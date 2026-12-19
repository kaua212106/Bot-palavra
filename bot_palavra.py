"""
bot_palavra.py - Bot de Discord da Palavra do Dia.

Recursos:
  - Cria sozinho os canais palavra-do-dia e configuração-palavra (se não existirem).
  - Vários envios por dia (cada um com horário, livro e tradução próprios).
  - Painel interativo + comandos / para configurar tudo.
  - Áudio (voz neural, edge-tts): mp3 anexado ou botão "Ouvir"; voz e velocidade configuráveis.
  - Cópia local da Bíblia (não depende da internet para ler versículos).
  - /versiculo: qualquer membro pede um versículo (referência, livro ou tema).
  - Plano de leitura: um capítulo por envio, em ordem.
  - Datas especiais (Natal, Páscoa, Dia das Mães...) + datas personalizadas.
  - Thread automática, alerta de falhas e pedidos de oração.

Instalação:
  pip install -U "discord.py>=2.3" tzdata edge-tts
  export DISCORD_TOKEN="seu_token"     (Windows: set DISCORD_TOKEN=seu_token)
  python bot_palavra.py

Convite do bot: escopos "bot" e "applications.commands".
Permissões: Administrador (ou, no mínimo, Gerenciar Canais, Ver Canais, Enviar
Mensagens, Inserir Links, Anexar Arquivos, Adicionar Reações e Criar Tópicos).
Fonte dos textos: https://bolls.life (gratuita, sem chave).
"""

import asyncio
import copy
import hashlib
import html
import importlib.util
import io
import json
import os
import random
import re
import time
import unicodedata
import zipfile
from datetime import date, datetime, timedelta
from typing import Optional
from urllib.parse import quote
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError, available_timezones

import aiohttp
import discord
from discord import app_commands
from discord.ext import tasks

# ----------------------------------------------------------------- CONFIG ---
CANAL_VERSICULO = "palavra-do-dia"
CANAL_CONFIG = "configuração-palavra"
CANAL_ORACAO = "pedidos-de-oração"
ARQUIVO_CONFIG = "config_palavra.json"
DIR_BIBLIAS = "biblias"
DIR_AUDIO = "audio_cache"

AUTO_BAIXAR = True       # baixa a Bíblia local das traduções usadas ao iniciar
MAX_ENVIOS = 12          # máximo de horários por dia
MAX_DATAS = 20           # máximo de datas personalizadas
TOLERANCIA_MIN = 10      # se o bot estava fora do ar, ainda envia até X min depois
MAX_HISTORICO = 300      # versículos lembrados para não repetir
MAX_MSGS = 40            # mensagens lembradas para o botão "Ouvir"
MAX_ORACOES = 300        # pedidos de oração lembrados
MAX_PAGINAS = 6          # máximo de mensagens para um capítulo longo
AUDIO_MAX_CHARS = 15000  # texto máximo lido em um áudio
HEADERS = {"User-Agent": "bot-palavra/3.0"}

PADRAO = {
    "fuso": "America/Sao_Paulo",
    "livro": "todos",              # todos | AT | NT | código de livro (ex: PSA)
    "traducao": "ARA",
    "ativo": True,
    "cargo_id": None,
    "envios": [
        {"id": 1, "hora": "08:00", "livro": None, "traducao": None,
         "ultimo_envio": None}
    ],
    "prox_id": 2,
    "canal_envio_id": None,
    "canal_config_id": None,
    "painel_canal_id": None,
    "painel_msg_id": None,
    # aparência
    "titulo": "📖 Palavra do Dia",
    "saudacao": "",
    "reacao": "🙏",
    "formato": "embed",            # embed | texto
    "evitar_repetir": True,
    "historico": [],
    # áudio
    "audio_modo": "botao",         # desligado | anexo | botao
    "voz": "pt-BR-AntonioNeural",
    "velocidade": 0,               # -30 a +30 (%)
    "audio_ler_ref": True,
    "msgs": {},                    # mensagens com botão "Ouvir"
    # extras
    "modo": "aleatorio",           # aleatorio | plano
    "plano_prox": None,            # ["JHN", 5]
    "thread_auto": False,
    "datas_especiais": True,
    "datas_custom": [],
    "alerta_falha": True,
    "oracao_ativo": True,
    "oracao_canal_id": None,
    "oracoes": {},
}

TRADUCOES = {
    "ARA": "Almeida Revista e Atualizada (1993)",
    "NVIPT": "Nova Versão Internacional",
    "OL": "O Livro",
    "KJV": "King James Version (inglês)",
    "WEB": "World English Bible (inglês)",
}
IDIOMA = {"ARA": "pt", "NVIPT": "pt", "OL": "pt", "KJV": "en", "WEB": "en"}
# nomes antigos (versões anteriores do bot) -> novos
ALIAS_TRAD = {"almeida": "ARA", "kjv": "KJV", "web": "WEB", "bbe": "KJV"}

AUDIO_MODOS = {
    "desligado": "🔇 Desligado",
    "anexo": "📎 Anexar mp3 em cada mensagem",
    "botao": "🔊 Botão «Ouvir» na mensagem",
}
VOZES = {  # voz -> (nome, gênero)
    "pt-BR-AntonioNeural": ("Antônio — Brasil (masculina)", "M"),
    "pt-BR-FranciscaNeural": ("Francisca — Brasil (feminina)", "F"),
    "pt-BR-ThalitaMultilingualNeural": ("Thalita — Brasil (feminina)", "F"),
    "pt-PT-DuarteNeural": ("Duarte — Portugal (masculina)", "M"),
    "pt-PT-RaquelNeural": ("Raquel — Portugal (feminina)", "F"),
}
VOZ_INGLES = {"M": "en-US-GuyNeural", "F": "en-US-JennyNeural"}  # p/ KJV e WEB
VELOCIDADES = [
    (-30, "Muito lenta (-30%)"), (-15, "Lenta (-15%)"), (0, "Normal"),
    (15, "Rápida (+15%)"), (30, "Muito rápida (+30%)"),
]

# código da API -> (nome em português, apelidos extras). A ordem é a da Bíblia.
LIVROS = {
    "GEN": ("Gênesis", []), "EXO": ("Êxodo", []), "LEV": ("Levítico", []),
    "NUM": ("Números", []), "DEU": ("Deuteronômio", []), "JOS": ("Josué", []),
    "JDG": ("Juízes", []), "RUT": ("Rute", []), "1SA": ("1 Samuel", []),
    "2SA": ("2 Samuel", []), "1KI": ("1 Reis", []), "2KI": ("2 Reis", []),
    "1CH": ("1 Crônicas", []), "2CH": ("2 Crônicas", []), "EZR": ("Esdras", []),
    "NEH": ("Neemias", []), "EST": ("Ester", []), "JOB": ("Jó", []),
    "PSA": ("Salmos", ["salmo"]), "PRO": ("Provérbios", []),
    "ECC": ("Eclesiastes", []),
    "SNG": ("Cantares", ["cantico dos canticos", "cantares de salomao"]),
    "ISA": ("Isaías", []), "JER": ("Jeremias", []), "LAM": ("Lamentações", []),
    "EZK": ("Ezequiel", []), "DAN": ("Daniel", []), "HOS": ("Oséias", []),
    "JOL": ("Joel", []), "AMO": ("Amós", []), "OBA": ("Obadias", []),
    "JON": ("Jonas", []), "MIC": ("Miquéias", []), "NAM": ("Naum", []),
    "HAB": ("Habacuque", []), "ZEP": ("Sofonias", []), "HAG": ("Ageu", []),
    "ZEC": ("Zacarias", []), "MAL": ("Malaquias", []),
    "MAT": ("Mateus", []), "MRK": ("Marcos", []), "LUK": ("Lucas", []),
    "JHN": ("João", []), "ACT": ("Atos", ["atos dos apostolos"]),
    "ROM": ("Romanos", []), "1CO": ("1 Coríntios", []),
    "2CO": ("2 Coríntios", []), "GAL": ("Gálatas", []), "EPH": ("Efésios", []),
    "PHP": ("Filipenses", []), "COL": ("Colossenses", []),
    "1TH": ("1 Tessalonicenses", []), "2TH": ("2 Tessalonicenses", []),
    "1TI": ("1 Timóteo", []), "2TI": ("2 Timóteo", []), "TIT": ("Tito", []),
    "PHM": ("Filemom", []), "HEB": ("Hebreus", []), "JAS": ("Tiago", []),
    "1PE": ("1 Pedro", []), "2PE": ("2 Pedro", []), "1JN": ("1 João", []),
    "2JN": ("2 João", []), "3JN": ("3 João", []), "JUD": ("Judas", []),
    "REV": ("Apocalipse", []),
}
ORDEM = list(LIVROS)  # 66 códigos, na ordem da Bíblia
ESCOPOS = {"todos", "AT", "NT"}

# número de capítulos de cada livro
_CAPS = [50, 40, 27, 36, 34, 24, 21, 4, 31, 24, 22, 25, 29, 36, 10, 13, 10, 42,
         150, 31, 12, 8, 66, 52, 5, 48, 12, 14, 3, 9, 1, 4, 7, 3, 3, 3, 2, 14, 4,
         28, 16, 24, 21, 28, 16, 16, 13, 6, 6, 4, 4, 5, 3, 6, 4, 3, 1, 13, 5, 5,
         3, 5, 1, 1, 1, 22]
CAPITULOS = dict(zip(ORDEM, _CAPS))


def normalizar(txt: str) -> str:
    """minúsculas, sem acento e sem espaços/pontuação simples (para comparar nomes)."""
    txt = unicodedata.normalize("NFD", txt.lower())
    txt = "".join(c for c in txt if unicodedata.category(c) != "Mn")
    return re.sub(r"[\s\-_.]+", "", txt)


def simplificar(txt: str) -> str:
    """minúsculas e sem acento, mantendo os espaços (para buscar palavras)."""
    txt = unicodedata.normalize("NFD", txt.lower())
    return "".join(c for c in txt if unicodedata.category(c) != "Mn")


INDICE_LIVROS = {}
for _cod, (_nome, _apelidos) in LIVROS.items():
    INDICE_LIVROS[normalizar(_nome)] = _cod
    for _ap in _apelidos:
        INDICE_LIVROS[normalizar(_ap)] = _cod

ATALHOS_LIVRO = {
    "todos": "todos", "todo": "todos", "aleatorio": "todos",
    "at": "AT", "antigotestamento": "AT",
    "nt": "NT", "novotestamento": "NT",
}


def resolver_livro(texto: str):
    """Aceita código, nome em português ou atalho. Retorna None se não achar."""
    if texto in LIVROS or texto in ESCOPOS:
        return texto
    chave = normalizar(texto)
    return ATALHOS_LIVRO.get(chave) or INDICE_LIVROS.get(chave)


def nome_livro_config(valor: str) -> str:
    if valor == "todos":
        return "Bíblia inteira (aleatório)"
    if valor == "AT":
        return "Antigo Testamento"
    if valor == "NT":
        return "Novo Testamento"
    return LIVROS[valor][0]


def cods_escopo(escopo: str) -> list:
    if escopo == "AT":
        return ORDEM[:39]
    if escopo == "NT":
        return ORDEM[39:]
    if escopo in LIVROS:
        return [escopo]
    return ORDEM


def lista_capitulos(escopo: str) -> list:
    return [(cod, n) for cod in cods_escopo(escopo)
            for n in range(1, CAPITULOS[cod] + 1)]


def parse_hora(valor: str):
    """'8:30', '08:30', '7h30', '20h' -> 'HH:MM' (ou None)."""
    m = re.fullmatch(r"\s*(\d{1,2})\s*(?:[:hH]\s*(\d{1,2})?)?\s*", valor or "")
    if not m:
        return None
    h, mi = int(m.group(1)), int(m.group(2) or 0)
    if not (0 <= h <= 23 and 0 <= mi <= 59):
        return None
    return f"{h:02d}:{mi:02d}"


def fuso_valido(nome: str) -> bool:
    try:
        ZoneInfo(nome)
        return True
    except (ZoneInfoNotFoundError, ValueError):
        return False


def parse_livro_opcional(txt: Optional[str]):
    """'' / 'padrão' -> (True, None) | livro válido -> (True, cod) | (False, None)."""
    txt = (txt or "").strip()
    if txt == "" or normalizar(txt) == "padrao":
        return True, None
    cod = resolver_livro(txt)
    return (cod is not None), cod


def parse_traducao_opcional(txt: Optional[str]):
    txt = (txt or "").strip()
    if txt == "" or normalizar(txt) == "padrao":
        return True, None
    t = ALIAS_TRAD.get(txt.lower(), txt.upper())
    return (t in TRADUCOES), (t if t in TRADUCOES else None)


def parse_referencia(txt: str):
    """'João 3:16', 'Salmos 23:1-3', 'Salmos 23' -> (cod, cap, ini, fim) ou None."""
    m = re.fullmatch(
        r"\s*(.+?)\s+(\d+)(?:\s*[:.,]\s*(\d+)(?:\s*[-–]\s*(\d+))?)?\s*", txt or "")
    if not m:
        return None
    cod = resolver_livro(m.group(1))
    if cod not in LIVROS:
        return None
    cap = int(m.group(2))
    if not 1 <= cap <= CAPITULOS[cod]:
        return None
    ini = int(m.group(3)) if m.group(3) else None
    fim = int(m.group(4)) if m.group(4) else ini
    if ini is not None and fim is not None and fim < ini:
        ini, fim = fim, ini
    return cod, cap, ini, fim


def parse_dia_mes(txt: str):
    m = re.fullmatch(r"\s*(\d{1,2})\s*[/.\-]\s*(\d{1,2})\s*", txt or "")
    if not m:
        return None
    dia, mes = int(m.group(1)), int(m.group(2))
    try:
        date(2024, mes, dia)  # 2024 é bissexto: aceita 29/02
    except ValueError:
        return None
    return dia, mes


def sn(valor: bool) -> str:
    return "Sim" if valor else "Não"


# ---------------------------------------------------------- PERSISTÊNCIA ---
def carregar() -> dict:
    if os.path.exists(ARQUIVO_CONFIG):
        with open(ARQUIVO_CONFIG, "r", encoding="utf-8") as f:
            return json.load(f)
    return {}


def salvar() -> None:
    tmp = ARQUIVO_CONFIG + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(dados, f, ensure_ascii=False, indent=2)
    os.replace(tmp, ARQUIVO_CONFIG)


dados = carregar()


def cfg(guild_id: int) -> dict:
    chave = str(guild_id)
    if chave not in dados:
        dados[chave] = copy.deepcopy(PADRAO)
    c = dados[chave]
    for k, v in PADRAO.items():  # garante chaves novas em configs antigas
        if k not in c:
            c[k] = copy.deepcopy(v)
    if "hora" in c:  # migra config da versão 1 (um horário só)
        c["envios"] = [{
            "id": 1, "hora": c.pop("hora"), "livro": None, "traducao": None,
            "ultimo_envio": c.pop("ultimo_envio", None),
        }]
        c["prox_id"] = 2
    if c["traducao"] in ALIAS_TRAD:  # migra nomes de tradução antigos
        c["traducao"] = ALIAS_TRAD[c["traducao"]]
    for e in c["envios"]:
        if e.get("traducao") in ALIAS_TRAD:
            e["traducao"] = ALIAS_TRAD[e["traducao"]]
    return c


def aparar(d: dict, limite: int) -> None:
    """Mantém só os últimos `limite` itens de um dict."""
    while len(d) > limite:
        d.pop(next(iter(d)))


def marcar_se_passou(c: dict, envio: dict) -> None:
    """Se o horário de hoje já passou, só começa a valer amanhã."""
    try:
        agora = datetime.now(ZoneInfo(c["fuso"]))
    except ZoneInfoNotFoundError:
        return
    h, m = map(int, envio["hora"].split(":"))
    if agora.hour * 60 + agora.minute >= h * 60 + m:
        envio["ultimo_envio"] = agora.date().isoformat()
    else:
        envio["ultimo_envio"] = None


def desc_envio(c: dict, e: dict) -> str:
    if e["livro"]:
        livro = nome_livro_config(e["livro"])
    else:
        livro = f"padrão ({nome_livro_config(c['livro'])})"
    extra = f" • {e['traducao']}" if e["traducao"] else ""
    return f"`{e['hora']}` — {livro}{extra}"


def aplicar_envio(c, hora_txt, livro_txt, traducao_txt, envio=None):
    """Cria ou edita um envio. Retorna (ok, mensagem)."""
    hora = parse_hora(hora_txt)
    if hora is None:
        return False, "⚠️ Horário inválido. Exemplos: `08:00`, `7h30`, `20h`."
    ok, livro = parse_livro_opcional(livro_txt)
    if not ok:
        return False, "⚠️ Não reconheci esse livro. Ex: `Salmos`, `João`, `AT`, `NT`."
    ok, traducao = parse_traducao_opcional(traducao_txt)
    if not ok:
        return False, f"⚠️ Tradução inválida. Opções: {', '.join(TRADUCOES)}."
    if any(e is not envio and e["hora"] == hora for e in c["envios"]):
        return False, f"⚠️ Já existe um envio às **{hora}**."
    if envio is None:
        if len(c["envios"]) >= MAX_ENVIOS:
            return False, f"⚠️ Limite de {MAX_ENVIOS} envios por dia atingido."
        envio = {"id": c["prox_id"]}
        c["prox_id"] += 1
        c["envios"].append(envio)
    envio.update(hora=hora, livro=livro, traducao=traducao)
    marcar_se_passou(c, envio)
    salvar()
    return True, f"⏰ Envio salvo: {desc_envio(c, envio)}"


# ------------------------------------------------- TEXTO: HTML / PASSAGEM ---
def limpar_html(txt: str) -> str:
    """O bolls.life devolve o texto em HTML: tira tags e marcações."""
    txt = re.sub(r"<S>.*?</S>", "", txt, flags=re.I | re.S)
    txt = re.sub(r"<br\s*/?>", " ", txt, flags=re.I)
    txt = re.sub(r"<[^>]+>", "", txt)
    return re.sub(r"\s+", " ", html.unescape(txt)).strip()


def mk_passagem(traducao: str, cod: str, cap: int, itens: list, tipo: str) -> dict:
    """tipo: versiculo (1 verso) | trecho (vários) | capitulo (inteiro)."""
    return {
        "cod": cod, "livro": LIVROS[cod][0], "capitulo": cap,
        "versos": itens, "tipo": tipo, "traducao": traducao,
        "traducao_nome": TRADUCOES.get(traducao, traducao),
    }


def ref_passagem(p: dict) -> str:
    if p["tipo"] == "capitulo":
        return f"{p['livro']} {p['capitulo']}"
    a, b = p["versos"][0][0], p["versos"][-1][0]
    if a == b:
        return f"{p['livro']} {p['capitulo']}:{a}"
    return f"{p['livro']} {p['capitulo']}:{a}-{b}"


def paginar(linhas: list, limite: int) -> list:
    pags, atual = [], ""
    for linha in linhas:
        linha = linha[:limite]
        if atual and len(atual) + 1 + len(linha) > limite:
            pags.append(atual)
            atual = linha
        else:
            atual = f"{atual}\n{linha}" if atual else linha
    if atual:
        pags.append(atual)
    if len(pags) > MAX_PAGINAS:
        pags = pags[:MAX_PAGINAS]
        pags[-1] += "\n… _(a leitura continua na sua Bíblia)_"
    return pags or ["…"]


# --------------------------------------------------- BÍBLIA LOCAL + API ---
_biblias: dict = {}     # traducao -> {cod: {cap: {ver: texto}}}
_indices: dict = {}     # (traducao, escopo) -> [(cod, cap, ver)]
_cache_cap: dict = {}   # (traducao, cod, cap) -> {ver: texto}  (API)


def caminho_local(traducao: str) -> str:
    return os.path.join(DIR_BIBLIAS, f"{traducao}.json")


def carregar_local(traducao: str):
    """Carrega a Bíblia baixada (ou None se não houver)."""
    if traducao in _biblias:
        return _biblias[traducao]
    caminho = caminho_local(traducao)
    if not os.path.exists(caminho):
        return None
    try:
        with open(caminho, "r", encoding="utf-8") as f:
            bruto = json.load(f)
        _biblias[traducao] = {
            cod: {int(cap): {int(v): t for v, t in vs.items()}
                  for cap, vs in caps.items()}
            for cod, caps in bruto.items()
        }
    except Exception as e:
        print(f"[erro] Bíblia local {traducao} inválida: {type(e).__name__}: {e}")
        return None
    return _biblias[traducao]


def indice_local(traducao: str, escopo: str):
    chave = (traducao, escopo)
    if chave in _indices:
        return _indices[chave]
    b = carregar_local(traducao)
    if not b:
        return None
    lista = [(cod, cap, ver) for cod in cods_escopo(escopo) if cod in b
             for cap, vs in b[cod].items() for ver in vs]
    _indices[chave] = lista
    return lista


def _gravar_local(traducao: str, estrutura: dict) -> None:
    os.makedirs(DIR_BIBLIAS, exist_ok=True)
    caminho = caminho_local(traducao)
    tmp = caminho + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(estrutura, f, ensure_ascii=False)
    os.replace(tmp, caminho)


async def baixar_biblia_local(traducao: str):
    """Baixa a tradução inteira. Retorna (ok, mensagem)."""
    if traducao not in TRADUCOES:
        return False, "tradução desconhecida"
    base = f"https://bolls.life/static/translations/{traducao}"
    timeout = aiohttp.ClientTimeout(total=300)
    bruto, erros = None, []
    async with aiohttp.ClientSession(timeout=timeout, headers=HEADERS) as s:
        try:
            async with s.get(base + ".json") as r:
                if r.status != 200:
                    raise RuntimeError(f"HTTP {r.status}")
                bruto = await r.json(content_type=None)
        except Exception as e:
            erros.append(f"json: {type(e).__name__}: {e}")
            try:  # plano B: versão zipada
                async with s.get(base + ".zip") as r:
                    if r.status != 200:
                        raise RuntimeError(f"HTTP {r.status}")
                    conteudo = await r.read()
                with zipfile.ZipFile(io.BytesIO(conteudo)) as z:
                    nome = next(n for n in z.namelist() if n.lower().endswith(".json"))
                    bruto = json.loads(z.read(nome).decode("utf-8"))
            except Exception as e2:
                erros.append(f"zip: {type(e2).__name__}: {e2}")
    if bruto is None:
        return False, " | ".join(erros)[:400]
    if isinstance(bruto, dict):
        bruto = bruto.get("verses") or []
    estrutura, n = {}, 0
    for item in bruto:
        try:
            b = int(item["book"])
            cap = int(item["chapter"])
            ver = int(item["verse"])
            texto = limpar_html(item["text"])
        except (KeyError, ValueError, TypeError):
            continue
        if not (1 <= b <= 66) or not texto:
            continue
        estrutura.setdefault(ORDEM[b - 1], {}).setdefault(str(cap), {})[str(ver)] = texto
        n += 1
    if n < 1000:
        exemplo = str(bruto[0])[:150] if bruto else "vazio"
        return False, f"arquivo em formato inesperado ({n} versículos lidos; exemplo: {exemplo})"
    await asyncio.to_thread(_gravar_local, traducao, estrutura)
    _biblias.pop(traducao, None)
    for chave in [k for k in _indices if k[0] == traducao]:
        _indices.pop(chave, None)
    return True, f"{n} versículos"


def traducoes_em_uso() -> set:
    usadas = {PADRAO["traducao"]}
    for c in dados.values():
        usadas.add(c.get("traducao", PADRAO["traducao"]))
        for e in c.get("envios", []):
            if e.get("traducao"):
                usadas.add(e["traducao"])
    return {t for t in usadas if t in TRADUCOES}


async def baixar_pendentes() -> None:
    for t in sorted(traducoes_em_uso()):
        if os.path.exists(caminho_local(t)):
            continue
        print(f"[info] baixando Bíblia local ({t})...")
        ok, msg = await baixar_biblia_local(t)
        print(f"[info] Bíblia local {t}: {'ok - ' if ok else 'FALHOU - '}{msg}")


def status_local() -> str:
    linhas = []
    for t, nome in TRADUCOES.items():
        p = caminho_local(t)
        if os.path.exists(p):
            linhas.append(f"✅ **{t}** — baixada ({os.path.getsize(p) / 1e6:.1f} MB)")
        else:
            linhas.append(f"❌ **{t}** — não baixada ({nome})")
    return "\n".join(linhas)


def nova_sessao() -> aiohttp.ClientSession:
    return aiohttp.ClientSession(
        timeout=aiohttp.ClientTimeout(total=15), headers=HEADERS)


async def _json(sessao: aiohttp.ClientSession, url: str):
    async with sessao.get(url) as r:
        if r.status != 200:
            raise RuntimeError(f"HTTP {r.status} em {url}")
        return await r.json(content_type=None)


async def obter_capitulo(traducao: str, cod: str, cap: int) -> dict:
    """{versículo: texto}. Usa a Bíblia local; senão a API. Levanta exceção se falhar."""
    b = carregar_local(traducao)
    if b and cod in b and cap in b[cod]:
        return b[cod][cap]
    chave = (traducao, cod, cap)
    if chave in _cache_cap:
        return _cache_cap[chave]
    async with nova_sessao() as s:
        j = await _json(
            s, f"https://bolls.life/get-text/{traducao}/{ORDEM.index(cod) + 1}/{cap}/")
    d = {}
    for v in j or []:
        texto = limpar_html(v.get("text", ""))
        if texto:
            d[int(v["verse"])] = texto
    if not d:
        raise RuntimeError(f"capítulo vazio ({cod} {cap})")
    if len(_cache_cap) > 300:
        _cache_cap.clear()
    _cache_cap[chave] = d
    return d


async def buscar_versiculo_api(traducao: str, livro: str):
    """Versículo aleatório pela API. Retorna (dict, None) ou (None, erro)."""
    erros = []
    async with nova_sessao() as s:
        if livro == "todos":
            try:
                j = await _json(s, f"https://bolls.life/get-random-verse/{traducao}/")
                cod = ORDEM[int(j["book"]) - 1]
                texto = limpar_html(j["text"])
                if texto:
                    return {"cod": cod, "cap": int(j["chapter"]),
                            "ver": int(j["verse"]), "texto": texto}, None
            except Exception as e:
                erros.append(f"{type(e).__name__}: {e}")
        cods = cods_escopo(livro)
        for _ in range(3):
            try:
                cod = random.choice(cods)
                cap = random.randint(1, CAPITULOS[cod])
                d = await obter_capitulo(traducao, cod, cap)
                ver = random.choice(list(d))
                return {"cod": cod, "cap": cap, "ver": ver, "texto": d[ver]}, None
            except Exception as e:
                erros.append(f"{type(e).__name__}: {e}")
    print(f"[erro] buscar_versiculo_api: {erros}")
    return None, " | ".join(erros[-3:])[:500]


async def passagem_aleatoria(traducao: str, livro: str):
    """Versículo aleatório. Retorna (passagem, None) ou (None, erro)."""
    lista = indice_local(traducao, livro)
    if lista:
        cod, cap, ver = random.choice(lista)
        texto = carregar_local(traducao)[cod][cap][ver]
        return mk_passagem(traducao, cod, cap, [(ver, texto)], "versiculo"), None
    v, erro = await buscar_versiculo_api(traducao, livro)
    if v is None:
        return None, erro
    return mk_passagem(traducao, v["cod"], v["cap"], [(v["ver"], v["texto"])],
                       "versiculo"), None


async def passagem_ref(traducao: str, cod: str, cap: int,
                       ini: Optional[int] = None, fim: Optional[int] = None) -> dict:
    d = await obter_capitulo(traducao, cod, cap)
    if ini is None:
        return mk_passagem(traducao, cod, cap, sorted(d.items()), "capitulo")
    fim = fim or ini
    itens = [(n, t) for n, t in sorted(d.items()) if ini <= n <= fim]
    if not itens:
        raise RuntimeError(f"versículo não encontrado em {LIVROS[cod][0]} {cap}")
    return mk_passagem(traducao, cod, cap, itens,
                       "versiculo" if len(itens) == 1 else "trecho")


def posicao_plano(c: dict):
    """(índice, lista de capítulos do escopo) da próxima leitura do plano."""
    lista = lista_capitulos(c["livro"])
    prox = tuple(c["plano_prox"]) if c["plano_prox"] else None
    idx = lista.index(prox) if prox in lista else 0
    return idx, lista


async def passagem_plano(c: dict, traducao: str):
    idx, lista = posicao_plano(c)
    cod, cap = lista[idx]
    p = await passagem_ref(traducao, cod, cap)
    p["plano"] = (idx + 1, len(lista))
    return p, idx


async def passagem_tema(traducao: str, tema: str) -> dict:
    """Procura um versículo sobre um tema (busca da API; plano B: busca local)."""
    achados = []
    try:
        async with nova_sessao() as s:
            urls = (
                f"https://bolls.life/v2/find/{traducao}?search={quote(tema)}&limit=15",
                f"https://bolls.life/search/{traducao}/?search={quote(tema)}",
            )
            for url in urls:
                try:
                    j = await _json(s, url)
                except Exception:
                    continue
                res = j.get("results", []) if isinstance(j, dict) else j
                achados = [r for r in res if isinstance(r, dict) and r.get("text")]
                if achados:
                    break
    except Exception as e:
        print(f"[erro] passagem_tema: {type(e).__name__}: {e}")
    curtos = [r for r in achados if len(limpar_html(r["text"])) <= 500]
    if curtos or achados:
        r = random.choice(curtos or achados)
        cod = ORDEM[int(r["book"]) - 1]
        return mk_passagem(traducao, cod, int(r["chapter"]),
                           [(int(r["verse"]), limpar_html(r["text"]))], "versiculo")
    b = carregar_local(traducao)
    if b:
        termos = simplificar(tema).split()
        ocorr = [(cod, cap, ver, t) for cod, caps in b.items()
                 for cap, vs in caps.items() for ver, t in vs.items()
                 if termos and all(x in simplificar(t) for x in termos)]
        if ocorr:
            cod, cap, ver, t = random.choice(ocorr)
            return mk_passagem(traducao, cod, cap, [(ver, t)], "versiculo")
    raise RuntimeError("nenhum versículo encontrado para esse tema")


async def buscar_sem_repetir(c: dict, traducao: str, livro: str):
    tentativas = 8 if c["evitar_repetir"] else 1
    p, erro = None, None
    for _ in range(tentativas):
        p, erro = await passagem_aleatoria(traducao, livro)
        if p is None:
            return None, erro
        if not c["evitar_repetir"] or chave_historico(p) not in c["historico"]:
            break
    return p, None


def chave_historico(p: dict) -> str:
    return f"{p['cod']} {p['capitulo']}:{p['versos'][0][0]}"


# ---------------------------------------------------------- DATAS ESPECIAIS ---
def pascoa(ano: int) -> date:
    """Domingo de Páscoa (algoritmo de Meeus/Jones/Butcher)."""
    a, b, c = ano % 19, ano // 100, ano % 100
    d, e = b // 4, b % 4
    f = (b + 8) // 25
    g = (b - f + 1) // 3
    h = (19 * a + b - d - g + 15) % 30
    i, k = c // 4, c % 4
    l = (32 + 2 * e + 2 * i - h - k) % 7
    m = (a + 11 * h + 22 * l) // 451
    mes = (h + l - 7 * m + 114) // 31
    dia = ((h + l - 7 * m + 114) % 31) + 1
    return date(ano, mes, dia)


def enesimo_dia_semana(ano: int, mes: int, dia_semana: int, n: int) -> date:
    """n-ésimo dia da semana do mês (segunda=0 ... domingo=6)."""
    primeiro = date(ano, mes, 1)
    desloc = (dia_semana - primeiro.weekday()) % 7
    return primeiro + timedelta(days=desloc + 7 * (n - 1))


def datas_builtin(ano: int) -> dict:
    p = pascoa(ano)
    return {
        date(ano, 1, 1): ("Ano Novo", "🎆 Feliz Ano Novo!", ("LAM", 3, 22, 23)),
        p - timedelta(days=2): ("Sexta-feira Santa", "✝️ Sexta-feira Santa", ("ISA", 53, 5, 5)),
        p: ("Páscoa", "🕊️ Feliz Páscoa! Ele ressuscitou!", ("MAT", 28, 5, 6)),
        p + timedelta(days=49): ("Pentecostes", "🔥 Feliz Pentecostes!", ("ACT", 2, 1, 4)),
        enesimo_dia_semana(ano, 5, 6, 2): ("Dia das Mães", "💐 Feliz Dia das Mães!", ("PRO", 31, 28, 29)),
        enesimo_dia_semana(ano, 8, 6, 2): ("Dia dos Pais", "👨‍👧 Feliz Dia dos Pais!", ("PRO", 20, 7, 7)),
        enesimo_dia_semana(ano, 11, 3, 4): ("Ação de Graças", "🙏 Dia de Ação de Graças!", ("1TH", 5, 18, 18)),
        enesimo_dia_semana(ano, 12, 6, 2): ("Dia da Bíblia", "📖 Feliz Dia da Bíblia!", ("PSA", 119, 105, 105)),
        date(ano, 12, 25): ("Natal", "🎄 Feliz Natal!", ("LUK", 2, 10, 11)),
    }


def achar_data_especial(c: dict, hoje: date):
    for d in c["datas_custom"]:
        if d["dia"] == hoje.day and d["mes"] == hoje.month:
            ref = parse_referencia(d["ref"]) if d["ref"] else None
            return {"nome": "Data especial", "saudacao": d["mensagem"], "ref": ref}
    if c["datas_especiais"]:
        item = datas_builtin(hoje.year).get(hoje)
        if item:
            nome, saudacao, ref = item
            return {"nome": nome, "saudacao": saudacao, "ref": ref}
    return None


# ------------------------------------------------------------------ ÁUDIO ---
_ultima_limpeza_audio = 0.0


def edge_tts_ok() -> bool:
    return importlib.util.find_spec("edge_tts") is not None


def fmt_vel(v: int) -> str:
    return "normal" if v == 0 else f"{v:+d}%"


def voz_efetiva(c: dict, traducao: str) -> str:
    if IDIOMA.get(traducao, "pt") == "pt":
        return c["voz"]
    genero = VOZES.get(c["voz"], ("", "M"))[1]
    return VOZ_INGLES[genero]


def texto_para_audio(c: dict, p: dict) -> str:
    corpo = " ".join(t for _, t in p["versos"])
    if not (c["audio_ler_ref"] and IDIOMA.get(p["traducao"], "pt") == "pt"):
        return corpo[:AUDIO_MAX_CHARS]
    if p["tipo"] == "capitulo":
        cab = f"{p['livro']}, capítulo {p['capitulo']}."
    else:
        a, b = p["versos"][0][0], p["versos"][-1][0]
        if a == b:
            cab = f"{p['livro']}, capítulo {p['capitulo']}, versículo {a}."
        else:
            cab = f"{p['livro']}, capítulo {p['capitulo']}, versículos {a} a {b}."
    return f"{cab} {corpo}"[:AUDIO_MAX_CHARS]


def limpar_audio_antigo() -> None:
    global _ultima_limpeza_audio
    if time.time() - _ultima_limpeza_audio < 3600:
        return
    _ultima_limpeza_audio = time.time()
    if not os.path.isdir(DIR_AUDIO):
        return
    limite = time.time() - 7 * 86400
    for nome in os.listdir(DIR_AUDIO):
        caminho = os.path.join(DIR_AUDIO, nome)
        try:
            if os.path.getmtime(caminho) < limite:
                os.remove(caminho)
        except OSError:
            pass


async def gerar_audio(texto: str, voz: str, velocidade: int) -> str:
    """Gera (ou reaproveita do cache) o mp3. Retorna o caminho do arquivo."""
    if not edge_tts_ok():
        raise RuntimeError("biblioteca edge-tts não instalada (pip install edge-tts)")
    import edge_tts
    os.makedirs(DIR_AUDIO, exist_ok=True)
    limpar_audio_antigo()
    chave = hashlib.sha1(texto.encode("utf-8")).hexdigest()[:16]
    caminho = os.path.join(DIR_AUDIO, f"{chave}_{voz}_{velocidade}.mp3")
    if os.path.exists(caminho) and os.path.getsize(caminho) > 0:
        return caminho
    tmp = caminho + ".tmp"
    comunicar = edge_tts.Communicate(texto, voz, rate=f"{velocidade:+d}%")
    await asyncio.wait_for(comunicar.save(tmp), timeout=180)
    os.replace(tmp, caminho)
    return caminho


async def audio_de_texto(guild: Optional[discord.Guild], c: dict, texto: str,
                         traducao: str) -> str:
    caminho = await gerar_audio(texto, voz_efetiva(c, traducao), c["velocidade"])
    limite = guild.filesize_limit if guild else 10 * 1024 * 1024
    if os.path.getsize(caminho) > limite:
        raise RuntimeError("o áudio passou do limite de upload do servidor")
    return caminho


# ---------------------------------------------------------------- CANAIS ---
_travas: dict = {}


def _trava(guild_id: int) -> asyncio.Lock:
    return _travas.setdefault(guild_id, asyncio.Lock())


def achar_canal_config(guild: discord.Guild):
    c = cfg(guild.id)
    canal = guild.get_channel(c["canal_config_id"]) if c["canal_config_id"] else None
    if isinstance(canal, discord.TextChannel):
        return canal
    return discord.utils.get(guild.text_channels, name=CANAL_CONFIG)


def categoria_de_referencia(guild: discord.Guild):
    c = cfg(guild.id)
    for canal_id in (c["canal_config_id"], c["canal_envio_id"]):
        canal = guild.get_channel(canal_id) if canal_id else None
        if canal is not None and canal.category is not None:
            return canal.category
    ref = achar_canal_config(guild)
    return ref.category if ref else None


async def obter_canal_envio(guild: discord.Guild) -> discord.TextChannel:
    """Usa o canal salvo; senão o que tem o nome padrão; senão cria um novo."""
    async with _trava(guild.id):
        c = cfg(guild.id)
        canal = guild.get_channel(c["canal_envio_id"]) if c["canal_envio_id"] else None
        if isinstance(canal, discord.TextChannel):
            return canal
        canal = discord.utils.get(guild.text_channels, name=CANAL_VERSICULO)
        if canal is None:
            canal = await guild.create_text_channel(
                CANAL_VERSICULO, category=categoria_de_referencia(guild),
                topic="📖 Um versículo da Bíblia todo dia.",
                reason="Canal criado automaticamente pelo bot da Palavra do Dia")
            print(f"[info] {guild.name}: canal #{CANAL_VERSICULO} criado")
        c["canal_envio_id"] = canal.id
        salvar()
        return canal


async def obter_canal_config(guild: discord.Guild) -> discord.TextChannel:
    async with _trava(guild.id):
        c = cfg(guild.id)
        canal = achar_canal_config(guild)
        if canal is None:
            overwrites = {
                guild.default_role: discord.PermissionOverwrite(view_channel=False),
                guild.me: discord.PermissionOverwrite(
                    view_channel=True, send_messages=True, embed_links=True,
                    read_message_history=True, attach_files=True),
            }
            canal = await guild.create_text_channel(
                CANAL_CONFIG, overwrites=overwrites,
                topic="⚙️ Painel de configuração da Palavra do Dia",
                reason="Canal criado automaticamente pelo bot da Palavra do Dia")
            print(f"[info] {guild.name}: canal #{CANAL_CONFIG} criado")
        c["canal_config_id"] = canal.id
        salvar()
        return canal


async def obter_canal_oracao(guild: discord.Guild) -> discord.TextChannel:
    async with _trava(guild.id):
        c = cfg(guild.id)
        canal = guild.get_channel(c["oracao_canal_id"]) if c["oracao_canal_id"] else None
        if isinstance(canal, discord.TextChannel):
            return canal
        canal = discord.utils.get(guild.text_channels, name=CANAL_ORACAO)
        if canal is None:
            canal = await guild.create_text_channel(
                CANAL_ORACAO, category=categoria_de_referencia(guild),
                topic="🙏 Use /oracao para enviar um pedido de oração.",
                reason="Canal criado automaticamente pelo bot da Palavra do Dia")
            print(f"[info] {guild.name}: canal #{CANAL_ORACAO} criado")
        c["oracao_canal_id"] = canal.id
        salvar()
        return canal


async def garantir_painel(guild: discord.Guild) -> None:
    """Garante que o painel exista (e esteja com o layout mais novo)."""
    canal = await obter_canal_config(guild)
    c = cfg(guild.id)
    msg = None
    if c["painel_msg_id"] and c["painel_canal_id"] == canal.id:
        try:
            msg = await canal.fetch_message(c["painel_msg_id"])
            await msg.edit(embed=embed_painel(guild), view=PainelView())
        except (discord.NotFound, discord.Forbidden):
            msg = None
    if msg is None:
        msg = await canal.send(embed=embed_painel(guild), view=PainelView())
        c["painel_canal_id"] = canal.id
        c["painel_msg_id"] = msg.id
        salvar()


async def preparar_guild(guild: discord.Guild) -> None:
    try:
        await obter_canal_envio(guild)
        await garantir_painel(guild)
    except discord.Forbidden:
        print(f"[aviso] {guild.name}: sem permissão para criar canais/enviar mensagens")
    except Exception as e:
        print(f"[erro] preparar_guild({guild.name}): {type(e).__name__}: {e}")


async def alertar(guild: discord.Guild, msg: str) -> None:
    """Avisa no canal de configuração (se o alerta estiver ligado)."""
    if not cfg(guild.id)["alerta_falha"]:
        return
    canal = achar_canal_config(guild)
    if canal is None:
        return
    try:
        await canal.send(f"⚠️ {msg}", allowed_mentions=discord.AllowedMentions.none())
    except discord.HTTPException:
        pass


# ----------------------------------------------------------------- ENVIO ---
def montar_mensagens(c: dict, p: dict, mencao: Optional[str] = None,
                     especial: Optional[dict] = None) -> list:
    """Lista de (texto, embed) — um capítulo longo vira várias mensagens."""
    ref = ref_passagem(p)
    modo_embed = c["formato"] == "embed"
    if p.get("plano"):
        titulo = f"📖 Leitura do dia — {ref}"
    else:
        titulo = c["titulo"] + (f" • {especial['nome']}" if especial else "")
    if p["tipo"] == "versiculo":
        linhas = [f"*“{p['versos'][0][1]}”*"]
    else:
        linhas = [f"**{n}** {t}" for n, t in p["versos"]]
    rodape = f"{ref} • {p['traducao_nome']}"
    if p.get("plano"):
        rodape += f" • leitura {p['plano'][0]}/{p['plano'][1]}"
    topo = "\n".join(x for x in (
        mencao, (especial or {}).get("saudacao"), c["saudacao"].strip()) if x)
    paginas = paginar(linhas, 3800 if modo_embed else 1400)
    msgs = []
    for i, pg in enumerate(paginas):
        ultima = i == len(paginas) - 1
        if modo_embed:
            emb = discord.Embed(description=pg, color=discord.Color.gold())
            if i == 0:
                emb.title = titulo
            if ultima:
                emb.set_footer(text=rodape)
            msgs.append(((topo or None) if i == 0 else None, emb))
        else:
            partes = []
            if i == 0:
                if topo:
                    partes.append(topo)
                partes.append(f"**{titulo}**")
            partes.append(pg)
            if ultima:
                partes.append(f"— **{ref}** ({p['traducao_nome']})")
            msgs.append(("\n".join(partes), None))
    return msgs


async def enviar_versiculo(guild: discord.Guild, envio: Optional[dict] = None,
                           especial: Optional[dict] = None, teste: bool = False):
    """Retorna (ok, info): info = menção do canal (ok) ou motivo da falha."""
    c = cfg(guild.id)
    livro = (envio or {}).get("livro") or c["livro"]
    traducao = (envio or {}).get("traducao") or c["traducao"]

    try:
        canal = await obter_canal_envio(guild)
    except discord.Forbidden:
        return False, ("não tenho permissão de **Gerenciar Canais** para criar "
                       f"`#{CANAL_VERSICULO}`.")
    except discord.HTTPException as e:
        return False, f"erro ao localizar/criar o canal: {e}"

    plano_idx = None
    try:
        if especial and especial.get("ref"):
            cod, cap, ini, fim = especial["ref"]
            p = await passagem_ref(traducao, cod, cap, ini, fim)
        elif c["modo"] == "plano":
            p, plano_idx = await passagem_plano(c, traducao)
        else:
            p, erro = await buscar_sem_repetir(c, traducao, livro)
            if p is None:
                return False, f"falha ao buscar o versículo ({erro})"
    except Exception as e:
        return False, f"falha ao buscar o texto ({type(e).__name__}: {e})"

    mencao = f"<@&{c['cargo_id']}>" if c["cargo_id"] else None
    msgs = montar_mensagens(c, p, mencao, especial)

    # áudio
    arquivo, texto_audio = None, None
    if c["audio_modo"] != "desligado":
        texto_audio = texto_para_audio(c, p)
    if c["audio_modo"] == "anexo":
        try:
            caminho = await audio_de_texto(guild, c, texto_audio, p["traducao"])
            arquivo = discord.File(caminho, filename="palavra-do-dia.mp3")
        except Exception as e:
            print(f"[aviso] {guild.name}: áudio não gerado: {type(e).__name__}: {e}")
            await alertar(guild, f"Não consegui gerar o áudio de hoje: {e}")

    # postagem
    primeira = None
    try:
        for i, (texto, emb) in enumerate(msgs):
            kw = {"allowed_mentions": discord.AllowedMentions(
                everyone=False, users=False, roles=True)}
            if texto:
                kw["content"] = texto
            if emb:
                kw["embed"] = emb
            if i == 0:
                if arquivo:
                    kw["file"] = arquivo
                if c["audio_modo"] == "botao":
                    kw["view"] = OuvirView()
            m = await canal.send(**kw)
            if i == 0:
                primeira = m
    except discord.Forbidden:
        return False, f"não tenho permissão para enviar mensagens em {canal.mention}."
    except discord.HTTPException as e:
        return False, f"erro ao enviar a mensagem: {e}"

    if c["audio_modo"] == "botao" and primeira:
        c["msgs"][str(primeira.id)] = {"audio": texto_audio, "trad": p["traducao"]}
        aparar(c["msgs"], MAX_MSGS)
    if c["reacao"] and primeira:
        try:
            await primeira.add_reaction(c["reacao"])
        except discord.HTTPException:
            pass
    if c["thread_auto"] and primeira:
        try:
            await primeira.create_thread(
                name=f"{ref_passagem(p)} — comentários"[:100], auto_archive_duration=1440)
        except discord.HTTPException as e:
            print(f"[aviso] {guild.name}: não consegui criar a thread: {e}")

    if not teste:
        if plano_idx is not None:
            _, lista = posicao_plano(c)
            c["plano_prox"] = list(lista[(plano_idx + 1) % len(lista)])
        elif p["tipo"] == "versiculo" and not especial:
            c["historico"].append(chave_historico(p))
            c["historico"] = c["historico"][-MAX_HISTORICO:]
    salvar()
    return True, canal.mention


# ----------------------------------------------------------------- PAINEL ---
def proxima_leitura(c: dict) -> str:
    idx, lista = posicao_plano(c)
    cod, cap = lista[idx]
    return f"{LIVROS[cod][0]} {cap} ({idx + 1}/{len(lista)})"


def embed_painel(guild: discord.Guild) -> discord.Embed:
    c = cfg(guild.id)
    cargo = f"<@&{c['cargo_id']}>" if c["cargo_id"] else "ninguém"
    canal = (f"<#{c['canal_envio_id']}>" if c["canal_envio_id"]
             else f"#{CANAL_VERSICULO} (automático)")
    envios = sorted(c["envios"], key=lambda e: e["hora"])
    horarios = ("\n".join("⏰ " + desc_envio(c, e) for e in envios)
                or "Nenhum horário — toque em **Horários** e adicione.")
    emb = discord.Embed(
        title="⚙️ Painel da Palavra do Dia",
        description=("Use os botões e menus abaixo para configurar.\n"
                     "Só quem tem **Gerenciar Servidor** pode alterar."),
        color=discord.Color.gold(),
    )
    emb.add_field(name="Envio", value="✅ Ativo" if c["ativo"] else "⏸️ Pausado")
    emb.add_field(name="🌎 Fuso", value=c["fuso"])
    emb.add_field(name="📢 Canal", value=canal)
    emb.add_field(name="📚 Livro padrão", value=nome_livro_config(c["livro"]))
    emb.add_field(name="📜 Tradução padrão",
                  value=TRADUCOES.get(c["traducao"], c["traducao"]))
    emb.add_field(name="🔔 Cargo marcado", value=cargo)
    emb.add_field(name=f"⏰ Horários ({len(envios)}/{MAX_ENVIOS})",
                  value=horarios, inline=False)
    emb.add_field(
        name="🎨 Aparência",
        value=(f"{c['titulo']} • formato {'embed' if c['formato'] == 'embed' else 'texto'}"
               f" • reação {c['reacao'] or '—'}"
               f" • sem repetir: {sn(c['evitar_repetir']).lower()}"),
        inline=False)
    audio = AUDIO_MODOS[c["audio_modo"]]
    if c["audio_modo"] != "desligado":
        nome_voz = VOZES.get(c["voz"], (c["voz"],))[0].split(" — ")[0]
        audio += f" • {nome_voz} • {fmt_vel(c['velocidade'])}"
    emb.add_field(name="🔊 Áudio", value=audio, inline=False)
    if c["modo"] == "plano":
        conteudo = f"📖 plano de leitura (próxima: {proxima_leitura(c)})"
    else:
        conteudo = "🎲 versículos aleatórios"
    emb.add_field(
        name="🧩 Extras",
        value=(f"{conteudo}\n🧵 thread: {sn(c['thread_auto']).lower()} • "
               f"🎉 datas especiais: {sn(c['datas_especiais']).lower()} "
               f"(+{len(c['datas_custom'])} suas) • "
               f"🚨 alerta: {sn(c['alerta_falha']).lower()} • "
               f"🙏 orações: {sn(c['oracao_ativo']).lower()}"),
        inline=False)
    return emb


async def atualizar_painel(guild: discord.Guild) -> None:
    c = cfg(guild.id)
    if not (c["painel_canal_id"] and c["painel_msg_id"]):
        return
    canal = guild.get_channel(c["painel_canal_id"])
    if canal is None:
        return
    try:
        msg = await canal.fetch_message(c["painel_msg_id"])
        await msg.edit(embed=embed_painel(guild))
    except (discord.NotFound, discord.Forbidden):
        pass


async def checar_permissao(interaction: discord.Interaction) -> bool:
    if interaction.user.guild_permissions.manage_guild:
        return True
    await interaction.response.send_message(
        "🚫 Você precisa da permissão **Gerenciar Servidor**.", ephemeral=True)
    return False


# ---- modais -----------------------------------------------------------------
class FusoModal(discord.ui.Modal):
    def __init__(self, atual: str):
        super().__init__(title="Fuso horário")
        self.fuso = discord.ui.TextInput(
            label="Fuso (nome IANA)", placeholder="America/Sao_Paulo",
            default=atual, max_length=50)
        self.add_item(self.fuso)

    async def on_submit(self, interaction: discord.Interaction):
        nome = self.fuso.value.strip()
        if not fuso_valido(nome):
            return await interaction.response.send_message(
                "⚠️ Fuso inválido. Exemplos: `America/Sao_Paulo`, "
                "`America/Manaus`, `Europe/Lisbon`.", ephemeral=True)
        c = cfg(interaction.guild_id)
        c["fuso"] = nome
        for e in c["envios"]:
            marcar_se_passou(c, e)
        salvar()
        await interaction.response.send_message(
            f"🌎 Fuso definido para **{nome}**.", ephemeral=True)
        await atualizar_painel(interaction.guild)


class EnvioModal(discord.ui.Modal):
    def __init__(self, envio: Optional[dict] = None):
        super().__init__(title="Novo envio" if envio is None else "Editar envio")
        self.envio_id = envio["id"] if envio else None
        self.hora = discord.ui.TextInput(
            label="Horário (24h)", placeholder="Ex: 08:30 ou 7h30",
            default=envio["hora"] if envio else None, max_length=5)
        self.livro = discord.ui.TextInput(
            label="Livro (opcional)", required=False, max_length=40,
            placeholder="Vazio = livro padrão. Ex: Salmos, João, NT",
            default=(nome_livro_config(envio["livro"])
                     if envio and envio["livro"] else None))
        self.traducao = discord.ui.TextInput(
            label="Tradução (opcional)", required=False, max_length=15,
            placeholder="Vazio = padrão. ARA, NVIPT, OL, KJV, WEB",
            default=envio["traducao"] if envio and envio["traducao"] else None)
        for item in (self.hora, self.livro, self.traducao):
            self.add_item(item)

    async def on_submit(self, interaction: discord.Interaction):
        c = cfg(interaction.guild_id)
        envio = None
        if self.envio_id is not None:
            envio = next((e for e in c["envios"] if e["id"] == self.envio_id), None)
            if envio is None:
                return await interaction.response.send_message(
                    "⚠️ Esse envio não existe mais.", ephemeral=True)
        ok, msg = aplicar_envio(
            c, self.hora.value, self.livro.value, self.traducao.value, envio)
        await interaction.response.send_message(msg, ephemeral=True)
        if ok:
            await atualizar_painel(interaction.guild)


class AparenciaModal(discord.ui.Modal):
    def __init__(self, c: dict):
        super().__init__(title="Texto da mensagem")
        self.titulo = discord.ui.TextInput(
            label="Título", default=c["titulo"], max_length=80)
        self.saudacao = discord.ui.TextInput(
            label="Saudação (opcional)", required=False, max_length=300,
            style=discord.TextStyle.paragraph, default=c["saudacao"] or None,
            placeholder="Ex: Bom dia, família! 🌅")
        self.reacao = discord.ui.TextInput(
            label="Reação automática (opcional)", required=False, max_length=10,
            default=c["reacao"] or None, placeholder="Ex: 🙏 (vazio = nenhuma)")
        for item in (self.titulo, self.saudacao, self.reacao):
            self.add_item(item)

    async def on_submit(self, interaction: discord.Interaction):
        c = cfg(interaction.guild_id)
        c["titulo"] = self.titulo.value.strip()
        c["saudacao"] = self.saudacao.value.strip()
        c["reacao"] = self.reacao.value.strip()
        salvar()
        await interaction.response.send_message("🎨 Aparência atualizada!", ephemeral=True)
        await atualizar_painel(interaction.guild)


def adicionar_data_custom(c: dict, data_txt: str, ref_txt: str, msg_txt: str):
    dm = parse_dia_mes(data_txt)
    if dm is None:
        return False, "⚠️ Data inválida. Use `dd/mm`, por exemplo `25/12`."
    ref_txt = (ref_txt or "").strip()
    if ref_txt and parse_referencia(ref_txt) is None:
        return False, "⚠️ Referência inválida. Exemplos: `João 3:16`, `Salmos 23:1-3`."
    if len(c["datas_custom"]) >= MAX_DATAS:
        return False, f"⚠️ Limite de {MAX_DATAS} datas personalizadas atingido."
    dia, mes = dm
    c["datas_custom"] = [d for d in c["datas_custom"]
                         if not (d["dia"] == dia and d["mes"] == mes)]
    c["datas_custom"].append({"dia": dia, "mes": mes, "ref": ref_txt,
                              "mensagem": (msg_txt or "").strip()[:300]})
    salvar()
    return True, f"🎉 Data **{dia:02d}/{mes:02d}** salva."


class DataModal(discord.ui.Modal):
    def __init__(self):
        super().__init__(title="Data personalizada")
        self.data = discord.ui.TextInput(
            label="Dia e mês", placeholder="dd/mm — ex: 25/12", max_length=5)
        self.ref = discord.ui.TextInput(
            label="Versículo (opcional)", required=False, max_length=40,
            placeholder="Ex: Salmos 23:1-3 (vazio = versículo aleatório)")
        self.msg = discord.ui.TextInput(
            label="Mensagem (opcional)", required=False, max_length=300,
            style=discord.TextStyle.paragraph,
            placeholder="Ex: 🎂 Feliz aniversário do nosso servidor!")
        for item in (self.data, self.ref, self.msg):
            self.add_item(item)

    async def on_submit(self, interaction: discord.Interaction):
        ok, msg = adicionar_data_custom(
            cfg(interaction.guild_id), self.data.value, self.ref.value, self.msg.value)
        await interaction.response.send_message(msg, ephemeral=True)
        if ok:
            await atualizar_painel(interaction.guild)


# ---- views efêmeras ---------------------------------------------------------
class SelecaoLivro(discord.ui.Select):
    def __init__(self, placeholder: str, opcoes: list, row: int):
        super().__init__(placeholder=placeholder, options=opcoes, row=row)

    async def callback(self, interaction: discord.Interaction):
        cod = self.values[0]
        c = cfg(interaction.guild_id)
        c["livro"] = cod
        salvar()
        await interaction.response.edit_message(
            content=f"📚 Livro padrão definido: **{nome_livro_config(cod)}**.", view=None)
        await atualizar_painel(interaction.guild)


class LivroView(discord.ui.View):
    """O Discord limita cada menu a 25 opções, então os 66 livros ficam em grupos."""

    GRUPOS = [
        ("📜 AT – Lei e Históricos", 0, 17),
        ("📜 AT – Poéticos e Profetas", 17, 39),
        ("✝️ NT – Evangelhos e Atos", 39, 44),
        ("✝️ NT – Epístolas e Apocalipse", 44, 66),
    ]

    def __init__(self):
        super().__init__(timeout=180)
        escopo = [
            discord.SelectOption(label="Bíblia inteira (aleatório)", value="todos"),
            discord.SelectOption(label="Antigo Testamento", value="AT"),
            discord.SelectOption(label="Novo Testamento", value="NT"),
        ]
        self.add_item(SelecaoLivro("🌍 Escopo: Bíblia inteira, AT ou NT", escopo, 0))
        for i, (titulo, ini, fim) in enumerate(self.GRUPOS, start=1):
            ops = [discord.SelectOption(label=LIVROS[c][0], value=c)
                   for c in ORDEM[ini:fim]]
            self.add_item(SelecaoLivro(titulo, ops, i))


def texto_horarios(c: dict) -> str:
    envios = sorted(c["envios"], key=lambda e: e["hora"])
    linhas = "\n".join("⏰ " + desc_envio(c, e) for e in envios) or "_Nenhum horário ainda._"
    return (f"**Horários de envio ({len(envios)}/{MAX_ENVIOS})** — fuso `{c['fuso']}`\n"
            f"{linhas}")


class HorariosView(discord.ui.View):
    def __init__(self, guild_id: int):
        super().__init__(timeout=300)
        c = cfg(guild_id)
        envios = sorted(c["envios"], key=lambda e: e["hora"])
        add = discord.ui.Button(
            label="Adicionar horário", emoji="➕", style=discord.ButtonStyle.success,
            disabled=len(envios) >= MAX_ENVIOS, row=0)
        add.callback = self.adicionar
        self.add_item(add)
        if envios:
            self.sel = discord.ui.Select(
                placeholder="✏️ Editar ou remover um horário", row=1,
                options=[discord.SelectOption(
                    label=f"{e['hora']} — "
                          f"{nome_livro_config(e['livro']) if e['livro'] else 'livro padrão'}",
                    value=str(e["id"])) for e in envios])
            self.sel.callback = self.escolher
            self.add_item(self.sel)

    async def adicionar(self, interaction: discord.Interaction):
        await interaction.response.send_modal(EnvioModal())

    async def escolher(self, interaction: discord.Interaction):
        c = cfg(interaction.guild_id)
        eid = int(self.sel.values[0])
        envio = next((e for e in c["envios"] if e["id"] == eid), None)
        if envio is None:
            return await interaction.response.edit_message(
                content="⚠️ Esse envio não existe mais.", view=None)
        await interaction.response.edit_message(
            content=f"Envio selecionado:\n⏰ {desc_envio(c, envio)}",
            view=EnvioItemView(eid))


class EnvioItemView(discord.ui.View):
    def __init__(self, envio_id: int):
        super().__init__(timeout=300)
        self.envio_id = envio_id

    @discord.ui.button(label="Editar", emoji="✏️", style=discord.ButtonStyle.primary)
    async def editar(self, interaction: discord.Interaction, _):
        c = cfg(interaction.guild_id)
        envio = next((e for e in c["envios"] if e["id"] == self.envio_id), None)
        if envio is None:
            return await interaction.response.edit_message(
                content="⚠️ Esse envio não existe mais.", view=None)
        await interaction.response.send_modal(EnvioModal(envio))

    @discord.ui.button(label="Remover", emoji="🗑️", style=discord.ButtonStyle.danger)
    async def remover(self, interaction: discord.Interaction, _):
        c = cfg(interaction.guild_id)
        c["envios"] = [e for e in c["envios"] if e["id"] != self.envio_id]
        salvar()
        await interaction.response.edit_message(
            content=texto_horarios(c), view=HorariosView(interaction.guild_id))
        await atualizar_painel(interaction.guild)

    @discord.ui.button(label="Voltar", emoji="⬅️", style=discord.ButtonStyle.secondary)
    async def voltar(self, interaction: discord.Interaction, _):
        c = cfg(interaction.guild_id)
        await interaction.response.edit_message(
            content=texto_horarios(c), view=HorariosView(interaction.guild_id))


class AparenciaView(discord.ui.View):
    def __init__(self, guild_id: int):
        super().__init__(timeout=300)
        c = cfg(guild_id)
        botoes = [
            ("Título, saudação e reação", "✏️", discord.ButtonStyle.primary, self.texto),
            (f"Formato: {'Embed' if c['formato'] == 'embed' else 'Texto simples'}",
             "🖼️", discord.ButtonStyle.secondary, self.formato),
            (f"Evitar repetidos: {sn(c['evitar_repetir'])}",
             "🔁", discord.ButtonStyle.secondary, self.repetir),
            ("Limpar histórico", "🧹", discord.ButtonStyle.secondary, self.limpar),
        ]
        for label, emoji, estilo, cb in botoes:
            b = discord.ui.Button(label=label, emoji=emoji, style=estilo)
            b.callback = cb
            self.add_item(b)

    async def texto(self, interaction: discord.Interaction):
        await interaction.response.send_modal(AparenciaModal(cfg(interaction.guild_id)))

    async def formato(self, interaction: discord.Interaction):
        c = cfg(interaction.guild_id)
        c["formato"] = "texto" if c["formato"] == "embed" else "embed"
        salvar()
        await interaction.response.edit_message(view=AparenciaView(interaction.guild_id))
        await atualizar_painel(interaction.guild)

    async def repetir(self, interaction: discord.Interaction):
        c = cfg(interaction.guild_id)
        c["evitar_repetir"] = not c["evitar_repetir"]
        salvar()
        await interaction.response.edit_message(view=AparenciaView(interaction.guild_id))
        await atualizar_painel(interaction.guild)

    async def limpar(self, interaction: discord.Interaction):
        cfg(interaction.guild_id)["historico"] = []
        salvar()
        await interaction.response.send_message(
            "🧹 Histórico de versículos enviados limpo.", ephemeral=True)


def texto_audio_painel(c: dict) -> str:
    aviso = "" if edge_tts_ok() else (
        "\n⚠️ A biblioteca de voz não está instalada. Rode `pip install edge-tts` "
        "e reinicie o bot.")
    return f"🔊 **Áudio dos versículos**{aviso}"


class AudioView(discord.ui.View):
    def __init__(self, guild_id: int):
        super().__init__(timeout=300)
        c = cfg(guild_id)
        self.s_modo = discord.ui.Select(
            placeholder="Modo do áudio", row=0,
            options=[discord.SelectOption(label=v, value=k, default=(k == c["audio_modo"]))
                     for k, v in AUDIO_MODOS.items()])
        self.s_voz = discord.ui.Select(
            placeholder="Voz", row=1,
            options=[discord.SelectOption(label=v[0], value=k, default=(k == c["voz"]))
                     for k, v in VOZES.items()])
        self.s_vel = discord.ui.Select(
            placeholder="Velocidade", row=2,
            options=[discord.SelectOption(label=lbl, value=str(val),
                                          default=(val == c["velocidade"]))
                     for val, lbl in VELOCIDADES])
        self.s_modo.callback = self.cb_modo
        self.s_voz.callback = self.cb_voz
        self.s_vel.callback = self.cb_vel
        b_ref = discord.ui.Button(
            label=f"Ler a referência: {sn(c['audio_ler_ref'])}", emoji="📖", row=3,
            style=discord.ButtonStyle.secondary)
        b_ref.callback = self.cb_ref
        b_teste = discord.ui.Button(
            label="Testar voz", emoji="▶️", row=3, style=discord.ButtonStyle.success)
        b_teste.callback = self.cb_teste
        for item in (self.s_modo, self.s_voz, self.s_vel, b_ref, b_teste):
            self.add_item(item)

    async def _definir(self, interaction: discord.Interaction, chave: str, valor):
        c = cfg(interaction.guild_id)
        c[chave] = valor
        salvar()
        await interaction.response.edit_message(
            content=texto_audio_painel(c), view=AudioView(interaction.guild_id))
        await atualizar_painel(interaction.guild)

    async def cb_modo(self, interaction: discord.Interaction):
        await self._definir(interaction, "audio_modo", self.s_modo.values[0])

    async def cb_voz(self, interaction: discord.Interaction):
        await self._definir(interaction, "voz", self.s_voz.values[0])

    async def cb_vel(self, interaction: discord.Interaction):
        await self._definir(interaction, "velocidade", int(self.s_vel.values[0]))

    async def cb_ref(self, interaction: discord.Interaction):
        c = cfg(interaction.guild_id)
        await self._definir(interaction, "audio_ler_ref", not c["audio_ler_ref"])

    async def cb_teste(self, interaction: discord.Interaction):
        await interaction.response.defer(ephemeral=True)
        c = cfg(interaction.guild_id)
        amostra = "A paz do Senhor! Este é um teste da voz escolhida para a Palavra do Dia."
        try:
            caminho = await audio_de_texto(interaction.guild, c, amostra, "ARA")
            await interaction.followup.send(
                "▶️ Prévia da voz:", file=discord.File(caminho, filename="teste-voz.mp3"),
                ephemeral=True)
        except Exception as e:
            await interaction.followup.send(
                f"❌ Não consegui gerar o áudio: {e}", ephemeral=True)


def texto_extras(c: dict) -> str:
    plano = (f"Próxima leitura do plano: **{proxima_leitura(c)}**"
             if c["modo"] == "plano" else "Plano de leitura desligado.")
    return (f"🧩 **Extras**\n{plano}\n\n**Bíblia local (funciona sem internet):**\n"
            f"{status_local()}")


class ExtrasView(discord.ui.View):
    def __init__(self, guild_id: int):
        super().__init__(timeout=300)
        c = cfg(guild_id)
        itens = [
            (0, f"Modo: {'Plano de leitura' if c['modo'] == 'plano' else 'Aleatório'}",
             "📖", self.cb_modo),
            (0, "Reiniciar plano", "🔄", self.cb_reiniciar),
            (1, f"Thread automática: {sn(c['thread_auto'])}", "🧵", self.cb_thread),
            (1, f"Datas especiais: {sn(c['datas_especiais'])}", "🎉", self.cb_datas),
            (1, f"Alerta de falha: {sn(c['alerta_falha'])}", "🚨", self.cb_alerta),
            (2, f"Pedidos de oração: {sn(c['oracao_ativo'])}", "🙏", self.cb_oracao),
            (2, "Data personalizada", "➕", self.cb_nova_data),
            (2, "Baixar Bíblia local", "📥", self.cb_baixar),
        ]
        for linha, label, emoji, cb in itens:
            b = discord.ui.Button(label=label, emoji=emoji, row=linha,
                                  style=discord.ButtonStyle.secondary)
            b.callback = cb
            self.add_item(b)

    async def _alternar(self, interaction: discord.Interaction, chave: str, valores=None):
        c = cfg(interaction.guild_id)
        if valores:
            c[chave] = valores[1] if c[chave] == valores[0] else valores[0]
        else:
            c[chave] = not c[chave]
        salvar()
        await interaction.response.edit_message(
            content=texto_extras(c), view=ExtrasView(interaction.guild_id))
        await atualizar_painel(interaction.guild)

    async def cb_modo(self, interaction: discord.Interaction):
        await self._alternar(interaction, "modo", ("aleatorio", "plano"))

    async def cb_thread(self, interaction: discord.Interaction):
        await self._alternar(interaction, "thread_auto")

    async def cb_datas(self, interaction: discord.Interaction):
        await self._alternar(interaction, "datas_especiais")

    async def cb_alerta(self, interaction: discord.Interaction):
        await self._alternar(interaction, "alerta_falha")

    async def cb_oracao(self, interaction: discord.Interaction):
        await self._alternar(interaction, "oracao_ativo")

    async def cb_reiniciar(self, interaction: discord.Interaction):
        c = cfg(interaction.guild_id)
        c["plano_prox"] = None
        salvar()
        await interaction.response.send_message(
            f"🔄 Plano reiniciado. Começa em **{proxima_leitura(c)}**.", ephemeral=True)
        await atualizar_painel(interaction.guild)

    async def cb_nova_data(self, interaction: discord.Interaction):
        await interaction.response.send_modal(DataModal())

    async def cb_baixar(self, interaction: discord.Interaction):
        await interaction.response.defer(ephemeral=True)
        c = cfg(interaction.guild_id)
        usadas = {c["traducao"]} | {e["traducao"] for e in c["envios"] if e["traducao"]}
        linhas = []
        for t in sorted(usadas):
            ok, msg = await baixar_biblia_local(t)
            linhas.append(f"{'✅' if ok else '❌'} **{t}**: {msg}")
        await interaction.followup.send("\n".join(linhas), ephemeral=True)


# ---- painel fixo (persistente) ----------------------------------------------
class PainelView(discord.ui.View):
    """Continua funcionando depois de reiniciar o bot."""

    def __init__(self):
        super().__init__(timeout=None)

    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        return await checar_permissao(interaction)

    @discord.ui.button(label="Horários", emoji="⏰", row=0,
                       style=discord.ButtonStyle.primary, custom_id="palavra:horarios")
    async def btn_horarios(self, interaction: discord.Interaction, _):
        await interaction.response.send_message(
            texto_horarios(cfg(interaction.guild_id)),
            view=HorariosView(interaction.guild_id), ephemeral=True)

    @discord.ui.button(label="Livro", emoji="📚", row=0,
                       style=discord.ButtonStyle.primary, custom_id="palavra:livro")
    async def btn_livro(self, interaction: discord.Interaction, _):
        await interaction.response.send_message(
            "Escolha o escopo **ou** um livro específico (padrão para todos os envios):",
            view=LivroView(), ephemeral=True)

    @discord.ui.button(label="Fuso", emoji="🌎", row=0,
                       style=discord.ButtonStyle.primary, custom_id="palavra:fuso")
    async def btn_fuso(self, interaction: discord.Interaction, _):
        await interaction.response.send_modal(FusoModal(cfg(interaction.guild_id)["fuso"]))

    @discord.ui.button(label="Aparência", emoji="🎨", row=0,
                       style=discord.ButtonStyle.primary, custom_id="palavra:aparencia")
    async def btn_aparencia(self, interaction: discord.Interaction, _):
        await interaction.response.send_message(
            "🎨 **Aparência da mensagem**",
            view=AparenciaView(interaction.guild_id), ephemeral=True)

    @discord.ui.button(label="Áudio", emoji="🔊", row=0,
                       style=discord.ButtonStyle.primary, custom_id="palavra:audio")
    async def btn_audio(self, interaction: discord.Interaction, _):
        await interaction.response.send_message(
            texto_audio_painel(cfg(interaction.guild_id)),
            view=AudioView(interaction.guild_id), ephemeral=True)

    @discord.ui.select(
        placeholder="📜 Tradução padrão", row=1, custom_id="palavra:traducao",
        options=[discord.SelectOption(label=nome, value=cod)
                 for cod, nome in TRADUCOES.items()])
    async def sel_traducao(self, interaction: discord.Interaction, select: discord.ui.Select):
        cfg(interaction.guild_id)["traducao"] = select.values[0]
        salvar()
        await interaction.response.edit_message(
            embed=embed_painel(interaction.guild), view=self)
        if AUTO_BAIXAR and not os.path.exists(caminho_local(select.values[0])):
            asyncio.create_task(baixar_pendentes())

    @discord.ui.select(
        cls=discord.ui.RoleSelect, placeholder="🔔 Cargo a marcar (vazio = ninguém)",
        min_values=0, max_values=1, row=2, custom_id="palavra:cargo")
    async def sel_cargo(self, interaction: discord.Interaction, select: discord.ui.RoleSelect):
        cfg(interaction.guild_id)["cargo_id"] = (
            select.values[0].id if select.values else None)
        salvar()
        await interaction.response.edit_message(
            embed=embed_painel(interaction.guild), view=self)

    @discord.ui.select(
        cls=discord.ui.ChannelSelect, channel_types=[discord.ChannelType.text],
        placeholder="📢 Canal de envio (vazio = palavra-do-dia automático)",
        min_values=0, max_values=1, row=3, custom_id="palavra:canal")
    async def sel_canal(self, interaction: discord.Interaction, select: discord.ui.ChannelSelect):
        cfg(interaction.guild_id)["canal_envio_id"] = (
            select.values[0].id if select.values else None)
        salvar()
        await interaction.response.edit_message(
            embed=embed_painel(interaction.guild), view=self)

    @discord.ui.button(label="Pausar / Ativar", emoji="⏯️", row=4,
                       style=discord.ButtonStyle.secondary, custom_id="palavra:toggle")
    async def btn_toggle(self, interaction: discord.Interaction, _):
        c = cfg(interaction.guild_id)
        c["ativo"] = not c["ativo"]
        salvar()
        await interaction.response.edit_message(
            embed=embed_painel(interaction.guild), view=self)

    @discord.ui.button(label="Enviar agora", emoji="📨", row=4,
                       style=discord.ButtonStyle.success, custom_id="palavra:enviar")
    async def btn_enviar(self, interaction: discord.Interaction, _):
        await interaction.response.defer(ephemeral=True)
        ok, info = await enviar_versiculo(interaction.guild, teste=True)
        await interaction.followup.send(
            f"📨 Enviado em {info}!" if ok else f"❌ Não consegui enviar: {info}",
            ephemeral=True)

    @discord.ui.button(label="Extras", emoji="🧩", row=4,
                       style=discord.ButtonStyle.primary, custom_id="palavra:extras")
    async def btn_extras(self, interaction: discord.Interaction, _):
        await interaction.response.send_message(
            texto_extras(cfg(interaction.guild_id)),
            view=ExtrasView(interaction.guild_id), ephemeral=True)


# ---- botão "Ouvir" (público e persistente) ----------------------------------
_cd_ouvir: dict = {}


class OuvirView(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=None)

    @discord.ui.button(label="Ouvir", emoji="🔊", style=discord.ButtonStyle.secondary,
                       custom_id="palavra:ouvir")
    async def ouvir(self, interaction: discord.Interaction, _):
        chave = (interaction.guild_id, interaction.user.id)
        agora = time.monotonic()
        if agora - _cd_ouvir.get(chave, 0) < 8:
            return await interaction.response.send_message(
                "⏳ Aguarde alguns segundos para pedir outro áudio.", ephemeral=True)
        _cd_ouvir[chave] = agora
        c = cfg(interaction.guild_id)
        reg = c["msgs"].get(str(interaction.message.id))
        if reg:
            texto, trad = reg["audio"], reg["trad"]
        else:  # mensagem antiga: tenta ler o texto direto da mensagem
            m = interaction.message
            bruto = (m.embeds[0].description if m.embeds and m.embeds[0].description
                     else m.content or "")
            texto, trad = re.sub(r"[*“”_>]", "", bruto).strip(), c["traducao"]
        if not texto:
            return await interaction.response.send_message(
                "😕 Não encontrei o texto desta mensagem.", ephemeral=True)
        await interaction.response.defer(ephemeral=True, thinking=True)
        try:
            caminho = await audio_de_texto(interaction.guild, c, texto, trad)
            await interaction.followup.send(
                file=discord.File(caminho, filename="palavra-do-dia.mp3"), ephemeral=True)
        except Exception as e:
            await interaction.followup.send(
                f"❌ Não consegui gerar o áudio: {e}", ephemeral=True)


# ---- pedidos de oração (público e persistente) ------------------------------
class OracaoView(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=None)

    @discord.ui.button(label="Estou orando", emoji="🙏", style=discord.ButtonStyle.primary,
                       custom_id="palavra:orando")
    async def orando(self, interaction: discord.Interaction, _):
        c = cfg(interaction.guild_id)
        reg = c["oracoes"].setdefault(
            str(interaction.message.id), {"autor": None, "orando": [], "respondida": False})
        uid = interaction.user.id
        if uid in reg["orando"]:
            reg["orando"].remove(uid)
        else:
            reg["orando"].append(uid)
        aparar(c["oracoes"], MAX_ORACOES)
        salvar()
        emb = interaction.message.embeds[0]
        emb.set_field_at(0, name="🙏 Orando", value=str(len(reg["orando"])), inline=False)
        await interaction.response.edit_message(embed=emb)

    @discord.ui.button(label="Respondida", emoji="✅", style=discord.ButtonStyle.success,
                       custom_id="palavra:respondida")
    async def respondida(self, interaction: discord.Interaction, _):
        c = cfg(interaction.guild_id)
        reg = c["oracoes"].setdefault(
            str(interaction.message.id), {"autor": None, "orando": [], "respondida": False})
        if not (interaction.user.id == reg["autor"]
                or interaction.user.guild_permissions.manage_guild):
            return await interaction.response.send_message(
                "🚫 Só quem fez o pedido (ou a liderança) pode marcar como respondida.",
                ephemeral=True)
        if reg["respondida"]:
            return await interaction.response.send_message(
                "✅ Este pedido já está marcado como respondido.", ephemeral=True)
        reg["respondida"] = True
        salvar()
        emb = interaction.message.embeds[0]
        emb.title = "🙌 Oração respondida!"
        emb.color = discord.Color.green()
        await interaction.response.edit_message(embed=emb)


# ------------------------------------------------------------------- BOT ---
class BotPalavra(discord.Client):
    def __init__(self):
        super().__init__(intents=discord.Intents.default())
        self.tree = app_commands.CommandTree(self)
        self.iniciado = False

    async def setup_hook(self):
        self.add_view(PainelView())   # reativa os botões após reiniciar
        self.add_view(OuvirView())
        self.add_view(OracaoView())
        await self.tree.sync()
        verificar_horario.start()


client = BotPalavra()
tree = client.tree


@client.event
async def on_ready():
    print(f"Conectado como {client.user}")
    if client.iniciado:
        return
    client.iniciado = True
    for guild in client.guilds:
        await preparar_guild(guild)
    if AUTO_BAIXAR:
        asyncio.create_task(baixar_pendentes())
    if not edge_tts_ok():
        print("[aviso] edge-tts não instalado: áudio indisponível (pip install edge-tts)")


@client.event
async def on_guild_join(guild: discord.Guild):
    await preparar_guild(guild)


@client.event
async def on_guild_channel_delete(channel):
    """Se apagarem um canal usado pelo bot, ele esquece o id e recria depois."""
    c = cfg(channel.guild.id)
    mudou = False
    if c["canal_envio_id"] == channel.id:
        c["canal_envio_id"] = None
        mudou = True
    if c["oracao_canal_id"] == channel.id:
        c["oracao_canal_id"] = None
        mudou = True
    if c["canal_config_id"] == channel.id:
        c["canal_config_id"] = c["painel_canal_id"] = c["painel_msg_id"] = None
        mudou = True
    if mudou:
        salvar()


_ultima_tentativa: dict = {}
_alertados: set = set()


@tasks.loop(seconds=20)
async def verificar_horario():
    for guild in client.guilds:
        try:
            c = cfg(guild.id)
            if not c["ativo"] or not c["envios"]:
                continue
            try:
                agora = datetime.now(ZoneInfo(c["fuso"]))
            except ZoneInfoNotFoundError:
                continue
            hoje = agora.date().isoformat()
            minutos = agora.hour * 60 + agora.minute
            primeiro = min(c["envios"], key=lambda e: (e["hora"], e["id"]))
            for e in list(c["envios"]):
                h, m = map(int, e["hora"].split(":"))
                atraso = minutos - (h * 60 + m)
                if not (0 <= atraso <= TOLERANCIA_MIN) or e["ultimo_envio"] == hoje:
                    continue
                chave = (guild.id, e["id"])
                if time.monotonic() - _ultima_tentativa.get(chave, 0) < 60:
                    continue  # espera 1 min entre tentativas que falharam
                _ultima_tentativa[chave] = time.monotonic()
                especial = achar_data_especial(c, agora.date()) if e is primeiro else None
                ok, info = await enviar_versiculo(guild, e, especial)
                if ok:
                    e["ultimo_envio"] = hoje
                    salvar()
                else:
                    print(f"[aviso] {guild.name}: envio das {e['hora']} falhou: {info}")
                    aviso = (guild.id, e["id"], hoje)
                    if aviso not in _alertados:
                        _alertados.add(aviso)
                        await alertar(
                            guild,
                            f"O envio das **{e['hora']}** falhou: {info}\n"
                            f"Vou tentar de novo por até {TOLERANCIA_MIN} minutos.")
        except Exception as ex:
            print(f"[erro] verificar_horario({guild.name}): {type(ex).__name__}: {ex}")
    if len(_alertados) > 500:
        _alertados.clear()


@verificar_horario.before_loop
async def _antes():
    await client.wait_until_ready()


# -------------------------------------------------------- SLASH COMMANDS ---
def restrito(func):
    """Só em servidor, só no canal de configuração, só com Gerenciar Servidor."""

    async def predicado(interaction: discord.Interaction) -> bool:
        if interaction.guild is None:
            raise app_commands.CheckFailure("Use este comando dentro de um servidor.")
        c = cfg(interaction.guild_id)
        if not (interaction.channel_id == c["canal_config_id"]
                or interaction.channel.name == CANAL_CONFIG):
            raise app_commands.CheckFailure(f"Use este comando em #{CANAL_CONFIG}.")
        if not interaction.user.guild_permissions.manage_guild:
            raise app_commands.CheckFailure(
                "Você precisa da permissão Gerenciar Servidor.")
        return True

    func = app_commands.check(predicado)(func)
    func = app_commands.guild_only()(func)
    func = app_commands.default_permissions(manage_guild=True)(func)
    return func


@tree.error
async def on_app_error(interaction: discord.Interaction, erro: app_commands.AppCommandError):
    if isinstance(erro, app_commands.CommandOnCooldown):
        msg = f"⏳ Calma! Tente de novo em {erro.retry_after:.0f}s."
    elif isinstance(erro, app_commands.CheckFailure):
        msg = f"🚫 {erro}"
    else:
        print(f"[erro] {type(erro).__name__}: {erro}")
        msg = "❌ Ocorreu um erro inesperado."
    try:
        if interaction.response.is_done():
            await interaction.followup.send(msg, ephemeral=True)
        else:
            await interaction.response.send_message(msg, ephemeral=True)
    except discord.HTTPException:
        pass


async def _responder(interaction: discord.Interaction, msg: str):
    await interaction.response.send_message(msg, ephemeral=True)
    await atualizar_painel(interaction.guild)


@tree.command(name="painel", description="Recria o painel de configuração neste canal")
@restrito
async def painel(interaction: discord.Interaction):
    c = cfg(interaction.guild_id)
    if c["painel_canal_id"] and c["painel_msg_id"]:
        antigo = interaction.guild.get_channel(c["painel_canal_id"])
        if antigo:
            try:
                await (await antigo.fetch_message(c["painel_msg_id"])).delete()
            except (discord.NotFound, discord.Forbidden):
                pass
    await interaction.response.send_message("✅ Painel criado!", ephemeral=True)
    msg = await interaction.channel.send(
        embed=embed_painel(interaction.guild), view=PainelView())
    c["painel_canal_id"] = interaction.channel.id
    c["painel_msg_id"] = msg.id
    salvar()


@tree.command(name="status", description="Mostra a configuração atual")
@restrito
async def status(interaction: discord.Interaction):
    await interaction.response.send_message(
        embed=embed_painel(interaction.guild), ephemeral=True)


# ---- horários ----
@tree.command(name="horarios", description="Lista os horários de envio")
@restrito
async def horarios(interaction: discord.Interaction):
    await interaction.response.send_message(
        texto_horarios(cfg(interaction.guild_id)), ephemeral=True)


async def livro_autocomplete(interaction: discord.Interaction, atual: str):
    n = normalizar(atual)
    opcoes = [
        ("Usar o livro padrão", "padrao"),
        ("Bíblia inteira (aleatório)", "todos"),
        ("Antigo Testamento", "AT"),
        ("Novo Testamento", "NT"),
    ] + [(nome, cod) for cod, (nome, _) in LIVROS.items()]
    return [app_commands.Choice(name=nome, value=cod)
            for nome, cod in opcoes if n in normalizar(nome)][:25]


async def livro_padrao_autocomplete(interaction: discord.Interaction, atual: str):
    return [ch for ch in await livro_autocomplete(interaction, atual)
            if ch.value != "padrao"]


async def envio_autocomplete(interaction: discord.Interaction, atual: str):
    c = cfg(interaction.guild_id)
    envios = sorted(c["envios"], key=lambda e: e["hora"])
    return [app_commands.Choice(
                name=e["hora"] + " — " + (
                    nome_livro_config(e["livro"]) if e["livro"] else "livro padrão"),
                value=str(e["id"]))
            for e in envios if atual in e["hora"]][:25]


TRAD_CHOICES = [app_commands.Choice(name=f"{k} — {v}", value=k)
                for k, v in TRADUCOES.items()]
TRAD_CHOICES_ENVIO = [app_commands.Choice(name="Usar a tradução padrão", value="padrao")] \
    + TRAD_CHOICES


@tree.command(name="horario_add", description="Adiciona um horário de envio")
@app_commands.describe(
    horario="Ex: 08:30, 7h30 ou 20h",
    livro="Livro só deste envio (vazio = padrão)",
    traducao="Tradução só deste envio (vazio = padrão)")
@app_commands.autocomplete(livro=livro_autocomplete)
@app_commands.choices(traducao=TRAD_CHOICES_ENVIO)
@restrito
async def horario_add(interaction: discord.Interaction, horario: str,
                      livro: Optional[str] = None,
                      traducao: Optional[app_commands.Choice[str]] = None):
    c = cfg(interaction.guild_id)
    ok, msg = aplicar_envio(c, horario, livro, traducao.value if traducao else None)
    await _responder(interaction, msg)


@tree.command(name="horario_editar", description="Edita um horário de envio")
@app_commands.describe(
    horario="Qual envio editar",
    novo_horario="Novo horário (opcional)",
    livro="Novo livro (opcional; 'Usar o livro padrão' limpa)",
    traducao="Nova tradução (opcional)")
@app_commands.autocomplete(horario=envio_autocomplete, livro=livro_autocomplete)
@app_commands.choices(traducao=TRAD_CHOICES_ENVIO)
@restrito
async def horario_editar(interaction: discord.Interaction, horario: str,
                         novo_horario: Optional[str] = None,
                         livro: Optional[str] = None,
                         traducao: Optional[app_commands.Choice[str]] = None):
    c = cfg(interaction.guild_id)
    envio = next((e for e in c["envios"] if str(e["id"]) == horario), None)
    if envio is None:
        return await interaction.response.send_message(
            "⚠️ Escolha um envio da lista.", ephemeral=True)
    ok, msg = aplicar_envio(
        c,
        novo_horario or envio["hora"],
        livro if livro is not None else (envio["livro"] or ""),
        traducao.value if traducao else (envio["traducao"] or ""),
        envio)
    await _responder(interaction, msg)


@tree.command(name="horario_remover", description="Remove um horário de envio")
@app_commands.describe(horario="Qual envio remover")
@app_commands.autocomplete(horario=envio_autocomplete)
@restrito
async def horario_remover(interaction: discord.Interaction, horario: str):
    c = cfg(interaction.guild_id)
    antes = len(c["envios"])
    c["envios"] = [e for e in c["envios"] if str(e["id"]) != horario]
    if len(c["envios"]) == antes:
        return await interaction.response.send_message(
            "⚠️ Escolha um envio da lista.", ephemeral=True)
    salvar()
    await _responder(interaction, "🗑️ Horário removido.")


# ---- padrões gerais ----
async def fuso_autocomplete(interaction: discord.Interaction, atual: str):
    atual = atual.lower()
    zonas = [z for z in sorted(available_timezones()) if atual in z.lower()]
    return [app_commands.Choice(name=z, value=z) for z in zonas[:25]]


@tree.command(name="fuso", description="Define o fuso horário")
@app_commands.describe(nome="Ex: America/Sao_Paulo")
@app_commands.autocomplete(nome=fuso_autocomplete)
@restrito
async def fuso(interaction: discord.Interaction, nome: str):
    if not fuso_valido(nome):
        return await interaction.response.send_message(
            "⚠️ Fuso inválido. Escolha uma das opções sugeridas.", ephemeral=True)
    c = cfg(interaction.guild_id)
    c["fuso"] = nome
    for e in c["envios"]:
        marcar_se_passou(c, e)
    salvar()
    await _responder(interaction, f"🌎 Fuso definido para **{nome}**.")


@tree.command(name="livro", description="Livro padrão (ou AT / NT / Bíblia inteira)")
@app_commands.describe(livro="Comece a digitar o nome do livro")
@app_commands.autocomplete(livro=livro_padrao_autocomplete)
@restrito
async def livro(interaction: discord.Interaction, livro: str):
    cod = resolver_livro(livro)
    if cod is None:
        return await interaction.response.send_message(
            "⚠️ Não reconheci esse livro. Escolha uma das opções sugeridas.",
            ephemeral=True)
    cfg(interaction.guild_id)["livro"] = cod
    salvar()
    await _responder(interaction, f"📚 Livro padrão: **{nome_livro_config(cod)}**.")


@tree.command(name="traducao", description="Tradução padrão da Bíblia")
@app_commands.describe(traducao="Tradução desejada")
@app_commands.choices(traducao=TRAD_CHOICES)
@restrito
async def traducao(interaction: discord.Interaction, traducao: app_commands.Choice[str]):
    cfg(interaction.guild_id)["traducao"] = traducao.value
    salvar()
    await _responder(interaction, f"📜 Tradução padrão: **{traducao.name}**.")
    if AUTO_BAIXAR and not os.path.exists(caminho_local(traducao.value)):
        asyncio.create_task(baixar_pendentes())


@tree.command(name="cargo", description="Cargo marcado no envio (vazio = remover)")
@app_commands.describe(cargo="Cargo a marcar")
@restrito
async def cargo(interaction: discord.Interaction, cargo: Optional[discord.Role] = None):
    cfg(interaction.guild_id)["cargo_id"] = cargo.id if cargo else None
    salvar()
    await _responder(
        interaction,
        f"🔔 O cargo **{cargo.name}** será marcado." if cargo
        else "🔕 Nenhum cargo será marcado.")


@tree.command(name="canal",
              description="Canal dos versículos (vazio = canal padrão automático)")
@app_commands.describe(canal="Canal de texto de destino")
@restrito
async def canal(interaction: discord.Interaction,
                canal: Optional[discord.TextChannel] = None):
    await interaction.response.defer(ephemeral=True)
    c = cfg(interaction.guild_id)
    if canal:
        c["canal_envio_id"] = canal.id
        salvar()
        msg = f"📢 Os versículos serão enviados em {canal.mention}."
    else:
        c["canal_envio_id"] = None
        salvar()
        try:
            padrao = await obter_canal_envio(interaction.guild)
            msg = f"📢 Canal padrão: {padrao.mention}."
        except discord.Forbidden:
            msg = "❌ Não tenho permissão de **Gerenciar Canais** para criar o canal."
    await interaction.followup.send(msg, ephemeral=True)
    await atualizar_painel(interaction.guild)


@tree.command(name="aparencia", description="Personaliza a mensagem do versículo")
@app_commands.describe(
    titulo="Título da mensagem",
    saudacao="Texto acima do versículo (use - para apagar)",
    reacao="Emoji adicionado automaticamente (use - para nenhum)",
    formato="Como a mensagem é montada",
    evitar_repetir="Evita repetir versículos já enviados")
@app_commands.choices(formato=[
    app_commands.Choice(name="Embed (caixa colorida)", value="embed"),
    app_commands.Choice(name="Texto simples", value="texto"),
])
@restrito
async def aparencia(interaction: discord.Interaction,
                    titulo: Optional[str] = None,
                    saudacao: Optional[str] = None,
                    reacao: Optional[str] = None,
                    formato: Optional[app_commands.Choice[str]] = None,
                    evitar_repetir: Optional[bool] = None):
    c = cfg(interaction.guild_id)
    if titulo is not None:
        c["titulo"] = titulo[:80]
    if saudacao is not None:
        c["saudacao"] = "" if saudacao.strip() == "-" else saudacao[:300]
    if reacao is not None:
        c["reacao"] = "" if reacao.strip() == "-" else reacao.strip()[:10]
    if formato is not None:
        c["formato"] = formato.value
    if evitar_repetir is not None:
        c["evitar_repetir"] = evitar_repetir
    salvar()
    await _responder(interaction, "🎨 Aparência atualizada!")


@tree.command(name="ativar", description="Liga o envio diário")
@restrito
async def ativar(interaction: discord.Interaction):
    cfg(interaction.guild_id)["ativo"] = True
    salvar()
    await _responder(interaction, "✅ Envio diário **ativado**.")


@tree.command(name="pausar", description="Pausa o envio diário")
@restrito
async def pausar(interaction: discord.Interaction):
    cfg(interaction.guild_id)["ativo"] = False
    salvar()
    await _responder(interaction, "⏸️ Envio diário **pausado**.")


@tree.command(name="enviar", description="Envia um versículo agora (teste)")
@restrito
async def enviar(interaction: discord.Interaction):
    await interaction.response.defer(ephemeral=True)
    ok, info = await enviar_versiculo(interaction.guild, teste=True)
    await interaction.followup.send(
        f"📨 Enviado em {info}!" if ok else f"❌ Não consegui enviar: {info}",
        ephemeral=True)


# ---- áudio ----
@tree.command(name="audio", description="Configura o áudio dos versículos")
@app_commands.describe(
    modo="Desligado, mp3 anexado ou botão Ouvir",
    voz="Voz usada na leitura",
    velocidade="Velocidade da fala",
    ler_referencia="Ler também 'Salmos, capítulo 23, versículo 1' antes do texto",
    testar="Gera uma prévia da voz")
@app_commands.choices(
    modo=[app_commands.Choice(name=v, value=k) for k, v in AUDIO_MODOS.items()],
    voz=[app_commands.Choice(name=v[0], value=k) for k, v in VOZES.items()],
    velocidade=[app_commands.Choice(name=lbl, value=val) for val, lbl in VELOCIDADES])
@restrito
async def audio(interaction: discord.Interaction,
                modo: Optional[app_commands.Choice[str]] = None,
                voz: Optional[app_commands.Choice[str]] = None,
                velocidade: Optional[app_commands.Choice[int]] = None,
                ler_referencia: Optional[bool] = None,
                testar: Optional[bool] = None):
    await interaction.response.defer(ephemeral=True)
    c = cfg(interaction.guild_id)
    if modo is not None:
        c["audio_modo"] = modo.value
    if voz is not None:
        c["voz"] = voz.value
    if velocidade is not None:
        c["velocidade"] = velocidade.value
    if ler_referencia is not None:
        c["audio_ler_ref"] = ler_referencia
    salvar()
    resumo = texto_audio_painel(c) + f"\nModo: **{AUDIO_MODOS[c['audio_modo']]}**" \
        f" • voz **{VOZES.get(c['voz'], (c['voz'],))[0]}**" \
        f" • velocidade **{fmt_vel(c['velocidade'])}**" \
        f" • ler referência: **{sn(c['audio_ler_ref'])}**"
    if testar:
        try:
            caminho = await audio_de_texto(
                interaction.guild, c,
                "A paz do Senhor! Este é um teste da voz escolhida para a Palavra do Dia.",
                "ARA")
            await interaction.followup.send(
                resumo, file=discord.File(caminho, filename="teste-voz.mp3"),
                ephemeral=True)
        except Exception as e:
            await interaction.followup.send(
                f"{resumo}\n❌ Não consegui gerar a prévia: {e}", ephemeral=True)
    else:
        await interaction.followup.send(resumo, ephemeral=True)
    await atualizar_painel(interaction.guild)


# ---- plano de leitura / extras ----
@tree.command(name="plano", description="Plano de leitura: um capítulo por envio, em ordem")
@app_commands.describe(
    modo="Aleatório (um versículo) ou plano de leitura (um capítulo)",
    iniciar="Onde começar. Ex: João 5 (precisa estar dentro do livro padrão)")
@app_commands.choices(modo=[
    app_commands.Choice(name="🎲 Versículos aleatórios", value="aleatorio"),
    app_commands.Choice(name="📖 Plano de leitura (capítulos)", value="plano"),
])
@restrito
async def plano(interaction: discord.Interaction,
                modo: Optional[app_commands.Choice[str]] = None,
                iniciar: Optional[str] = None):
    c = cfg(interaction.guild_id)
    if iniciar:
        r = parse_referencia(iniciar)
        if r is None or r[2] is not None:
            return await interaction.response.send_message(
                "⚠️ Use um capítulo, por exemplo `João 5` ou `Salmos 119`.", ephemeral=True)
        if (r[0], r[1]) not in lista_capitulos(c["livro"]):
            return await interaction.response.send_message(
                f"⚠️ Esse capítulo está fora do escopo atual "
                f"(**{nome_livro_config(c['livro'])}**). Ajuste com `/livro` antes.",
                ephemeral=True)
        c["plano_prox"] = [r[0], r[1]]
    if modo is not None:
        c["modo"] = modo.value
    salvar()
    await _responder(
        interaction,
        f"📖 Plano de leitura **{'ligado' if c['modo'] == 'plano' else 'desligado'}**. "
        f"Próxima leitura: **{proxima_leitura(c)}**.")


@tree.command(name="biblia_local",
              description="Baixa a Bíblia para funcionar sem depender da internet")
@app_commands.describe(traducao="Tradução a baixar (vazio = mostra o status)")
@app_commands.choices(traducao=TRAD_CHOICES)
@restrito
async def biblia_local(interaction: discord.Interaction,
                       traducao: Optional[app_commands.Choice[str]] = None):
    if traducao is None:
        return await interaction.response.send_message(status_local(), ephemeral=True)
    await interaction.response.defer(ephemeral=True)
    ok, msg = await baixar_biblia_local(traducao.value)
    await interaction.followup.send(
        f"✅ **{traducao.value}** baixada ({msg})." if ok
        else f"❌ Não consegui baixar **{traducao.value}**: {msg}", ephemeral=True)


async def data_autocomplete(interaction: discord.Interaction, atual: str):
    c = cfg(interaction.guild_id)
    return [app_commands.Choice(
                name=f"{d['dia']:02d}/{d['mes']:02d}" + (f" — {d['ref']}" if d["ref"] else ""),
                value=f"{d['dia']}/{d['mes']}")
            for d in c["datas_custom"]][:25]


@tree.command(name="datas", description="Mostra as datas especiais")
@restrito
async def datas(interaction: discord.Interaction):
    c = cfg(interaction.guild_id)
    hoje = datetime.now(ZoneInfo(c["fuso"])).date() if fuso_valido(c["fuso"]) else date.today()
    nativas = sorted(datas_builtin(hoje.year).items())
    linhas = [f"**Datas automáticas ({'ligadas' if c['datas_especiais'] else 'desligadas'}):**"]
    for d, (nome, _, ref) in nativas:
        cod, cap, ini, fim = ref
        refx = f"{LIVROS[cod][0]} {cap}:{ini}" + (f"-{fim}" if fim != ini else "")
        linhas.append(f"`{d.day:02d}/{d.month:02d}` {nome} — {refx}")
    linhas.append("\n**Suas datas:**")
    if c["datas_custom"]:
        for d in c["datas_custom"]:
            extra = f" — {d['ref']}" if d["ref"] else ""
            linhas.append(f"`{d['dia']:02d}/{d['mes']:02d}`{extra} {d['mensagem'][:60]}")
    else:
        linhas.append("_Nenhuma. Use `/data_add`._")
    await interaction.response.send_message("\n".join(linhas)[:1990], ephemeral=True)


@tree.command(name="data_add", description="Adiciona uma data especial sua")
@app_commands.describe(
    data="Dia e mês, ex: 25/12",
    versiculo="Referência opcional, ex: Salmos 23:1-3",
    mensagem="Mensagem opcional, ex: Feliz aniversário do servidor!")
@restrito
async def data_add(interaction: discord.Interaction, data: str,
                   versiculo: Optional[str] = None, mensagem: Optional[str] = None):
    ok, msg = adicionar_data_custom(cfg(interaction.guild_id), data, versiculo, mensagem)
    await _responder(interaction, msg)


@tree.command(name="data_remover", description="Remove uma data especial sua")
@app_commands.describe(data="Qual data remover")
@app_commands.autocomplete(data=data_autocomplete)
@restrito
async def data_remover(interaction: discord.Interaction, data: str):
    c = cfg(interaction.guild_id)
    dm = parse_dia_mes(data)
    antes = len(c["datas_custom"])
    if dm:
        c["datas_custom"] = [d for d in c["datas_custom"]
                             if not (d["dia"] == dm[0] and d["mes"] == dm[1])]
    if len(c["datas_custom"]) == antes:
        return await interaction.response.send_message(
            "⚠️ Escolha uma data da lista.", ephemeral=True)
    salvar()
    await _responder(interaction, "🗑️ Data removida.")


# ---- comandos para todos os membros ----
@tree.command(name="versiculo", description="Receba um versículo agora")
@app_commands.describe(
    referencia="Passagem exata. Ex: João 3:16 ou Salmos 23:1-3",
    livro="Versículo aleatório de um livro (ou AT / NT)",
    tema="Versículo sobre um tema. Ex: esperança, paz, coragem",
    traducao="Tradução (padrão: a do servidor)",
    audio="Anexar o áudio da leitura")
@app_commands.autocomplete(livro=livro_padrao_autocomplete)
@app_commands.choices(traducao=TRAD_CHOICES)
@app_commands.guild_only()
@app_commands.checks.cooldown(1, 20.0, key=lambda i: (i.guild_id, i.user.id))
async def versiculo(interaction: discord.Interaction,
                    referencia: Optional[str] = None,
                    livro: Optional[str] = None,
                    tema: Optional[str] = None,
                    traducao: Optional[app_commands.Choice[str]] = None,
                    audio: Optional[bool] = False):
    c = cfg(interaction.guild_id)
    trad = traducao.value if traducao else c["traducao"]
    await interaction.response.defer()
    try:
        if referencia:
            r = parse_referencia(referencia)
            if r is None:
                raise RuntimeError("não entendi a referência. Ex: `João 3:16` ou `Salmos 23`")
            p = await passagem_ref(trad, *r)
        elif tema:
            p = await passagem_tema(trad, tema.strip())
        else:
            escopo = resolver_livro(livro) if livro else None
            p, erro = await passagem_aleatoria(trad, escopo or c["livro"])
            if p is None:
                raise RuntimeError(erro)
        msgs = montar_mensagens({**c, "saudacao": ""}, p)
        arquivo = None
        aviso = ""
        if audio:
            try:
                caminho = await audio_de_texto(
                    interaction.guild, c, texto_para_audio(c, p), p["traducao"])
                arquivo = discord.File(caminho, filename="versiculo.mp3")
            except Exception as e:
                aviso = f"\n_(áudio indisponível: {e})_"
        for i, (texto, emb) in enumerate(msgs):
            kw = {}
            if texto or (i == 0 and aviso):
                kw["content"] = (texto or "") + (aviso if i == 0 else "")
            if emb:
                kw["embed"] = emb
            if i == 0 and arquivo:
                kw["file"] = arquivo
            await interaction.followup.send(**kw)
    except Exception as e:
        await interaction.edit_original_response(
            content=f"❌ Não consegui buscar o versículo: {e}")


@tree.command(name="oracao", description="Envie um pedido de oração para a comunidade")
@app_commands.describe(pedido="Seu pedido de oração", anonimo="Esconder o seu nome")
@app_commands.guild_only()
@app_commands.checks.cooldown(1, 60.0, key=lambda i: (i.guild_id, i.user.id))
async def oracao(interaction: discord.Interaction,
                 pedido: app_commands.Range[str, 5, 1000],
                 anonimo: Optional[bool] = False):
    c = cfg(interaction.guild_id)
    if not c["oracao_ativo"]:
        return await interaction.response.send_message(
            "🙏 Os pedidos de oração estão desativados neste servidor.", ephemeral=True)
    await interaction.response.defer(ephemeral=True)
    try:
        canal_oracao = await obter_canal_oracao(interaction.guild)
    except discord.Forbidden:
        return await interaction.followup.send(
            "❌ Não tenho permissão para criar o canal de orações.", ephemeral=True)
    autor = "Anônimo" if anonimo else interaction.user.display_name
    emb = discord.Embed(title="🙏 Pedido de oração", description=pedido,
                        color=discord.Color.blue())
    emb.add_field(name="🙏 Orando", value="0", inline=False)
    emb.set_footer(text=f"Pedido de {autor}")
    msg = await canal_oracao.send(
        embed=emb, view=OracaoView(), allowed_mentions=discord.AllowedMentions.none())
    c["oracoes"][str(msg.id)] = {
        "autor": interaction.user.id, "orando": [], "respondida": False}
    aparar(c["oracoes"], MAX_ORACOES)
    salvar()
    await interaction.followup.send(
        f"🙏 Seu pedido foi enviado em {canal_oracao.mention}.", ephemeral=True)


# ------------------------------------------------------------------ MAIN ---
if __name__ == "__main__":
    token = os.getenv("DISCORD_TOKEN")
    if not token:
        raise SystemExit("Defina a variável de ambiente DISCORD_TOKEN.")
    client.run(token)
