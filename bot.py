#!/usr/bin/env python3
"""
BLUVON PICKS - bot de análisis diario de fútbol para Telegram (versión 2).

Qué hace en cada ejecución:
  1. Revisa los picks de días anteriores y marca aciertos y fallos (historial.json).
  2. Descarga los partidos de hoy y todos los resultados de esta temporada y la anterior
     de cada liga (football-data.org, plan gratuito).
  3. Ajusta un modelo Dixon-Coles por liga: ataque y defensa de cada equipo, ventaja de
     local, corrección de marcadores bajos y más peso a los partidos recientes.
  4. Corrige cada partido con la forma reciente y los enfrentamientos directos.
  5. Calcula más de 30 mercados (1X2, doble oportunidad, empate no válido, hándicap,
     goles, goles por equipo, ambos marcan, combinados, portería a cero, primera parte...).
  6. Elige cada día, con algo de variedad, un pick seguro, uno medio, uno arriesgado,
     una combinada y secciones extra (dato curioso, duelo del día, resultado exacto...).
  7. Publica el mensaje en Telegram.

Solo usa la librería estándar de Python 3.9+.

  python bot.py              analiza y publica
  python bot.py --dry-run    analiza y lo muestra por pantalla sin publicar
  python bot.py --demo       datos simulados, sin claves (para probar)
  python bot.py --chat-id    muestra el ID numérico de los chats donde está el bot
"""
import json
import math
import os
import random
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import date, datetime, timedelta
from html import escape
from zoneinfo import ZoneInfo

# ============================================================ configuración
TELEGRAM_TOKEN = os.environ.get("TELEGRAM_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "@bluvonbets").strip()
FOOTBALL_DATA_TOKEN = os.environ.get("FOOTBALL_DATA_TOKEN", "").strip()
TZ = ZoneInfo(os.environ.get("BOT_TIMEZONE", "Europe/Madrid"))
HISTORIAL = os.environ.get("HISTORIAL", os.path.join(os.path.dirname(os.path.abspath(__file__)), "historial.json"))

LIGAS = {  # código football-data -> (nombre, bandera)
    "PD": ("LaLiga", "\U0001F1EA\U0001F1F8"),
    "PL": ("Premier League", "\U0001F3F4\U000E0067\U000E0062\U000E0065\U000E006E\U000E0067\U000E007F"),
    "SA": ("Serie A", "\U0001F1EE\U0001F1F9"),
    "BL1": ("Bundesliga", "\U0001F1E9\U0001F1EA"),
    "FL1": ("Ligue 1", "\U0001F1EB\U0001F1F7"),
    "CL": ("Champions", "\u2B50"),
    "DED": ("Eredivisie", "\U0001F1F3\U0001F1F1"),
    "PPL": ("Liga Portugal", "\U0001F1F5\U0001F1F9"),
    "ELC": ("Championship", "\U0001F3F4\U000E0067\U000E0062\U000E0065\U000E006E\U000E0067\U000E007F"),
    "BSA": ("Brasileirão", "\U0001F1E7\U0001F1F7"),
}
if os.environ.get("LIGAS"):
    LIGAS = {k: v for k, v in LIGAS.items() if k in os.environ["LIGAS"].split(",")}

VIDA_MEDIA_DIAS = 120     # un partido de hace 120 días pesa la mitad
PESO_TEMP_ANTERIOR = 0.6  # la temporada pasada cuenta, pero menos
SUAVIZADO = 4.0           # partidos "medios" añadidos para no exagerar rachas cortas
MIN_PARTIDOS = 5          # partidos mínimos del equipo esta temporada para analizarlo
MAX_GOLES = 10
PRUDENCIA = 0.15         # 0 = confía del todo en el modelo; más alto = más conservador

# ============================================================ mercados
# clave: (texto, tipo, interés, evaluador(gl, gv, gl_descanso, gv_descanso) -> True/False/None)
MERCADOS = {
    "1":        ("Gana {h}", "resultado", 1.10, lambda a, b, c, d: a > b),
    "X":        ("Empate", "resultado", 0.80, lambda a, b, c, d: a == b),
    "2":        ("Gana {a}", "resultado", 1.20, lambda a, b, c, d: a < b),
    "1X":       ("{h} o empate (1X)", "resultado", 0.90, lambda a, b, c, d: a >= b),
    "X2":       ("{a} o empate (X2)", "resultado", 1.00, lambda a, b, c, d: a <= b),
    "12":       ("No hay empate (12)", "resultado", 0.75, lambda a, b, c, d: a != b),
    "DNB1":     ("{h} empate no válido", "resultado", 0.85, lambda a, b, c, d: None if a == b else a > b),
    "DNB2":     ("{a} empate no válido", "resultado", 0.90, lambda a, b, c, d: None if a == b else a < b),
    "1_-1.5":   ("{h} gana por 2 o más", "resultado", 1.30, lambda a, b, c, d: a - b >= 2),
    "2_-1.5":   ("{a} gana por 2 o más", "resultado", 1.35, lambda a, b, c, d: b - a >= 2),
    "O15":      ("Más de 1.5 goles", "goles", 0.90, lambda a, b, c, d: a + b >= 2),
    "O25":      ("Más de 2.5 goles", "goles", 1.15, lambda a, b, c, d: a + b >= 3),
    "O35":      ("Más de 3.5 goles", "goles", 1.20, lambda a, b, c, d: a + b >= 4),
    "U25":      ("Menos de 2.5 goles", "goles", 0.90, lambda a, b, c, d: a + b <= 2),
    "U35":      ("Menos de 3.5 goles", "goles", 0.80, lambda a, b, c, d: a + b <= 3),
    "BTTS":     ("Ambos equipos marcan", "goles", 1.15, lambda a, b, c, d: a > 0 and b > 0),
    "BTTS_NO":  ("No marcan ambos", "goles", 0.90, lambda a, b, c, d: a == 0 or b == 0),
    "H_O05":    ("Marca {h}", "goles", 0.80, lambda a, b, c, d: a >= 1),
    "A_O05":    ("Marca {a}", "goles", 0.90, lambda a, b, c, d: b >= 1),
    "H_O15":    ("{h} marca 2 o más", "goles", 1.15, lambda a, b, c, d: a >= 2),
    "A_O15":    ("{a} marca 2 o más", "goles", 1.25, lambda a, b, c, d: b >= 2),
    "HT_GOL":   ("Gol en la primera parte", "goles", 1.00, lambda a, b, c, d: None if c is None else c + d >= 1),
    "HT_O15":   ("Más de 1.5 goles en la 1ª parte", "goles", 1.20, lambda a, b, c, d: None if c is None else c + d >= 2),
    "1_BTTS":   ("Gana {h} y marcan ambos", "combinado", 1.35, lambda a, b, c, d: a > b and b > 0),
    "2_BTTS":   ("Gana {a} y marcan ambos", "combinado", 1.40, lambda a, b, c, d: b > a and a > 0),
    "1_O15":    ("Gana {h} y más de 1.5 goles", "combinado", 1.20, lambda a, b, c, d: a > b and a + b >= 2),
    "2_O15":    ("Gana {a} y más de 1.5 goles", "combinado", 1.25, lambda a, b, c, d: b > a and a + b >= 2),
    "BTTS_O25": ("Ambos marcan y más de 2.5 goles", "combinado", 1.30, lambda a, b, c, d: a > 0 and b > 0 and a + b >= 3),
    "CS1":      ("{h} deja la portería a cero", "combinado", 1.15, lambda a, b, c, d: b == 0),
    "CS2":      ("{a} deja la portería a cero", "combinado", 1.20, lambda a, b, c, d: a == 0),
    "1_NIL":    ("{h} gana sin encajar", "combinado", 1.35, lambda a, b, c, d: a > b and b == 0),
    "2_NIL":    ("{a} gana sin encajar", "combinado", 1.40, lambda a, b, c, d: b > a and a == 0),
}

# ============================================================ HTTP
def http_get(url, headers=None):
    for intento in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=headers or {}), timeout=40) as r:
                return json.loads(r.read().decode())
        except urllib.error.HTTPError as e:
            if e.code == 429 and intento < 2:
                time.sleep(65)
                continue
            raise


def api(path):
    """football-data.org: máximo 10 llamadas por minuto en el plan gratuito."""
    try:
        return http_get("https://api.football-data.org/v4" + path, {"X-Auth-Token": FOOTBALL_DATA_TOKEN})
    except urllib.error.HTTPError as e:
        print(f"Aviso: {path} -> HTTP {e.code}")
        return {}
    finally:
        time.sleep(6.5)


def telegram(metodo, params):
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/{metodo}"
    req = urllib.request.Request(url, data=urllib.parse.urlencode(params).encode())
    try:
        with urllib.request.urlopen(req, timeout=40) as r:
            return json.loads(r.read().decode())
    except urllib.error.HTTPError as e:
        return json.loads(e.read().decode() or "{}")


# ============================================================ descarga de datos
def nombre(t):
    return t.get("shortName") or t.get("name") or "?"


def fecha_local(utc):
    return datetime.fromisoformat(utc.replace("Z", "+00:00")).astimezone(TZ)


def convertir(m, actual):
    ft, ht = m["score"]["fullTime"], m["score"].get("halfTime") or {}
    if ft.get("home") is None:
        return None
    return {"id": m["id"], "h": m["homeTeam"]["id"], "a": m["awayTeam"]["id"],
            "hn": nombre(m["homeTeam"]), "an": nombre(m["awayTeam"]),
            "hg": ft["home"], "ag": ft["away"], "hth": ht.get("home"), "hta": ht.get("away"),
            "fecha": fecha_local(m["utcDate"]).date(), "actual": actual}


def descargar(hoy):
    data = api(f"/matches?dateFrom={hoy}&dateTo={hoy + timedelta(days=1)}")
    hoy_partidos, temporada = {}, {}
    for m in data.get("matches", []):
        liga = m["competition"]["code"]
        if liga not in LIGAS or m["status"] not in ("SCHEDULED", "TIMED"):
            continue
        ini = fecha_local(m["utcDate"])
        if ini.date() != hoy:
            continue
        hoy_partidos.setdefault(liga, []).append({
            "id": m["id"], "h": m["homeTeam"]["id"], "a": m["awayTeam"]["id"],
            "hn": nombre(m["homeTeam"]), "an": nombre(m["awayTeam"]),
            "hora": ini.strftime("%H:%M"), "liga": liga})
        if m.get("season", {}).get("startDate"):
            temporada[liga] = int(m["season"]["startDate"][:4])
    resultados = {}
    for liga in hoy_partidos:
        lista = [r for m in api(f"/competitions/{liga}/matches?status=FINISHED").get("matches", [])
                 if (r := convertir(m, True))]
        if liga in temporada:
            prev = api(f"/competitions/{liga}/matches?season={temporada[liga] - 1}&status=FINISHED")
            lista += [r for m in prev.get("matches", []) if (r := convertir(m, False))]
        resultados[liga] = lista
    return hoy_partidos, resultados


def resultados_recientes(desde, hasta):
    data = api(f"/matches?dateFrom={desde}&dateTo={hasta}&status=FINISHED")
    return {m["id"]: r for m in data.get("matches", []) if (r := convertir(m, True))}


# ============================================================ modelo Dixon-Coles
def pois(k, lam):
    return math.exp(-lam) * lam ** k / math.factorial(k)


def tau(i, j, lh, la, rho):
    if i == 0 and j == 0: return 1 - lh * la * rho
    if i == 0 and j == 1: return 1 + lh * rho
    if i == 1 and j == 0: return 1 + la * rho
    if i == 1 and j == 1: return 1 - rho
    return 1.0


class ModeloLiga:
    def __init__(self, partidos, hoy):
        self.partidos = partidos
        self.hoy = hoy
        for p in partidos:
            dias = max(0, (hoy - p["fecha"]).days)
            p["w"] = 0.5 ** (dias / VIDA_MEDIA_DIAS) * (1 if p["actual"] else PESO_TEMP_ANTERIOR)
        self.equipos = {p["h"] for p in partidos} | {p["a"] for p in partidos}
        self.ajustar()
        self.ajustar_rho()
        goles = sum(p["hg"] + p["ag"] for p in partidos if p["hth"] is not None)
        goles_ht = sum(p["hth"] + p["hta"] for p in partidos if p["hth"] is not None)
        self.ratio_ht = goles_ht / goles if goles else 0.44
        self.ratio_ht = min(0.5, max(0.38, self.ratio_ht))

    def ajustar(self):
        P = self.partidos
        W = sum(p["w"] for p in P)
        mu = sum(p["w"] * (p["hg"] + p["ag"]) for p in P) / (2 * W)
        home = 1.2
        att = {t: 1.0 for t in self.equipos}
        dfn = {t: 1.0 for t in self.equipos}
        for _ in range(80):
            num_a = {t: 0.0 for t in self.equipos}; den_a = dict(num_a)
            num_d = dict(num_a); den_d = dict(num_a)
            for p in P:
                w, h, a = p["w"], p["h"], p["a"]
                num_a[h] += w * p["hg"]; den_a[h] += w * mu * home * dfn[a]
                num_a[a] += w * p["ag"]; den_a[a] += w * mu * dfn[h]
                num_d[h] += w * p["ag"]; den_d[h] += w * mu * att[a]
                num_d[a] += w * p["hg"]; den_d[a] += w * mu * home * att[h]
            k = SUAVIZADO * mu
            att = {t: (num_a[t] + k) / (den_a[t] + k) for t in self.equipos}
            dfn = {t: (num_d[t] + k) / (den_d[t] + k) for t in self.equipos}
            ma = sum(att.values()) / len(att); md = sum(dfn.values()) / len(dfn)
            att = {t: v / ma for t, v in att.items()}
            dfn = {t: v / md for t, v in dfn.items()}
            home = sum(p["w"] * p["hg"] for p in P) / sum(p["w"] * mu * att[p["h"]] * dfn[p["a"]] for p in P)
            mu = sum(p["w"] * (p["hg"] + p["ag"]) for p in P) / sum(
                p["w"] * (home * att[p["h"]] * dfn[p["a"]] + att[p["a"]] * dfn[p["h"]]) for p in P)
        self.mu, self.home, self.att, self.dfn = mu, home, att, dfn

    def lambdas_base(self, h, a):
        return (self.mu * self.home * self.att[h] * self.dfn[a], self.mu * self.att[a] * self.dfn[h])

    def ajustar_rho(self):
        mejor, mejor_ll = 0.0, -1e18
        bajos = [p for p in self.partidos if p["hg"] <= 1 and p["ag"] <= 1]
        for r in [x / 100 for x in range(-13, 4)]:
            ll = 0
            for p in bajos:
                lh, la = self.lambdas_base(p["h"], p["a"])
                t = tau(p["hg"], p["ag"], lh, la, r)
                if t <= 0:
                    ll = -1e18; break
                ll += p["w"] * math.log(t)
            if ll > mejor_ll:
                mejor, mejor_ll = r, ll
        self.rho = mejor

    def forma(self, t, n=6):
        """Factor de ataque y defensa según cómo rinde el equipo frente a lo esperado últimamente."""
        ult = sorted([p for p in self.partidos if p["actual"] and t in (p["h"], p["a"])],
                     key=lambda p: p["fecha"])[-n:]
        if len(ult) < 3:
            return 1.0, 1.0
        r_att = r_def = esp = 0.0
        for p in ult:
            lh, la = self.lambdas_base(p["h"], p["a"])
            if p["h"] == t:
                r_att += p["hg"] - lh; r_def += p["ag"] - la; esp += lh
            else:
                r_att += p["ag"] - la; r_def += p["hg"] - lh; esp += la
        base = max(esp / len(ult), 0.6)
        f_att = min(1.06, max(0.94, 1 + 0.2 * (r_att / len(ult)) / base))
        f_def = min(1.06, max(0.94, 1 + 0.2 * (r_def / len(ult)) / base))
        return f_att, f_def

    def h2h(self, h, a):
        return sorted([p for p in self.partidos if {p["h"], p["a"]} == {h, a}], key=lambda p: p["fecha"])[-6:]

    def predecir(self, h, a):
        lh, la = self.lambdas_base(h, a)
        # prudencia: acerca un poco cada estimación a la media de la liga
        lh = lh ** (1 - PRUDENCIA) * (self.mu * self.home) ** PRUDENCIA
        la = la ** (1 - PRUDENCIA) * self.mu ** PRUDENCIA
        fa_h, fd_h = self.forma(h)
        fa_a, fd_a = self.forma(a)
        lh *= fa_h * fd_a
        la *= fa_a * fd_h
        enf = self.h2h(h, a)
        if len(enf) >= 3:
            media = sum(p["hg"] + p["ag"] for p in enf) / len(enf)
            esc = min(1.08, max(0.92, 1 + 0.12 * (media / (lh + la) - 1)))
            lh *= esc; la *= esc
        return lh, la


def mercados(lh, la, rho, ratio_ht):
    M = [[pois(i, lh) * pois(j, la) * tau(i, j, lh, la, rho) for j in range(MAX_GOLES + 1)]
         for i in range(MAX_GOLES + 1)]
    tot = sum(map(sum, M))
    P = {k: 0.0 for k in MERCADOS}
    marcador = (0, 0, 0)
    for i in range(MAX_GOLES + 1):
        for j in range(MAX_GOLES + 1):
            q = M[i][j] / tot
            if q > marcador[2]:
                marcador = (i, j, q)
            for k, (_, _, _, ev) in MERCADOS.items():
                if k.startswith("HT") or k.startswith("DNB"):
                    continue
                if ev(i, j, None, None):
                    P[k] += q
    lam_ht = (lh + la) * ratio_ht
    P["HT_GOL"] = 1 - math.exp(-lam_ht)
    P["HT_O15"] = 1 - math.exp(-lam_ht) * (1 + lam_ht)
    P["DNB1"] = P["1"] / (P["1"] + P["2"])
    P["DNB2"] = P["2"] / (P["1"] + P["2"])
    return P, marcador


# ============================================================ estadísticas de equipo
def stats_equipo(partidos, t):
    ps = sorted([p for p in partidos if p["actual"] and t in (p["h"], p["a"])], key=lambda p: p["fecha"])
    res = []
    for p in ps:
        local = p["h"] == t
        gf, gc = (p["hg"], p["ag"]) if local else (p["ag"], p["hg"])
        res.append({"gf": gf, "gc": gc, "local": local, "r": "V" if gf > gc else ("E" if gf == gc else "D")})
    return res


def racha(res, cond):
    n = 0
    for r in reversed(res):
        if not cond(r):
            break
        n += 1
    return n


def clasificacion(partidos):
    tabla = {}
    for p in partidos:
        if not p["actual"]:
            continue
        for t, gf, gc in ((p["h"], p["hg"], p["ag"]), (p["a"], p["ag"], p["hg"])):
            s = tabla.setdefault(t, {"pts": 0, "dg": 0, "gf": 0, "pj": 0})
            s["pj"] += 1; s["gf"] += gf; s["dg"] += gf - gc
            s["pts"] += 3 if gf > gc else (1 if gf == gc else 0)
    orden = sorted(tabla, key=lambda t: (-tabla[t]["pts"], -tabla[t]["dg"], -tabla[t]["gf"]))
    return {t: (i + 1, tabla[t]) for i, t in enumerate(orden)}, len(orden)


FORMA_ICONO = {"V": "\u2705", "E": "\u2796", "D": "\u274C"}


def datos_curiosos(a, res_h, res_a, pos, n_equipos):
    datos = []
    for eq, res in ((a["hn"], res_h), (a["an"], res_a)):
        ult10 = res[-10:]
        n = racha(res, lambda r: r["gf"] > 0)
        if n >= 5: datos.append(f"{eq} ha marcado en sus últimos {n} partidos.")
        n = racha(res, lambda r: r["gc"] == 0)
        if n >= 3: datos.append(f"{eq} lleva {n} partidos seguidos sin encajar.")
        n = racha(res, lambda r: r["r"] != "D")
        if n >= 6: datos.append(f"{eq} suma {n} partidos sin perder.")
        n = racha(res, lambda r: r["r"] == "V")
        if n >= 4: datos.append(f"{eq} encadena {n} victorias seguidas.")
        n = racha(res, lambda r: r["r"] != "V")
        if n >= 5: datos.append(f"{eq} no gana desde hace {n} partidos.")
        n = racha(res, lambda r: r["gc"] > 0)
        if n >= 7: datos.append(f"{eq} ha encajado en sus últimos {n} partidos.")
        if len(ult10) >= 8:
            o25 = sum(r["gf"] + r["gc"] >= 3 for r in ult10)
            if o25 >= 7: datos.append(f"En {o25} de los últimos {len(ult10)} partidos de {eq} hubo más de 2.5 goles.")
            btts = sum(r["gf"] > 0 and r["gc"] > 0 for r in ult10)
            if btts >= 7: datos.append(f"En {btts} de los últimos {len(ult10)} partidos de {eq} marcaron ambos.")
            u25 = sum(r["gf"] + r["gc"] <= 2 for r in ult10)
            if u25 >= 8: datos.append(f"{u25} de los últimos {len(ult10)} partidos de {eq} acabaron con menos de 2.5 goles.")
    casa = [r for r in res_h if r["local"]]
    if len(casa) >= 5:
        v = sum(r["r"] == "V" for r in casa)
        if v / len(casa) >= 0.75: datos.append(f"{a['hn']} ha ganado {v} de sus {len(casa)} partidos en casa esta temporada.")
        if v / len(casa) <= 0.15: datos.append(f"{a['hn']} solo ha ganado {v} de {len(casa)} partidos en casa esta temporada.")
    fuera = [r for r in res_a if not r["local"]]
    if len(fuera) >= 5:
        v = sum(r["r"] == "V" for r in fuera)
        if v / len(fuera) >= 0.6: datos.append(f"{a['an']} ha ganado {v} de sus {len(fuera)} salidas esta temporada.")
        d = sum(r["r"] == "D" for r in fuera)
        if d / len(fuera) >= 0.75: datos.append(f"{a['an']} ha perdido {d} de sus {len(fuera)} partidos fuera.")
    ph, pa = pos.get(a["h"], (None,))[0], pos.get(a["a"], (None,))[0]
    if ph == 1 or pa == 1:
        lider = a["hn"] if ph == 1 else a["an"]
        datos.append(f"Juega el líder: {lider}.")
    if ph and pa and min(ph, pa) <= 4 and max(ph, pa) >= n_equipos - 2:
        datos.append(f"Choque de extremos: {ph}º contra {pa}º de la tabla.")
    return datos


# ============================================================ análisis del día
def analizar(hoy_partidos, resultados, hoy):
    analisis = []
    for liga, lista in hoy_partidos.items():
        datos = resultados.get(liga) or []
        if sum(p["actual"] for p in datos) < 20 and len(datos) < 60:
            continue
        modelo = ModeloLiga(datos, hoy)
        pos, n_eq = clasificacion(datos)
        for m in lista:
            if m["h"] not in modelo.att or m["a"] not in modelo.att:
                continue
            res_h, res_a = stats_equipo(datos, m["h"]), stats_equipo(datos, m["a"])
            if len(res_h) < MIN_PARTIDOS or len(res_a) < MIN_PARTIDOS:
                continue
            lh, la = modelo.predecir(m["h"], m["a"])
            P, marcador = mercados(lh, la, modelo.rho, modelo.ratio_ht)
            analisis.append({**m, "lh": lh, "la": la, "P": P, "marcador": marcador,
                             "forma_h": "".join(FORMA_ICONO[r["r"]] for r in res_h[-5:]),
                             "forma_a": "".join(FORMA_ICONO[r["r"]] for r in res_a[-5:]),
                             "pos_h": pos.get(m["h"], (None,))[0], "pos_a": pos.get(m["a"], (None,))[0],
                             "datos": datos_curiosos(m, res_h, res_a, pos, n_eq),
                             "h2h": modelo.h2h(m["h"], m["a"])})
    return analisis


def candidatos(analisis):
    out = []
    for a in analisis:
        for k, (txt, tipo, interes, _) in MERCADOS.items():
            p = a["P"][k]
            out.append({"a": a, "k": k, "tipo": tipo, "interes": interes, "p": p,
                        "texto": txt.format(h=a["hn"], a=a["an"])})
    return out


def elegir(analisis, rng, recientes=()):
    """recientes: mercados usados en los últimos días, que se penalizan para variar."""
    cands = candidatos(analisis)
    for c in cands:
        if c["k"] in recientes:
            c["interes"] *= 0.75
    usados_partido, usados_mercado = set(), set()

    def mejor(pmin, pmax, tipos=None, peso_p=1.0):
        opciones = [c for c in cands if pmin <= c["p"] <= pmax and c["a"]["id"] not in usados_partido
                    and c["k"] not in usados_mercado and (tipos is None or c["tipo"] in tipos)]
        if not opciones:
            return None
        elegido = max(opciones, key=lambda c: c["interes"] * c["p"] ** peso_p + rng.uniform(0, 0.12))
        usados_partido.add(elegido["a"]["id"]); usados_mercado.add(elegido["k"])
        return elegido

    picks = {
        "seguro": mejor(0.72, 0.88, peso_p=2.0),
        "medio": mejor(0.55, 0.72, peso_p=1.5),
        "arriesgado": mejor(0.30, 0.52, tipos={"combinado", "resultado", "goles"}, peso_p=0.7),
    }
    combi = []
    for _ in range(3):
        c = mejor(0.74, 0.90, peso_p=3.0)
        if c:
            combi.append(c)
        prob = math.prod(x["p"] for x in combi) if combi else 0
        if len(combi) >= 2 and prob < 0.5:
            break
    if len(combi) >= 2:
        while len(combi) > 2 and math.prod(x["p"] for x in combi) < 0.42:
            combi.pop()
        picks["combinada"] = combi
    return picks


# ============================================================ historial de aciertos
def cargar_historial():
    try:
        with open(HISTORIAL, encoding="utf-8") as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return []


def guardar_historial(h):
    with open(HISTORIAL, "w", encoding="utf-8") as f:
        json.dump(h[-400:], f, ensure_ascii=False, indent=1)


def resolver_historial(hist, hoy, buscar_resultados):
    pendientes = [e for e in hist if e["estado"] == "pendiente"]
    if not pendientes:
        return
    desde = max(min(date.fromisoformat(e["fecha"]) for e in pendientes), hoy - timedelta(days=9))
    finales = buscar_resultados(desde, hoy)
    for e in pendientes:
        r = finales.get(e["match_id"])
        if r:
            ok = MERCADOS[e["mercado"]][3](r["hg"], r["ag"], r["hth"], r["hta"])
            e["estado"] = "nulo" if ok is None else ("acierto" if ok else "fallo")
            e["marcador"] = f"{r['hg']}-{r['ag']}"
        elif (hoy - date.fromisoformat(e["fecha"])).days > 9:
            e["estado"] = "nulo"


def resumen_historial(hist, hoy):
    ayer = (hoy - timedelta(days=1)).isoformat()
    de_ayer = [e for e in hist if e["fecha"] == ayer and e["estado"] in ("acierto", "fallo")]
    lineas = []
    if de_ayer:
        ac = sum(e["estado"] == "acierto" for e in de_ayer)
        detalle = "  ".join(("\u2705" if e["estado"] == "acierto" else "\u274C") + f" {escape(e['texto'])} ({e['marcador']})"
                            for e in de_ayer if e["tipo_pick"] != "combinada")
        lineas.append(f"\U0001F4CA <b>Ayer: {ac}/{len(de_ayer)} acertados</b>")
        if detalle:
            lineas.append(f"<i>{detalle}</i>")
    hace30 = (hoy - timedelta(days=30)).isoformat()
    mes = [e for e in hist if e["fecha"] >= hace30 and e["estado"] in ("acierto", "fallo")]
    if len(mes) >= 5:
        ac = sum(e["estado"] == "acierto" for e in mes)
        lineas.append(f"\U0001F4C8 Últimos 30 días: <b>{ac}/{len(mes)}</b> ({ac / len(mes):.0%})")
    return lineas


# ============================================================ mensaje
TITULOS = [
    "\u26BD <b>BLUVON PICKS</b> \u00B7 Análisis del día",
    "\U0001F4CA <b>BLUVON PICKS</b> \u00B7 Lo que dicen los números hoy",
    "\U0001F3DF\uFE0F <b>BLUVON PICKS</b> \u00B7 La jornada al microscopio",
    "\U0001F50E <b>BLUVON PICKS</b> \u00B7 Hoy el modelo ve esto",
    "\u26A1 <b>BLUVON PICKS</b> \u00B7 Picks del día",
]
CABECERAS = {
    "seguro": ["\U0001F6E1\uFE0F <b>Pick seguro</b>", "\U0001F512 <b>El más sólido del día</b>", "\U0001F6E1\uFE0F <b>Pick de confianza</b>"],
    "medio": ["\U0001F3AF <b>Pick del día</b>", "\U0001F3AF <b>Pick con valor</b>", "\U0001F4A1 <b>El que más nos gusta</b>"],
    "arriesgado": ["\U0001F525 <b>Pick arriesgado</b>", "\U0001F3B2 <b>Para los valientes</b>", "\U0001F680 <b>Cuota alta</b>"],
    "combinada": ["\U0001F517 <b>Combinada del día</b>", "\U0001F9E9 <b>La combinada</b>"],
}
CIERRES = [
    "\U0001F4DA <i>Cuota justa = la que corresponde a la probabilidad del modelo. Si la casa paga menos, no hay valor.</i>",
    "\U0001F4DA <i>Compara siempre la cuota justa con la de la casa: solo hay valor si la de la casa es mayor.</i>",
    "\U0001F4DA <i>Una probabilidad del 70 % significa que falla 3 de cada 10 veces. Gestiona tu banca.</i>",
]
AVISO = ("\u26A0\uFE0F <i>Contenido educativo basado en estadística. Ningún pronóstico es seguro. "
         "Solo +18. Juega con responsabilidad: jugarbien.es</i>")


def cab_partido(a):
    nombre_liga, bandera = LIGAS[a["liga"]]
    return f"{escape(a['hn'])} vs {escape(a['an'])} <i>({bandera} {nombre_liga}, {a['hora']})</i>"


def linea_pick(c):
    return (f"{cab_partido(c['a'])}\n    \u27A1\uFE0F <b>{escape(c['texto'])}</b>\n"
            f"    Probabilidad: <b>{c['p']:.0%}</b> \u00B7 Cuota justa: <b>{1 / c['p']:.2f}</b>")


def seccion_goles(analisis, rng):
    top = sorted(analisis, key=lambda a: a["lh"] + a["la"], reverse=True)[:3]
    out = ["\U0001F4A5 <b>Partidos con más goles esperados</b>"]
    for i, a in enumerate(top, 1):
        out.append(f"{i}. {cab_partido(a)}\n    {a['lh'] + a['la']:.1f} goles esperados \u00B7 +2.5: {a['P']['O25']:.0%} "
                   f"\u00B7 Ambos marcan: {a['P']['BTTS']:.0%}")
    return out


def seccion_duelo(analisis, rng):
    con_pos = [a for a in analisis if a["pos_h"] and a["pos_a"]]
    if not con_pos:
        return []
    a = min(con_pos, key=lambda a: a["pos_h"] + a["pos_a"] + abs(a["pos_h"] - a["pos_a"]) * 0.5)
    P = a["P"]
    out = ["\u2694\uFE0F <b>Duelo del día</b>", cab_partido(a),
           f"    {escape(a['hn'])} ({a['pos_h']}º) {a['forma_h']}",
           f"    {escape(a['an'])} ({a['pos_a']}º) {a['forma_a']}",
           f"    1: {P['1']:.0%} \u00B7 X: {P['X']:.0%} \u00B7 2: {P['2']:.0%}"]
    if a["h2h"]:
        ult = a["h2h"][-1]
        out.append(f"    Último duelo: {escape(ult['hn'])} {ult['hg']}-{ult['ag']} {escape(ult['an'])}")
    return out


def seccion_marcador(analisis, rng):
    a = max(analisis, key=lambda a: a["marcador"][2])
    i, j, q = a["marcador"]
    return ["\U0001F9EE <b>Resultado exacto más probable</b>",
            f"{cab_partido(a)}\n    <b>{i}-{j}</b> \u00B7 Probabilidad {q:.0%} (cuota justa {1 / q:.1f})"]


def seccion_dato(analisis, rng):
    todos = [(a, d) for a in analisis for d in a["datos"]]
    if not todos:
        return []
    elegidos = rng.sample(todos, min(2, len(todos)))
    return ["\U0001F9E0 <b>Datos del día</b>"] + [f"\u2022 {escape(d)}" for _, d in elegidos]


def mensaje(analisis, picks, hist_lineas, hoy, rng):
    L = [rng.choice(TITULOS), f"\U0001F4C5 {hoy.strftime('%d/%m/%Y')} \u00B7 {len(analisis)} partidos analizados", ""]
    if hist_lineas:
        L += hist_lineas + [""]
    for clave in ("seguro", "medio", "arriesgado"):
        c = picks.get(clave)
        if c:
            L += [rng.choice(CABECERAS[clave]), linea_pick(c), ""]
    combi = picks.get("combinada")
    if combi:
        prob = math.prod(c["p"] for c in combi)
        L.append(rng.choice(CABECERAS["combinada"]))
        for c in combi:
            L.append(f"\u2022 {escape(c['a']['hn'])} vs {escape(c['a']['an'])}: <b>{escape(c['texto'])}</b> ({c['p']:.0%})")
        L += [f"    Probabilidad conjunta: <b>{prob:.0%}</b> \u00B7 Cuota justa: <b>{1 / prob:.2f}</b>", ""]
    extras = [seccion_goles, seccion_duelo, seccion_marcador, seccion_dato]
    for f in rng.sample(extras, 2):
        bloque = f(analisis, rng)
        if bloque:
            L += bloque + [""]
    L += [rng.choice(CIERRES), "", AVISO]
    texto = "\n".join(L)
    while len(texto) > 4000 and "" in L:  # límite de Telegram
        corte = max(i for i, x in enumerate(L[:-4]) if x == "")
        L = L[:corte] + L[-3:]
        texto = "\n".join(L)
    return texto


def registrar(hist, picks, hoy):
    for tipo, c in picks.items():
        for x in (c if isinstance(c, list) else [c]):
            if x:
                hist.append({"fecha": hoy.isoformat(), "match_id": x["a"]["id"], "mercado": x["k"],
                             "texto": f"{x['a']['hn']}-{x['a']['an']}: {x['texto']}", "prob": round(x["p"], 3),
                             "tipo_pick": tipo, "estado": "pendiente"})


# ============================================================ datos simulados (--demo)
def demo(hoy):
    rng = random.Random(7)
    nombres = {"PD": ["Real Madrid", "Barça", "Atlético", "Villarreal", "Betis", "Sevilla", "Girona", "Athletic",
                      "Real Sociedad", "Valencia", "Osasuna", "Celta", "Mallorca", "Getafe", "Rayo", "Alavés",
                      "Espanyol", "Levante", "Elche", "Oviedo"],
               "PL": ["Arsenal", "Man City", "Liverpool", "Chelsea", "Newcastle", "Tottenham", "Aston Villa",
                      "Brighton", "Man United", "West Ham", "Fulham", "Brentford", "Everton", "Wolves",
                      "Bournemouth", "Forest", "Palace", "Leeds", "Burnley", "Sunderland"]}
    hoy_p, res, ayer = {}, {}, {}
    mid = 1000
    for liga, eqs in nombres.items():
        ids = {n: i + (100 if liga == "PL" else 0) for i, n in enumerate(eqs)}
        fz = {n: (rng.uniform(0.6, 1.7), rng.uniform(0.65, 1.4)) for n in eqs}
        lista = []

        def jugar(l, v, f, actual):
            nonlocal mid
            lam_l = 1.45 * fz[l][0] * fz[v][1] / 1.1
            lam_v = 1.15 * fz[v][0] * fz[l][1] / 1.1
            gl = sum(rng.random() < lam_l / 12 for _ in range(12))
            gv = sum(rng.random() < lam_v / 12 for _ in range(12))
            mid += 1
            return {"id": mid, "h": ids[l], "a": ids[v], "hn": l, "an": v, "hg": gl, "ag": gv,
                    "hth": sum(rng.random() < 0.44 for _ in range(gl)), "hta": sum(rng.random() < 0.44 for _ in range(gv)),
                    "fecha": f, "actual": actual}

        for jornada in range(38):
            rng.shuffle(eqs)
            for i in range(0, 20, 2):
                lista.append(jugar(eqs[i], eqs[i + 1], hoy - timedelta(days=150 + 7 * (38 - jornada)), False))
        for jornada in range(16):
            rng.shuffle(eqs)
            for i in range(0, 20, 2):
                lista.append(jugar(eqs[i], eqs[i + 1], hoy - timedelta(days=1 + 7 * (16 - jornada)), True))
        for p in lista[-10:]:
            ayer[p["id"]] = p
        rng.shuffle(eqs)
        hoy_p[liga] = [{"id": 9000 + i + (50 if liga == "PL" else 0), "h": ids[eqs[i]], "a": ids[eqs[i + 1]],
                        "hn": eqs[i], "an": eqs[i + 1], "hora": f"{13 + i // 2}:{'00' if i % 4 else '30'}", "liga": liga}
                       for i in range(0, 20, 2)]
        res[liga] = lista
    return hoy_p, res, ayer


# ============================================================ main
def main():
    args = set(sys.argv[1:])
    if "--chat-id" in args:
        if not TELEGRAM_TOKEN:
            sys.exit("Pon antes TELEGRAM_TOKEN")
        vistos = set()
        for u in telegram("getUpdates", {}).get("result", []):
            for k in ("message", "channel_post", "my_chat_member", "chat_member"):
                chat = (u.get(k) or {}).get("chat")
                if chat and chat["id"] not in vistos:
                    vistos.add(chat["id"])
                    print(chat["id"], chat.get("title") or chat.get("username"))
        if not vistos:
            print("No hay mensajes. Escribe algo en el grupo y vuelve a probar.")
        return

    hoy = datetime.now(TZ).date()
    rng = random.Random(hoy.toordinal())
    es_demo = "--demo" in args
    hist = cargar_historial() if not es_demo else []

    if es_demo:
        hoy_p, resultados, ayer = demo(hoy)
        ejemplo = list(ayer.values())[:3]
        for k, p in zip(("O15", "1X", "BTTS"), ejemplo):
            hist.append({"fecha": (hoy - timedelta(days=1)).isoformat(), "match_id": p["id"], "mercado": k,
                         "texto": f"{p['hn']}-{p['an']}: {MERCADOS[k][0].format(h=p['hn'], a=p['an'])}",
                         "prob": 0.7, "tipo_pick": "medio", "estado": "pendiente"})
        resolver_historial(hist, hoy, lambda d, h: ayer)
    else:
        if not FOOTBALL_DATA_TOKEN:
            sys.exit("Falta FOOTBALL_DATA_TOKEN")
        resolver_historial(hist, hoy, resultados_recientes)
        hoy_p, resultados = descargar(hoy)

    analisis = analizar(hoy_p, resultados, hoy)
    hist_lineas = resumen_historial(hist, hoy)
    if not analisis:
        print("Hoy no hay partidos analizables. No se publica nada.")
        if not es_demo:
            guardar_historial(hist)
        return
    hace3 = (hoy - timedelta(days=3)).isoformat()
    recientes = {e["mercado"] for e in hist if e["fecha"] >= hace3}
    picks = elegir(analisis, rng, recientes)
    texto = mensaje(analisis, picks, hist_lineas, hoy, rng)

    if es_demo or "--dry-run" in args:
        print(texto)
        print(f"\n[{len(texto)} caracteres]")
        return
    if not TELEGRAM_TOKEN:
        sys.exit("Falta TELEGRAM_TOKEN")
    r = telegram("sendMessage", {"chat_id": TELEGRAM_CHAT_ID, "text": texto, "parse_mode": "HTML",
                                 "disable_web_page_preview": "true"})
    if not r.get("ok"):
        sys.exit(f"Telegram rechazó el mensaje: {r}")
    registrar(hist, picks, hoy)
    guardar_historial(hist)
    print("Publicado en Telegram.")


if __name__ == "__main__":
    main()
