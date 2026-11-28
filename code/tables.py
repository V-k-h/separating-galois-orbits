"""Generate LaTeX tables for the paper from data/*.json (sage -python tables.py)."""
import ast
import json
import os
from collections import Counter
from math import factorial

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")
OUT = os.path.join(HERE, "..", "paper", "tables")

SHORT = {"id": "1", "1-z": "\\theta", "1/z": "\\iota", "z/(z-1)": "\\kappa",
         "1/(1-z)": "\\rho", "(z-1)/z": "\\rho^2"}


def lmfdb(name):
    grp, _, l0, l1, li, _g = name.split("-")
    return f"{grp}-{'.'.join(l0)}\\_{'.'.join(l1)}\\_{'.'.join(li)}"


def is_AS(r):
    return r["degree"] >= 5 and r["group_order"] in (factorial(r["degree"]), factorial(r["degree"]) // 2)


def first_family(r):
    for k, lab in [("R", "R"), ("A", "A"), ("M", "M"), ("C", "C"), ("RAM", "R+M"), ("RAMC", "R+M+C"),
                   ("W", "W"), ("all", "all")]:
        if r["combos"][k]["explained"]:
            return lab
    return f"--- ({r['combos']['all']['classes']}/{len(r['orbit_sizes'])})"


# Rows of Table tab:fourteen (paper Section "The fourteen remaining passports"), in order.
FOURTEEN = ["8T50-[10,10,3]-521-521-3311-g0", "9T33-[10,10,4]-522-522-42111-g0",
            "9T34-[10,12,6]-5211-432-3222-g0", "9T34-[14,12,2]-72-432-222111-g0",
            "9T34-[14,3,6]-72-33111-3222-g0", "9T34-[15,20,2]-531-54-222111-g0",
            "9T34-[20,4,6]-54-42111-3222-g0", "9T34-[7,14,4]-711-72-411111-g0",
            "7T7-[5,12,12]-511-43-43-g1", "7T7-[6,6,5]-61-61-511-g1", "7T7-[7,4,10]-7-4111-52-g1",
            "8T50-[8,4,4]-8-41111-44-g1", "8T50-[8,4,6]-8-41111-62-g1", "7T6-[7,7,6]-7-7-322-g2"]
# Rows separated by Hurwitz curves of four-point covers (Table tab:hurwitzsep;
# code/hurwitz_coalesce.py, code/hurwitz2_analyse.py, data/hurwitz_fir*/).
HURWITZ_ROWS = {1, 9, 10, 11, 12, 13, 14}
SYMWORD = {r"\dagger": "maps", r"\ast": "maps", r"\ddagger": "braid", r"\P": "lift"}


def final_status(name, later_syms):
    """Short description of how the orbits of a passport left by the standard invariants are separated."""
    words = []
    for sym in later_syms:
        w = SYMWORD[sym]
        if w not in words:
            words.append(w)
    if name in FOURTEEN:
        row = FOURTEEN.index(name) + 1
        words.append(("Hurw." if row in HURWITZ_ROWS else "open") + f"~({row})")
    return "+".join(words)


_FULL = {}


def later_marks(C):
    """Marks of the later methods (Sections 6, 7, 9) that refine the standard-invariant partition."""
    from sweep import refine
    later_parts = {}                      # name -> [(symbol, partition)]
    sp = os.path.join(DATA, "singerman.json")
    if os.path.exists(sp):
        for x in json.load(open(sp)):
            if x["newly_separated"]:
                full = len(x["partition_combined"]) == len(x["orbit_sizes"])
                later_parts.setdefault(x["name"], []).append(
                    (r"\dagger" if full else r"\ast", x["partition_combined"]))
    try:
        for name, P in braid_refinements(load_braid_rows()).items():
            later_parts.setdefault(name, []).append((r"\ddagger", P))
    except Exception as e:
        print("braid marks skipped:", e)
    for f in ("lifting_joint.json", "mc_lifts.json"):
        lp = os.path.join(DATA, f)
        if os.path.exists(lp):
            for x in json.load(open(lp)):
                if x.get("newly_separated"):
                    later_parts.setdefault(x["name"], []).append((r"\P", x["partition_combined"]))
    out = {}
    for name, parts in later_parts.items():
        cen = next((x for x in C if x["name"] == name), None)
        if cen is None:
            continue
        n = len(cen["orbit_sizes"])
        comb, syms = cen["combos"]["all"]["partition"], []
        for sym, P in parts:
            sig = {i: k for k, cls in enumerate(P) for i in cls}
            new = refine(comb, [sig.get(i, -1 - i) for i in range(n)])
            if len(new) > len(comb) and sym not in syms:
                syms.append(sym)
            comb = new
        if syms:
            out[name] = syms
            _FULL[name] = len(comb) == n
    return out


def full_after(cen, name):
    return _FULL.get(name, False)


def census_tables():
    C = json.load(open(os.path.join(DATA, "census.json")))
    later_syms = later_marks(C)
    lines = [r"\begin{longtable}{>{\ttfamily\footnotesize}l c r l l l l}",
             r"\caption{All 88 BelyiDB passports with at least two Galois orbits (bad-orbit passports excluded). "
             r"Columns: genus, $|G|$, orbit sizes, number of real (achiral) dessins per orbit; ``standard'' gives the "
             r"first family of standard invariants (in the order R, A, M, C, R+M, R+M+C, W, all) whose values are "
             r"pairwise distinct across the orbits, and ``---'' means that the standard invariants do not separate "
             r"all orbits (classes/orbits in parentheses); ``final'' says what separates the orbits in that case: "
             r"Belyi-extending maps (Section~\ref{sec:library}), the braid invariant (Section~\ref{sec:braid}), "
             r"lifting invariants (``lift'', Section~\ref{sec:liftinv}) or Hurwitz curves (Proposition~\ref{prop:hurwitz}), "
             r"or ``open'', with the row of Table~\ref{tab:fourteen} in brackets.}\label{tab:census}\\",
             r"\toprule passport & $g$ & $|G|$ & orbits & real & standard & final\\ \midrule\endfirsthead",
             r"\toprule passport & $g$ & $|G|$ & orbits & real & standard & final\\ \midrule\endhead",
             r"\bottomrule\endfoot"]
    for r in C:
        fin = "" if r["combos"]["all"]["explained"] else final_status(r["name"], later_syms.get(r["name"], []))
        lines.append(f"{lmfdb(r['name'])} & {r['genus']} & {r['group_order']} & "
                     f"{','.join(map(str, r['orbit_sizes']))} & {','.join(map(str, r['real_counts']))} & "
                     f"{first_family(r)} & {fin}\\\\")
    lines.append(r"\end{longtable}")
    open(os.path.join(OUT, "census.tex"), "w").write("\n".join(lines) + "\n")

    # summary counts
    rows = []
    for tag, pred in [("$A_d$ or $S_d$", is_AS), ("other", lambda r: not is_AS(r)), ("all", lambda r: True)]:
        sub = [r for r in C if pred(r)]
        cnt = {k: sum(r["combos"][k]["explained"] for r in sub) for k in ["R", "A", "M", "C", "W", "B", "RAMC", "all"]}
        rows.append(f"{tag} & {len(sub)} & " + " & ".join(str(cnt[k]) for k in ["R", "A", "M", "C", "W", "B", "RAMC", "all"]) + r"\\")
    summ = [r"\begin{tabular}{l r r r r r r r r r}", r"\toprule",
            r"monodromy & passports & R & A & M & C & W & B & R+A+M+C & all\\", r"\midrule"] + rows + [r"\bottomrule", r"\end{tabular}"]
    open(os.path.join(OUT, "census_summary.tex"), "w").write("\n".join(summ) + "\n")

    # unexplained
    un = [r for r in C if not r["combos"]["all"]["explained"]]
    lines = [r"\begin{longtable}{>{\ttfamily\footnotesize}l c l l l l}",
             r"\caption{The 33 split passports whose Galois orbits are not all separated by the standard invariants "
             r"R+A+M+C+W+B. ``Classes'' lists the partition of the orbits (numbered in BelyiDB order) into classes "
             r"with identical standard invariants; ``Stab'' lists the Möbius stabiliser of each orbit "
             r"($\theta:z\mapsto 1-z$, $\iota:z\mapsto1/z$, $\kappa:z\mapsto z/(z-1)$, $\rho:z\mapsto 1/(1-z)$); "
             r"``final'' is as in Table~\ref{tab:census}. Marks: $^\dagger$ fully explained in Section~\ref{sec:library}; "
             r"$^\ast$ refined there; $^\ddagger$ explained by the braid invariant (Section~\ref{sec:braid}); "
             r"$^\P$ separated by a lifting invariant (Section~\ref{sec:liftinv}); $^\S$ refined but not fully separated. "
             r"Several marks: the methods together separate the orbits.}\label{tab:unexplained}\\",
             r"\toprule passport & $g$ & orbits (real) & classes & Stab & final\\ \midrule\endfirsthead",
             r"\toprule passport & $g$ & orbits (real) & classes & Stab & final\\ \midrule\endhead",
             r"\bottomrule\endfoot"]
    syms = later_syms
    later = {}
    for name, ss in syms.items():
        cen = next((x for x in C if x["name"] == name), None)
        if cen is None or not ss:
            continue
        later[name] = "$^{" + "".join(ss) + ("" if full_after(cen, name) else r"\S") + "}$"
    for r in sorted(un, key=lambda r: (r["genus"], r["degree"], r["name"])):
        orb = ",".join(f"{s}({x})" for s, x in zip(r["orbit_sizes"], r["real_counts"]))
        cls = "".join("\\{" + ",".join(map(str, p)) + "\\}" for p in r["combos"]["all"]["partition"])
        stab = "; ".join("$" + ",".join(SHORT[h] for h in m if h != "id") + "$" if len(m) > 1 else "--" for m in r["mobius"])
        lines.append(f"{lmfdb(r['name'])}{later.get(r['name'], '')} & {r['genus']} & {orb} & ${cls}$ & {stab} & "
                     f"{final_status(r['name'], syms.get(r['name'], []))}\\\\")
    lines.append(r"\end{longtable}")
    open(os.path.join(OUT, "unexplained.tex"), "w").write("\n".join(lines) + "\n")
    return C




def braid_refinements(rows):
    """Partition of orbits by the braid invariant, comparing only the (canonical point,
    prime) pairs computed for EVERY orbit of the passport."""
    out = {}
    for name, orbs in rows.items():
        avail = None
        for lst in orbs.values():
            keys = {(x["point"], p) for x in lst for p in (x.get("orders") or x["full"])}
            avail = keys if avail is None else avail & keys
        sig = {}
        for oi, lst in orbs.items():
            vals = []
            for x in lst:
                d = x.get("orders") or x["full"]
                vals += [((x["point"], p), d[p]) for p in d if (x["point"], p) in avail]
            sig[oi] = repr(sorted(vals))
        groups = {}
        for oi, sgn in sig.items():
            groups.setdefault(sgn, []).append(int(oi))
        out[name] = sorted(sorted(g) for g in groups.values())
    return out

def load_braid_rows():
    """Ellenberg symplectic braid invariants, from the JSON outputs and the run logs."""
    import re
    rows = {}
    for fn in ("braid_invariants.json", "braid_invariants_deg9.json", "braid_invariants_deg9b.json"):
        p = os.path.join(DATA, fn)
        if not os.path.exists(p):
            continue
        for name, orbs in json.load(open(p)).items():
            for oi, lst in orbs.items():
                rows.setdefault(name, {})[str(oi)] = [x for x in lst if "error" not in x]
    pat = re.compile(r"^(\S+) orbit (\d+) \(size \d+\) point (\S+): Sp_(\d+) image orders (\{.*?\}) "
                     r"full=(\{.*?\}) checks_ok=(\w+)")
    for logname in ("braid_invariants.log", "braid_invariants_deg9.log", "braid_invariants_deg9b.log"):
        logp = os.path.join(DATA, logname)
        if not os.path.exists(logp):
            continue
        for ln in open(logp):
            m = pat.match(ln)
            # the first job also started degree 9 with a different prime policy; ignore that part
            if not m or (m.group(1).startswith("9T") and logname == "braid_invariants.log"):
                continue
            name, oi = m.group(1), m.group(2)
            lst = rows.setdefault(name, {}).setdefault(oi, [])
            if not any(x.get("point") == m.group(3) for x in lst):
                lst.append(dict(point=m.group(3), genus_hyperelliptic=int(m.group(4)) // 2,
                                full=ast.literal_eval(m.group(6)), orders=ast.literal_eval(m.group(5)),
                                checks=[dict(ok=m.group(7) == "True")]))
    return rows


def braid_table():
    """Ellenberg symplectic braid invariants for the unexplained genus-0 passports."""
    rows = load_braid_rows()
    parts = braid_refinements(rows)
    lines = [r"\begin{tabular}{>{\ttfamily\footnotesize}l c c l c}", r"\toprule",
             r"passport & orbits & can.\ pts & primes & image $=\mathrm{Sp}_{2g}(\mathbb F_p)$\\", r"\midrule"]
    allfull = True
    for name in sorted(rows, key=lambda n: (int(n.split("T")[0]), n)):
        orbs = rows[name]
        pts = sorted({x["point"] for o in orbs.values() for x in o})
        primes = sorted({int(p) for o in orbs.values() for x in o for p in x["full"]})
        full = all(v for o in orbs.values() for x in o for v in x["full"].values())
        ok = all(c.get("ok", True) for o in orbs.values() for x in o for c in x["checks"])
        allfull &= full and ok
        g = next(iter(next(iter(orbs.values()))))["genus_hyperelliptic"]
        if full:
            verdict = "all"
        elif len(parts[name]) == 1:
            verdict = "proper at 1 point, same on all orbits"
        else:
            verdict = "no: classes " + "".join("\\{" + ",".join(map(str, c)) + "\\}" for c in parts[name])
        lines.append(f"{lmfdb(name)} & {len(orbs)} & {len(pts)} & {','.join(map(str, primes))} (Sp$_{{{2*g}}}$) & "
                     f"{verdict}{'' if ok else ' (check failed)'}\\\\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    open(os.path.join(OUT, "braid.tex"), "w").write("\n".join(lines) + "\n")
    return rows, allfull


def sweep_tables():
    S = json.load(open(os.path.join(DATA, "sweep.json")))
    SG = json.load(open(os.path.join(DATA, "singerman.json"))) if os.path.exists(os.path.join(DATA, "singerman.json")) else []
    lines = [r"\begin{tabular}{>{\ttfamily\footnotesize}l l l l}", r"\toprule",
             r"passport & before library & after library & separating map(s)\\", r"\midrule"]
    for r in S:
        if not r["separating"]:
            continue
        maps = sorted({f"{s['source'].split('-')[0]} at ({','.join(s['points'])})" for s in r["separating"]})
        fmt = lambda P: "".join("\\{" + ",".join(map(str, c)) + "\\}" for c in P)
        maps_tex = "; ".join(maps).replace("+Infinity", r"$\infty$")
        lines.append(f"{lmfdb(r['name'])} & ${fmt(r['partition_before'])}$ & ${fmt(r['partition_after'])}$ & "
                     f"\\small {maps_tex}\\\\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    open(os.path.join(OUT, "sweep.tex"), "w").write("\n".join(lines) + "\n")
    return S, SG


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    C = census_tables()
    print("wrote census tables for", len(C), "passports")
    if os.path.exists(os.path.join(DATA, "sweep.json")):
        sweep_tables()
        print("wrote sweep table")
    rows, allfull = braid_table()
    print("wrote braid table for", len(rows), "passports; all full:", allfull)
