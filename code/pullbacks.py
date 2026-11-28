"""Detect pullback structures predicted by the pullback theorem (sage -python).

If D = psi^* E for a right factor psi of a Belyi-extending map phi = phi_N o psi,
then phi o beta factors through E: the monodromy group of phi o beta has, besides
the 'sheet' block system (m blocks of size d), a block system with blocks of size
deg(psi) = [N : Gamma_1] transverse to the sheets, whose quotient is phi_N o E.
`extra_blocks` returns all block systems of Mon(phi o beta) other than the sheet
system, with their quotient dessins.
"""
from invariants import apply_map, form
from perm import canonical, cycle_type, s_inf, transitive_id


def block_systems_full(gens):
    from sage.all import libgap
    n = len(gens[0])
    G = libgap.Group([libgap.PermList([v + 1 for v in g]) for g in gens])
    out, seen = [], set()
    for blk in G.AllBlocks():
        orb = libgap.Orbit(G, blk, libgap.OnSets)
        system = tuple(sorted(tuple(sorted(int(v) - 1 for v in b)) for b in orb))
        if system in seen or len(system) in (1, n):
            continue
        seen.add(system)
        out.append(system)
    return out


def quotient(gens, system):
    where = {v: i for i, b in enumerate(system) for v in b}
    return tuple(tuple(where[g[b[0]]] for b in system) for g in gens)


def extra_blocks(D, phi, h="id"):
    d = len(D[0])
    C = apply_map(phi, apply_map(h, D))
    sheets = tuple(sorted(tuple(range(j * d, (j + 1) * d)) for j in range(len(C[0]) // d)))
    res = []
    for system in block_systems_full(C):
        if system == sheets:
            continue
        Q = quotient(C, system)
        res.append(dict(block_size=len(system[0]), n_blocks=len(system),
                        transverse=all(len({v // d for v in b}) == len(b) for b in system),
                        quotient=Q, types=[cycle_type(t) for t in (Q[0], Q[1], s_inf(*Q))]))
    return res


if __name__ == "__main__":
    from belyidb import load
    from census import convert, quotient_index
    from perm import genus
    recs = {r["name"]: r for r in load()}
    qidx = quotient_index(list(recs.values()))
    cases = [("9T34-[7,14,2]-711-72-222111-g0", "W5", "id"),
             ("9T34-[20,10,2]-54-522-222111-g0", "W5", "1-z"),
             ("9T33-[15,15,2]-531-531-22221-g0", "W5", "id"),
             ("9T33-[15,15,2]-531-531-22221-g0", "W5", "1-z")]
    for name, phi, h in cases:
        print(f"== {name}  phi = {phi} o {h}")
        for oi, orb in enumerate(recs[name]["orbits"]):
            D = convert(orb[0])
            ex = [e for e in extra_blocks(D, phi, h) if e["transverse"]]
            msg = []
            for e in ex:
                Q = e["quotient"]
                lab = qidx.get(form(Q))
                order, tid = transitive_id(Q) if len(Q[0]) <= 30 else (None, None)
                msg.append(f"blocks {e['n_blocks']}x{e['block_size']} -> E: types {e['types']}, genus {genus(*Q)}, "
                           f"group {tid}, BelyiDB orbit {lab[:2] if lab else None}")
            print(f"   orbit {oi} (size {len(orb)}): " + ("; ".join(msg) if msg else "no transverse block system (not a pullback)"))
