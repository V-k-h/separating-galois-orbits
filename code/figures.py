"""Vector figures for the paper (sage -python figures.py).

fig_benchmark_dessins.pdf: the four dessins of 9T34-6.1.1.1_5.2.2_6.1.1.1 drawn from
the exact Belyi maps (preimage of [0,1]); black = beta^-1(0), white = beta^-1(1).
"""
import json
import os

import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
import numpy as np

from benchmark_validate import beta_coeffs
from monodromy import fibre, track

HERE = os.path.dirname(os.path.abspath(__file__))
FIG = os.path.join(HERE, "..", "paper", "figures")


def edges(num, den, eps=1e-2):
    """The d edges of the dessin: lifts of [eps, 1-eps] joined to their endpoints."""
    out = []
    start = fibre(num, den, 0.5)
    for sgn in (-1, 1):
        path = (lambda s, sgn=sgn: 0.5 + sgn * s * (0.5 - eps))
        out.append(track(num, den, path, start=start))
    lo, hi = out
    b0, b1 = fibre(num, den, 0.0), fibre(num, den, 1.0)
    res = []
    for k in range(len(start)):
        a = b0[np.argmin(np.abs(b0 - lo[k][-1]))]
        b = b1[np.argmin(np.abs(b1 - hi[k][-1]))]
        res.append(np.concatenate([[a], lo[k][::-1], hi[k][1:], [b]]))
    return res


def draw(ax, num, den, title):
    E = edges(num, den)
    for e in E:
        ax.plot(e.real, e.imag, color="0.15", lw=1.1, zorder=1)
    blacks = fibre(num, den, 0.0)
    whites = fibre(num, den, 1.0)
    # cluster multiple roots for display
    def uniq(pts, tol=1e-3):
        out = []
        for p in pts:
            if all(abs(p - q) > tol for q in out):
                out.append(p)
        return np.array(out)
    b, w = uniq(blacks), uniq(whites)
    ax.scatter(b.real, b.imag, s=34, color="black", zorder=3)
    ax.scatter(w.real, w.imag, s=34, facecolor="white", edgecolor="black", linewidth=1.1, zorder=3)
    ax.set_title(title, fontsize=9)
    ax.set_aspect("equal")
    ax.set_xticks([]); ax.set_yticks([])
    for s in ax.spines.values():
        s.set_linewidth(0.4); s.set_color("0.6")
    allpts = np.concatenate(E)
    xr = [allpts.real.min(), allpts.real.max()]
    yr = [allpts.imag.min(), allpts.imag.max()]
    pad = 0.08 * max(xr[1] - xr[0], yr[1] - yr[0])
    ax.set_xlim(xr[0] - pad, xr[1] + pad)
    ax.set_ylim(yr[0] - pad, yr[1] + pad)


def main():
    os.makedirs(FIG, exist_ok=True)
    ex = json.load(open(os.path.join(HERE, "..", "data", "benchmark_exact.json")))
    val = json.load(open(os.path.join(HERE, "..", "data", "benchmark_validation.json")))
    ident = {(v["disc"], v["embedding"]): v["enumerated_index"] for v in val["identification"]}
    fig, axes = plt.subplots(1, 4, figsize=(10, 2.9))
    panels = []
    for comp in ex["components"]:
        name = r"$\mathbb{Q}(\sqrt{-35})$" if comp["disc"] == -35 else r"$\mathbb{Q}(\sqrt{15})$"
        for ei, emb in enumerate(comp["embeddings"]):
            panels.append((comp["disc"], ei, name, emb))
    for ax, (disc, ei, name, emb) in zip(axes, panels):
        num, den = beta_coeffs(emb)
        q = complex(emb["q"].replace(" ", "")) if isinstance(emb["q"], str) else emb["q"]
        lbl = f"$D_{ident[(disc, ei)]}$, " + name + f"\n$q\\approx{q.real:.3f}{q.imag:+.3f}i$"
        draw(ax, num, den, lbl)
    fig.tight_layout()
    fig.savefig(os.path.join(FIG, "fig_benchmark_dessins.pdf"))
    print("wrote", os.path.join(FIG, "fig_benchmark_dessins.pdf"))


if __name__ == "__main__":
    main()
