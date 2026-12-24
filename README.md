# Separating Galois orbits of dessins d'enfants: code and data

Code and data for the paper *Separating Galois orbits of dessins d'enfants* by Vijaykumar Singh (2026).

The paper studies the 88 split passports of the database of Musty, Schiavone, Sijsling and Voight (BelyiDB, commit
`aa663d2`) whose orbit data are not flagged. It proves that the stored orbits are the Galois orbits, explains the
splitting of 81 of the 88 passports by Galois invariants computed from the permutation triples, and shows that in the
other seven the orbits differ in their reduction at 5 or 7.

## Contents

- `code/`: SageMath scripts (GAP through libgap) and numpy code. Run them with `sage -python` from `code/`, or
  through the `Makefile`.
- `data/`: the results and logs used in the paper. `data/cache/` is created by `make data` and is not part of the
  repository.
- `MANIFEST.md`: for each computational statement of the paper, the script, the `make` target and the output file.
- `Makefile`: one target per group of computations.

## Requirements

SageMath 10.5 or later, with GAP through libgap; the computations were run with SageMath 10.5. `make data` needs
git and about 600 MB of disk space for a sparse clone of BelyiDB.

## Reproducing

```
make data        # sparse clone of BelyiDB at commit aa663d2, then the orbit data in data/
make census      # the census with the standard invariants
make datacheck   # completeness, the exact Belyi check, and the proofs that the stored orbits are the Galois orbits
                 # (also clones the certified monodromy results of Guillemot and Voight, about 5 MB, at a
                 # pinned commit, for the comparison in code/gv_crosswalk.py)
```

Use `make SAGE=/path/to/sage <target>` if `sage` is not on your `PATH`. Most targets take minutes, some take hours.
The Hurwitz-curve sweeps ran on the Fir cluster and the reduction census on the Trillium cluster of the Digital
Research Alliance of Canada; their outputs are in `data/`, and the comments in the `Makefile` say how to rerun them.

The kinds of evidence in `MANIFEST.md` are those of the paper: **E** exact computation on specified input,
**N** numerical input checked independently, **D** the database of Belyi maps.

## License

The code is released under the MIT License (`LICENSE`). The data in `data/` are released under the Creative Commons
Attribution 4.0 International License (`data/LICENSE.md`). Some data are derived from BelyiDB, which is released
under the MIT License; see `THIRD_PARTY_NOTICES.md`.

## Citation

V. Singh, *Separating Galois orbits of dessins d'enfants*, preprint, 2026.
