# Claim → script → output

For each computational statement of the paper *Separating Galois orbits of dessins d'enfants* (numbering as in
the version of 2026-11-28), the script that produces it, the `make` target that runs it, and the output
it writes. Scripts live in `code/` and run with `sage -python` from that directory (see the Makefile).
Everything starts from BelyiDB at commit `aa663d2` (`make data`).

Kinds of evidence, as in the introduction of the paper:
**E** exact computation on specified input (Sage, GAP);
**N** numerical input (path tracking) checked independently (Appendix A);
**D** the database of Belyi maps (BelyiDB); its orbit data are proved to be the Galois orbits (Data check, Appendix A).

| Statement | Kind | Script(s) | Target | Output |
|---|---|---|---|---|
| Rem. 2.1 (database product convention, 5136 triples) | E | `belyidb.py`, `census.py` | `data`, `census` | `data/census.log` |
| Lemma 2.4, Lemma 2.5 (wreath recursions) | N | `monodromy.py`, `belyi_extending.py` | `benchmark` | `data/wreath_recursions.json` |
| Table 1 (Belyi-extending maps verified exactly) | E | `belyi_extending.py` | `benchmark` | — |
| Ex. 3.6 (Wood's example) | E | `census.py` (composites), GAP | `census` | `data/census.json` |
| Rem. 3.10 (almost simple linking formula, 17 208 cases) | E | `linking_almost_simple.py` | `linkingas` | `data/linking_almost_simple.json` |
| Prop. 3.8 (three W5 pullbacks) | E | `pullbacks.py` | `pullbacks` | standard output |
| Thm 4.1, Table 3, Fig. 1 (benchmark) | E+N | `enumerate_passport.py`, `benchmark_exact.py`, `benchmark_validate.py`, `figures.py` | `benchmark`, `figures` | `data/benchmark_validation.json`, `paper/figures/` |
| Tables 4, 5, A.10 (census, final status) | E+D | `census.py`, `tables.py` | `census`, `tables` | `data/census.json`, `paper/tables/` |
| Data check (Section 5, Appendix A): completeness of the 88 passports (721 dessins) | E | `census_completeness.py` | `datacheck` | `data/census_completeness.json` |
| Data check (Section 5, Appendix A): the two flagged passports (Belyi property; certified monodromy of every embedding) | E | `genus1_belyi_check.py`, `certified_genus1.py` (floating-point version `genus1_monodromy.py`) | `datacheck` | `data/genus1_belyi_check.log`, `data/certified_genus1.json`, `data/genus1_monodromy.json` |
| Data check (Section 5, Appendix A): every stored map of the 88 passports is a Belyi map (exact) | E | `census_belyi_check.py` | `datacheck` | `data/census_belyi_check.json` and `.stdout` |
| Data check (Section 5, Appendix A): confirmation of the orbit partition of the 82 passports in the LMFDB by the certified monodromy of Guillemot and Voight (crosswalk: one entry and one Moebius relabelling of {0, 1, oo} per stored orbit; their repository at commit 213afa1, cloned by `make gvdata`) | E (input: Guillemot--Voight) | `gv_crosswalk.py` | `datacheck` | `data/gv_crosswalk.json`, `data/gv_crosswalk.log` |
| Data check (Section 5, Appendix A): orbit partition of the two flagged genus-1 passports without path tracking | E | `genus1_partition_exact.py` | `datacheck` | `data/genus1_partition_exact.log` |
| Appendix A: negative controls (perturbed maps phi + 1/7 rejected and phi^2 accepted by the Belyi check in genus 0, 1, 2; altered wreath recursions rejected by the exact test of Lemma lem:peripheral, Section 2) | E | `negative_controls.py` | `datacheck` | `data/negative_controls.log` |
| Data check (Section 5, Appendix A): confirmation for the six genus-0 passports not in the LMFDB (certified monodromy of the embeddings of one stored map per orbit; resumable cache `data/certified_genus0_db/`) | E | `certified_genus0_db.py` | `datacheck` | `data/certified_genus0_db.json`, `data/certified_genus0_db.log` |
| Data check, Section 5 and Appendix A: orbit partition of 81 of the 88 passports without path tracking (exact invariants of the Belyi pairs, degree bounds, complex conjugation, exact real-circle profiles, exhaustive placement); coordinate-change regression test; test of the real-circle conventions against numerical path lifting | E (test: N) | `orbit_partition_exact.py`, `real_profiles.py`, `orbit_partition_invariance.py`, `real_profiles_check.py` | `datacheck` | `data/orbit_partition_exact/` (`orbit_results.json`, `orbit_summary.tsv`, `invariance.log`, `real_profiles_check.log`) |
| Data check (Section 5, Appendix A): orbit partition of the other seven passports (certified monodromy of the embeddings of one stored map per orbit; genus 0 as in `certified_genus0_db.py`, genus 1 and 2 by the pencil of x-coordinates; resumable cache `data/certified_db_rest/`) | E | `certified_db_rest.py` | `datacheck` | `data/certified_db_rest.json`, `data/certified_db_rest.log` |
| Section 8.4, isogeny factorisations | E | `genus_one.py` | `genus1` | `data/genus_one.log` |
| Section 5, lower bounds for 992 uncomputed passports | E | `scan_uncomputed.py` | `scan` | `data/scan_uncomputed.json` |
| Section 9.2, Hurwitz-curve lower bounds (85 raised, 232 with at least 2 orbits) | E | `hurwitz_lowerbound.py` (run on the Fir cluster), independent recomputation `hurwitz_lb_verify.py` | `hurwitzlb` | `data/hurwitz_lb/`, `data/hurwitz_lowerbound.json`, `data/hurwitz_lb_verify.json` |
| Section 6.1, Table 6 (983-map library) | E+N | `map_library.py`, `sweep.py` | `library`, `sweep` | `data/map_library.log`, `data/sweep.json` |
| Section 6.2 (48 Singerman realisations) | E+N | `singerman.py` | `singerman` | `data/singerman.json` |
| Thm 6.3 (enumeration of pullback structures; realisability of the candidates) | E | `pullback_candidates.py`, `pullback_census.py` | `deficit` | `data/pullback_candidates*.json`, `data/pullback_census.json` (948/860/31/25 accounting; the candidate list of every passport is the certificate) |
| Theorem 6.3(d), Lemma 6.4, Propositions 6.5 and 6.6 (rigidity): which genus-1/2 pullback candidates are realised (7T7 yes along (j); 8T49 no; 7T6 no), the Scott-inequality terms used in the proof of Prop. 6.5, the exhaustive (2,4,6.2) search in S_8, and the uniqueness of the dessins (2.2.2.1, 3.3.1, 5.2) and (2.2, 3.1, 3.1) | E | `beyondH_candidates.py` | `deficit` | `data/beyondH_candidates.log` |
| Thm 6.7 (impossibility) | E | follows from Thm 6.3 and the census | — | — |
| Table 7, Prop. 7.2 (braid invariant) | N | `braid_invariant.py`, `braid_verify.py` | `braid` | `data/braid_invariants*.json`, `data/braid_verify.json` |
| Rem. 7.6 (torsion family; pole versus simple zero) | E | `torsion_family.py` | `mc` | `data/torsion_family.json` |
| Prop. 7.7, census by middle convolution | E | `middle_convolution.py`, `mc_census.py` | `mc` | `data/mc_census.json` |
| Prop. 7.8 (structure of the PSU image) | E | `psu_probe.py`, `export_certificates.py` | `mc`, `certificates` | `data/psu_probe.json`, `data/certificates.json` |
| Prop. 7.9 (self-twists), Section 7.2 sample | E | `self_twist.py`, `symmetric_sampler.py`, `selftwist_analysis.py`, `export_certificates.py` | `selftwist`, `certificates` | `data/self_twist.json`, `data/selftwist_*.json`, `data/certificates.json` |
| Prop. 7.10 checks (Jordan rule, "Frequency" paragraph; `local_twist_star.py` treats the case without (*), which the paper no longer discusses) | E | `local_twist.py`, `local_twist_star.py` | `selftwist` | `data/local_twist*.json` |
| Thm 8.4 (lifting invariants) | E | `lifting_joint.py` | `liftinv` | `data/lifting_joint.json` |
| Props 8.5–8.7, Rem. 8.8 (class counts) | E | `lifting_counts.py` | `liftinv` | `data/lifting_counts*.log` |
| Thm 8.9, Rem. 8.10 (Zapponi's trees) | E | `five_petal_check.py`, `zapponi_lifting.py` | `liftinv`, `fourteen` | `data/k_petal_check.log`, `data/zapponi_lifting.log` |
| Prop. 8.11 computations | E | `mc_cells.py`, `cyclic_lifts.py` | `mccells`, `cycliclifts` | `data/mc_cells_aggregate.log`, `data/mc_lifts.json` |
| Rem. 8.13 (excluded pairs of Thm 8.12) | E | `liftrigid_examples.py` | `liftinv` | `data/liftrigid_examples.log` |
| Table 8 (fields of the fourteen) | D | `unexplained_fields.py` | `fourteen` | `data/unexplained_fields.log` |
| Section 9.1, K_loc example for S7 regular | E | `kloc_s7_regular.py` | `hurwitz` | `data/kloc_s7_regular.log` |
| Section 9.1 / App. A (45 extensions) | E | `extension_counts.g` | `fourteen` | `data/extension_counts.log` |
| Prop. 9.4, Table 9 (Hurwitz curves) | E | `hurwitz_coalesce.py` (sweep run on the Fir cluster), `hurwitz2_analyse.py`, `hurwitz_spin_flip.py`; independent recomputation of Table 9 `hurwitz_table_verify.py` | `fourteen`, `hurwitz` | `data/hurwitz_fir/`, `data/hurwitz_fir2/`, `data/hurwitz_fir3/` (round 3, rows 2-8), `data/hurwitz2_analyse.log`, `data/hurwitz3_analyse.log`, `data/hurwitz_spin_flip.log`, `data/hurwitz_table_verify.log` |
| Prop. 9.8 (reduction profiles) | E+D | `padic_reduction.py` | `fourteen` | `data/padic_reduction.log` |
| Props 9.10, 9.17 (row 8 in characteristic 3, 5) | E | `charp_count.py`, `row8_nondegeneracy.py` | `fourteen` | `data/charp_count.log`, `data/row8_nondegeneracy.log` |
| Section 9.4, reduction census (675 of 725 orbits) | E+D | `reduction_census.py` (run on the Trillium cluster) | `reductioncensus` | `data/reduction_census.json` |
| Cor. 9.16 test (96 of 795 pairs) | E | `minsigma_test.py` | `fourteen` | `data/minsigma_test.log` |
| Prop. 9.18 (row 1 at 7: tails, Cartier, groups; exact type-IV resolvent) | E | `row1_wewers_check.py`, `row1_resolvent.py`, `row1_newtail.sage`, `row1_newtail_rescale.sage` | `reduction` | `data/row1_wewers_check.log`, `data/row1_resolvent.log`, `data/row1_newtail*.log` |
| Prop. 9.19 (row 12, j-invariants) | E+D | `row12_j.py` | `fourteen` | `data/row12_j.log` |
| Prop. 9.13 (rows 9, 10, 11, 13, 14) | E+D | `row9_reduction.py`, `positive_genus_curves.py` | `reduction` | `data/row9_reduction.log`, `data/positive_genus_curves.log` |
| Section 10, Specht modules (2320 records) | E | `mc_specht.py` | `mcspecht` | `data/mc_specht.jsonl` |
| Lemma lem:peripheral: exact test of all 1049 wreath recursions (18 + 983 + 48) | E | `biset_certificate.py` | `certified` | `data/biset_certificate.log` |
| Section 6: the (h) realisations separating 8T46 are one map H over Q, H = T o W5 o L | E | `h_rational.py` | `certified` | `data/h_rational.log` |
| Appendix A, certified wreath recursions (census maps, 48 Singerman realisations, 983 library maps) | E | `certified_words.py` | `certified` | `data/certified_words_{census,singerman,library_0..9}.json` and `.log` |
| Appendix A, certified wreath recursions: fibre points on a cut line identified by exact containment in their certified boxes | E | `cut_line_check.py` | `certified` | `data/cut_line_check.log` |
| Appendix A | E+N | as listed there | — | — |

Notes.
- Two sweeps ran on Alliance clusters and are not rerun by `make all`: the Hurwitz sweep (Fir) and the
  reduction census (Trillium). Their raw outputs are committed in `data/`.
- `data/cache/BelyiDB` is not committed; `make data` fetches it at the pinned commit.
