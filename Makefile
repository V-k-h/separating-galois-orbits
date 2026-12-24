# Requires SageMath >= 10.5 (GAP via libgap).
# Override SAGE if `sage` is on your PATH, e.g. `make SAGE=sage`.
SAGE ?= sage
PY = cd code && $(SAGE) -python

.PHONY: all data benchmark census genus1 library sweep singerman pullbacks braid mc mccells cycliclifts liftinv fourteen deficit selftwist scan figures tables linkingas mcspecht datacheck certificates hurwitz reduction reductioncensus certified hurwitzlb gvdata

all: benchmark census genus1 library sweep singerman pullbacks braid mc mccells cycliclifts liftinv fourteen deficit selftwist scan linkingas mcspecht datacheck certificates hurwitz reduction certified figures tables

# BelyiDB map files only (sparse checkout, ~500 MB); pinned commit aa663d2
data/cache/BelyiDB:
	mkdir -p data/cache
	git clone -q --filter=blob:none --sparse https://github.com/michaelmusty/BelyiDB.git data/cache/BelyiDB
	cd data/cache/BelyiDB && git checkout -q aa663d2aded41c6844f3237ac26f687f7382bda3 && git sparse-checkout set belyi_db

data: data/cache/BelyiDB
	$(PY) belyidb.py

# Certified monodromy of the LMFDB Belyi maps by Guillemot and Voight (results/*.json only); pinned commit 213afa1
data/cache/belyi-monodromy:
	mkdir -p data/cache
	git clone -q https://gitlab.inria.fr/aguillem/belyi-monodromy.git data/cache/belyi-monodromy
	cd data/cache/belyi-monodromy && git checkout -q 213afa1771896875c3d5d387d10801b23c12a8a4

gvdata: data/cache/belyi-monodromy

benchmark:
	$(PY) enumerate_passport.py 9 6,1,1,1 5,2,2 6,1,1,1
	$(PY) benchmark_exact.py
	$(PY) belyi_extending.py
	$(PY) benchmark_validate.py

census: data
	$(PY) census.py | tee ../data/census.log

genus1: data
	$(PY) genus_one.py | tee ../data/genus_one.log

# 983 Belyi-extending maps over Q from rational genus-0 BelyiDB dessins (degree <= 6)
library: data
	$(PY) map_library.py 6 | tee ../data/map_library.log

# evaluate the library on the unexplained passports (4 shards in parallel)
sweep: library
	for k in 0 1 2 3; do ($(PY) sweep.py $$k 4 > ../data/sweep_$$k.log 2>&1) & done; wait
	$(PY) sweep.py merge 4

# Galois-stable realisations of Singerman's triangle-group inclusions, all 88 passports
singerman: data
	$(PY) singerman.py | tee ../data/singerman.log

# explicit W5 pullbacks (Proposition on rigid pullbacks)
pullbacks: data
	$(PY) pullbacks.py

# Ellenberg's symplectic braid invariant on the unexplained genus-0 passports (slow: ~1-2 h)
GENUS0_D78 = "7T6-[5,4,6]-511-421-322-g0" "8T50-[10,10,3]-521-521-3311-g0" "8T50-[12,12,3]-431-431-3311-g0"
GENUS0_D9 = "9T33-[10,10,4]-522-522-42111-g0" "9T34-[10,12,6]-5211-432-3222-g0" "9T34-[14,12,2]-72-432-222111-g0" \
	"9T34-[14,3,6]-72-33111-3222-g0" "9T34-[15,20,2]-531-54-222111-g0" "9T34-[20,4,6]-54-42111-3222-g0" \
	"9T34-[7,14,4]-711-72-411111-g0" "9T34-[8,3,6]-81-3111111-63-g0"
braid: data
	$(PY) braid_invariant.py $(GENUS0_D78) | tee ../data/braid_invariants.log
	$(PY) braid_invariant.py --out=braid_invariants_deg9.json $(GENUS0_D9) | tee ../data/braid_invariants_deg9.log
	$(PY) braid_verify.py

# Ellenberg's invariant via middle convolution over F_p (exact; 6 shards)
mc: data
	for k in 0 1 2 3 4 5; do ($(PY) mc_census.py 9 $$k 6 > ../data/mc_census_$$k.log 2>&1) & done; wait
	$(PY) psu_probe.py
	$(PY) torsion_family.py > ../data/torsion_family.log 2>&1

# The linking formula for almost simple primitive monodromy (Remark rem:linking)
linkingas: data
	for k in 0 1 2 3; do (for s in $$(seq $$k 4 90); do $(PY) linking_almost_simple.py $$s 91; done > ../data/linking_almost_simple_$$k.log 2>&1) & done; wait
	$(PY) linking_almost_simple.py merge 91 > ../data/linking_almost_simple.log 2>&1
	rm -f data/linking_almost_simple_[0-9]*.json data/linking_almost_simple_[0-9]*.log

# Middle convolutions of Specht-module local systems on the genus-zero rows of Table tab:fourteen
# (element orders, a heuristic only, are skipped where they need factorisations of p^e - 1 for large e)
mcspecht: data
	rm -f data/mc_specht.jsonl
	for part in 8,1 7,2 7,1,1 6,3; do for p in 3 5 7 11; do $(PY) mc_specht.py $$part $$p 2 >> ../data/mc_specht.jsonl; done; \
	  $(PY) mc_specht.py $$part 7 3 >> ../data/mc_specht.jsonl; $(PY) mc_specht.py $$part 5 4 >> ../data/mc_specht.jsonl; done
	$(PY) mc_specht.py 6,2,1 3 2 >> ../data/mc_specht.jsonl
	for a in "5 2" "7 2" "11 2" "7 3" "5 4"; do (export MC_SPECHT_NOORDERS=1; $(PY) mc_specht.py 6,2,1 $$a >> ../data/mc_specht.jsonl); done
	for part in 7,1 6,2 6,1,1 5,3; do for p in 3 5 7 11; do $(PY) mc_specht.py $$part $$p 2 1 >> ../data/mc_specht.jsonl; done; \
	  $(PY) mc_specht.py $$part 7 3 1 >> ../data/mc_specht.jsonl; $(PY) mc_specht.py $$part 5 4 1 >> ../data/mc_specht.jsonl; done
	for p in 3 5 7; do $(PY) mc_specht.py 5,2,1 $$p 2 1 >> ../data/mc_specht.jsonl; done
	for a in "11 2" "7 3" "5 4"; do (export MC_SPECHT_NOORDERS=1; $(PY) mc_specht.py 5,2,1 $$a 1 >> ../data/mc_specht.jsonl); done

# Deficit-lemma enumeration of pullback structures (genus 0 targets; genus 1-2 targets)
deficit:
	$(PY) pullback_candidates.py
	$(PY) pullback_candidates.py higher
	$(PY) pullback_census.py > ../data/pullback_census.log 2>&1
	$(PY) beyondH_candidates.py > /dev/null

# Mod-p self-twists: the three exceptional passports, a random sample, and the local
# obstruction (Dettweiler-Reiter rule) checked on every sampled dessin
selftwist: data
	$(PY) self_twist.py
	$(PY) symmetric_sampler.py 1 40 7 10 > ../data/selftwist_sample_1.log 2>&1
	for s in 11 12 13 14 15 16; do ($(PY) symmetric_sampler.py $$s 1500 > ../data/selftwist_sample_$$s.log 2>&1) & done; wait
	$(PY) selftwist_analysis.py
	for k in 0 1 2 3 4 5 6 7; do ($(PY) local_twist.py $$k 8 > ../data/local_twist_$$k.log 2>&1) & done; wait
	$(PY) local_twist.py merge 8 > ../data/local_twist_merge.log 2>&1
	rm -f data/local_twist_[0-9]*.json data/local_twist_[0-9]*.log
	for k in 0 1 2 3 4 5; do ($(PY) local_twist_star.py $$k 6 > ../data/local_twist_star_$$k.log 2>&1) & done; wait
	$(PY) local_twist_star.py merge 6 > ../data/local_twist_star_merge.log 2>&1
	rm -f data/local_twist_star_[0-9]*.json data/local_twist_star_[0-9]*.log

# Lower bounds on Galois orbits for passports without computed Belyi maps
mccells: data
	for k in 0 1 2 3 4 5 6 7 8 9 10 11; do ($(PY) mc_cells.py run $$k 12 > ../data/mc_cells_$$k.log 2>&1) & done; wait
	$(PY) mc_cells.py aggregate > ../data/mc_cells_aggregate.log 2>&1
	$(PY) mc_cells.py lifts > ../data/mc_lifts.log 2>&1

cycliclifts: data
	for k in 0 1 2 3 4 5 6 7 8 9 10 11; do ($(PY) cyclic_lifts.py run 3 $$k 12 > ../data/cyclic_lifts_3_$$k.log 2>&1) & done; wait
	$(PY) cyclic_lifts.py aggregate 3 > ../data/cyclic_lifts_3_aggregate.log 2>&1

liftinv: data
	$(PY) lifting_invariant.py > ../data/lifting_invariant.log 2>&1
	$(PY) lifting_joint.py > ../data/lifting_joint.log 2>&1
	$(PY) lifting_counts.py > ../data/lifting_counts.log 2>&1
	$(PY) lifting_counts.py --raw > ../data/lifting_counts_raw.log 2>&1
	$(PY) liftrigid_examples.py > ../data/liftrigid_examples.log 2>&1
	cd code && for v in "1 2 3" "1 2 4" "2 3 4" "1 3 5" "2 5 9" "1 2 3 4 5 6 7" "1 2 3 4 5 6 8"; do $(SAGE) -python -I five_petal_check.py $$v; done > ../data/k_petal_check.log 2>&1

fourteen: data
	$(PY) unexplained_fields.py > ../data/unexplained_fields.log 2>&1
	$(PY) padic_reduction.py 5 7 > ../data/padic_reduction.log 2>&1
	$(PY) charp_count.py > ../data/charp_count.log 2>&1
	$(PY) row8_nondegeneracy.py > ../data/row8_nondegeneracy.log 2>&1
	$(PY) wreath_count_check.py > ../data/wreath_count_check.log 2>&1
	cd code && $(SAGE) -gap -q extension_counts.g > ../data/extension_counts.log 2>&1
	$(PY) zapponi_lifting.py > ../data/zapponi_lifting.log 2>&1
	$(PY) row12_j.py > ../data/row12_j.log 2>&1
	cd code && python3 minsigma_test.py > ../data/minsigma_test.log
	$(PY) zapponi_lifting.py powering | grep '^eps' >> ../data/zapponi_lifting.log
	$(PY) heisenberg_lifts.py > ../data/heisenberg_lifts.log 2>&1
	$(PY) hurwitz_coalesce.py '9T34-[7,14,4]-711-72-411111-g0' oo,0,1 > ../data/hurwitz_9T34-7144-711-72-411111-g0.log 2>&1
	$(PY) hurwitz_coalesce.py '9T34-[14,3,6]-72-33111-3222-g0' oo,0,1 > ../data/hurwitz_9T34-1436-72-33111-3222-g0.log 2>&1
	$(PY) hurwitz_coalesce.py '7T7-[6,6,5]-61-61-511-g1' oo,0,1 > ../data/hurwitz_7T7-665-61-61-511-g1.log 2>&1
	$(PY) hurwitz_coalesce.py '8T50-[8,4,4]-8-41111-44-g1' oo,0,1 > ../data/hurwitz_8T50-844-8-41111-44-g1.log 2>&1

scan: data
	for k in 0 1 2 3 4 5 6 7; do ($(PY) scan_uncomputed.py $$k 8 > ../data/scan_$$k.log 2>&1) & done; wait
	$(PY) scan_uncomputed.py merge 8

# The two passports in which Guillemot-Voight found a stored map and its stored triple to disagree:
# monodromy of every stored genus-1 map under every complex embedding (Section sec:census)
datacheck: data gvdata
	$(PY) gv_crosswalk.py > ../data/gv_crosswalk.log 2>&1
	$(PY) genus1_monodromy.py > ../data/genus1_monodromy.log 2>&1
	$(PY) census_completeness.py > ../data/census_completeness.log 2>&1
	$(PY) genus1_belyi_check.py > ../data/genus1_belyi_check.log 2>&1
	$(PY) certified_genus1.py > ../data/certified_genus1.log 2>&1
	$(PY) census_belyi_check.py > ../data/census_belyi_check.stdout 2>&1
	$(PY) genus1_partition_exact.py > /dev/null
	$(PY) certified_genus0_db.py > ../data/certified_genus0_db.stdout 2>&1
	$(PY) certified_db_rest.py > ../data/certified_db_rest.stdout 2>&1
	$(PY) negative_controls.py > /dev/null
	mkdir -p data/orbit_partition_exact
	$(PY) orbit_partition_exact.py > ../data/orbit_partition_exact/run.stdout 2>&1
	$(PY) orbit_partition_invariance.py > ../data/orbit_partition_exact/invariance.log 2>&1
	$(PY) real_profiles_check.py > ../data/orbit_partition_exact/real_profiles_check.log 2>&1

# Certified (interval arithmetic) wreath recursions of all Belyi-extending maps: census maps, Singerman
# realisations and the 983-map library (about two hours)
certified: library
	$(PY) biset_certificate.py > /dev/null
	$(PY) h_rational.py > /dev/null
	$(PY) cut_line_check.py > ../data/cut_line_check.log 2>&1
	$(PY) certified_words.py census > ../data/certified_words_census.log 2>&1
	$(PY) certified_words.py singerman > ../data/certified_words_singerman.log 2>&1
	for k in 0 1 2 3 4 5 6 7 8 9; do (CW_LIMIT=1800 $(PY) certified_words.py library $$k 10 > ../data/certified_words_library_$$k.log 2>&1) & done; wait

# Explicit matrices, intertwiners and the F_9-structure behind prop:psu-structure and prop:selftwist
certificates: data
	$(PY) export_certificates.py > ../data/certificates.log 2>&1

# Hurwitz curves of four-point covers (Section sec:hurwitz, Proposition prop:hurwitz). The sweep itself ran on
# the Fir cluster (raw output in data/hurwitz_fir/ and data/hurwitz_fir2/); the four
# rows of the `fourteen` target recompute single curves.  These steps analyse the sweep and check the spin
# argument and the K_loc example of Section sec:fourteen.
hurwitz:
	python3 code/hurwitz2_analyse.py > data/hurwitz2_analyse.log
	python3 code/hurwitz2_analyse.py data/hurwitz_fir3 > data/hurwitz3_analyse.log
	$(PY) hurwitz_table_verify.py > /dev/null 2>&1
	$(PY) hurwitz_spin_flip.py > ../data/hurwitz_spin_flip.log 2>&1
	cd code && python3 kloc_s7_regular.py > ../data/kloc_s7_regular.log

# Reduction at 5 and 7 beyond the `fourteen` target: Proposition prop:row1at7 and the new tail of the rational
# dessin, Proposition prop:posgenus (rows 9-14)
reduction: data
	$(PY) row1_wewers_check.py > ../data/row1_wewers_check.log 2>&1
	$(PY) row1_resolvent.py > ../data/row1_resolvent.log 2>&1
	cd code && $(SAGE) row1_newtail.sage > ../data/row1_newtail.log 2>&1
	cd code && $(SAGE) row1_newtail_rescale.sage > ../data/row1_newtail_rescale.log 2>&1
	$(PY) row9_reduction.py > ../data/row9_reduction.log 2>&1
	$(PY) positive_genus_curves.py > ../data/positive_genus_curves.log 2>&1

# Reduction census at tame primes p || |G| for all genus-0 passports (slow; ran on the Trillium cluster,
# in shards merged with `reduction_census.py merge N`)
reductioncensus: data
	$(PY) reduction_census.py 9 40

figures:
	mkdir -p paper/figures
	$(PY) figures.py

tables:
	mkdir -p paper/tables
	$(PY) tables.py

# Hurwitz-curve lower bounds for the passports without Belyi maps: the sweep ran on Fir
# (400 shards -> data/hurwitz_lb/); merge, then recompute every raised bound independently
hurwitzlb:
	$(PY) hurwitz_lowerbound.py merge 400
	$(PY) hurwitz_lb_verify.py > ../data/hurwitz_lb_verify.log 2>&1
