# Zero-Import Lean 4.37.1 Formalization (`PtolemaicTripodThresholds`)

This directory contains a self-contained, zero-external-import Lean 4 formalization over `Init` alone (toolchain `leanprover/lean4:v4.37.1`, `18` exported theorems, `0 sorry`, `0 native_decide`) verifying disconnected 7-vertex thresholds, $\mathrm{CAT}(0)$ Euclidean-cone separations, Berg–Nikolaev ceilings, and closed-form six-site constant-potential Ptolemaic witnesses for simultaneous tripod covers.

## Build & Axiom Audit

```powershell
cd lean
lake build PtolemaicTripodThresholds Verify
```

`Verify.lean` runs `#print axioms` on all `18` exported theorems to confirm that neither `sorryAx` nor compiler-trusted reflection (`Lean.ofReduceBool` / `Lean.trustCompiler`) appears anywhere in the proof DAG.

## Module Structure

- `PtolemaicTripodThresholds/Basic.lean` — Finite rational sums (`sumFin`), pseudometrics (`IsPseudometric`), 4-point Ptolemy inequality (`IsPtolemaic`), 4-point CAT(0) Berg–Nikolaev squared-diagonal inequality (`IsBergNikolaev`), Zhou's continuous copositive capacity normalization (`IsMassAdmissible`), 3-leaf tripod metrics (`IsNormalizedTripod`), universal 2-site and 3-site mass-test inequalities (`mass_test_two_any`, `mass_test_three_any`), and the tripod envelope ceiling (`tripod_sorted_bound`, `tripod_coloring_bound`).
- `PtolemaicTripodThresholds/DisjointK4K3.lean` — Sharp isolate-free disconnected 7-vertex threshold $n_{\mathrm{disc}}^* = 7$ and three-way CAT(0) vs. Ptolemaic separation on $K_4 \sqcup K_3$:
  - `disjointK4K3_L3_upper_bound` & `weightedK4K3_3_4_L3_upper_bound`: exhaustive kernel verification across all $3^7 = 2{,}187$ three-colorings proving $L_3(K_4 \sqcup K_3) \le \frac{49}{8}$ and $L_3(K_4(3) \sqcup K_3(4)) \le \frac{144}{7}$.
  - `disjointWitnessD7_block_sos` & `disjointK4K3_ptolemaic_eq_25_div_4`: exact block-diagonal SOS proof and component mass upper bounds proving $B_{\mathrm{PZ}}(K_4 \sqcup K_3) = \frac{25}{4} > \frac{49}{8}$ and $B_{\mathrm{PZ}}(K_4(3) \sqcup K_3(4)) = 21 > \frac{144}{7}$ (exact ratio $\frac{49}{48}$).
  - `disjointK4K3_cat0_cone_exceeds_L3` & `disjointK4K3_cat0_cone_336_377_505`: Pythagorean $(65, 72, 97)$ and $(336, 377, 505)$ rational metrics on the $\mathrm{CAT}(0)$ Euclidean cone $\mathrm{Cone}(K_{4,3})$ achieving $\frac{404}{65}$ and $\frac{10490}{1681}$ ($> \frac{49}{8}$), satisfying both `IsAdmissible` and `IsBergNikolaev`.
  - `disjointWitnessD7_violates_berg_nikolaev` & `disjointK4K3_berg_nikolaev_box_and_sym_gap`: exact Berg–Nikolaev $\mathrm{CAT}(0)$ violation of $D_7^*$ ($\frac{4}{9} + \frac{9}{16} = \frac{145}{144} > 1$) and quantitative Berg–Nikolaev ceiling $\le \frac{3397}{544} = \frac{25}{4} - \frac{3}{544} < \frac{25}{4}$ across the $12$-dimensional cross-distance box $[\frac{23}{48}, \frac{25}{48}]^{12}$ and globally across all $(S_4 \times S_3)$-invariant Berg–Nikolaev pseudometrics.
- `PtolemaicTripodThresholds/WedgeK4K3.lean` — Closed-form five-square SOS witness and six-site constant-potential radius bound on `G#083` ($K_4 \vee K_3$, `6` vertices, `9` edges):
  - `wedgeK4K3_L3_upper_bound` & `wedgeK4K3_tripod_attains_49_div_8`: exhaustive kernel verification across all $3^6 = 729$ three-colorings plus canonical $(3,3,2)$ tripod attainment proving $L_3(K_4 \vee K_3) = \frac{49}{8}$.
  - `wedgeWitnessD_five_square_sos` & `wedgeK4K3_strict_ptolemaic_separation`: 5-square rational $LDL^\top$ sum-of-squares identity and full triangle + 4-point Ptolemy check proving $D^* = (\frac{33}{50}, \frac{33}{50}, \frac{33}{40}, \frac{33}{64}, \frac{33}{80})$ is admissible and achieves $W_{K_4 \vee K_3} : D^* = \frac{9801}{1600} = (\frac{99}{40})^2 > \frac{49}{8}$.
  - `wedgeWitnessD_violates_berg_nikolaev` & `wedgeWitnessD_constant_potential_and_l1_radius`: closed-form Berg–Nikolaev violation of $D^*$ and proof that $D^* p^* = \frac{1}{2}\mathbf{1}_6$ at $p^* = \frac{1}{33}(10, 5, 5, 5, 4, 4) \in \Delta_6$ with $\|p^* - \frac{1}{6}\mathbf{1}_6\|_1 = \frac{3}{11}$ (bounding Winters's six-site tight-tripod radius $\rho_1 \le \frac{3}{11}$).
