# Sharp Vertex Thresholds and CAT(0) Separations for Simultaneous Tripod Covers of Ptolemaic Graph Relaxations

Companion pure-stdlib zero-floating-point Python verifier (`verifiers/verify_tripod_thresholds.py`, `0` floating-point literals or references enforced via `ast.parse`, uncompressed zero-float JSON certificates `< 210 KiB` each with zero nested archives), zero-import Lean 4 (`leanprover/lean4:v4.37.1` over `Init`, `0 sorry`, `0 native_decide`) formalization, and manuscript (`paper/ptolemaic_tripod_thresholds.tex` and `paper/ptolemaic_tripod_thresholds.pdf`).

---

## Main Results

For a finite nonnegatively edge-weighted graph $(V, W)$, let $L_3(W) \le \kappa_{\mathrm{CAT}(0)}(W) \le B_{\mathrm{PZ}}(W)$ denote the maximum edge-distance pairing $W : D = \sum_{i < j} W_{ij} D_{ij}$ over symmetric pseudometrics normalized by Zhou's quadratic capacity $Z(D) = \max_{p \in \Delta_{|V|}} 2p^\top D p \le 1$ and satisfying, respectively, three-site tripod structure, geodesic $\mathrm{CAT}(0)$ embeddability, or Ptolemy's four-point inequality. Wang, Cao, Li, and Gao (`arXiv:2611.37796`) proved $B_{\mathrm{PZ}}(W) = L_3(W)$ for $|V| \le 5$, and Winters (`hexagon:2612.11535v1`, December 29, 2026) extended equality to every disconnected $6$-vertex weighted graph. We determine both sharp vertex thresholds where simultaneous tripod covers fail:

1. **Sharp Connected $6$-Vertex Threshold ($n^* = 6$ via $K_4 \vee K_3$, $6$ vertices, $9$ edges):**
   - Exact simultaneous tripod ceiling across all $3^6 = 729$ three-colorings:
     $$L_3(K_4 \vee K_3) = \frac{49}{8} = 6.125,$$
     attained at $c^* = (0, 0, 1, 2, 1, 2)$ with cross-weights $(3, 3, 2)$ and arm lengths $(\frac{21}{32}, \frac{7}{32}, \frac{7}{32})$.
   - Closed-form Ptolemaic witness $D^* = (\frac{33}{50}, \frac{33}{50}, \frac{33}{40}, \frac{33}{64}, \frac{33}{80})$ from the $3$-parameter $S_3 \times S_2$ Ptolemaic family $(a, b, r) = (1, 1, \frac{5}{8})$ normalized by $Z = \frac{50}{33}$, admitting an exact five-square rational $LDL^\top$ sum-of-squares copositivity identity (hence also negative-type $\ell_2^2$) with $Z(D^*) = 1$ at $p^* = \frac{1}{33}(10, 5, 5, 5, 4, 4)$ and achieving
     $$B_{\mathrm{PZ}}(K_4 \vee K_3) \ge W_{K_4 \vee K_3} : D^* = \frac{9801}{1600} = \left(\frac{99}{40}\right)^2 = \frac{49}{8} + \frac{1}{1600} > \frac{49}{8}$$
     (interior continuous $S_3 \times S_2$ family optimum $\ge 6.1262739047$, strictly interior rational witness $> 6.12627287$).

2. **Sharp Disconnected $7$-Vertex Threshold ($n_{\mathrm{disc}}^* = 7$) and $\mathrm{CAT}(0)$ Separations on $K_4 \sqcup K_3$:**
   - **Exact Ptolemaic vs. Tripod Formulas on $K_4(1) \sqcup K_3(w)$ ($w > 0$):**
     $$L_3\bigl(K_4(1) \sqcup K_3(w)\bigr) = \frac{(4 + 3w)^2}{4(1 + w)} < 4 + \frac{9}{4}w = B_{\mathrm{PZ}}\bigl(K_4(1) \sqcup K_3(w)\bigr),$$
     with unweighted ($w = 1$) values $L_3(K_4 \sqcup K_3) = \frac{49}{8} < \frac{25}{4} = B_{\mathrm{PZ}}(K_4 \sqcup K_3)$ via $D_7^* = (\frac{2}{3}, \frac{3}{4}, \frac{1}{2})$, and maximum ratio $\frac{B_{\mathrm{PZ}}}{L_3} = 1 + \frac{w}{(4+3w)^2} \le \frac{49}{48}$ uniquely attained at $w = \frac{4}{3}$ ($K_4(3) \sqcup K_3(4)$: $B_{\mathrm{PZ}} = 21 > \frac{144}{7} = L_3$).
   - **Global $\mathrm{CAT}(0)$ Lower Bound via $\mathrm{Cone}(K_{4,3})$:** By Gromov's Link Theorem, the Euclidean cone over $K_{4,3}$ with link edge length $\frac{\pi}{2}$ (link girth $4$, cycle length $\ge 2\pi$) is geodesically $\mathrm{CAT}(0)$. Exact Pythagorean rational ray triples $(65, 72, 97)$ and $(336, 377, 505)$ certify unconditionally that
     $$L_3(K_4 \sqcup K_3) = \frac{49}{8} < \frac{404}{65} < \frac{10490}{1681} \le \kappa_{\mathrm{CAT}(0)}(K_4 \sqcup K_3)$$
     (continuous $\mathrm{Cone}(K_{4,3})$ maximum $\approx 6.24038050$).
   - **Berg–Nikolaev $\mathrm{CAT}(0)$ Violation and Quantitative Ceiling:** The Ptolemaic optimum $D_7^*$ violates Berg–Nikolaev's four-point $\mathrm{CAT}(0)$ inequality ($\frac{4}{9} + \frac{9}{16} = \frac{145}{144} > 1$), its $32 \times 21$ linearized KKT + active $(2, 2)$-Ptolemy Jacobian has full column rank $21/21$ over $\mathbb{Q}$, and every Berg–Nikolaev pseudometric in the $12$-dimensional cross-distance box $[\frac{23}{48}, \frac{25}{48}]^{12}$ as well as every $(S_4 \times S_3)$-invariant Berg–Nikolaev (hence $(S_4 \times S_3)$-invariant $\mathrm{CAT}(0)$) pseudometric globally obeys
     $$\kappa_{\mathrm{CAT}(0)}^{S_4 \times S_3}(K_4 \sqcup K_3) \le \frac{3397}{544} = \frac{25}{4} - \frac{3}{544} < \frac{25}{4} = B_{\mathrm{PZ}}(K_4 \sqcup K_3).$$

3. **Exact Positivstellensatz Equality Certificates and Evidence-Bounded $6$-Vertex Census:**
   - Exact rational Degree-2 RLT / copositive / pair-SOC linear-programming dual certificates (`verifiers/deg2_lp_equality_certs.json`) prove $L_3(G) = \kappa_{\mathrm{CAT}(0)}(G) = B_{\mathrm{PZ}}(G)$ unconditionally on **$70$ of the $112$ connected $6$-vertex simple graphs** (including $K_6$, $K_{2,2,2}$, $K_3 \square K_2$, $K_{3,3}$, and $C_6$) and on **$4$ named $7$-vertex simple graphs**:
     $$B_{\mathrm{PZ}}(K_7) = L_3(K_7) = \frac{49}{4}, \quad B_{\mathrm{PZ}}(F_7^-) = L_3(F_7^-) = \frac{49}{4}, \quad B_{\mathrm{PZ}}(W_6) = L_3(W_6) = \frac{75}{8}, \quad B_{\mathrm{PZ}}(K_{3,4}) = L_3(K_{3,4}) = 12.$$
   - On the remaining **$41$ connected $6$-vertex simple graphs**, multi-start GPU and cutting-plane SLSQP primal searches find zero excess above $L_3(G)$ (`0.00e+00` to $< 10^{-11}$), but exact upper-bound certificates for those $41$ graphs (and unrestricted non-symmetric $\kappa_{\mathrm{CAT}(0)}(K_4 \sqcup K_3) \stackrel{?}{<} \frac{25}{4}$) remain open (Open Problems 5.3 and 5.4).

---

## Repository Layout

- `paper/ptolemaic_tripod_thresholds.tex` & `paper/ptolemaic_tripod_thresholds.pdf` — Manuscript source and compiled PDF.
- `verifiers/verify_tripod_thresholds.py` — Pure-stdlib AST-enforced zero-float rational verifier (`13`-mutant `--selftest`).
- `verifiers/separation_witnesses_6v_7v.json` & `verifiers/deg2_lp_equality_certs.json` — Uncompressed zero-float rational witnesses, KKT rank-`21` Jacobian, and `74` exact Positivstellensatz equality certificates (`< 210 KiB` per file).
- `verifiers/README.txt` — Ancillary (`anc/`) manifest and reproduction guide.
- `lean/` — Zero-import Lean 4 (`leanprover/lean4:v4.37.1` over `Init`) formalization of `16` exported theorems and `#print axioms` audit (`lean/Verify.lean`).

---

## Verification Commands

```powershell
python -I -B verifiers/verify_tripod_thresholds.py --selftest

cd lean
lake build PtolemaicTripodThresholds Verify
```

---

## License

All verification scripts, certificate JSON files, and Lean 4 formalizations are licensed under the Apache License, Version 2.0 (`LICENSE`); the manuscript in `paper/` is distributed under CC BY 4.0.
