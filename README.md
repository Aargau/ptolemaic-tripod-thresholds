# Disconnected Seven-Vertex Thresholds, CAT(0) Euclidean-Cone Separations, and Formal Certificates for Simultaneous Tripod Covers of Ptolemaic Graph Relaxations

Companion pure-stdlib zero-floating-point Python verifier (`verifiers/verify_tripod_thresholds.py`, `0` floating-point literals or references enforced via `ast.parse`, uncompressed zero-float JSON certificates `< 1.1 MiB` each with zero nested archives), zero-import Lean 4 (`leanprover/lean4:v4.37.1` over `Init`, `0 sorry`, `0 native_decide`) formalization of `18` exported theorems, and manuscript (`paper/ptolemaic_tripod_thresholds.tex` and `paper/ptolemaic_tripod_thresholds.pdf`).

---

## Main Results

For a finite nonnegatively edge-weighted graph $(V, W)$, let $L_3(W) \le \kappa_{\mathrm{CAT}(0)}(W) \le B_{\mathrm{PZ}}(W)$ denote the maximum edge-distance pairing $W : D = \sum_{i < j} W_{ij} D_{ij}$ over symmetric pseudometrics normalized by Zhou's quadratic capacity $Z(D) = \max_{p \in \Delta_{|V|}} 2p^\top D p \le 1$ and satisfying three-site tripod structure, geodesic $\mathrm{CAT}(0)$ embeddability, or Ptolemy's four-point inequality. Prior work settled $|V| \le 5$ (Wang, Cao, Li, and Gao, `arXiv:2611.37796`), all $156$ simple graphs on $|V| \le 6$ (Tomar, `hexagon:2612.00226v10`), all $853$ connected $7$-vertex simple graphs (Rumiantsev, `hexagon:2612.06034v1`), and all disconnected $6$-vertex weighted graphs (Winters, `hexagon:2612.11535v1`, December 29, 2026), leaving **isolate-free disconnected $7$-vertex graphs** open. We resolve this disconnected $7$-vertex regime completely:

1. **Sharp Isolate-Free Disconnected $7$-Vertex Threshold ($n_{\mathrm{disc}}^* = 7$) and $\mathrm{CAT}(0)$ Separations on $K_4 \sqcup K_3$:**
   - **Exact Ptolemaic vs. Tripod Formulas on $K_4(1) \sqcup K_3(w)$ ($w > 0$):**
     $$L_3\bigl(K_4(1) \sqcup K_3(w)\bigr) = \frac{(4 + 3w)^2}{4(1 + w)} < 4 + \frac{9}{4}w = B_{\mathrm{PZ}}\bigl(K_4(1) \sqcup K_3(w)\bigr),$$
     with unweighted ($w = 1$) values $L_3(K_4 \sqcup K_3) = \frac{49}{8} < \frac{25}{4} = B_{\mathrm{PZ}}(K_4 \sqcup K_3)$ via $D_7^* = (\frac{2}{3}, \frac{3}{4}, \frac{1}{2})$, and maximum ratio $\frac{B_{\mathrm{PZ}}}{L_3} = 1 + \frac{w}{(4+3w)^2} \le \frac{49}{48}$ uniquely attained at $w = \frac{4}{3}$ ($K_4(3) \sqcup K_3(4)$: $B_{\mathrm{PZ}} = 21 > \frac{144}{7} = L_3$).
   - **Global $\mathrm{CAT}(0)$ Lower Bound via $\mathrm{Cone}(K_{4,3})$:** By Gromov's Link Theorem, the Euclidean cone over $K_{4,3}$ with link edge length $\frac{\pi}{2}$ (link girth $4$, cycle length $\ge 2\pi$) is geodesically $\mathrm{CAT}(0)$. Exact Pythagorean rational ray triples $(65, 72, 97)$ and $(336, 377, 505)$ certify unconditionally that
     $$L_3(K_4 \sqcup K_3) = \frac{49}{8} < \frac{404}{65} < \frac{10490}{1681} \le \kappa_{\mathrm{CAT}(0)}(K_4 \sqcup K_3)$$
     (continuous $\mathrm{Cone}(K_{4,3})$ maximum $\approx 6.24038050$).
   - **Berg–Nikolaev $\mathrm{CAT}(0)$ Violation and Quantitative Ceiling:** The Ptolemaic optimum $D_7^*$ violates Berg–Nikolaev's four-point $\mathrm{CAT}(0)$ inequality ($\frac{4}{9} + \frac{9}{16} = \frac{145}{144} > 1$), its $32 \times 21$ linearized KKT + active $(2, 2)$-Ptolemy Jacobian has full column rank $21/21$ over $\mathbb{Q}$, and every Berg–Nikolaev pseudometric in the $12$-dimensional cross-distance box $[\frac{23}{48}, \frac{25}{48}]^{12}$ as well as every $(S_4 \times S_3)$-invariant Berg–Nikolaev (hence $(S_4 \times S_3)$-invariant $\mathrm{CAT}(0)$) pseudometric globally obeys
     $$\kappa_{\mathrm{CAT}(0)}^{S_4 \times S_3}(K_4 \sqcup K_3) \le \frac{3397}{544} = \frac{25}{4} - \frac{3}{544} < \frac{25}{4} = B_{\mathrm{PZ}}(K_4 \sqcup K_3).$$

2. **Complete Classification of All $35$ Isolate-Free Disconnected $7$-Vertex Simple Graphs (and Full $1{,}044$-Graph $7$-Vertex Synthesis):**
   - Among the **$35$ non-isomorphic disconnected $7$-vertex simple graphs without isolated vertices** (`21` splits of `5 + 2`, `12` splits of `4 + 3`, `2` splits of `3 + 2 + 2`), **all $34$ graphs other than $K_4 \sqcup K_3$ satisfy $L_3(G) = \kappa_{\mathrm{CAT}(0)}(G) = B_{\mathrm{PZ}}(G)$** unconditionally (`21` via single-leaf global Degree-2 Positivstellensatz certificates, `2` via a `716`-leaf three-orbit diameter-pair guillotine box certificate on $K_5 \sqcup K_2$ plus subgraph monotonicity on $(K_5 - e) \sqcup K_2$, `1` via a five-line convexity proof on $\mathrm{diamond} \sqcup K_3$ from Winters's triangle-envelope integral inequality at $t = \frac{2}{3}$, `4` via edge-disjoint vertex-splitting pullback to $r K_3 \sqcup s K_2$, and `6` directly by Winters Theorem 1 and WCLG Corollary 21).
   - Consequently, **$K_4 \sqcup K_3$ is the unique isolate-free disconnected $7$-vertex simple graph with $B_{\mathrm{PZ}}(G) > L_3(G)$**, and **$K_4 \sqcup K_3$ is the unique disconnected $7$-vertex simple graph (across all $191$, even allowing isolated vertices) with $\kappa_{\mathrm{CAT}(0)}(G) > L_3(G)$**. Combined with Rumiantsev (`853` connected) and Tomar–Winters (`156` with isolates), across all **$1{,}044$ seven-vertex simple graphs**, `1,039` satisfy $L_3 = \kappa_{\mathrm{CAT}(0)} = B_{\mathrm{PZ}}$, `1` (`(K_4 \vee K_3) \sqcup K_1`) satisfies $L_3 = \kappa_{\mathrm{CAT}(0)} < B_{\mathrm{PZ}}$, and `4` satisfy $L_3 < \kappa_{\mathrm{CAT}(0)} \le B_{\mathrm{PZ}}$.

3. **Closed-Form Five-Square SOS Witness in Zero-Import Lean 4 and $\frac{3}{11}$ Six-Site Radius Bound on $K_4 \vee K_3$:**
   - For Tomar's unique connected $6$-vertex Ptolemaic exception `G#083` ($K_4 \vee K_3 = K_1 \vee (K_3 \sqcup K_2)$), the closed-form $5$-integer rational negative-type ($\ell_2^2$) Ptolemaic metric $D^* = (\frac{33}{50}, \frac{33}{50}, \frac{33}{40}, \frac{33}{64}, \frac{33}{80})$ admits a five-square rational $LDL^\top$ sum-of-squares identity in `Init`-only Lean 4.37.1 achieving
     $$W_{K_4 \vee K_3} : D^* = \frac{9801}{1600} = \left(\frac{99}{40}\right)^2 = \frac{49}{8} + \frac{1}{1600} > \frac{49}{8} = L_3(K_4 \vee K_3)$$
     (interior continuous $S_3 \times S_2$ family optimum $\ge 6.1262739047$, strictly interior rational witness $> 6.12627287$), with closed-form Berg–Nikolaev violation $(\frac{231}{1600})^2 = \frac{53361}{2560000} > 0$.
   - Because $D^* p^* = \frac{1}{2}\mathbf{1}_6$ is constant across all six sites at $p^* = \frac{1}{33}(10, 5, 5, 5, 4, 4) \in \Delta_6$ while $H(D^*) \ge \frac{9801}{9800} > 1 = Z(D^*)$, $D^*$ furnishes the explicit rational upper bound $\rho_1 \le \|p^* - \frac{1}{6}\mathbf{1}_6\|_1 = \frac{3}{11}$ (and $\rho_\infty \le \frac{3}{22}$) on the absolute six-site tight-tripod radius of Winters (`hexagon:2612.12940v1`, Theorem 1).

4. **Subdivision-Free Global Degree-2 Positivstellensatz Certificates:**
   - Single-leaf global Degree-2 RLT / copositive / pair-SOC linear-programming dual certificates (`verifiers/deg2_lp_equality_certs.json`) certify $B_{\mathrm{PZ}}(G) = L_3(G)$ directly over $[0, 1]^m$ without spatial box branching on **$70/111$ non-$(K_4 \vee K_3)$ connected $6$-vertex simple graphs**, **$21/34$ non-$(K_4 \sqcup K_3)$ isolate-free disconnected $7$-vertex simple graphs**, and **$4$ benchmark connected $7$-vertex simple graphs** ($K_7: \frac{49}{4}$, $F_7^-: \frac{49}{4}$, $W_6: \frac{75}{8}$, $K_{3,4}: 12$).

---

## Repository Layout

- `paper/ptolemaic_tripod_thresholds.tex` & `paper/ptolemaic_tripod_thresholds.pdf` — Manuscript source and compiled PDF.
- `verifiers/verify_tripod_thresholds.py` — Pure-stdlib AST-enforced zero-float rational verifier (`16`-mutant `--selftest`).
- `verifiers/separation_witnesses_6v_7v.json`, `verifiers/deg2_lp_equality_certs.json`, & `verifiers/k5_disjoint_k2_box_cert.json` — Uncompressed zero-float rational witnesses, KKT rank-`21` Jacobian, `95` single-leaf Positivstellensatz equality certificates, `35`-graph isolate-free disconnected `7`-vertex classification, and `716`-leaf `K_5 u K_2` guillotine box certificate (`< 1.1 MiB` per file).
- `verifiers/README.txt` — Ancillary (`anc/`) manifest and reproduction guide.
- `lean/` — Zero-import Lean 4 (`leanprover/lean4:v4.37.1` over `Init`) formalization of `18` exported theorems and `#print axioms` audit (`lean/Verify.lean`).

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
