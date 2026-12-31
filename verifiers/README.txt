Ancillary Zero-Float Python Verifier and Exact Rational Certificates
====================================================================

Manuscript:
  Disconnected Seven-Vertex Thresholds, CAT(0) Euclidean-Cone Separations,
  and Formal Certificates for Simultaneous Tripod Covers of Ptolemaic
  Graph Relaxations
  Author: Justin Bronder (Corabo Inc., bronder@corabo.com)
  Date:   December 31, 2026

Requirements:
  - Python 3.10+ standard library ONLY (zero third-party packages).
  - Zero floating-point literals or type references in the verifier script
    (enforced at startup via ast.parse) and zero floating-point tokens in
    JSON certificate files (enforced via json.loads parse_float hook).
  - Every file in this directory is uncompressed plain text (< 1.1 MiB each;
    zero nested archives).

Quick Verification Command (run from repository root or anc/ parent):
  python -I -B verifiers/verify_tripod_thresholds.py --selftest

Companion Zero-Import Lean 4 Formalization (lean/, toolchain leanprover/lean4:v4.37.1):
  cd lean
  lake build PtolemaicTripodThresholds Verify

File Inventory:
  1. verify_tripod_thresholds.py
     Pure-stdlib zero-float exact rational verifier checking:
       - Disconnected 7-vertex threshold n_disc^* = 7 and CAT(0) separations
         on K_4 u K_3: exact Ptolemaic optimum D_7^* = (2/3, 3/4, 1/2)
         achieving B_PZ(K_4 u K_3) = 25/4 > 49/8 = L_3(K_4 u K_3), weighted
         K_4(3) u K_3(4) achieving B_PZ = 21 > 144/7 = L_3 (ratio 49/48),
         Berg-Nikolaev CAT(0) violation (2/3)^2 + (3/4)^2 - 1 = 1/144 > 0 of
         D_7^*, full column rank 21/21 of the 32 x 21 linearized KKT + active
         (2,2)-Ptolemy Jacobian at D_7^*, and exact Pythagorean (65, 72, 97)
         and (336, 377, 505) rational metrics on the CAT(0) Euclidean cone
         Cone(K_{4,3}) achieving 404/65 and 10490/1681 (> 49/8).
       - Complete classification of all 35 isolate-free disconnected 7-vertex
         simple graphs (21 of split 5+2, 12 of split 4+3, 2 of split 3+2+2):
         pure-stdlib canonical enumeration, pairwise non-isomorphism, 21
         single-leaf global Degree-2 Positivstellensatz certificates, 716-leaf
         3-orbit diameter-pair guillotine box certificate on K_5 u K_2 plus
         subgraph monotonicity on (K_5 - e) u K_2, weighted triangle-envelope
         decomposition of diamond u K_3, 4 edge-disjoint vertex-splitting
         pullbacks to r K_3 u s K_2, and 6 direct Winters/WCLG structural
         checks, confirming 34 equalities and K_4 u K_3 as the unique
         isolate-free disconnected 7-vertex separator.
       - Closed-form 5-integer negative-type Ptolemaic witness D^* = (33/50,
         33/50, 33/40, 33/64, 33/80) on connected 6-vertex G#083 = K_4 v K_3
         achieving W : D^* = 9801/1600 > 49/8 = L_3(K_4 v K_3), closed-form
         Berg-Nikolaev violation (231/1600)^2 = 53361/2560000 > 0, and
         constant row potential D^* p^* = (1/2) 1_6 at p^* = (10,5,5,5,4,4)/33
         with ||p^* - (1/6) 1_6||_1 = 3/11 (bounding Winters's 6-site radius).
       - Pure-stdlib canonical S_6 enumeration of all 156 simple 6-vertex
         graphs and subdivision-free single-leaf global Degree-2 LP
         certificates for 70/111 connected 6-vertex graphs and 4 benchmark
         connected 7-vertex graphs (K_7, F_7^- = K_7 \ K_3, W_6, K_{3,4}).
       - 16-mutant adversarial negative-control --selftest calling the real
         validator functions directly.

  2. separation_witnesses_6v_7v.json
     Exact rational witness matrices (W, D), constant-potential maximizer p^*,
     Pythagorean Cone(K_{4,3}) triples, and 32 x 21 KKT Jacobian matrix for
     K_4 v K_3, K_4 u K_3, and K_4(3) u K_3(4).

  3. deg2_lp_equality_certs.json
     Subdivision-free single-leaf rational Degree-2 Positivstellensatz
     certificates for 70 connected 6-vertex graphs, 21 isolate-free
     disconnected 7-vertex graphs, and 4 benchmark connected 7-vertex graphs,
     plus the complete 35-graph isolate-free disconnected 7-vertex census.

  4. k5_disjoint_k2_box_cert.json
     716-leaf 3-orbit diameter-pair binary guillotine box-subdivision
     Positivstellensatz certificate proving B_PZ(K_5 u K_2) <= 36/5.
