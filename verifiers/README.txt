Ancillary Zero-Float Python Verifier and Exact Rational Certificates
====================================================================

Manuscript:
  Sharp Vertex Thresholds and CAT(0) Separations for Simultaneous Tripod
  Covers of Ptolemaic Graph Relaxations
  Author: Justin Bronder (Corabo Inc., bronder@corabo.com)
  Date:   December 30, 2026

Requirements:
  - Python 3.10+ standard library ONLY (zero third-party packages).
  - Zero floating-point literals or type references in the verifier script
    (enforced at startup via ast.parse) and zero floating-point tokens in
    JSON certificate files (enforced via json.loads parse_float hook).
  - Every file in this directory is uncompressed plain text (< 3.0 MiB each;
    zero nested archives).

Quick Verification Command (run from repository root or anc/ parent):
  python -I -B verifiers/verify_tripod_thresholds.py --selftest

Companion Zero-Import Lean 4 Formalization (lean/, toolchain leanprover/lean4:v4.37.1):
  cd lean
  lake build PtolemaicTripodThresholds Verify

File Inventory:
  1. verify_tripod_thresholds.py
     Pure-stdlib zero-float exact rational verifier checking:
       - Connected 6-vertex threshold n^* = 6 on G#083 = K_4 v K_3 (6 vertices,
         9 edges): closed-form Ptolemaic witness D^* = (33/50, 33/50, 33/40,
         33/64, 33/80) achieving W : D^* = 9801/1600 > 49/8 = L_3(K_4 v K_3)
         and high-precision interior witness, with all 60 triangle inequalities,
         all 45 four-point Ptolemy inequalities, exact KKT face capacity
         Z(D^*) = 1 across all 2^6 - 7 = 57 faces, and all 3^5 = 243 reduced
         3-colorings verified in exact fractions.Fraction arithmetic.
       - Disconnected 7-vertex threshold n_disc^* = 7 and three-way separation
         on K_4 u K_3: exact Ptolemaic optimum D_7^* = (2/3, 3/4, 1/2)
         achieving B_PZ(K_4 u K_3) = 25/4 > 49/8 = L_3(K_4 u K_3), weighted
         K_4(3) u K_3(4) achieving B_PZ = 21 > 144/7 = L_3 (ratio 49/48),
         Berg-Nikolaev CAT(0) violation (2/3)^2 + (3/4)^2 - 1 = 1/144 > 0 of
         D_7^*, full column rank 21/21 of the 32 x 21 linearized KKT + active
         (2,2)-Ptolemy Jacobian at D_7^*, and exact Pythagorean (65, 72, 97)
         and (336, 377, 505) rational metrics on the CAT(0) Euclidean cone
         Cone(K_{4,3}) achieving 404/65 and 10490/1681 (> 49/8).
       - Pure-stdlib canonical S_6 enumeration of all 156 simple 6-vertex
         graphs (112 connected + 44 disconnected), exact Degree-2 RLT /
         copositive LP Positivstellensatz equality certificates proving
         B_PZ(G) = L_3(G) for 70 connected 6-vertex simple graphs and 4 named
         7-vertex simple graphs (K_7, F_7^- = K_7 \ K_3, W_6, K_{3,4}), and
         partition audit of the remaining 41 primal-census 6-vertex graphs.
       - 12-mutant adversarial negative-control --selftest calling the real
         validator functions directly.

  2. separation_witnesses_6v_7v.json
     Exact rational witness matrices (W, D), simplex maximizers p^*,
     Pythagorean Cone(K_{4,3}) triples, and 32 x 21 KKT Jacobian matrix for
     K_4 v K_3, K_4 u K_3, and K_4(3) u K_3(4).

  3. deg2_lp_equality_certs.json
     Exact rational Degree-2 RLT / copositive LP dual Positivstellensatz
     certificates for 70 connected 6-vertex simple graphs and 4 named 7-vertex
     simple graphs (K_7, F_7^- = K_7 \ K_3, W_6, K_{3,4}), together with the
     exact L_3 census table for the remaining 41 connected 6-vertex graphs.
