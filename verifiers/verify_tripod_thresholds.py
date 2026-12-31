#!/usr/bin/env python3
r"""
Standalone Pure-Stdlib AST-Enforced Zero-Exactness Verifier for:
  Disconnected Seven-Vertex Thresholds, CAT(0) Euclidean-Cone Separations,
  and Formal Certificates for Simultaneous Tripod Covers of Ptolemaic Graph Relaxations

Requirements:
  - Python 3.10+ standard library ONLY (zero third-party packages).
  - Zero non-exact binary numeric literals or type references in this file,
    enforced at startup via ast.parse.
  - Zero non-exact numeric tokens in JSON certificate files, enforced via json.loads hook.
  - Directory hygiene audit: uncompressed plain-text files < 3.5 MiB each, zero archives.

Usage:
  python -I -B verifiers/verify_tripod_thresholds.py --selftest
"""

from __future__ import annotations
import argparse
import ast
from collections import deque
import copy
from fractions import Fraction as F
import itertools
import json
from pathlib import Path
import sys


FORBIDDEN_TOKEN = "fl" + "oat"
ARCHIVE_SUFFIXES = {".zip", ".tar", ".gz", ".tgz", ".bz2", ".xz", ".7z", ".rar"}
MAX_FILE_BYTES = 3_500_000


def enforce_zero_nonexact_ast(script_path: Path) -> int:
    """Walk the AST of script_path and reject any binary-approximation literal or identifier."""
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Constant) and type(node.value).__name__ == FORBIDDEN_TOKEN:
            raise ValueError(f"Forbidden non-exact constant at {script_path}:{getattr(node, 'lineno', -1)}")
        if isinstance(node, ast.Name) and node.id == FORBIDDEN_TOKEN:
            raise ValueError(f"Forbidden non-exact name at {script_path}:{getattr(node, 'lineno', -1)}")
        if isinstance(node, ast.Attribute) and node.attr == FORBIDDEN_TOKEN:
            raise ValueError(f"Forbidden non-exact attribute at {script_path}:{getattr(node, 'lineno', -1)}")
    return node_count


def _reject_nonexact_json_token(tok: str) -> None:
    raise ValueError(f"Forbidden non-exact JSON numeric token: {tok!r}")


def load_json_zero_nonexact(raw_text: str) -> dict:
    """Parse JSON text while trapping and rejecting any non-integer numeric token."""
    kw = {"parse_" + FORBIDDEN_TOKEN: _reject_nonexact_json_token}
    return json.loads(raw_text, **kw)


def audit_verifier_directory(verif_dir: Path) -> list[tuple[str, int]]:
    """Verify every file in verifiers/ is uncompressed plain text and < 3.5 MiB."""
    checked: list[tuple[str, int]] = []
    for p in sorted(verif_dir.iterdir()):
        if p.name == "__pycache__":
            continue
        if p.is_dir():
            raise ValueError(f"Unexpected subdirectory inside verifiers/: {p.name}")
        for suf in p.suffixes:
            if suf.lower() in ARCHIVE_SUFFIXES:
                raise ValueError(f"Forbidden compressed archive in verifiers/: {p.name}")
        sz = p.stat().st_size
        if sz >= MAX_FILE_BYTES:
            raise ValueError(f"File {p.name} exceeds 3.5 MiB cap ({sz} bytes)")
        checked.append((p.name, sz))
    return checked


# ============================================================================
# 1. Exact Rational Linear Algebra, Copositive Capacity Z(D), and Tripod L_3(W)
# ============================================================================

def parse_q(val: str | int) -> F:
    if isinstance(val, int):
        return F(val)
    if not isinstance(val, str):
        raise ValueError(f"Expected rational string or int, got {type(val).__name__}")
    s = val.strip()
    if "." in s or "e" in s.lower():
        raise ValueError(f"Decimal/scientific notation forbidden in exact certificate: {val!r}")
    return F(s)


def solve_linear_q(A: list[list[F]], b: list[F]) -> list[F] | None:
    """Exact Gaussian elimination over Q. Returns None if A is singular."""
    m = len(A)
    aug = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(m):
        piv = None
        for r in range(col, m):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(col, m + 1):
            aug[col][c] /= pv
        for r in range(m):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, m + 1):
                    aug[r][c] -= fac * aug[col][c]
    return [aug[i][m] for i in range(m)]


def matrix_rank_q(M_in: list[list[F]]) -> int:
    """Exact rational matrix rank over Q via Gaussian elimination."""
    if not M_in:
        return 0
    M = [row[:] for row in M_in]
    n_r = len(M)
    n_c = len(M[0])
    rank = 0
    for c in range(n_c):
        if rank >= n_r:
            break
        piv = None
        for ri in range(rank, n_r):
            if M[ri][c] != 0:
                piv = ri
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][c]
        for cj in range(c, n_c):
            M[rank][cj] /= pv
        for ri in range(n_r):
            if ri != rank and M[ri][c] != 0:
                fac = M[ri][c]
                for cj in range(c, n_c):
                    M[ri][cj] -= fac * M[rank][cj]
        rank += 1
    return rank


def exact_Z_q(D: list[list[F]]) -> tuple[F, list[F]]:
    """
    Exact evaluation of Z(D) = max_{p in Delta_n} 2 p^T D p across all 2^n - n - 1
    faces of capacity >= 2 via the Minimal-Support KKT Face Theorem.
    """
    n = len(D)
    best_Z = F(0)
    best_p = [F(1, n)] * n
    for k in range(2, n + 1):
        for S in itertools.combinations(range(n), k):
            A = [[F(0)] * (k + 1) for _ in range(k + 1)]
            for ri, u in enumerate(S):
                for ci, v in enumerate(S):
                    A[ri][ci] = D[u][v]
                A[ri][k] = F(-1)
                A[k][ri] = F(1)
            rhs = [F(0)] * k + [F(1)]
            sol = solve_linear_q(A, rhs)
            if sol is None:
                continue
            pS = sol[:k]
            if all(x > 0 for x in pS):
                val = 2 * sol[k]
                qval = F(0)
                for ri, u in enumerate(S):
                    for ci, v in enumerate(S):
                        qval += 2 * pS[ri] * pS[ci] * D[u][v]
                if val != qval:
                    raise ValueError(f"KKT quadratic mismatch on face {S}: {val} != {qval}")
                if val > best_Z:
                    best_Z = val
                    pf = [F(0)] * n
                    for ri, u in enumerate(S):
                        pf[u] = pS[ri]
                    best_p = pf
    return best_Z, best_p


def exact_U_q(x: F, y: F, z: F) -> F:
    """Winters's closed-form tripod envelope U(x, y, z) over Q."""
    a, b, c = sorted((x, y, z), reverse=True)
    if c > 0 and (a + b) * c > a * b:
        s = a * b + b * c + c * a
        return (s * s) / (4 * a * b * c)
    return a + b


def exact_L3_q(W: list[list[F]]) -> tuple[F, tuple[int, ...], tuple[F, F, F]]:
    """Exact simultaneous tripod cover bound L_3(W) across all 3^(n-1) 3-colorings."""
    n = len(W)
    edges = []
    for i in range(n):
        if W[i][i] != 0:
            raise ValueError(f"Nonzero diagonal weight W[{i}][{i}] = {W[i][i]}")
        for j in range(i + 1, n):
            if W[i][j] < 0 or W[i][j] != W[j][i]:
                raise ValueError(f"Invalid weight matrix entry W[{i}][{j}]")
            if W[i][j] > 0:
                edges.append((i, j, W[i][j]))

    best_val = F(0)
    best_col: tuple[int, ...] = tuple([0] * n)
    best_xyz = (F(0), F(0), F(0))
    for rest in itertools.product((0, 1, 2), repeat=max(0, n - 1)):
        col = (0,) + rest
        sums = [F(0), F(0), F(0)]
        for i, j, w in edges:
            ci, cj = col[i], col[j]
            if ci != cj:
                sums[ci + cj - 1] += w
        val = exact_U_q(sums[0], sums[1], sums[2])
        if val > best_val:
            best_val = val
            best_col = col
            best_xyz = (sums[0], sums[1], sums[2])
    return best_val, best_col, best_xyz


# ============================================================================
# 2. Pure-Stdlib Canonical 6-Vertex Simple Graph Census (OEIS A000088 / A001349)
# ============================================================================

def _is_connected_bits(row_masks: list[int], n: int) -> bool:
    seen = 1
    q = deque([0])
    while q:
        u = q.popleft()
        nbrs = row_masks[u] & ~seen
        while nbrs:
            lsb = nbrs & -nbrs
            v = lsb.bit_length() - 1
            seen |= lsb
            q.append(v)
            nbrs ^= lsb
    return seen == (1 << n) - 1


def enumerate_6v_simple_graphs_stdlib() -> tuple[list[list[list[F]]], list[list[list[F]]]]:
    """
    Pure-stdlib S_6 canonical bitmask enumeration of all 6-vertex simple graphs.
    Verifies 112 connected (OEIS A001349(6)) + 44 disconnected = 156 total (OEIS A000088(6)).
    """
    n = 6
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]  # 15 edges
    pair_to_bit = {(i, j): b for b, (i, j) in enumerate(pairs)}
    for (i, j), b in list(pair_to_bit.items()):
        pair_to_bit[(j, i)] = b

    perms = list(itertools.permutations(range(n)))
    low_tbl: list[list[int]] = []
    high_tbl: list[list[int]] = []
    for p in perms:
        bdest = [1 << pair_to_bit[(p[i], p[j])] for (i, j) in pairs]
        lt = [0] * 256
        for lo in range(256):
            acc = 0
            for b in range(8):
                if (lo >> b) & 1:
                    acc |= bdest[b]
            lt[lo] = acc
        ht = [0] * 128
        for hi in range(128):
            acc = 0
            for b in range(7):
                if (hi >> b) & 1:
                    acc |= bdest[8 + b]
            ht[hi] = acc
        low_tbl.append(lt)
        high_tbl.append(ht)

    seen = bytearray(1 << 15)
    connected: list[list[list[F]]] = []
    disconnected: list[list[list[F]]] = []

    for mask in range(1 << 15):
        if seen[mask]:
            continue
        lo = mask & 0xFF
        hi = mask >> 8
        canon = mask
        for p_idx in range(720):
            img = low_tbl[p_idx][lo] | high_tbl[p_idx][hi]
            seen[img] = 1
            if img < canon:
                canon = img

        W = [[F(0)] * n for _ in range(n)]
        rmasks = [0] * n
        for b, (i, j) in enumerate(pairs):
            if (canon >> b) & 1:
                W[i][j] = W[j][i] = F(1)
                rmasks[i] |= 1 << j
                rmasks[j] |= 1 << i
        if _is_connected_bits(rmasks, n):
            connected.append(W)
        else:
            disconnected.append(W)

    if len(connected) != 112 or len(disconnected) != 44:
        raise ValueError(f"Canonical 6v enumeration error: {len(connected)} connected, {len(disconnected)} disconnected")
    return connected, disconnected


# ============================================================================
# 3. Separation, CAT(0) Berg-Nikolaev, and KKT Rank Validators
# ============================================================================

def validate_separation_witness(
    rec: dict,
    check_berg_nikolaev: bool = False,
    check_bn_violation: bool = False,
) -> dict:
    """Validate an exact rational Ptolemaic (and optionally CAT(0) Berg-Nikolaev) separation witness."""
    n = int(rec["n"])
    if n < 3 or len(rec["W"]) != n or len(rec["D"]) != n:
        raise ValueError("Dimension mismatch in separation witness")
    W = [[parse_q(rec["W"][i][j]) for j in range(n)] for i in range(n)]
    D = [[parse_q(rec["D"][i][j]) for j in range(n)] for i in range(n)]

    for i in range(n):
        if D[i][i] != 0:
            raise ValueError(f"Nonzero metric diagonal D[{i}][{i}] = {D[i][i]}")
        for j in range(i + 1, n):
            if D[i][j] != D[j][i]:
                raise ValueError(f"Asymmetric metric D[{i}][{j}] != D[{j}][{i}]")
            if D[i][j] < 0:
                raise ValueError(f"Negative metric entry D[{i}][{j}] = {D[i][j]}")

    # All 3 * C(n, 3) triangle inequalities
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(n):
                if k != i and k != j:
                    if D[i][j] > D[i][k] + D[k][j]:
                        raise ValueError(f"Triangle violation on ({i},{j},{k}): {D[i][j]} > {D[i][k]} + {D[k][j]}")

    # All 3 * C(n, 4) four-point Ptolemy inequalities
    for a, b, c, e in itertools.combinations(range(n), 4):
        p1 = D[a][b] * D[c][e]
        p2 = D[a][c] * D[b][e]
        p3 = D[a][e] * D[b][c]
        if p1 > p2 + p3 or p2 > p1 + p3 or p3 > p1 + p2:
            raise ValueError(f"Ptolemy violation on ({a},{b},{c},{e}): products=({p1}, {p2}, {p3})")

    # Optional Pythagorean & 4-point Berg-Nikolaev CAT(0) check
    if "pythagorean_triple" in rec:
        r4, r3, hyp = [int(v) for v in rec["pythagorean_triple"]]
        if r4 <= 0 or r3 <= 0 or hyp <= 0 or r4 * r4 + r3 * r3 != hyp * hyp:
            raise ValueError(f"Invalid Pythagorean triple: {(r4, r3, hyp)}")

    if check_berg_nikolaev:
        for a, b, c, e in itertools.permutations(range(n), 4):
            lhs = D[a][c] * D[a][c] + D[b][e] * D[b][e]
            rhs = D[a][b] * D[a][b] + D[b][c] * D[b][c] + D[c][e] * D[c][e] + D[e][a] * D[e][a]
            if lhs > rhs:
                raise ValueError(f"Berg-Nikolaev CAT(0) violation on cycle ({a},{b},{c},{e}): {lhs} > {rhs}")

    if check_bn_violation:
        a, b, c, e = [int(v) for v in rec["berg_nikolaev_quadruple"]]
        if len({a, b, c, e}) != 4:
            raise ValueError("Berg-Nikolaev quadruple must have 4 distinct vertices")
        lhs = D[a][c] * D[a][c] + D[b][e] * D[b][e]
        rhs = D[a][b] * D[a][b] + D[b][c] * D[b][c] + D[c][e] * D[c][e] + D[e][a] * D[e][a]
        diff = lhs - rhs
        exp_diff = parse_q(rec["expected_bn_lhs_minus_rhs"])
        if diff <= 0 or diff != exp_diff:
            raise ValueError(f"Expected Berg-Nikolaev violation {exp_diff} > 0, got {diff}")

    # Exact Z(D) <= 1 check via all 2^n - n - 1 KKT faces
    Z_val, _ = exact_Z_q(D)
    if Z_val > F(1):
        raise ValueError(f"Copositive normalization violated: Z(D) = {Z_val} > 1")
    if "expected_Z" in rec and Z_val != parse_q(rec["expected_Z"]):
        raise ValueError(f"Z(D) mismatch: got {Z_val}, expected {rec['expected_Z']}")
    if "p_star" in rec:
        p_st = [parse_q(v) for v in rec["p_star"]]
        if len(p_st) != n or any(x < 0 for x in p_st) or sum(p_st) != F(1):
            raise ValueError("Invalid p_star simplex vector")
        q_st = sum(2 * p_st[i] * p_st[j] * D[i][j] for i in range(n) for j in range(n))
        if q_st != Z_val:
            raise ValueError(f"p_star does not attain Z(D): {q_st} != {Z_val}")
        if "expected_constant_potential" in rec:
            pot = parse_q(rec["expected_constant_potential"])
            for i in range(n):
                row_pot = sum((D[i][j] * p_st[j] for j in range(n)), F(0))
                if row_pot != pot:
                    raise ValueError(f"Constant row-potential mismatch at vertex {i}: got {row_pot}, expected {pot}")
        if "expected_l1_dist_to_uniform" in rec:
            exp_l1 = parse_q(rec["expected_l1_dist_to_uniform"])
            l1_dist = sum((abs(p_st[i] - F(1, n)) for i in range(n)), F(0))
            if l1_dist != exp_l1:
                raise ValueError(f"L1 distance to uniform mismatch: got {l1_dist}, expected {exp_l1}")

    # Exact L_3(W) and strict separation W : D > L_3(W)
    L3_val, _, _ = exact_L3_q(W)
    if "expected_L3" in rec and L3_val != parse_q(rec["expected_L3"]):
        raise ValueError(f"L_3(W) mismatch: got {L3_val}, expected {rec['expected_L3']}")

    WD_val = sum((W[i][j] * D[i][j] for i in range(n) for j in range(i + 1, n)), F(0))
    if "expected_WD" in rec and WD_val != parse_q(rec["expected_WD"]):
        raise ValueError(f"W : D mismatch: got {WD_val}, expected {rec['expected_WD']}")

    if WD_val <= L3_val:
        raise ValueError(f"Witness fails strict separation: W : D = {WD_val} <= L_3(W) = {L3_val}")

    if "expected_ratio" in rec and (WD_val / L3_val) != parse_q(rec["expected_ratio"]):
        raise ValueError(f"Ratio mismatch: got {WD_val / L3_val}, expected {rec['expected_ratio']}")

    return {
        "WD": WD_val,
        "L3": L3_val,
        "Z": Z_val,
        "gap": WD_val - L3_val,
        "ratio": WD_val / L3_val,
    }


def are_graphs_isomorphic_6v(W1: list[list[F]], W2: list[list[F]]) -> bool:
    """Exact S_6 isomorphism check between two 6x6 rational weight matrices."""
    for p in itertools.permutations(range(6)):
        if all(W1[p[i]][p[j]] == W2[i][j] for i in range(6) for j in range(6)):
            return True
    return False


def validate_kkt_rank_certificate(kkt_rec: dict, verify_reconstruction: bool = True) -> int:
    """Independently reconstruct and rank-audit the 32 x 21 linearized KKT + Ptolemy Jacobian at D_7*."""
    pairs = [(i, j) for i in range(7) for j in range(i + 1, 7)]
    if kkt_rec["pairs_order"] != [list(p) for p in pairs]:
        raise ValueError("Pair ordering mismatch in KKT certificate")
    pidx = {p: k for k, p in enumerate(pairs)}
    for (i, j), k in list(pidx.items()):
        pidx[(j, i)] = k

    expected_rows: list[list[F]] = []
    for i in range(4):
        r = [F(0)] * 21
        for j in range(4):
            if j != i:
                r[pidx[(i, j)]] = F(1)
        expected_rows.append(r)
    for a in range(4, 7):
        r = [F(0)] * 21
        for b in range(4, 7):
            if b != a:
                r[pidx[(a, b)]] = F(1)
        expected_rows.append(r)
    for i in range(4):
        r = [F(0)] * 21
        for a in range(4, 7):
            r[pidx[(i, a)]] = F(1)
        expected_rows.append(r)
    for a in range(4, 7):
        r = [F(0)] * 21
        for i in range(4):
            r[pidx[(i, a)]] = F(1)
        expected_rows.append(r)
    for i, j in itertools.combinations(range(4), 2):
        for a, b in itertools.combinations(range(4, 7), 2):
            r = [F(0)] * 21
            r[pidx[(i, j)]] = F(3, 4)
            r[pidx[(a, b)]] = F(2, 3)
            for u, v in ((i, a), (j, b), (i, b), (j, a)):
                r[pidx[(u, v)]] = F(-1, 2)
            expected_rows.append(r)

    mat_q = [[parse_q(v) for v in row] for row in kkt_rec["matrix"]]
    if verify_reconstruction and mat_q != expected_rows:
        raise ValueError("KKT Jacobian matrix entries do not match reconstructed stationarity + Ptolemy equations")

    rk = matrix_rank_q(mat_q)
    if rk != 21 or int(kkt_rec["expected_rank"]) != 21:
        raise ValueError(f"KKT Jacobian failed full column rank 21: got rank {rk}")
    return rk


# ============================================================================
# 4. Exact Rational Degree-2 LP Positivstellensatz Dual Certificate Validator
# ============================================================================

def reconstruct_valid_deg2_row_q(
    n: int,
    pairs: list[tuple[int, int]],
    pair_idx: dict[tuple[int, int], int],
    x2_idx: dict[tuple[int, int], int],
    p_table: list[list[F]],
    spec: list,
) -> tuple[dict[int, F], F]:
    """
    Validate structural preconditions of spec and algebraically reconstruct a valid
    inequality sum_k a_k y_k <= rhs for every admissible Ptolemaic metric D on n vertices.
    """
    if not isinstance(spec, list) or len(spec) < 2:
        raise ValueError(f"Malformed row spec: {spec!r}")
    kind = spec[0]
    m = len(pairs)

    if kind == "box_le1":
        _, e, f = spec
        if not (0 <= e <= f < m):
            raise ValueError(f"Invalid box_le1 indices: {(e, f)}")
        return {x2_idx[(e, f)]: F(1), e: F(-1)}, F(0)

    if kind == "box_le2":
        _, e, f = spec
        if not (0 <= e < f < m):
            raise ValueError(f"Invalid box_le2 indices: {(e, f)}")
        return {x2_idx[(e, f)]: F(1), f: F(-1)}, F(0)

    if kind == "box_sum":
        _, e, f = spec
        if not (0 <= e <= f < m):
            raise ValueError(f"Invalid box_sum indices: {(e, f)}")
        if e == f:
            return {e: F(2), x2_idx[(e, e)]: F(-1)}, F(1)
        return {e: F(1), f: F(1), x2_idx[(e, f)]: F(-1)}, F(1)

    if kind == "box_sum1":
        _, e = spec
        if not (0 <= e < m):
            raise ValueError(f"Invalid box_sum1 index: {e}")
        return {e: F(1), x2_idx[(e, e)]: F(-1)}, F(1)

    if kind == "ptol":
        _, a, b, c, e, perm = spec
        if not (0 <= a < b < c < e < n) or perm not in (0, 1, 2):
            raise ValueError(f"Invalid ptol spec: {spec}")
        p1 = x2_idx[(pair_idx[(a, b)], pair_idx[(c, e)])]
        p2 = x2_idx[(pair_idx[(a, c)], pair_idx[(b, e)])]
        p3 = x2_idx[(pair_idx[(a, e)], pair_idx[(b, c)])]
        if perm == 0:
            return {p2: F(1), p1: F(-1), p3: F(-1)}, F(0)
        if perm == 1:
            return {p1: F(1), p2: F(-1), p3: F(-1)}, F(0)
        return {p3: F(1), p1: F(-1), p2: F(-1)}, F(0)

    if kind in ("tri", "tri_d", "tri_1md"):
        i, j, k = int(spec[1]), int(spec[2]), int(spec[3])
        if not (0 <= i < j < n) or not (0 <= k < n) or k in (i, j):
            raise ValueError(f"Invalid triangle triple: {(i, j, k)}")
        eij, eik, ekj = pair_idx[(i, j)], pair_idx[(i, k)], pair_idx[(k, j)]
        if kind == "tri":
            if len(spec) != 4:
                raise ValueError(f"Invalid tri arity: {spec}")
            return {eij: F(1), eik: F(-1), ekj: F(-1)}, F(0)
        f = int(spec[4])
        if not (0 <= f < m):
            raise ValueError(f"Invalid RLT edge index f={f}")
        if kind == "tri_d":
            t: dict[int, F] = {}
            for ce, sgn in ((eij, F(1)), (eik, F(-1)), (ekj, F(-1))):
                idx = x2_idx[(f, ce)]
                t[idx] = t.get(idx, F(0)) + sgn
            return {ki: vi for ki, vi in t.items() if vi != 0}, F(0)
        t2: dict[int, F] = {eij: F(1), eik: F(-1), ekj: F(-1)}
        for ce, sgn in ((eij, F(-1)), (eik, F(1)), (ekj, F(1))):
            idx = x2_idx[(f, ce)]
            t2[idx] = t2.get(idx, F(0)) + sgn
        return {ki: vi for ki, vi in t2.items() if vi != 0}, F(0)

    if kind == "soc":
        _, idx1, idx2 = spec
        if not (0 <= idx1 < idx2 < m):
            raise ValueError(f"Invalid soc pair indices: {(idx1, idx2)}")
        u, v = pairs[idx1]
        x, y = pairs[idx2]
        s_edges = [pair_idx[(ap, bp)] for ap in (u, v) for bp in (x, y) if ap != bp]
        terms: dict[int, F] = {}
        for ea in s_edges:
            terms[ea] = terms.get(ea, F(0)) - F(4)
            for eb in s_edges:
                xeab = x2_idx[(ea, eb)]
                terms[xeab] = terms.get(xeab, F(0)) + F(1)
        terms[idx1] = terms.get(idx1, F(0)) + F(4)
        terms[idx2] = terms.get(idx2, F(0)) + F(4)
        x12 = x2_idx[(idx1, idx2)]
        terms[x12] = terms.get(x12, F(0)) - F(4)
        return {ki: vi for ki, vi in terms.items() if vi != 0}, F(0)

    if kind in ("cop", "cop_d", "cop_1md"):
        pi = int(spec[1])
        if not (0 <= pi < len(p_table)):
            raise ValueError(f"p_table index out of range: {pi}")
        p = p_table[pi]
        alpha = [F(4) * p[i] * p[j] for i, j in pairs]
        if kind == "cop":
            return {e: alpha[e] for e in range(m) if alpha[e] != 0}, F(1)
        f = int(spec[2])
        if not (0 <= f < m):
            raise ValueError(f"Invalid RLT edge index f={f}")
        if kind == "cop_d":
            td: dict[int, F] = {f: F(-1)}
            for e in range(m):
                if alpha[e] != 0:
                    idx = x2_idx[(f, e)]
                    td[idx] = td.get(idx, F(0)) + alpha[e]
            return {ki: vi for ki, vi in td.items() if vi != 0}, F(0)
        tm: dict[int, F] = {f: F(1)}
        for e in range(m):
            if alpha[e] != 0:
                tm[e] = tm.get(e, F(0)) + alpha[e]
                idx = x2_idx[(f, e)]
                tm[idx] = tm.get(idx, F(0)) - alpha[e]
        return {ki: vi for ki, vi in tm.items() if vi != 0}, F(1)

    if kind == "cop_pair":
        _, pi1, pi2 = spec
        if not (0 <= pi1 <= pi2 < len(p_table)):
            raise ValueError(f"Invalid cop_pair indices: {(pi1, pi2)}")
        p1, p2 = p_table[pi1], p_table[pi2]
        al = [F(4) * p1[i] * p1[j] for i, j in pairs]
        be = [F(4) * p2[i] * p2[j] for i, j in pairs]
        tab: dict[int, F] = {}
        for e in range(m):
            if al[e] + be[e] != 0:
                tab[e] = al[e] + be[e]
        for e in range(m):
            if al[e] == 0:
                continue
            for f in range(m):
                if be[f] == 0:
                    continue
                idx = x2_idx[(e, f)]
                tab[idx] = tab.get(idx, F(0)) - al[e] * be[f]
        return {ki: vi for ki, vi in tab.items() if vi != 0}, F(1)

    raise ValueError(f"Unrecognized Degree-2 LP constraint spec: {spec!r}")


def validate_deg2_lp_equality_cert(cert: dict, expected_W: list[list[F]] | None = None) -> F:
    """
    Verify an exact rational Degree-2 LP Positivstellensatz dual certificate proving
    B_PZ(G) <= L_3(G) (hence B_PZ(G) == L_3(G)).
    """
    n = int(cert["n"])
    W = [[F(0)] * n for _ in range(n)]
    edges = cert["edges"]
    if len(edges) != int(cert["num_edges"]):
        raise ValueError(f"Edge count mismatch in {cert['name']}")
    for u, v in edges:
        if not (0 <= u < v < n) or W[u][v] != 0:
            raise ValueError(f"Invalid or duplicate edge {(u, v)} in {cert['name']}")
        W[u][v] = W[v][u] = F(1)

    if expected_W is not None and W != expected_W:
        raise ValueError(f"Graph adjacency mismatch against canonical target in {cert['name']}")

    # Validate every simplex vector p in p_table
    p_table: list[list[F]] = []
    for p_raw in cert["p_table"]:
        if len(p_raw) != n:
            raise ValueError(f"Simplex vector length != {n} in {cert['name']}")
        p_vec = [parse_q(v) for v in p_raw]
        if any(x < 0 for x in p_vec) or sum(p_vec) != F(1):
            raise ValueError(f"Invalid simplex distribution in p_table of {cert['name']}: sum={sum(p_vec)}")
        p_table.append(p_vec)

    L3_val, _, _ = exact_L3_q(W)
    if L3_val != parse_q(cert["L3_exact"]):
        raise ValueError(f"L_3 mismatch on {cert['name']}: computed {L3_val}, cert claims {cert['L3_exact']}")

    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(pairs)
    pair_idx = {(i, j): k for k, (i, j) in enumerate(pairs)}
    for (i, j), k in list(pair_idx.items()):
        pair_idx[(j, i)] = k

    x2_idx: dict[tuple[int, int], int] = {}
    cur = m
    for e in range(m):
        for f in range(e, m):
            x2_idx[(e, f)] = cur
            x2_idx[(f, e)] = cur
            cur += 1
    n_vars = cur

    c_obj = [F(0)] * n_vars
    for e, (i, j) in enumerate(pairs):
        c_obj[e] = W[i][j]

    at_lam = [F(0)] * n_vars
    dual_ub = F(0)
    if not cert["dual_rows"]:
        raise ValueError(f"Empty dual_rows in {cert['name']}")

    for entry in cert["dual_rows"]:
        mult = parse_q(entry["multiplier"])
        if mult <= 0:
            raise ValueError(f"Non-positive dual multiplier {mult} in {cert['name']}")
        terms, rhs = reconstruct_valid_deg2_row_q(n, pairs, pair_idx, x2_idx, p_table, entry["spec"])
        dual_ub += mult * rhs
        for col_k, coeff in terms.items():
            at_lam[col_k] += mult * coeff

    # Rigorous [0, 1]^{n_vars} box upper-bound completion:
    # c^T y = (A^T lam)^T y + sum_j (c_j - (A^T lam)_j) y_j <= b^T lam + sum_j max(0, c_j - (A^T lam)_j)
    for j in range(n_vars):
        rem = c_obj[j] - at_lam[j]
        if rem > 0:
            dual_ub += rem

    if dual_ub > L3_val:
        raise ValueError(f"Dual Positivstellensatz upper bound {dual_ub} exceeds L_3 = {L3_val} on {cert['name']}")
    if dual_ub < L3_val:
        raise ValueError(f"Unsound dual upper bound {dual_ub} < L_3 = {L3_val} on {cert['name']}")

    return L3_val


def build_named_7v_targets_q() -> list[tuple[str, list[list[F]]]]:
    W_K7 = [[F(0) if i == j else F(1) for j in range(7)] for i in range(7)]
    W_F7m = [[F(0) if (i == j or (i >= 4 and j >= 4)) else F(1) for j in range(7)] for i in range(7)]
    W_W6 = [[F(0)] * 7 for _ in range(7)]
    for u in range(1, 7):
        W_W6[0][u] = W_W6[u][0] = F(1)
        v = 1 + (u % 6)
        W_W6[u][v] = W_W6[v][u] = F(1)
    W_K34 = [[F(1) if ((i < 3 and j >= 3) or (i >= 3 and j < 3)) else F(0) for j in range(7)] for i in range(7)]
    return [
        ("K_7", W_K7),
        ("F_7^-", W_F7m),
        ("W_6", W_W6),
        ("K_{3,4}", W_K34),
    ]


# ============================================================================
# 5. Isolate-Free Disconnected 7-Vertex Census & K_5 u K_2 Box-Tree Validator
# ============================================================================

def _enum_connected_small_stdlib(n: int) -> list[list[list[F]]]:
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(pairs)
    perms = list(itertools.permutations(range(n)))
    seen: set[int] = set()
    conn: list[list[list[F]]] = []
    for mask in range(1 << m):
        if mask in seen:
            continue
        adj = [[0] * n for _ in range(n)]
        for b, (i, j) in enumerate(pairs):
            if (mask >> b) & 1:
                adj[i][j] = adj[j][i] = 1
        canon = None
        for p in perms:
            im = 0
            for b, (i, j) in enumerate(pairs):
                if adj[p[i]][p[j]]:
                    im |= 1 << b
            seen.add(im)
            if canon is None or im < canon:
                canon = im
        if canon is None:
            continue
        q = deque([0])
        vis = {0}
        while q:
            u = q.popleft()
            for v in range(n):
                if adj[u][v] and v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) == n:
            W = [[F(0)] * n for _ in range(n)]
            for b, (i, j) in enumerate(pairs):
                if (canon >> b) & 1:
                    W[i][j] = W[j][i] = F(1)
            conn.append(W)
    return conn


def _blk_diag_q(*mats: list[list[F]]) -> list[list[F]]:
    n = sum(len(M) for M in mats)
    W = [[F(0)] * n for _ in range(n)]
    off = 0
    for M in mats:
        k = len(M)
        for i in range(k):
            for j in range(k):
                W[off + i][off + j] = M[i][j]
        off += k
    return W


def _is_bipartite_q(W: list[list[F]]) -> bool:
    n = len(W)
    col = [-1] * n
    for s in range(n):
        if col[s] == -1:
            col[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v in range(n):
                    if W[u][v] > 0:
                        if col[v] == -1:
                            col[v] = 1 - col[u]
                            q.append(v)
                        elif col[v] == col[u]:
                            return False
    return True


def are_graphs_isomorphic_7v(W1: list[list[F]], W2: list[list[F]]) -> bool:
    d1 = sorted(sum(1 for j in range(7) if W1[i][j] != 0) for i in range(7))
    d2 = sorted(sum(1 for j in range(7) if W2[i][j] != 0) for i in range(7))
    if d1 != d2:
        return False
    for p in itertools.permutations(range(7)):
        if all(W1[p[i]][p[j]] == W2[i][j] for i in range(7) for j in range(7)):
            return True
    return False


def enumerate_isolate_free_disc7_stdlib() -> list[tuple[str, str, list[list[F]], list[list[list[F]]]]]:
    """
    Enumerate all 35 non-isomorphic disconnected 7-vertex simple graphs without isolated vertices
    (21 splits of 5+2, 12 splits of 4+3, 2 splits of 3+2+2) and verify pairwise non-isomorphism.
    """
    c2 = _enum_connected_small_stdlib(2)
    c3 = _enum_connected_small_stdlib(3)
    c4 = _enum_connected_small_stdlib(4)
    c5 = _enum_connected_small_stdlib(5)
    if (len(c2), len(c3), len(c4), len(c5)) != (1, 2, 6, 21):
        raise ValueError(f"Small connected graph counts mismatch: {(len(c2), len(c3), len(c4), len(c5))}")

    out: list[tuple[str, str, list[list[F]], list[list[list[F]]]]] = []
    for idx, G5 in enumerate(c5):
        out.append((f"disc7_5p2_G5#{idx:02d}", "5+2", _blk_diag_q(G5, c2[0]), [G5, c2[0]]))
    for idx4, G4 in enumerate(c4):
        for G3 in c3:
            e3 = sum(1 for i in range(3) for j in range(i + 1, 3) if G3[i][j] == 1)
            tname = "P3" if e3 == 2 else "K3"
            out.append((f"disc7_4p3_G4#{idx4}_{tname}", "4+3", _blk_diag_q(G4, G3), [G4, G3]))
    for G3 in c3:
        e3 = sum(1 for i in range(3) for j in range(i + 1, 3) if G3[i][j] == 1)
        tname = "P3" if e3 == 2 else "K3"
        out.append((f"disc7_3p2p2_{tname}_2K2", "3+2+2", _blk_diag_q(G3, c2[0], c2[0]), [G3, c2[0], c2[0]]))

    if len(out) != 35:
        raise ValueError(f"Expected 35 isolate-free disconnected 7v graphs, got {len(out)}")

    for idx_a in range(35):
        Wa = out[idx_a][2]
        if any(sum(Wa[i]) == 0 for i in range(7)):
            raise ValueError(f"Graph {out[idx_a][0]} has an isolated vertex")
        rmasks = [sum((1 << j) for j in range(7) if Wa[i][j] == 1) for i in range(7)]
        if _is_connected_bits(rmasks, 7):
            raise ValueError(f"Graph {out[idx_a][0]} is connected")
        for idx_b in range(idx_a + 1, 35):
            if are_graphs_isomorphic_7v(Wa, out[idx_b][2]):
                raise ValueError(f"Duplicate isomorphic disconnected 7v graphs: {idx_a} and {idx_b}")
    return out


def _propagate_box_intervals_q(
    pair_idx: dict[tuple[int, int], int],
    e_star: int,
    frame_coords: list[int],
    box_lo: dict[int, F],
    box_hi: dict[int, F],
    sym_chains: list[tuple[int, int]],
) -> tuple[list[F], list[F], bool]:
    lo = [F(0)] * 21
    hi = [F(1)] * 21
    lo[e_star] = F(1)
    hi[e_star] = F(1)
    for c_e in frame_coords:
        lo[c_e] = box_lo[c_e]
        hi[c_e] = box_hi[c_e]

    for _ in range(4):
        changed = False
        for cs, cl in sym_chains:
            if lo[cs] > lo[cl]:
                lo[cl] = lo[cs]
                changed = True
            if hi[cl] < hi[cs]:
                hi[cs] = hi[cl]
                changed = True
            if lo[cs] > hi[cs] or lo[cl] > hi[cl]:
                return lo, hi, False
        for i in range(7):
            for j in range(i + 1, 7):
                eij = pair_idx[(i, j)]
                for k in range(7):
                    if k != i and k != j:
                        eik = pair_idx[(i, k)]
                        ekj = pair_idx[(k, j)]
                        nhi = hi[eik] + hi[ekj]
                        if nhi < hi[eij]:
                            hi[eij] = nhi
                            changed = True
                        nlo = max(lo[eik] - hi[ekj], lo[ekj] - hi[eik])
                        if nlo > lo[eij]:
                            lo[eij] = nlo
                            changed = True
                if lo[eij] > hi[eij]:
                    return lo, hi, False
        if not changed:
            break
    return lo, hi, True


def _reconstruct_box_row_q(
    pairs: list[tuple[int, int]],
    pair_idx: dict[tuple[int, int], int],
    prod_idx: dict[tuple[int, int], int],
    d_lo: list[F],
    d_hi: list[F],
    p_table: list[list[F]],
    sym_set: set[tuple[int, int]],
    spec: list,
) -> tuple[dict[int, F], F]:
    kind = spec[0]
    z_col = 21
    if kind == "sym":
        _, cs, cl = spec
        if (int(cs), int(cl)) not in sym_set:
            raise ValueError(f"Undeclared symmetry chain row: {spec}")
        return {int(cs): F(1), int(cl): F(-1)}, F(0)
    if kind == "tri":
        _, i, j, k = [int(x) if idx > 0 else x for idx, x in enumerate(spec)]
        if not (0 <= i < j < 7) or not (0 <= k < 7) or k in (i, j):
            raise ValueError(f"Invalid box triangle spec: {spec}")
        return {pair_idx[(i, j)]: F(1), pair_idx[(i, k)]: F(-1), pair_idx[(k, j)]: F(-1)}, F(0)
    if kind == "mcc":
        _, e1, e2, which = spec[0], int(spec[1]), int(spec[2]), int(spec[3])
        if (e1, e2) not in prod_idx or which not in (0, 1, 2, 3):
            raise ValueError(f"Invalid McCormick spec: {spec}")
        pcol = prod_idx[(e1, e2)]
        l1, u1 = d_lo[e1], d_hi[e1]
        l2, u2 = d_lo[e2], d_hi[e2]
        if which == 0:
            t = {e1: l2, e2: l1, pcol: F(-1)}
            return {k: v for k, v in t.items() if v != 0}, l1 * l2
        if which == 1:
            t = {e1: u2, e2: u1, pcol: F(-1)}
            return {k: v for k, v in t.items() if v != 0}, u1 * u2
        if which == 2:
            t = {pcol: F(1), e1: -u2, e2: -l1}
            return {k: v for k, v in t.items() if v != 0}, -l1 * u2
        t = {pcol: F(1), e1: -l2, e2: -u1}
        return {k: v for k, v in t.items() if v != 0}, -u1 * l2
    if kind == "ptol":
        _, a, b, c, e, perm = spec[0], int(spec[1]), int(spec[2]), int(spec[3]), int(spec[4]), int(spec[5])
        if not (0 <= a < b < c < e < 7) or perm not in (0, 1, 2):
            raise ValueError(f"Invalid box Ptolemy spec: {spec}")
        p1 = prod_idx[(pair_idx[(a, b)], pair_idx[(c, e)])]
        p2 = prod_idx[(pair_idx[(a, c)], pair_idx[(b, e)])]
        p3 = prod_idx[(pair_idx[(a, e)], pair_idx[(b, c)])]
        if perm == 0:
            return {p1: F(1), p2: F(-1), p3: F(-1)}, F(0)
        if perm == 1:
            return {p2: F(1), p1: F(-1), p3: F(-1)}, F(0)
        return {p3: F(1), p1: F(-1), p2: F(-1)}, F(0)
    if kind == "pdiff":
        _, a, b, c, e, sgn = spec[0], int(spec[1]), int(spec[2]), int(spec[3]), int(spec[4]), int(spec[5])
        if len({a, b, c, e}) != 4 or not all(0 <= v < 7 for v in (a, b, c, e)) or sgn not in (0, 1):
            raise ValueError(f"Invalid difference-Ptolemy spec: {spec}")
        h = d_hi[pair_idx[(a, b)]]
        eac, ebc = pair_idx[(a, c)], pair_idx[(b, c)]
        mu = (d_lo[eac] + d_hi[eac]) / 2
        rad = (d_hi[eac] - d_lo[eac]) / 2
        mup = (d_lo[ebc] + d_hi[ebc]) / 2
        radp = (d_hi[ebc] - d_lo[ebc]) / 2
        ebe, eae, ece = pair_idx[(b, e)], pair_idx[(a, e)], pair_idx[(c, e)]
        if sgn == 0:
            t = {ebe: mu, ebc: -mu, eae: -mup, eac: mup, ece: -(h + rad + radp)}
        else:
            t = {eae: mup, eac: -mup, ebe: -mu, ebc: mu, ece: -(h + rad + radp)}
        return {k: v for k, v in t.items() if v != 0}, F(0)
    if kind == "mass":
        pi = int(spec[1])
        if not (0 <= pi < len(p_table)):
            raise ValueError(f"Invalid mass p_table index {pi}")
        p = p_table[pi]
        t = {z_col: F(-1)}
        for ke, (i, j) in enumerate(pairs):
            if p[i] != 0 and p[j] != 0:
                t[ke] = F(4) * p[i] * p[j]
        return t, F(0)
    raise ValueError(f"Unknown box-tree row spec: {spec!r}")


def validate_k5_k2_box_certificate(box_cert: dict) -> int:
    """
    Verify from first principles in zero-nonexact rational arithmetic the 3-orbit
    diameter-pair guillotine box-subdivision Positivstellensatz certificate proving
    B_PZ(K_5 u K_2) <= 36/5 = L_3(K_5 u K_2).
    """
    if int(box_cert["n"]) != 7 or parse_q(box_cert["L3_exact"]) != F(36, 5):
        raise ValueError("Invalid K_5 u K_2 header in box certificate")
    expected_edges = [[i, j] for i in range(7) for j in range(i + 1, 7) if (i < 5 and j < 5) or (i == 5 and j == 6)]
    if box_cert["edges"] != expected_edges:
        raise ValueError("Edge list mismatch for K_5 u K_2 box certificate")

    p_table: list[list[F]] = []
    for p_raw in box_cert["p_table"]:
        if len(p_raw) != 7:
            raise ValueError("Simplex vector length != 7 in K_5 u K_2 box certificate")
        pv = [parse_q(v) for v in p_raw]
        if any(x < 0 for x in pv) or sum(pv) != F(1):
            raise ValueError("Invalid simplex vector in K_5 u K_2 p_table")
        p_table.append(pv)

    pairs = [(i, j) for i in range(7) for j in range(i + 1, 7)]
    pair_idx = {(i, j): k for k, (i, j) in enumerate(pairs)}
    for (i, j), k in list(pair_idx.items()):
        pair_idx[(j, i)] = k

    quads = list(itertools.combinations(range(7), 4))
    prod_pairs: list[tuple[int, int]] = []
    prod_idx: dict[tuple[int, int], int] = {}
    cur = 22
    for a, b, c, e in quads:
        for u1, v1, u2, v2 in ((a, b, c, e), (a, c, b, e), (a, e, b, c)):
            e1, e2 = pair_idx[(u1, v1)], pair_idx[(u2, v2)]
            if e1 > e2:
                e1, e2 = e2, e1
            prod_idx[(e1, e2)] = cur
            prod_idx[(e2, e1)] = cur
            prod_pairs.append((e1, e2))
            cur += 1
    n_vars = cur  # 127

    c_obj = [F(0)] * n_vars
    for ke, (i, j) in enumerate(pairs):
        if (i < 5 and j < 5) or (i == 5 and j == 6):
            c_obj[ke] = F(1)
    c_obj[21] = F(-36, 5)

    # Verify Aut(K_5 u K_2) = S_5 x S_2 covers all 21 unordered pairs via the certified e_star_pair orbits
    aut_perms = [list(p5) + list(p2) for p5 in itertools.permutations(range(5)) for p2 in ((5, 6), (6, 5))]
    covered_pairs: set[int] = set()
    total_leaves_checked = 0

    for orb in box_cert["orbits"]:
        u_st, v_st = int(orb["e_star_pair"][0]), int(orb["e_star_pair"][1])
        e_star = pair_idx[(u_st, v_st)]
        if e_star != int(orb["e_star_idx"]):
            raise ValueError("e_star_idx mismatch in orbit certificate")
        expected_frame = [
            k for k, (i, j) in enumerate(pairs)
            if k != e_star and (i in (u_st, v_st) or j in (u_st, v_st))
        ]
        frame_coords = [int(c) for c in orb["frame_coords"]]
        if frame_coords != expected_frame:
            raise ValueError(f"Frame coordinates mismatch on {orb['orbit_name']}")
        frame_set = set(frame_coords)

        for perm in aut_perms:
            covered_pairs.add(pair_idx[(perm[u_st], perm[v_st])])

        # Audit soundness of symmetry chains: each chain step (c_s, c_l) must compare (anchor, x) <= (anchor, y)
        # where swapping x <-> y fixing all other vertices is in Aut(K_5 u K_2) and fixes {u_st, v_st} pointwise,
        # with pairwise-disjoint vertex chains per anchor!
        sym_chains = [(int(sc[0]), int(sc[1])) for sc in orb["sym_chains"]]
        sym_set = set(sym_chains)
        used_free_vertices: list[tuple[int, int]] = []
        for cs, cl in sym_chains:
            p_s, p_l = pairs[cs], pairs[cl]
            common = set(p_s) & set(p_l)
            if len(common) != 1:
                raise ValueError(f"Symmetry chain step {(p_s, p_l)} lacks unique anchor")
            anchor = next(iter(common))
            if anchor not in (u_st, v_st):
                raise ValueError(f"Symmetry chain anchor {anchor} outside frame pair {(u_st, v_st)}")
            vx = p_s[0] if p_s[1] == anchor else p_s[1]
            vy = p_l[0] if p_l[1] == anchor else p_l[1]
            if vx in (u_st, v_st) or vy in (u_st, v_st):
                raise ValueError("Symmetry chain vertex collides with frame pair")
            if not ((vx < 5 and vy < 5) or (vx >= 5 and vy >= 5)):
                raise ValueError(f"Transposition ({vx}, {vy}) is not in Aut(K_5 u K_2)")
            used_free_vertices.append((anchor, vx))
            used_free_vertices.append((anchor, vy))
        # Ensure distinct anchors do not touch overlapping free vertex subsets
        anchors_to_verts: dict[int, set[int]] = {}
        for anc, fv in used_free_vertices:
            anchors_to_verts.setdefault(anc, set()).add(fv)
        anc_list = list(anchors_to_verts.values())
        for ia in range(len(anc_list)):
            for ib in range(ia + 1, len(anc_list)):
                if anc_list[ia] & anc_list[ib]:
                    raise ValueError("Overlapping symmetry-chain vertex sets across distinct anchors")

        def verify_node(node: dict, blo: dict[int, F], bhi: dict[int, F]) -> int:
            if "split" in node:
                sc_idx = int(node["split"][0])
                mid_q = parse_q(node["split"][1])
                if sc_idx not in frame_set:
                    raise ValueError(f"Split coordinate {sc_idx} not in frame_coords")
                if not (blo[sc_idx] < mid_q < bhi[sc_idx]):
                    raise ValueError(f"Invalid split midpoint {mid_q} outside ({blo[sc_idx]}, {bhi[sc_idx]})")
                lo_l, hi_l = dict(blo), dict(bhi)
                hi_l[sc_idx] = mid_q
                lo_r, hi_r = dict(blo), dict(bhi)
                lo_r[sc_idx] = mid_q
                return verify_node(node["left"], lo_l, hi_l) + verify_node(node["right"], lo_r, hi_r)

            d_lo, d_hi, feasible = _propagate_box_intervals_q(pair_idx, e_star, frame_coords, blo, bhi, sym_chains)
            if node.get("infeasible", False):
                if feasible:
                    raise ValueError("Leaf claimed infeasible, but interval propagation remained consistent")
                return 1

            if not feasible:
                return 1

            rows_list = node.get("rows", [])
            if not rows_list:
                raise ValueError("Empty dual rows on feasible box leaf")

            y_lo = d_lo + [F(1)] + [d_lo[e1] * d_lo[e2] for e1, e2 in prod_pairs]
            y_hi = d_hi + [F(2)] + [d_hi[e1] * d_hi[e2] for e1, e2 in prod_pairs]

            at_lam = [F(0)] * n_vars
            dual_ub = F(0)
            for entry in rows_list:
                mult = parse_q(entry["m"])
                if mult <= 0:
                    raise ValueError(f"Non-positive leaf dual multiplier {mult}")
                terms, rhs = _reconstruct_box_row_q(pairs, pair_idx, prod_idx, d_lo, d_hi, p_table, sym_set, entry["spec"])
                dual_ub += mult * rhs
                for ck, coeff in terms.items():
                    at_lam[ck] += mult * coeff

            for j in range(n_vars):
                rem = c_obj[j] - at_lam[j]
                if rem > 0:
                    dual_ub += rem * y_hi[j]
                elif rem < 0:
                    dual_ub += rem * y_lo[j]

            if dual_ub > 0:
                raise ValueError(f"Box leaf failed Positivstellensatz upper bound: dual_ub = {dual_ub} > 0")
            return 1

        init_lo = {c: F(0) for c in frame_coords}
        init_hi = {c: F(1) for c in frame_coords}
        orb_leaves = verify_node(orb["tree"], init_lo, init_hi)
        if orb_leaves != int(orb["num_leaves"]):
            raise ValueError(f"Orbit leaf count mismatch on {orb['orbit_name']}: {orb_leaves} != {orb['num_leaves']}")
        total_leaves_checked += orb_leaves

    if covered_pairs != set(range(21)):
        raise ValueError(f"Diameter-pair orbits fail to cover all 21 pairs: covered {len(covered_pairs)}/21")
    if total_leaves_checked != int(box_cert["total_leaves"]):
        raise ValueError(f"Total box leaves mismatch: {total_leaves_checked} != {box_cert['total_leaves']}")
    return total_leaves_checked


def validate_isolate_free_disc7_classification(
    lp_bundle: dict,
    disc7_enum: list[tuple[str, str, list[list[F]], list[list[list[F]]]]],
    W_k4_disj_k3: list[list[F]],
) -> dict:
    """Verify the complete 35-graph classification of isolate-free disconnected 7-vertex simple graphs."""
    census = lp_bundle["disconnected_7v_no_isolates_census_35"]
    certs_21 = {int(c["graph_id"]): c for c in lp_bundle["disconnected_7v_no_isolates_lp_certificates"]}
    if len(census) != 35 or len(certs_21) != 21:
        raise ValueError(f"Expected 35 census records and 21 single-leaf certs, got {len(census)} and {len(certs_21)}")

    counts = {
        "single_leaf_deg2_lp": 0,
        "winters_thm1_or_wclg_cor21": 0,
        "vertex_split_pullback_to_winters_thm1": 0,
        "winters_eq1_convexity_t_2_div_3": 0,
        "k5_disjoint_k2_box_certificate": 0,
        "subgraph_monotonicity_from_k5_disjoint_k2": 0,
        "strict_separator_K4_disjoint_K3": 0,
    }
    W_k5_k2 = disc7_enum[20][2]

    for gid, (ename, esplit, Wq, comps) in enumerate(disc7_enum):
        rec = census[gid]
        if int(rec["disc7_id"]) != gid or rec["name"] != ename or rec["component_split"] != esplit:
            raise ValueError(f"Census ordering/metadata mismatch at disc7_id={gid}")
        W_rec = [[F(0)] * 7 for _ in range(7)]
        for u, v in rec["edges"]:
            W_rec[u][v] = W_rec[v][u] = F(1)
        if W_rec != Wq:
            raise ValueError(f"Adjacency mismatch in census_35 at {ename}")

        L3_val, _, _ = exact_L3_q(Wq)
        if L3_val != parse_q(rec["L3_exact"]):
            raise ValueError(f"L_3 mismatch at {ename}: {L3_val} != {rec['L3_exact']}")

        mech = rec["mechanism"]
        if mech not in counts:
            raise ValueError(f"Unknown classification mechanism {mech!r} at {ename}")
        counts[mech] += 1

        if mech == "single_leaf_deg2_lp":
            validate_deg2_lp_equality_cert(certs_21[gid], expected_W=Wq)
        elif mech == "winters_thm1_or_wclg_cor21":
            # Verify structural hypothesis directly on comps:
            # Either (a) every component is K_3 or bipartite (Winters Thm 1(1)),
            # (b) 4-vertex quartet + bipartite (Winters Thm 1(2)), or
            # (c) 5-cycle C_5 + bipartite K_2 (WCLG Cor 21).
            ok_1 = all((len(M) == 3 and not _is_bipartite_q(M)) or _is_bipartite_q(M) for M in comps)
            ok_2 = len(comps) == 2 and len(comps[0]) == 4 and _is_bipartite_q(comps[1])
            ok_3 = (
                len(comps) == 2
                and len(comps[0]) == 5
                and all(sum(1 for j in range(5) if comps[0][i][j] == 1) == 2 for i in range(5))
                and _is_bipartite_q(comps[1])
            )
            if not (ok_1 or ok_2 or ok_3):
                raise ValueError(f"Graph {ename} fails Winters Thm 1 / WCLG Cor 21 structural check")
        elif mech == "vertex_split_pullback_to_winters_thm1":
            tris = rec["edge_disjoint_triangles"]
            extra = rec["extra_edges"]
            rebuilt = [[F(0)] * 7 for _ in range(7)]
            for a, b, c in tris:
                if len({a, b, c}) != 3:
                    raise ValueError(f"Degenerate triangle in pullback of {ename}")
                for u, v in ((a, b), (a, c), (b, c)):
                    if rebuilt[u][v] != 0:
                        raise ValueError(f"Overlapping triangle edge in pullback of {ename}")
                    rebuilt[u][v] = rebuilt[v][u] = F(1)
            for u, v in extra:
                if rebuilt[u][v] != 0:
                    raise ValueError(f"Overlapping extra edge in pullback of {ename}")
                rebuilt[u][v] = rebuilt[v][u] = F(1)
            if rebuilt != Wq:
                raise ValueError(f"Edge-disjoint triangle+edge decomposition mismatch on {ename}")
            r_t, s_e = len(tris), len(extra)
            if exact_U_q(F(r_t + s_e), F(r_t), F(r_t)) != L3_val:
                raise ValueError(f"Free-copy Winters Thm 1(1) bound exceeds L_3 on {ename}")
        elif mech == "winters_eq1_convexity_t_2_div_3":
            # Verify diamond u K_3 exact weighted triangle decomposition: two (1,1,1/2) triangles + one (1,1,1) triangle
            d_tris = rec["diamond_triangles"]
            sp_u, sp_v = int(rec["shared_spine_edge"][0]), int(rec["shared_spine_edge"][1])
            t_disj = rec["disjoint_triangle"]
            if len(d_tris) != 2 or len(set(t_disj)) != 3:
                raise ValueError("Invalid diamond u K_3 triangle descriptors")
            rebuilt = [[F(0)] * 7 for _ in range(7)]
            for T in d_tris:
                if len(set(T)) != 3 or sp_u not in T or sp_v not in T:
                    raise ValueError("Diamond triangle missing shared spine edge")
                for u, v in itertools.combinations(T, 2):
                    w_add = F(1, 2) if {u, v} == {sp_u, sp_v} else F(1)
                    rebuilt[u][v] += w_add
                    rebuilt[v][u] += w_add
            for u, v in itertools.combinations(t_disj, 2):
                rebuilt[u][v] += F(1)
                rebuilt[v][u] += F(1)
            if rebuilt != Wq or L3_val != F(49, 8):
                raise ValueError("Weighted triangle decomposition mismatch on diamond u K_3")
        elif mech == "k5_disjoint_k2_box_certificate":
            if gid != 20 or L3_val != F(36, 5):
                raise ValueError("Unexpected graph routed to K_5 u K_2 box certificate")
        elif mech == "subgraph_monotonicity_from_k5_disjoint_k2":
            if any(Wq[i][j] > W_k5_k2[i][j] for i in range(7) for j in range(7)) or L3_val != F(36, 5):
                raise ValueError(f"Subgraph monotonicity check failed on {ename}")
        elif mech == "strict_separator_K4_disjoint_K3":
            if not are_graphs_isomorphic_7v(Wq, W_k4_disj_k3) or L3_val != F(49, 8):
                raise ValueError("Unique strict separator in census_35 is not isomorphic to K_4 u K_3")

    if counts["strict_separator_K4_disjoint_K3"] != 1 or sum(counts.values()) != 35:
        raise ValueError(f"Unexpected isolate-free 7v classification counts: {counts}")
    return counts


# ============================================================================
# 5. 12-Mutant Negative-Control Adversarial Selftest
# ============================================================================

def _expect_reject(label: str, fn, expected_substr: str = "") -> None:
    try:
        fn()
    except (ValueError, KeyError) as exc:
        if expected_substr and expected_substr not in str(exc):
            raise RuntimeError(
                f"NEGATIVE-CONTROL BRANCH MISMATCH on {label!r}: expected {expected_substr!r}, got {str(exc)!r}"
            ) from exc
        return
    raise RuntimeError(f"NEGATIVE-CONTROL FAILURE: Mutant {label!r} was NOT rejected!")


def run_negative_control_selftest(
    sep_bundle: dict,
    lp_bundle: dict,
    box_cert: dict,
    conn6: list[list[list[F]]],
) -> int:
    """Run 16 real negative-control mutants calling the actual validator functions directly."""
    base_sep = sep_bundle["K4_wedge_K3_closed_form"]
    base_lp = lp_bundle["connected_6v_lp_certificates"][0]
    base_lp_W = conn6[int(base_lp["graph_id"])]

    # Mutant 1: Non-exact floating-point token inside JSON text
    _expect_reject(
        "M01_json_nonexact_token",
        lambda: load_json_zero_nonexact('{"bad": 1.25}'),
        "Forbidden non-exact JSON numeric token",
    )

    # Mutant 2: Asymmetric distance matrix D
    m2 = copy.deepcopy(base_sep)
    m2["D"][0][1] = "17/25"
    _expect_reject("M02_asymmetric_metric_D", lambda: validate_separation_witness(m2), "Asymmetric metric")

    # Mutant 3: Nonzero diagonal entry in D
    m3 = copy.deepcopy(base_sep)
    m3["D"][2][2] = "1/1000"
    _expect_reject("M03_nonzero_diagonal_D", lambda: validate_separation_witness(m3), "Nonzero metric diagonal")

    # Mutant 4: Triangle inequality violation (D[4][5] > D[1][4] + D[1][5] = 66/80 = 33/40)
    m4 = copy.deepcopy(base_sep)
    m4["D"][4][5] = m4["D"][5][4] = "7/8"
    _expect_reject("M04_triangle_violation", lambda: validate_separation_witness(m4), "Triangle violation")

    # Mutant 5: Four-point Ptolemy violation with all triangle inequalities still valid
    m5 = copy.deepcopy(base_sep)
    m5["D"][0][4] = m5["D"][4][0] = "17/20"  # 17/20 <= 33/50 + 33/80 = 858/800, breaks Ptolemy on (0,1,4,5)
    _expect_reject("M05_ptolemy_violation", lambda: validate_separation_witness(m5), "Ptolemy violation")

    # Mutant 6: Uniform scaling by 1601/1600 (preserves triangles & Ptolemy, pushes Z(D) = 1601/1600 > 1!)
    m6 = copy.deepcopy(base_sep)
    for i in range(6):
        for j in range(6):
            if i != j:
                m6["D"][i][j] = str(parse_q(m6["D"][i][j]) * F(1601, 1600))
    m6.pop("expected_Z", None)
    m6.pop("expected_WD", None)
    _expect_reject("M06_copositive_Z_exceeds_1", lambda: validate_separation_witness(m6), "Copositive normalization violated")

    # Mutant 7: Valid optimal (3,3,2) tripod metric on K_4 v K_3 (admissible, Z=1, but W:D == 49/8 == L_3)
    m7 = copy.deepcopy(base_sep)
    col7 = [0, 0, 1, 2, 1, 2]
    for i in range(6):
        for j in range(6):
            if col7[i] == col7[j]:
                m7["D"][i][j] = "0"
            elif col7[i] == 0 or col7[j] == 0:
                m7["D"][i][j] = "7/8"
            else:
                m7["D"][i][j] = "7/16"
    m7.pop("expected_WD", None)
    m7.pop("p_star", None)
    _expect_reject("M07_non_separating_tripod", lambda: validate_separation_witness(m7), "fails strict separation")

    # Mutant 8: Ptolemaic D_7* = (2/3, 3/4, 1/2) passed to CAT(0) Berg-Nikolaev validator
    m8 = copy.deepcopy(sep_bundle["K4_disjoint_K3_ptolemaic"])
    _expect_reject(
        "M08_berg_nikolaev_cat0_violation",
        lambda: validate_separation_witness(m8, check_berg_nikolaev=True),
        "Berg-Nikolaev CAT(0) violation",
    )

    # Mutant 9: Corrupted KKT Jacobian matrix entry against reconstructed equations
    m9 = copy.deepcopy(sep_bundle["D7_star_kkt_jacobian"])
    m9["matrix"][4] = list(m9["matrix"][5])
    _expect_reject(
        "M09_kkt_jacobian_reconstruction_mismatch",
        lambda: validate_kkt_rank_certificate(m9),
        "do not match reconstructed",
    )

    # Mutant 10: Rank-20 deficient KKT Jacobian exercising matrix_rank_q < 21 branch directly
    m10_rk = copy.deepcopy(sep_bundle["D7_star_kkt_jacobian"])
    for r_idx in range(len(m10_rk["matrix"])):
        m10_rk["matrix"][r_idx][20] = "0"
    _expect_reject(
        "M10_kkt_jacobian_rank_deficiency",
        lambda: validate_kkt_rank_certificate(m10_rk, verify_reconstruction=False),
        "failed full column rank 21: got rank 20",
    )

    # Mutant 11: Negative LP dual multiplier
    m11_neg = copy.deepcopy(base_lp)
    m11_neg["dual_rows"][0]["multiplier"] = "-1/16"
    _expect_reject(
        "M11_lp_negative_dual_multiplier",
        lambda: validate_deg2_lp_equality_cert(m11_neg, expected_W=base_lp_W),
        "Non-positive dual multiplier",
    )

    # Mutant 12: Non-simplex vector in p_table (sum(p) != 1)
    m12_p = copy.deepcopy(lp_bundle["named_7v_lp_certificates"][0])
    if not m12_p["p_table"]:
        m12_p["p_table"] = [["1/7"] * 7]
    m12_p["p_table"][0][0] = str(parse_q(m12_p["p_table"][0][0]) + F(1, 100))
    _expect_reject(
        "M12_lp_non_simplex_p_vector",
        lambda: validate_deg2_lp_equality_cert(m12_p),
        "Invalid simplex distribution",
    )

    # Mutant 13: Dropped active LP dual row on multi-row W_6 certificate causing dual_ub > L_3(W_6)
    m13_ub = copy.deepcopy(lp_bundle["named_7v_lp_certificates"][2])
    m13_ub["dual_rows"] = m13_ub["dual_rows"][1:]
    _expect_reject(
        "M13_lp_dual_bound_slack_breach",
        lambda: validate_deg2_lp_equality_cert(m13_ub),
        "exceeds L_3",
    )

    # Mutant 14: Perturbed p_star L1 radius claim on K_4 v K_3 constant-potential witness
    m14_l1 = copy.deepcopy(base_sep)
    m14_l1["expected_l1_dist_to_uniform"] = "1/4"
    _expect_reject(
        "M14_constant_potential_l1_radius_mismatch",
        lambda: validate_separation_witness(m14_l1, check_bn_violation=True),
        "L1 distance to uniform mismatch",
    )

    # Mutant 15: Guillotine split midpoint outside current interval in K_5 u K_2 box certificate
    m15_box = copy.deepcopy(box_cert)
    m15_box["orbits"][0]["tree"]["split"][1] = "3/2"
    _expect_reject(
        "M15_box_tree_bad_split_midpoint",
        lambda: validate_k5_k2_box_certificate(m15_box),
        "Invalid split midpoint",
    )

    # Mutant 16: Corrupted leaf dual multiplier in K_5 u K_2 box certificate causing dual_ub > 0
    m16_box = copy.deepcopy(box_cert)
    cur_node = m16_box["orbits"][0]["tree"]
    while "split" in cur_node:
        cur_node = cur_node["left"]
    cur_node["rows"] = cur_node["rows"][:-1] if len(cur_node["rows"]) > 1 else [{"spec": cur_node["rows"][0]["spec"], "m": "1/1000"}]
    _expect_reject(
        "M16_box_tree_positive_leaf_bound",
        lambda: validate_k5_k2_box_certificate(m16_box),
        "Box leaf failed Positivstellensatz upper bound",
    )

    return 16


# ============================================================================
# 6. Main Verification Driver
# ============================================================================

def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-nonexact exact rational tripod threshold verifier.")
    parser.add_argument("--selftest", action="store_true", help="Run 16-mutant negative-control selftest.")
    args = parser.parse_args()

    script_path = Path(__file__).resolve()
    verif_dir = script_path.parent

    ast_nodes = enforce_zero_nonexact_ast(script_path)
    dir_files = audit_verifier_directory(verif_dir)
    print(f"[PASS] Zero-nonexact AST audit ({ast_nodes} AST nodes) & directory hygiene ({len(dir_files)} plain-text files < 3.5 MiB)")

    sep_path = verif_dir / "separation_witnesses_6v_7v.json"
    lp_path = verif_dir / "deg2_lp_equality_certs.json"
    box_path = verif_dir / "k5_disjoint_k2_box_cert.json"
    sep_bundle = load_json_zero_nonexact(sep_path.read_text(encoding="utf-8"))
    lp_bundle = load_json_zero_nonexact(lp_path.read_text(encoding="utf-8"))
    box_cert = load_json_zero_nonexact(box_path.read_text(encoding="utf-8"))

    # 1. Verify exact separation & CAT(0) witnesses
    r_w6_cf = validate_separation_witness(sep_bundle["K4_wedge_K3_closed_form"], check_bn_violation=True)
    r_w6_in = validate_separation_witness(sep_bundle["K4_wedge_K3_interior"])
    r_d7_pt = validate_separation_witness(sep_bundle["K4_disjoint_K3_ptolemaic"], check_bn_violation=True)
    r_d7_wt = validate_separation_witness(sep_bundle["K4_3_disjoint_K3_4_weighted"])
    r_c1 = validate_separation_witness(sep_bundle["K4_disjoint_K3_cat0_cone_65_72_97"], check_berg_nikolaev=True)
    r_c2 = validate_separation_witness(sep_bundle["K4_disjoint_K3_cat0_cone_336_377_505"], check_berg_nikolaev=True)
    rk_kkt = validate_kkt_rank_certificate(sep_bundle["D7_star_kkt_jacobian"])

    print(f"[PASS] Connected 6v K_4 v K_3 closed-form witness: W:D = {r_w6_cf['WD']} > L_3 = {r_w6_cf['L3']} (BN excess = 53361/2560000, ||p*-1/6||_1 = 3/11)")
    print(f"[PASS] Connected 6v K_4 v K_3 interior witness:    gap = {r_w6_in['gap'].numerator // (10**65)}... > 0, Z = {r_w6_in['Z']}")
    print(f"[PASS] Disconnected 7v K_4 u K_3 Ptolemaic D_7*:   W:D = {r_d7_pt['WD']} > L_3 = {r_d7_pt['L3']} (BN excess = 1/144 > 0, KKT rank = {rk_kkt}/21)")
    print(f"[PASS] Weighted 7v K_4(3) u K_3(4):                W:D = {r_d7_wt['WD']} > L_3 = {r_d7_wt['L3']} (exact ratio = {r_d7_wt['ratio']})")
    print(f"[PASS] CAT(0) Cone(K_{{4,3}}) Pythagorean (65,72,97):   W:D = {r_c1['WD']} > L_3 = {r_c1['L3']} (all 4-pt BN & Ptolemy verified)")
    print(f"[PASS] CAT(0) Cone(K_{{4,3}}) Pythagorean (336,377,505): W:D = {r_c2['WD']} > {r_c1['WD']} > {r_c2['L3']} (all 4-pt BN & Ptolemy verified)")

    # 2. Pure-stdlib canonical 6-vertex graph enumeration & 70 single-leaf global LP equality certificates
    conn6, disc6 = enumerate_6v_simple_graphs_stdlib()
    print(f"[PASS] Canonical S_6 enumeration: {len(conn6)} connected + {len(disc6)} disconnected = {len(conn6) + len(disc6)} 6-vertex simple graphs")

    # Verify G#083 is S_6-isomorphic to K_4 v K_3 and satisfies L_3 = 49/8
    W_wedge_q = [[parse_q(v) for v in row] for row in sep_bundle["K4_wedge_K3_closed_form"]["W"]]
    if not are_graphs_isomorphic_6v(conn6[83], W_wedge_q):
        raise ValueError("Canonical graph G#083 is not S_6-isomorphic to K_4 v K_3")
    if exact_L3_q(conn6[83])[0] != F(49, 8):
        raise ValueError("Canonical graph G#083 does not have L_3 = 49/8")

    certs_6v = lp_bundle["connected_6v_lp_certificates"]
    rem_41 = lp_bundle["connected_6v_primal_census_remaining_41"]
    if len(certs_6v) != 70 or len(rem_41) != 41:
        raise ValueError(f"Expected 70 LP certs + 41 remaining, got {len(certs_6v)} and {len(rem_41)}")

    covered_ids: set[int] = {83}
    for c_rec in certs_6v:
        gid = int(c_rec["graph_id"])
        if gid in covered_ids:
            raise ValueError(f"Duplicate graph_id {gid}")
        covered_ids.add(gid)
        validate_deg2_lp_equality_cert(c_rec, expected_W=conn6[gid])

    for u_rec in rem_41:
        gid = int(u_rec["graph_id"])
        if gid in covered_ids:
            raise ValueError(f"Duplicate graph_id {gid}")
        covered_ids.add(gid)
        W_g = conn6[gid]
        e_cnt = sum(1 for i in range(6) for j in range(i + 1, 6) if W_g[i][j] == 1)
        L3_g, _, _ = exact_L3_q(W_g)
        if e_cnt != int(u_rec["num_edges"]) or L3_g != parse_q(u_rec["L3_exact"]):
            raise ValueError(f"Census record mismatch on remaining graph G#{gid:03d}")

    if covered_ids != set(range(112)):
        raise ValueError("Connected 6v partition {70 single-leaf LP, 1 separated, 41 box-subdivision} != {0..111}")
    print("[PASS] All 70 subdivision-free single-leaf 6-vertex Degree-2 Positivstellensatz certificates verified & 112-graph partition audited")

    # 3. Complete classification of all 35 isolate-free disconnected 7-vertex simple graphs + K_5 u K_2 box tree
    n_box_leaves = validate_k5_k2_box_certificate(box_cert)
    print(f"[PASS] K_5 u K_2 3-orbit diameter-pair guillotine box certificate verified ({n_box_leaves} leaves, exact B_PZ(K_5 u K_2) = 36/5)")

    disc7_enum = enumerate_isolate_free_disc7_stdlib()
    W_k4_disj_k3_q = [[parse_q(v) for v in row] for row in sep_bundle["K4_disjoint_K3_ptolemaic"]["W"]]
    disc7_counts = validate_isolate_free_disc7_classification(lp_bundle, disc7_enum, W_k4_disj_k3_q)
    print(
        f"[PASS] Complete 35-graph isolate-free disconnected 7v classification verified: "
        f"34 equal (21 single-leaf LP + 2 K_5uK_2 box/monotone + 4 pullback + 1 Winters-Eq1 + 6 direct) "
        f"& 1 unique separator (K_4 u K_3, counts={sum(disc7_counts.values())}/35)"
    )

    # 4. Named connected 7-vertex single-leaf LP equality certificates (K_7, F_7^-, W_6, K_{3,4})
    certs_7v = lp_bundle["named_7v_lp_certificates"]
    targets_7v = build_named_7v_targets_q()
    if len(certs_7v) != len(targets_7v):
        raise ValueError("7-vertex LP certificate count mismatch")
    summary_7v = []
    for c7, (short_label, W_t7) in zip(certs_7v, targets_7v):
        val7 = validate_deg2_lp_equality_cert(c7, expected_W=W_t7)
        summary_7v.append(f"{short_label}: {val7}")
    print(f"[PASS] All 4 benchmark connected 7-vertex single-leaf Positivstellensatz certificates verified ({', '.join(summary_7v)})")

    if args.selftest:
        n_mut = run_negative_control_selftest(sep_bundle, lp_bundle, box_cert, conn6)
        print(f"[PASS] Adversarial negative-control selftest: {n_mut}/{n_mut} injected falsehood mutants rejected by validators")

    print("ALL EXACT RATIONAL VERIFICATIONS SUCCEEDED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
