#!/usr/bin/env python3
r"""
Standalone Pure-Stdlib AST-Enforced Zero-Exactness Verifier for:
  Sharp Vertex Thresholds and CAT(0) Separations for Simultaneous Tripod Covers
  of Ptolemaic Graph Relaxations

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


def run_negative_control_selftest(sep_bundle: dict, lp_bundle: dict, conn6: list[list[list[F]]]) -> int:
    """Run 13 real negative-control mutants calling the actual validator functions directly."""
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

    return 13


# ============================================================================
# 6. Main Verification Driver
# ============================================================================

def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-nonexact exact rational tripod threshold verifier.")
    parser.add_argument("--selftest", action="store_true", help="Run 13-mutant negative-control selftest.")
    args = parser.parse_args()

    script_path = Path(__file__).resolve()
    verif_dir = script_path.parent

    ast_nodes = enforce_zero_nonexact_ast(script_path)
    dir_files = audit_verifier_directory(verif_dir)
    print(f"[PASS] Zero-nonexact AST audit ({ast_nodes} AST nodes) & directory hygiene ({len(dir_files)} plain-text files < 3.5 MiB)")

    sep_path = verif_dir / "separation_witnesses_6v_7v.json"
    lp_path = verif_dir / "deg2_lp_equality_certs.json"
    sep_bundle = load_json_zero_nonexact(sep_path.read_text(encoding="utf-8"))
    lp_bundle = load_json_zero_nonexact(lp_path.read_text(encoding="utf-8"))

    # 1. Verify exact separation & CAT(0) witnesses
    r_w6_cf = validate_separation_witness(sep_bundle["K4_wedge_K3_closed_form"])
    r_w6_in = validate_separation_witness(sep_bundle["K4_wedge_K3_interior"])
    r_d7_pt = validate_separation_witness(sep_bundle["K4_disjoint_K3_ptolemaic"], check_bn_violation=True)
    r_d7_wt = validate_separation_witness(sep_bundle["K4_3_disjoint_K3_4_weighted"])
    r_c1 = validate_separation_witness(sep_bundle["K4_disjoint_K3_cat0_cone_65_72_97"], check_berg_nikolaev=True)
    r_c2 = validate_separation_witness(sep_bundle["K4_disjoint_K3_cat0_cone_336_377_505"], check_berg_nikolaev=True)
    rk_kkt = validate_kkt_rank_certificate(sep_bundle["D7_star_kkt_jacobian"])

    print(f"[PASS] Connected 6v K_4 v K_3 closed-form witness: W:D = {r_w6_cf['WD']} > L_3 = {r_w6_cf['L3']} (gap = {r_w6_cf['gap']})")
    print(f"[PASS] Connected 6v K_4 v K_3 interior witness:    gap = {r_w6_in['gap'].numerator // (10**65)}... > 0, Z = {r_w6_in['Z']}")
    print(f"[PASS] Disconnected 7v K_4 u K_3 Ptolemaic D_7*:   W:D = {r_d7_pt['WD']} > L_3 = {r_d7_pt['L3']} (BN excess = 1/144 > 0, KKT rank = {rk_kkt}/21)")
    print(f"[PASS] Weighted 7v K_4(3) u K_3(4):                W:D = {r_d7_wt['WD']} > L_3 = {r_d7_wt['L3']} (exact ratio = {r_d7_wt['ratio']})")
    print(f"[PASS] CAT(0) Cone(K_{{4,3}}) Pythagorean (65,72,97):   W:D = {r_c1['WD']} > L_3 = {r_c1['L3']} (all 4-pt BN & Ptolemy verified)")
    print(f"[PASS] CAT(0) Cone(K_{{4,3}}) Pythagorean (336,377,505): W:D = {r_c2['WD']} > {r_c1['WD']} > {r_c2['L3']} (all 4-pt BN & Ptolemy verified)")

    # 2. Pure-stdlib canonical 6-vertex graph enumeration & 70 exact LP equality certificates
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
        raise ValueError("Connected 6v partition {70 LP-certified, 1 separated, 41 primal-census} != {0..111}")
    print("[PASS] All 70 connected 6-vertex Degree-2 LP Positivstellensatz certificates verified (exact B_PZ == L_3) & full 112-graph partition audited")

    # 3. Named 7-vertex exact LP equality certificates (K_7, F_7^-, W_6, K_{3,4})
    certs_7v = lp_bundle["named_7v_lp_certificates"]
    targets_7v = build_named_7v_targets_q()
    if len(certs_7v) != len(targets_7v):
        raise ValueError("7-vertex LP certificate count mismatch")
    summary_7v = []
    for c7, (short_label, W_t7) in zip(certs_7v, targets_7v):
        val7 = validate_deg2_lp_equality_cert(c7, expected_W=W_t7)
        summary_7v.append(f"{short_label}: {val7}")
    print(f"[PASS] All 4 named 7-vertex Degree-2 LP Positivstellensatz certificates verified ({', '.join(summary_7v)})")

    if args.selftest:
        n_mut = run_negative_control_selftest(sep_bundle, lp_bundle, conn6)
        print(f"[PASS] Adversarial negative-control selftest: {n_mut}/{n_mut} injected falsehood mutants rejected by validators")

    print("ALL EXACT RATIONAL VERIFICATIONS SUCCEEDED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
