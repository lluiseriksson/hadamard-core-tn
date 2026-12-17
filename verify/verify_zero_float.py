#!/usr/bin/env python3
"""
verify_zero_float.py
Self-enforcing zero-float exact arithmetic (int / Fraction) verification suite
for: "Resolution of the Crans-Fallat-Johnson Conjecture and All-Dimension
Structure of the Hadamard Core of Totally Nonnegative Matrices"
Author: Lluis Eriksson (2026)

Every check uses exact arbitrary-precision integers and rational numbers only.
A built-in AST audit enforces (0 float literals, 0 float/numeric-lib imports,
0 float() calls) across this file.
"""

import ast
import sys
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations
from math import gcd

# ==============================================================================
# 0. SELF-ENFORCING AST AUDIT: MUST REPORT AST_AUDIT=(0, 0, 0)
# ==============================================================================
FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "decimal", "cmath", "math.isfinite"}


def run_ast_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    float_lits = 0
    bad_imports = 0
    float_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
    assert (float_lits, bad_imports, float_calls) == (0, 0, 0), (
        f"AST_AUDIT FAILED: ({float_lits}, {bad_imports}, {float_calls})"
    )
    print(f"AST_AUDIT=({float_lits}, {bad_imports}, {float_calls})")


# ==============================================================================
# 1. EXACT POLYNOMIAL & MATRIX ENGINE OVER Z AND Q
# ==============================================================================
def poly_add(p, q):
    res = dict(p)
    for k, v in q.items():
        nv = res.get(k, 0) + v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def poly_sub(p, q):
    res = dict(p)
    for k, v in q.items():
        nv = res.get(k, 0) - v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def poly_mul(p, q):
    res = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            nv = res.get(k, 0) + v1 * v2
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
    return res


def poly_var(nvars, idx):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): 1}


def poly_const(nvars, val):
    if val == 0:
        return {}
    return {tuple([0] * nvars): val}


def poly_mat_mul(A, B, nvars):
    n = len(A)
    C = [[{} for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = {}
            for k in range(n):
                if A[i][k] and B[k][j]:
                    acc = poly_add(acc, poly_mul(A[i][k], B[k][j]))
            C[i][j] = acc
    return C


def det_exact(M):
    """Exact Bareiss / expansion determinant for integer or Fraction square matrix."""
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if n == 3:
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
    # Bareiss fraction-free for n >= 4 (works for int; Fraction uses Gaussian elimination)
    if isinstance(M[0][0], Fraction):
        A = [[M[i][j] for j in range(n)] for i in range(n)]
        det = Fraction(1)
        for k in range(n):
            piv = None
            for i in range(k, n):
                if A[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return Fraction(0)
            if piv != k:
                A[k], A[piv] = A[piv], A[k]
                det = -det
            det *= A[k][k]
            for i in range(k + 1, n):
                fac = A[i][k] / A[k][k]
                for j in range(k + 1, n):
                    A[i][j] -= fac * A[k][j]
        return det
    # Exact Laplace expansion along row 0 for small int matrices (n <= 5)
    total = 0
    for c in range(n):
        v = M[0][c]
        if v == 0:
            continue
        sub = [[M[r][j] for j in range(n) if j != c] for r in range(1, n)]
        cof = det_exact(sub)
        total += v * cof if (c % 2 == 0) else -v * cof
    return total


def submatrix(M, rows, cols):
    return [[M[r][c] for c in cols] for r in rows]


def hadamard(A, B):
    return [[A[i][j] * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def transpose(M):
    return [[M[j][i] for j in range(len(M))] for i in range(len(M[0]))]


def is_tn_exact(M):
    r, c = len(M), len(M[0])
    for k in range(1, min(r, c) + 1):
        for rows in combinations(range(r), k):
            for cols in combinations(range(c), k):
                if det_exact(submatrix(M, rows, cols)) < 0:
                    return False
    return True


def is_zero_one_minors(M):
    r, c = len(M), len(M[0])
    for k in range(1, min(r, c) + 1):
        for rows in combinations(range(r), k):
            for cols in combinations(range(c), k):
                d = det_exact(submatrix(M, rows, cols))
                if d not in (0, 1):
                    return False
    return True


def perm_sign(p):
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return -1 if (inv % 2) else 1


# ==============================================================================
# 2. MASTER CERTIFICATES (LOCKED DIGIT-FOR-DIGIT WITH LEAN 4 AND PAPER APPENDIX)
# ==============================================================================
BASIS_MATS = [[[1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1]], [[1, 1, 0, 0], [1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1]], [[1, 0, 0, 0], [1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1]], [[1, 1, 1, 0], [1, 1, 1, 0], [0, 1, 1, 0], [0, 1, 1, 1]], [[1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1]], [[1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1]], [[1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1]], [[1, 1, 0, 0], [1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1]], [[1, 0, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1]], [[1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1], [0, 0, 1, 1]], [[1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1]], [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1]], [[1, 0, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1]], [[1, 1, 1, 0], [1, 1, 1, 0], [0, 1, 1, 1], [0, 1, 1, 1]], [[1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1]], [[1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1]], [[1, 0, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]], [[1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1], [0, 1, 1, 1]], [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1]], [[1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]], [[1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]], [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]]

CONIC_DECOMPS = [(0, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[0, 1]]), (1, [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[1, 1]]), (2, [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[2, 1]]), (3, [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 1]]), (4, [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[4, 1]]), (5, [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[5, 1]]), (6, [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[6, 1]]), (7, [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[7, 1]]), (8, [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[8, 1]]), (9, [1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [[9, 1]]), (10, [1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[10, 1]]), (11, [1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0], [[11, 1]]), (12, [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[12, 1]]), (13, [1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[13, 1]]), (14, [1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[14, 1]]), (15, [1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [[15, 1]]), (16, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[16, 1]]), (17, [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [[17, 1]]), (18, [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0], [[18, 1]]), (19, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[19, 1]]), (20, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [[20, 1]]), (21, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [[21, 1]]), (22, [2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[2, 1], [5, 1]]), (24, [2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[6, 1], [16, 1]]), (25, [2, 2, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [[7, 1], [17, 1]]), (26, [2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [[7, 1], [19, 1]]), (28, [2, 2, 2, 0, 2, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0], [[8, 1], [11, 1]]), (29, [2, 2, 2, 2, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [[12, 1], [15, 1]]), (30, [2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0], [[16, 1], [18, 1]]), (31, [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [[16, 1], [20, 1]]), (32, [2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1], [[17, 1], [21, 1]]), (33, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [[19, 1], [21, 1]]), (34, [3, 3, 3, 2, 3, 2, 2, 2, 2, 0, 2, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0], [[10, 1], [16, 1], [18, 1]]), (35, [3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [[13, 1], [16, 1], [20, 1]]), (36, [3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [[16, 2], [21, 1]]), (37, [3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [[16, 1], [21, 2]]), (39, [4, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1], [[16, 2], [17, 1], [21, 1]]), (40, [4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [[16, 2], [19, 1], [21, 1]]), (41, [6, 6, 5, 5, 5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1], [[7, 1], [16, 2], [17, 1], [19, 1], [21, 1]])]

WITNESSES = {'W_V1': [[15, 9, 3, 0], [9, 25, 18, 3], [0, 20, 46, 24], [0, 2, 47, 37]], 'W_V3': [[1, 1, 1, 0], [1, 2, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2]], 'W_V5': [[0, 1, 1, 1], [0, 1, 2, 2], [0, 0, 1, 1], [0, 0, 0, 0]], 'W_V6': [[0, 1, 1, 0], [0, 1, 2, 1], [0, 1, 2, 1], [0, 0, 0, 0]]}

V1 = [[1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1]]
V2 = [[1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
V3 = [[1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1]]
V4 = [[1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1]]
V5 = [[1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
V6 = [[1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1], [0, 0, 1, 1]]
W3 = [[1, 1, 0], [1, 1, 1], [1, 1, 1]]
T3 = [[1, 1, 0], [1, 1, 1], [0, 1, 1]]

V8 = {
    "V1": V1, "V1T": transpose(V1),
    "V3": V3, "V3T": transpose(V3),
    "V5": V5, "V5T": transpose(V5),
    "V6": V6, "V6T": transpose(V6),
}


# ==============================================================================
# 3. THEOREM 1 VERIFICATION: ALL 170 MONOMIALS, 42 VECTORS, 39 CONIC + E1/E2/E3
# ==============================================================================
def verify_theorem1():
    # 3a. Expand B_4(l1..l6, u1..u6) = L(l1..l6) * U(u1..u6) symbolically in Z[l1..l6, u1..u6]
    nvars = 12
    L = [[poly_const(nvars, 1 if i == j else 0) for j in range(4)] for i in range(4)]
    idx = 0
    for k in range(1, 4):
        for i in range(3, k - 1, -1):
            E = [[poly_const(nvars, 1 if r == c else 0) for c in range(4)] for r in range(4)]
            E[i][i - 1] = poly_var(nvars, idx)
            L = poly_mat_mul(L, E, nvars)
            idx += 1
    U = [[poly_const(nvars, 1 if i == j else 0) for j in range(4)] for i in range(4)]
    idx = 6
    for k in range(3, 0, -1):
        for i in range(k, 4):
            E = [[poly_const(nvars, 1 if r == c else 0) for c in range(4)] for r in range(4)]
            E[i - 1][i] = poly_var(nvars, idx)
            U = poly_mat_mul(U, E, nvars)
            idx += 1
    B = poly_mat_mul(L, U, nvars)

    perms4 = list(permutations(range(4)))
    monom_to_vec = {}
    for pi_idx, p in enumerate(perms4):
        prod_p = poly_const(nvars, 1)
        for i in range(4):
            prod_p = poly_mul(prod_p, B[i][p[i]])
        for monom, coeff in prod_p.items():
            if monom not in monom_to_vec:
                monom_to_vec[monom] = [0] * 24
            monom_to_vec[monom][pi_idx] += coeff

    assert len(monom_to_vec) == 170, f"Expected 170 monomials, got {len(monom_to_vec)}"

    norm_vecs = {}
    for monom, vec in monom_to_vec.items():
        g = reduce(gcd, [abs(x) for x in vec if x != 0])
        nv = tuple(x // g for x in vec)
        norm_vecs.setdefault(nv, []).append((monom, g))
    unique_nvs = sorted(norm_vecs.keys())
    assert len(unique_nvs) == 42, f"Expected 42 normalized vectors, got {len(unique_nvs)}"

    # 3b. Verify all 22 basis matrices are 0-1 TN_4 with {0,1} minors
    assert len(BASIS_MATS) == 22
    basis_pvs = []
    for M in BASIS_MATS:
        assert is_zero_one_minors(M)
        pv = tuple(1 if all(M[i][p[i]] == 1 for i in range(4)) else 0 for p in perms4)
        basis_pvs.append(pv)
    assert len(set(basis_pvs)) == 22

    # 3c. Verify all 39 exact positive-integer conic decompositions
    assert len(CONIC_DECOMPS) == 39
    conic_idxs = set()
    for nv_idx, nv_list, terms in CONIC_DECOMPS:
        assert tuple(nv_list) == unique_nvs[nv_idx]
        conic_idxs.add(nv_idx)
        assert all(w > 0 for _, w in terms)
        for r in range(24):
            assert sum(w * basis_pvs[j][r] for j, w in terms) == nv_list[r]

    # 3d. Verify the 3 remaining normalized vectors match E1, E2, E3 EXACTLY in Z[a11..a44],
    # plus exact linear cone-separation certificates and the 4 exceptional monomials!
    rem_idxs = sorted(set(range(42)) - conic_idxs)
    assert rem_idxs == [23, 27, 38], f"Unexpected remaining indices: {rem_idxs}"

    # Linear separation: every basis support vector satisfies v[4231] <= v[3412] and v[3412] <= v[3421] + v[4312]
    idx_4231 = perms4.index((3, 1, 2, 0))
    idx_3412 = perms4.index((2, 3, 0, 1))
    idx_3421 = perms4.index((2, 3, 1, 0))
    idx_4312 = perms4.index((3, 2, 0, 1))
    for pv in basis_pvs:
        assert pv[idx_4231] <= pv[idx_3412]
        assert pv[idx_3412] <= pv[idx_3421] + pv[idx_4312]
    assert unique_nvs[27][idx_4231] > unique_nvs[27][idx_3412]
    assert unique_nvs[38][idx_4231] > unique_nvs[38][idx_3412]
    assert unique_nvs[23][idx_3412] > unique_nvs[23][idx_3421] + unique_nvs[23][idx_4312]

    # Verify the exact 4 exceptional monomials in (l1..l6, u1..u6)
    exc_monoms = {r: [m for m, _ in norm_vecs[unique_nvs[r]]] for r in rem_idxs}
    assert exc_monoms[23] == [(0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0)]
    assert sorted(exc_monoms[27]) == [
        (1, 1, 2, 0, 0, 0, 0, 0, 0, 2, 1, 1),
        (1, 1, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1),
    ]
    assert exc_monoms[38] == [(1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1)]

    def poly_A_from_nv(nv):
        res = {}
        for r, p in enumerate(perms4):
            c = perm_sign(p) * nv[r]
            if c == 0:
                continue
            e = [0] * 16
            for i in range(4):
                e[4 * i + p[i]] = 1
            res[tuple(e)] = res.get(tuple(e), 0) + c
        return {k: v for k, v in res.items() if v != 0}

    a = [[poly_var(16, 4 * i + j) for j in range(4)] for i in range(4)]

    def pdet2(r0, r1, c0, c1):
        return poly_sub(poly_mul(a[r0][c0], a[r1][c1]), poly_mul(a[r0][c1], a[r1][c0]))

    def pdet3(rs, cs):
        t0 = poly_mul(a[rs[0]][cs[0]], pdet2(rs[1], rs[2], cs[1], cs[2]))
        t1 = poly_mul(a[rs[0]][cs[1]], pdet2(rs[1], rs[2], cs[0], cs[2]))
        t2 = poly_mul(a[rs[0]][cs[2]], pdet2(rs[1], rs[2], cs[0], cs[1]))
        return poly_add(poly_sub(t0, t1), t2)

    pdet4 = poly_sub(
        poly_add(
            poly_sub(
                poly_mul(a[0][0], pdet3([1, 2, 3], [1, 2, 3])),
                poly_mul(a[0][1], pdet3([1, 2, 3], [0, 2, 3])),
            ),
            poly_mul(a[0][2], pdet3([1, 2, 3], [0, 1, 3])),
        ),
        poly_mul(a[0][3], pdet3([1, 2, 3], [0, 1, 2])),
    )

    E1_expr = poly_sub(
        poly_add(pdet4, poly_mul(pdet2(0, 1, 0, 1), pdet2(2, 3, 2, 3))),
        poly_mul(pdet2(0, 1, 2, 3), pdet2(2, 3, 0, 1)),
    )
    E2_expr = poly_add(
        poly_add(E1_expr, poly_mul(a[0][0], pdet3([1, 2, 3], [1, 2, 3]))),
        poly_mul(poly_mul(a[0][0], a[1][1]), pdet2(2, 3, 2, 3)),
    )
    E3_expr = poly_add(
        poly_add(
            poly_mul(a[0][0], pdet3([1, 2, 3], [1, 2, 3])),
            poly_mul(a[3][3], pdet3([0, 1, 2], [0, 1, 2])),
        ),
        poly_mul(pdet2(0, 3, 1, 2), pdet2(1, 2, 0, 3)),
    )

    assert poly_A_from_nv(unique_nvs[27]) == E1_expr
    assert poly_A_from_nv(unique_nvs[38]) == E2_expr
    assert poly_A_from_nv(unique_nvs[23]) == E3_expr

    # 3e. Verify all 32 3x3 (W3, W3T) tests are covered by V8
    W3T = transpose(W3)
    for r in combinations(range(4), 3):
        for c in combinations(range(4), 3):
            assert any(submatrix(M, r, c) == W3 for M in V8.values())
            assert any(submatrix(M, r, c) == W3T for M in V8.values())

    # 3f. Verify all 4 irredundancy witnesses and global lower bound |T| >= 8 over ALL 65,536 binary 4x4 matrices!
    tn4_pos_per = generate_01_tn(4)
    assert len(tn4_pos_per) == 160
    # Exhaustive unrestricted enumeration over all 2^16 = 65,536 binary 4x4 matrices!
    tn4_all = []
    for mask in range(65536):
        M = [[(mask >> (4 * i + j)) & 1 for j in range(4)] for i in range(4)]
        if is_tn_exact(M):
            tn4_all.append(M)
    assert len(tn4_all) == 2011, f"Expected 2011 binary TN_4 matrices, got {len(tn4_all)}"

    fail_sets_pos = {}
    fail_sets_all = {}
    for name, target in [("W_V1", "V1"), ("W_V3", "V3"), ("W_V5", "V5"), ("W_V6", "V6")]:
        W = WITNESSES[name]
        assert is_tn_exact(W)
        for k, M in V8.items():
            ok = is_tn_exact(hadamard(W, M))
            if k == target:
                assert not ok, f"{name} should fail {target}"
            else:
                assert ok, f"{name} should pass {k}"
        fpos = {tuple(tuple(row) for row in M) for M in tn4_pos_per if not is_tn_exact(hadamard(W, M))}
        fall = {tuple(tuple(row) for row in M) for M in tn4_all if not is_tn_exact(hadamard(W, M))}
        fail_sets_pos[target] = fpos
        fail_sets_pos[target + "T"] = {tuple(tuple(row) for row in transpose(M)) for M in fpos}
        fail_sets_all[target] = fall
        fail_sets_all[target + "T"] = {tuple(tuple(row) for row in transpose(M)) for M in fall}
    assert [len(fail_sets_pos[k]) for k in ("V1", "V3", "V5", "V6")] == [1, 1, 4, 4]
    assert [len(fail_sets_all[k]) for k in ("V1", "V3", "V5", "V6")] == [1, 1, 9, 9]
    keys8 = list(fail_sets_all.keys())
    for i in range(len(keys8)):
        for j in range(i + 1, len(keys8)):
            assert fail_sets_all[keys8[i]].isdisjoint(fail_sets_all[keys8[j]]), (
                f"Overlap between {keys8[i]} and {keys8[j]}"
            )
    assert det_exact(hadamard(WITNESSES["W_V1"], V1)) == -18084
    assert det_exact(hadamard(WITNESSES["W_V3"], V3)) == -2
    print("THEOREM_1_PASS: 170 monomials, 42 classes (39 Z-conic + E1/E2/E3 with separation certs), 22 basis, 2011 binary TN_4, |T|>=8 certified.")


# ==============================================================================
# 4. THEOREM 2 VERIFICATION: T3-AVOIDANCE & (0, 1)-TU FOR n = 3, 4, 5
# ==============================================================================
def gen_nondec(length, lo, hi):
    if length == 0:
        yield ()
        return
    for v in range(lo, hi + 1):
        for rest in gen_nondec(length - 1, v, hi):
            yield (v,) + rest


def has_T3_submatrix(M):
    n = len(M)
    for r in combinations(range(n), 3):
        for c in combinations(range(n), 3):
            if submatrix(M, r, c) == T3:
                return True
    return False


def generate_01_tn(n):
    mats = []
    for Ls in gen_nondec(n, 0, n - 1):
        if any(Ls[i] > i for i in range(n)):
            continue
        for Rs in gen_nondec(n, 0, n - 1):
            if any(Rs[i] < i for i in range(n)):
                continue
            M = [[1 if Ls[i] <= j <= Rs[i] else 0 for j in range(n)] for i in range(n)]
            if is_tn_exact(M):
                mats.append(M)
    return mats


def verify_theorem2():
    assert det_exact(T3) == -1
    expected_counts = {3: (24, 25), 4: (160, 196), 5: (1096, 1764)}
    for n, (exp_tn, exp_stair) in expected_counts.items():
        stair_cnt = 0
        tn_cnt = 0
        for Ls in gen_nondec(n, 0, n - 1):
            if any(Ls[i] > i for i in range(n)):
                continue
            for Rs in gen_nondec(n, 0, n - 1):
                if any(Rs[i] < i for i in range(n)):
                    continue
                stair_cnt += 1
                M = [[1 if Ls[i] <= j <= Rs[i] else 0 for j in range(n)] for i in range(n)]
                avoids_T3 = not has_T3_submatrix(M)
                tn_ok = is_tn_exact(M)
                assert avoids_T3 == tn_ok, f"Mismatch at n={n}: M={M}"
                if tn_ok:
                    tn_cnt += 1
                    assert is_zero_one_minors(M), f"Non-{{0,1}} minor at n={n}: M={M}"
        assert (tn_cnt, stair_cnt) == (exp_tn, exp_stair), (
            f"n={n}: got ({tn_cnt}, {stair_cnt}), expected ({exp_tn}, {exp_stair})"
        )
    print("THEOREM_2_PASS: T3-avoidance <=> TN and {0,1}-minors verified exhaustively for n=3 (24/25), n=4 (160/196), n=5 (1096/1764).")


# ==============================================================================
# 5. THEOREM 3 VERIFICATION: EXACT Q-CHECK OF SPECTRAL PARITY & SIGN-TP FACTORS
# ==============================================================================
def inv_triangular_exact(T, lower=True):
    n = len(T)
    inv = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for col in range(n):
        if lower:
            for row in range(col, n):
                s = Fraction(1) if row == col else Fraction(0)
                for k in range(col, row):
                    s -= T[row][k] * inv[k][col]
                inv[row][col] = s / T[row][row]
        else:
            for row in range(col, -1, -1):
                s = Fraction(1) if row == col else Fraction(0)
                for k in range(row + 1, col + 1):
                    s -= T[row][k] * inv[k][col]
                inv[row][col] = s / T[row][row]
    return inv


def mat_mul_Q(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def verify_theorem3():
    # Exact rational verification of Theorem 3 factorization for (n, a, b) = (5, 2, 3), (6, 2, 4), (6, 3, 4)
    for (n, a, b) in [(5, 2, 3), (6, 2, 4), (6, 3, 4)]:
        # Construct exact positive bidiagonal L, D, U over Q
        L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        step = 1
        for k in range(1, n):
            for i in range(n - 1, k - 1, -1):
                E = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
                E[i][i - 1] = Fraction(step, step + 2)
                L = mat_mul_Q(L, E)
                step += 1
        D = [[Fraction(i + 1, 1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
        U = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        step = 1
        for k in range(n - 1, 0, -1):
            for i in range(k, n):
                E = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
                E[i - 1][i] = Fraction(step, step + 3)
                U = mat_mul_Q(U, E)
                step += 1
        A = mat_mul_Q(mat_mul_Q(L, D), U)
        Linv = inv_triangular_exact(L, lower=True)
        Uinv = inv_triangular_exact(U, lower=False)
        F1 = mat_mul_Q([row[:a] for row in Linv[b:]], [row[:a] for row in L[:a]])
        F2 = mat_mul_Q([row[b:] for row in U[:a]], [row[b:] for row in Uinv[b:]])
        nb = n - b
        # Check (-1)^(b-a-1) S_{n-b} F1 J_a is strictly TP and J_a F2 S_{n-b} is strictly TP!
        sgn = -1 if ((b - a - 1) % 2) else 1
        F1_tilde = [[Fraction(sgn * ((-1) ** i)) * F1[i][a - 1 - j] for j in range(a)] for i in range(nb)]
        F2_tilde = [[Fraction((-1) ** j) * F2[a - 1 - i][j] for j in range(nb)] for i in range(a)]
        for Mcheck in (F1_tilde, F2_tilde):
            rm, cm = len(Mcheck), len(Mcheck[0])
            for sz in range(1, min(rm, cm) + 1):
                for rs in combinations(range(rm), sz):
                    for cs in combinations(range(cm), sz):
                        assert det_exact(submatrix(Mcheck, rs, cs)) > 0
        # Verify exact determinant identity det(A o B_{a,b}(s)) == det(A) * det(I - (1-s) X) at s = 1/3!
        D3inv = [[Fraction(1) / D[b + i][b + i] if i == j else Fraction(0) for j in range(nb)] for i in range(nb)]
        D1 = [[D[i][i] if i == j else Fraction(0) for j in range(a)] for i in range(a)]
        X = mat_mul_Q(mat_mul_Q(D3inv, F1), mat_mul_Q(D1, F2))
        s = Fraction(1, 3)
        Bs = [[s if (i < a and j >= b) else Fraction(1) for j in range(n)] for i in range(n)]
        lhs = det_exact(hadamard(A, Bs))
        ImX = [[(Fraction(1) if i == j else Fraction(0)) - (1 - s) * X[i][j] for j in range(nb)] for i in range(nb)]
        rhs = det_exact(A) * det_exact(ImX)
        assert lhs == rhs
    # Also verify exact Vandermonde TP_4 separation showing single-corner tests do not suffice for rank-2 multipliers
    A_vand = [[2 ** (i * j) for j in range(4)] for i in range(4)]
    for sz in range(1, 5):
        for rs in combinations(range(4), sz):
            for cs in combinations(range(4), sz):
                assert det_exact(submatrix(A_vand, rs, cs)) > 0
    assert det_exact(A_vand) == 1008
    for a0 in (1, 2, 3):
        for b0 in (1, 2, 3):
            Vne = [[0 if (i < a0 and j >= b0) else 1 for j in range(4)] for i in range(4)]
            assert is_tn_exact(hadamard(A_vand, Vne))
            assert is_tn_exact(hadamard(A_vand, transpose(Vne)))
    assert det_exact(hadamard(A_vand, V3)) == -512
    x_v, y_v = [0, 4, 4, 16], [0, 0, 1, 1]
    B_pos = [[1 + x_v[i] * y_v[j] for j in range(4)] for i in range(4)]
    assert is_tn_exact(B_pos)
    assert det_exact(hadamard(A_vand, B_pos)) == -7248
    print("THEOREM_3_PASS: Exact Q verification of sign-TP factors, Sylvester LDU identity, and Vandermonde single-corner vs rank-2 separation.")


# ==============================================================================
# 6. THEOREM 4 VERIFICATION: G3(q), G4(q) EXACT ROOTS & q_dom RIGOROUS TAIL BOUND
# ==============================================================================
def G_mat_Q(n, q):
    return [[q ** ((i - j) ** 2) for j in range(n)] for i in range(n)]


def verify_theorem4():
    # 6a. Exact polynomial evaluations for q_3* in (7861513/10^7, 7861514/10^7)
    q3_lo = Fraction(7861513, 10000000)
    q3_hi = Fraction(7861514, 10000000)
    assert q3_lo ** 4 + q3_lo ** 2 - 1 < 0 < q3_hi ** 4 + q3_hi ** 2 - 1
    assert det_exact(hadamard(G_mat_Q(3, q3_lo), W3)) > 0
    assert det_exact(hadamard(G_mat_Q(3, q3_hi), W3)) < 0

    # 6b. Exact polynomial evaluations for q_4_hat in (6823278/10^7, 6823279/10^7)
    q4_lo = Fraction(6823278, 10000000)
    q4_hi = Fraction(6823279, 10000000)
    assert q4_lo ** 3 + q4_lo - 1 < 0 < q4_hi ** 3 + q4_hi - 1
    t_cap = Fraction(466, 1000)
    assert q4_hi ** 2 < t_cap
    assert 1 - 2 * t_cap - t_cap ** 2 + t_cap ** 3 + t_cap ** 4 + t_cap ** 5 == Fraction(21170459740576, 10 ** 15) > 0
    assert 1 - t_cap - t_cap ** 2 - t_cap ** 3 == Fraction(215649304, 10 ** 9) > 0
    # Check ALL 8 minimal test matrices pass at q4_lo, and V3 fails at q4_hi!
    G4_lo = G_mat_Q(4, q4_lo)
    G4_hi = G_mat_Q(4, q4_hi)
    for name, M in V8.items():
        MQ = [[Fraction(x) for x in row] for row in M]
        assert is_tn_exact(hadamard(G4_lo, MQ)), f"G4(q4_lo) failed {name}"
    assert det_exact(hadamard(G4_hi, [[Fraction(x) for x in row] for row in V3])) < 0

    # 6c. Rigorous exact rational enclosure of q_dom (theta_3(0, q_dom) = 2):
    # Tail bound: for 0 < q < 1 and M >= 1, sum_{m >= M} q^(m^2) <= q^(M^2) / (1 - q^(2M+1))
    # since (M+k)^2 >= M^2 + k*(2M+1) for all k >= 0!
    q_lo = Fraction(455933, 1000000)
    q_hi = Fraction(455934, 1000000)
    M_cut = 5
    y_lo = q_lo ** (2 * M_cut + 1)
    assert 0 < y_lo < 1, "Geometric ratio |y| < 1 violated"
    partial_lo = sum(q_lo ** (m * m) for m in range(1, M_cut))
    tail_upper_lo = (q_lo ** (M_cut * M_cut)) / (1 - y_lo)
    assert 2 * (partial_lo + tail_upper_lo) < 1, "Lower bound q_lo failed"

    partial_hi = sum(q_hi ** (m * m) for m in range(1, M_cut))
    assert 2 * partial_hi > 1, "Upper bound q_hi failed"
    print("THEOREM_4_PASS: Exact Q enclosures certified for q_3*, q_4*, and q_dom (with geometric tail |y|<1).")


if __name__ == "__main__":
    run_ast_audit(__file__)
    verify_theorem1()
    verify_theorem2()
    verify_theorem3()
    verify_theorem4()
    print("ZERO_FLOAT_ALL_PASS")
