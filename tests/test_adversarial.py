"""
test_adversarial.py
Pytest suite with adversarial negative controls for:
  "Resolution of the Crans-Fallat-Johnson Conjecture and All-Dimension
   Structure of the Hadamard Core of Totally Nonnegative Matrices"
Author: Lluis Eriksson (2026)
"""

from fractions import Fraction
import os
import sys
import pytest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "verify"))
import verify_zero_float as vzf


def test_zero_float_ast_audit():
    vzf.run_ast_audit(vzf.__file__)


def test_theorem1_full_certification():
    vzf.verify_theorem1()


def test_theorem2_full_certification():
    vzf.verify_theorem2()


def test_theorem3_exact_Q_certification():
    vzf.verify_theorem3()


def test_theorem4_exact_Q_certification():
    vzf.verify_theorem4()


@pytest.mark.parametrize("dropped", ["V1", "V1T", "V3", "V3T", "V5", "V5T", "V6", "V6T"])
def test_adversarial_dropping_any_of_8_breaks_sufficiency(dropped):
    """Negative control: removing ANY single matrix from V8 admits a TN_4 matrix
    passing all 7 remaining tests while failing membership in CTN_4."""
    base = dropped[:-1] if dropped.endswith("T") else dropped
    W = vzf.WITNESSES["W_" + base]
    if dropped.endswith("T"):
        W = vzf.transpose(W)
    assert vzf.is_tn_exact(W)
    for name, M in vzf.V8.items():
        ok = vzf.is_tn_exact(vzf.hadamard(W, M))
        if name == dropped:
            assert not ok
        else:
            assert ok


def test_adversarial_V2_and_V4_are_redundant():
    """Verify V2 and V4 are strictly implied by V8 on all 4 witnesses."""
    for name, W in vzf.WITNESSES.items():
        # Every witness failing V1/V3/V5/V6 still passes V2, V2T, V4, V4T!
        for red in (vzf.V2, vzf.transpose(vzf.V2), vzf.V4, vzf.transpose(vzf.V4)):
            assert vzf.is_tn_exact(vzf.hadamard(W, red))


def test_adversarial_T3_breaks_TN():
    """Negative control: T3 is a main-diagonal staircase 0-1 matrix with det = -1."""
    assert vzf.det_exact(vzf.T3) == -1
    assert not vzf.is_tn_exact(vzf.T3)


def test_adversarial_non_TN_matrix_violates_E1():
    """Negative control: E1(A) >= 0 fails on non-TN matrices."""
    A_bad = [[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0]]
    # A_bad is nonnegative but not TN (det A[12,12] = -1)
    assert not vzf.is_tn_exact(A_bad)
    # Construct explicit non-TN matrix with E1 < 0:
    # A = [[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]] -> det=1, d12*d34=0, d12_34*d34_12=1 -> E1=0;
    # scale top-right and bottom-left blocks so d12_34*d34_12 > det + d12*d34:
    A_neg = [[1, 0, 2, 0], [0, 1, 0, 2], [2, 0, 1, 0], [0, 2, 0, 1]]
    assert not vzf.is_tn_exact(A_neg)
    d4 = vzf.det_exact(A_neg)
    d12 = vzf.det_exact(vzf.submatrix(A_neg, [0, 1], [0, 1]))
    d34 = vzf.det_exact(vzf.submatrix(A_neg, [2, 3], [2, 3]))
    d12_34 = vzf.det_exact(vzf.submatrix(A_neg, [0, 1], [2, 3]))
    d34_12 = vzf.det_exact(vzf.submatrix(A_neg, [2, 3], [0, 1]))
    E1_val = d4 + d12 * d34 - d12_34 * d34_12
    assert E1_val == -6 < 0


def test_adversarial_G4_above_q4_star_leaves_CTN4():
    """Negative control: for q = 6823279/10^7 > q_4*, G_4(q) o V_3 has negative det."""
    q_above = Fraction(6823279, 10000000)
    G4 = vzf.G_mat_Q(4, q_above)
    V3Q = [[Fraction(x) for x in row] for row in vzf.V3]
    assert vzf.det_exact(vzf.hadamard(G4, V3Q)) < 0


def test_adversarial_G3_above_q3_star_leaves_CTN3():
    """Negative control: for q = 7861514/10^7 > q_3*, G_3(q) o W_3 has negative det."""
    q_above = Fraction(7861514, 10000000)
    G3 = vzf.G_mat_Q(3, q_above)
    W3Q = [[Fraction(x) for x in row] for row in vzf.W3]
    assert vzf.det_exact(vzf.hadamard(G3, W3Q)) < 0


def test_adversarial_rank2_odd_gap_without_01_hypothesis():
    """Negative control for Theorem 3: a TP_5 matrix failing A o V_{2,3} in TN_5 can have
    det(A o V_{2,3}) > 0 yet det(A o B_{2,3}(s)) < 0 for s in (0, 1) (lambda_1 > lambda_2 > 1)."""
    # Build all-ones bidiagonal L, U with D = diag(104, 104, 1, 1, 1)
    n = 5
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            E = [[Fraction(1 if r == c else 0) for c in range(n)] for r in range(n)]
            E[i][i - 1] = Fraction(1)
            L = vzf.mat_mul_Q(L, E)
    U = vzf.transpose(L)
    D = [[Fraction(104 if i < 2 else 1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    A = vzf.mat_mul_Q(vzf.mat_mul_Q(L, D), U)
    V23 = [[Fraction(0 if (i < 2 and j >= 3) else 1) for j in range(n)] for i in range(n)]
    assert vzf.det_exact(vzf.hadamard(A, V23)) > 0
    assert not vzf.is_tn_exact(vzf.hadamard(A, V23))
    s_bad = Fraction(999, 1000)
    B_bad = [[s_bad if (i < 2 and j >= 3) else Fraction(1) for j in range(n)] for i in range(n)]
    assert vzf.det_exact(vzf.hadamard(A, B_bad)) < 0


def test_adversarial_single_corner_does_not_suffice_for_rank2():
    """Negative control for Remark on single-corner vs full rank-two Hadamard core:
    A = (2^{(i-1)(j-1)}) in TP_4 passes all 18 single-corner tests yet fails rank-2 V_3 and B=(1+x_i y_j)."""
    A_vand = [[2 ** (i * j) for j in range(4)] for i in range(4)]
    assert vzf.det_exact(A_vand) == 1008
    for a0 in (1, 2, 3):
        for b0 in (1, 2, 3):
            Vne = [[0 if (i < a0 and j >= b0) else 1 for j in range(4)] for i in range(4)]
            assert vzf.is_tn_exact(vzf.hadamard(A_vand, Vne))
            assert vzf.is_tn_exact(vzf.hadamard(A_vand, vzf.transpose(Vne)))
    assert vzf.det_exact(vzf.hadamard(A_vand, vzf.V3)) == -512
    x_v, y_v = [0, 4, 4, 16], [0, 0, 1, 1]
    B_pos = [[1 + x_v[i] * y_v[j] for j in range(4)] for i in range(4)]
    assert vzf.is_tn_exact(B_pos)
    assert vzf.det_exact(vzf.hadamard(A_vand, B_pos)) == -7248
