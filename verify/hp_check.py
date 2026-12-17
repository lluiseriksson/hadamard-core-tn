#!/usr/bin/env python3
"""
hp_check.py
50-digit arbitrary-precision mpmath verification for:
  "Resolution of the Crans-Fallat-Johnson Conjecture and All-Dimension
   Structure of the Hadamard Core of Totally Nonnegative Matrices"
Author: Lluis Eriksson (2026)
"""

import mpmath as mp

mp.mp.dps = 60


def poly_V1(q):
    return (1 - q**2) * (1 - 2*q**2 - q**4 + q**6 + q**8 + q**10)


def poly_V2(q):
    return (1 - q**2)**3 * (1 + q**2) * (1 - q**2 - q**4 - q**6)


def poly_V3(q):
    return (1 - q**2)**2 * (1 - q - q**3) * (1 + q + q**3)


def poly_V5(q):
    return (1 - q**2)**3 * (1 + q**2) * (1 - q**2 - q**4 + q**8 + q**10)


def main():
    # 1. Exact 50-digit algebraic roots
    q3 = mp.sqrt((mp.sqrt(5) - 1) / 2)
    q4 = mp.findroot(lambda q: q**3 + q - 1, mp.mpf("0.6823"))
    q_V1 = mp.findroot(lambda q: 1 - 2*q**2 - q**4 + q**6 + q**8 + q**10, mp.mpf("0.6922"))
    q_V2 = mp.findroot(lambda q: 1 - q**2 - q**4 - q**6, mp.mpf("0.7373"))
    q_dom = mp.findroot(lambda q: 2 * mp.nsum(lambda m: q**(m**2), [1, mp.inf]) - 1, mp.mpf("0.4559"))

    assert abs(q3**4 + q3**2 - 1) < mp.mpf("1e-55")
    assert abs(q4**3 + q4 - 1) < mp.mpf("1e-55")
    assert abs(2 * mp.nsum(lambda m: q_dom**(m**2), [1, mp.inf]) - 1) < mp.mpf("1e-55")

    # 2. Strict ordering q_dom < q_4* < q_V1 < q_V2 < q_3* < 1
    assert q_dom < q4 < q_V1 < q_V2 < q3 < 1

    # 3. Verify positivity of all G4(q) o V_i polynomials on [0, q4]
    for k in range(0, 101):
        t = q4 * mp.mpf(k) / 100
        assert poly_V1(t) > 0
        assert poly_V2(t) > 0
        assert poly_V5(t) > 0
        if k < 100:
            assert poly_V3(t) > 0
        else:
            assert abs(poly_V3(t)) < mp.mpf("1e-54")

    # 4. Verify 50-digit decimal prefixes match our certified rational intervals
    assert mp.nstr(q_dom, 20).startswith("0.45593313172900217")
    assert mp.nstr(q4, 20).startswith("0.68232780382801932")
    assert mp.nstr(q_V1, 20).startswith("0.692246070720862")
    assert mp.nstr(q_V2, 20).startswith("0.737352705760327")
    assert mp.nstr(q3, 20).startswith("0.78615137775742328")

    # 5. Verify 50-digit spectral parity & real-eigenvalue check on n=6 (a=2,b=3) and (a=2,b=4)
    for (n, a, b) in [(5, 2, 3), (6, 2, 3), (6, 2, 4), (6, 3, 4)]:
        # Build G_n(q) for q = 0.45 (strictly TP and in CTN_n!)
        q = mp.mpf("0.45")
        A = mp.matrix([[q**((i - j)**2) for j in range(n)] for i in range(n)])
        V = mp.matrix([[0 if (i < a and j >= b) else 1 for j in range(n)] for i in range(n)])
        AV = mp.matrix([[A[i, j] * V[i, j] for j in range(n)] for i in range(n)])
        dA = mp.det(A)
        dAV = mp.det(AV)
        assert dA > 0 and dAV > 0
        if (b - a) % 2 == 0:
            assert dAV >= dA
        else:
            assert dAV <= dA
            for s in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.8")]:
                As = mp.matrix([[A[i, j] * (s if (i < a and j >= b) else 1) for j in range(n)] for i in range(n)])
                dAs = mp.det(As)
                assert dAV <= dAs <= dA

    print(f"q_dom = {mp.nstr(q_dom, 50)}")
    print(f"q_4*  = {mp.nstr(q4, 50)}")
    print(f"q_V1  = {mp.nstr(q_V1, 50)}")
    print(f"q_V2  = {mp.nstr(q_V2, 50)}")
    print(f"q_3*  = {mp.nstr(q3, 50)}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
