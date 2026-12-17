# Resolution of the Crans-Fallat-Johnson Conjecture and All-Dimension Structure of the Hadamard Core of Totally Nonnegative Matrices

**Author:** Lluis Eriksson (2026)  
**License:** MIT (`LICENSE`)

## Overview

This repository accompanies the paper *"Resolution of the Crans-Fallat-Johnson Conjecture and All-Dimension Structure of the Hadamard Core of Totally Nonnegative Matrices"* and provides an independent, multi-layer verification artifact covering:

1. **Theorem 1 (Resolution of Crans-Fallat-Johnson Conjecture 6.1 & Exact Minimum-Cardinality Characterization of $\mathcal{C}\mathrm{TN}_{m,n}$ for $\min\{m,n\} \le 4$):**
   Complete symbolic bidiagonal expansion of $\det(A \circ B_4(l,u))$ into 170 monomials and 42 normalized permutation-multiplicity classes (39 exact positive-integer conic decompositions over the 22 distinct permutation-support classes of 0-1 $\mathrm{TN}_4$ matrices plus 3 exact polynomial identities $E_1, E_2, E_3 \ge 0$ on $\mathrm{TN}_4$), sharpening the 6-pair (12-matrix) conjectured test family of Crans, Fallat, and Johnson (2001) to the exact minimum-cardinality 8-matrix test set $\{V_1, V_3, V_5, V_6, V_1^T, V_3^T, V_5^T, V_6^T\}$ with explicit integer irredundancy witnesses and a proof that every 0-1 $\mathrm{TN}_4$ test set has cardinality at least $8$.
2. **Theorem 2 (All-Dimension Single-Forbidden-Submatrix and Total-Unimodularity Classification of 0-1 TN Matrices):**
   Exhaustive exact certification for $n = 3$ ($24/25$), $n = 4$ ($160/196$), and $n = 5$ ($1096/1764$) that a 0-1 matrix with positive permanent is totally nonnegative if and only if it is a main-diagonal Ferrers-band matrix avoiding the single $3 \times 3$ submatrix $T_3$, and every minor lies in $\{0, 1\}$.
3. **Theorem 3 (All-Dimension Spectral Parity Law and Rank-Two Hadamard Core Characterization):**
   Exact $\mathbb{Q}$ verification of the sign-conjugated total positivity of the corner-block perturbation factors $\widetilde{F}_1 = (-1)^{b-a-1} S_{n-b} (L^{-1})_{31} L_{11} J_a$ and $\widetilde{F}_2 = J_a U_{13} U_{33}^{-1} S_{n-b}$ and the Sylvester $LDU$ identity $\det(A \circ B_{a,b}(s)) = \det(A)\det(I_{n-b} - (1-s)X)$ in dimensions $n = 5, 6$, plus 50-digit high-precision checks and an adversarial negative control showing necessity of the full $A \circ V_{a,b} \in \mathrm{TN}_n$ hypothesis.
4. **Theorem 4 (Gaussian/Polya Kernels $G_n(q) = (q^{(i-j)^2})$ in $\mathcal{C}\mathrm{TN}_n$):**
   Exact algebraic polynomial factorizations and rational enclosures for $q_3^* \approx 0.7861513778$ ($q^4 + q^2 - 1 = 0$), $q_4^* \approx 0.6823278038$ ($q^3 + q - 1 = 0$, tight at $V_3$ and $V_3^T$), and the universal all-dimension Jacobi-theta sufficiency threshold $q_{\mathrm{dom}} \approx 0.4559331317$ ($\theta_3(0, q_{\mathrm{dom}}) = 2$).

## Verification Stack

| Layer | File | Purpose | Command |
| :--- | :--- | :--- | :--- |
| Layer 1 | `lean/HadamardCoreTN.lean`, `lean/AuditAxioms.lean` | Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, standard axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$) | `cd lean && lake build && lake env lean AuditAxioms.lean` |
| Layer 2 | `verify/verify_zero_float.py` | Self-enforcing zero-float exact $\mathbb{Z}/\mathbb{Q}$ audit (`AST_AUDIT=(0, 0, 0)`) | `python verify/verify_zero_float.py` |
| Layer 3 | `verify/hp_check.py` | 50-digit `mpmath` high-precision audit (`HP_ALL_PASS`) | `python verify/hp_check.py` |
| Layer 4 | `tests/test_adversarial.py` | 19-test `pytest -v -W error` suite with adversarial negative controls | `pytest -v -W error` |
| Layer 5 | `paper/main.tex`, `paper/main.pdf` | Publication manuscript and complete self-contained certificate Appendix | `python verify/check_tex_parity.py` |

## Honest Paper-to-Lean Scope Mapping

| Paper Result | Lean 4.36.0 Declaration(s) | Scope Certified in Lean 4 |
| :--- | :--- | :--- |
| Theorem 1 (V2/V4/V5 reductions) | `thm_V2_reduction`, `thm_V4_reduction`, `thm_V5_reduction` | Exact universal $\mathbb{Z}$-identities |
| Theorem 1 (Exceptional monomials $E_1, E_2, E_3$) | `thm_E1_LDU_identity`, `thm_E1_LDU_nonneg`, `thm_E2_nonneg`, `thm_E3_nonneg` | Exact 16-variable $LDU$ identity and nonnegativity |
| Theorem 1 (39 conic decompositions & 22 basis matrices) | `thm_all_39_conic_decomps`, `thm_all_22_basis_zero_one_TN4`, `thm_V8_covers_all_32_3x3_tests` | Kernel-checked exact integer decompositions and coverage |
| Theorem 1 (8-matrix irredundancy witnesses) | `thm_witness_V1`, `thm_witness_V3`, `thm_witness_V5`, `thm_witness_V6` | Kernel-checked exact integer witnesses |
| Theorem 2 ($T_3$ obstruction) | `thm_T3_det_neg_one` | Exact determinant $\det(T_3) = -1$ (all-$n$ induction proved in paper) |
| Theorem 4 ($G_3, G_4$ polynomials & enclosures) | `thm_G3_W3_poly`, `thm_G4_V1..V6_poly`, `thm_q3_root_enclosure`, `thm_q4_root_enclosure`, `thm_qdom_lower_bound`, `thm_qdom_upper_bound` | Exact universal $\mathbb{Z}[q]$ identities and rational enclosures |

The continuous/all-dimension arguments (Whitney density of $\mathrm{TP}_4$ in $\mathrm{TN}_4$, all-$n$ induction in Theorem 2, all-$n$ $LDU$/Perron-Frobenius spectral parity proof in Theorem 3, and the all-$n$ Gallai/Gershgorin proof in Theorem 4) are proved analytically in `paper/main.tex`; Lean 4 certifies all finite algebraic identities, conic decompositions, witnesses, and polynomial enclosures using only standard axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$.
