# Resolution of the Crans-Fallat-Johnson Conjecture, Minimal Hadamard-Core Tests, and a Spectral Parity Law for Totally Nonnegative Matrices

**Author:** Lluis Eriksson (2026)  
**License:** MIT (`LICENSE`)

## Overview

This repository accompanies the paper *"Resolution of the Crans-Fallat-Johnson Conjecture, Minimal Hadamard-Core Tests, and a Spectral Parity Law for Totally Nonnegative Matrices"* and provides an independent, multi-layer verification artifact covering:

1. **Theorem 1.1 (Resolution of Crans-Fallat-Johnson Conjecture 6.1 & Exact Minimum-Cardinality Characterization of $\mathcal{C}\mathrm{TN}_{m,n}$ for $\min\{m,n\} \le 4$):**
   Complete symbolic bidiagonal expansion of $\det(A \circ B_4(l,u))$ into $170$ monomials and $42$ normalized permutation-multiplicity classes ($39$ exact positive-integer conic decompositions over the $22$ distinct permutation-support classes of positive-permanent $(0,1)$-$\mathrm{TN}_4$ matrices, plus $3$ exceptional classes with exact linear cone-separation inequalities and exact identities $E_1, E_2, E_3 \ge 0$ on $\mathrm{TN}_4$). Sharpens the $12$-matrix conjectured test family of Crans, Fallat, and Johnson (2001) to the $8$-matrix family $\mathcal{V}_8 = \{V_1, V_3, V_5, V_6, V_1^T, V_3^T, V_5^T, V_6^T\}$, proves redundancy of $V_2, V_4$ (CFJ's $V_1^{\mathrm{CFJ}}, V_3^{\mathrm{CFJ}}$), and establishes via four integer witnesses and exhaustive enumeration of all $65{,}536$ binary $4\times 4$ matrices ($2{,}011$ unrestricted binary $\mathrm{TN}_4$) that every uniform $(0,1)$-$\mathrm{TN}_4$ test set has cardinality at least $8$.
2. **Proposition 1.2 (Positive-Permanent $(0,1)$-$\mathrm{TN}$ Structure and $\{0,1\}$-Minors, cf. Brualdi-Kirkland 2010):**
   Self-contained inductive proof of the positive-permanent square Ferrers-band + $T_3$-avoidance characterization and $\{0,1\}$-total unimodularity, exhaustively certified for $n = 3$ ($24/25$), $n = 4$ ($160/196$), and $n = 5$ ($1096/1764$).
3. **Theorem 1.3 (All-Dimension Spectral Parity Law for Single-Corner Perturbations):**
   Exact $\mathbb{Q}$ verification of the sign-conjugated total positivity of $\widetilde{F}_1 = (-1)^{b-a-1} S_{n-b} (L^{-1})_{31} L_{11} J_a$ and $\widetilde{F}_2 = J_a U_{13} U_{33}^{-1} S_{n-b}$ and the Sylvester $LDU$ identity $\det(A \circ B_{a,b}(s)) = \det(A)\det(I_{n-b} - (1-s)X)$ in dimensions $n = 5, 6$, plus the explicit Vandermonde $\mathrm{TP}_4$ separation showing that single-corner tests do not suffice for general rank-two $\mathrm{TN}$ multipliers once $n \ge 4$.
4. **Theorem 1.4 (Gaussian/Polya Kernels $G_n(q) = (q^{(i-j)^2})$ in $\mathcal{C}\mathrm{TN}_n$):**
   Exact algebraic polynomial factorizations and rational enclosures for the nontrivial thresholds $\widehat{q}_3 = \sqrt{(\sqrt{5}-1)/2} \approx 0.7861513778$ (recovering CFJ 2001 Example 3.6), $\widehat{q}_4 \approx 0.6823278038$ ($q^3 + q - 1 = 0$, tight at $V_3, V_3^T$), and the all-dimension bounds $1/2 \le \widehat{q}_\infty \le \widehat{q}_4$ (via Katkova-Vishnyakova 2006) alongside the elementary Gallai-Gershgorin threshold $q_{\mathrm{dom}} \approx 0.4559331317$ ($\theta_3(0, q_{\mathrm{dom}}) = 2$).

## Verification Stack

| Layer | File | Purpose | Command |
| :--- | :--- | :--- | :--- |
| Layer 1 | `lean/HadamardCoreTN.lean`, `lean/AuditAxioms.lean` | Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, 28 audited theorems, standard axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$, zero `Classical.choice`) | `cd lean && lake build && lake env lean AuditAxioms.lean` |
| Layer 2 | `verify/verify_zero_float.py` | Self-enforcing zero-float exact $\mathbb{Z}/\mathbb{Q}$ audit (`AST_AUDIT=(0, 0, 0)`) | `python verify/verify_zero_float.py` |
| Layer 3 | `verify/hp_check.py` | 50-digit `mpmath` high-precision audit (`HP_ALL_PASS`) | `python verify/hp_check.py` |
| Layer 4 | `verify/check_tex_parity.py` | Selected manuscript constant, witness, and branding consistency check | `python verify/check_tex_parity.py` |
| Layer 5 | `tests/test_adversarial.py` | 20-test `pytest -v -W error` suite with adversarial negative controls | `pytest -v -W error` |

## Honest Paper-to-Lean Scope Mapping

| Paper Result | Lean 4.36.0 Declaration(s) | Scope Certified in Lean 4 |
| :--- | :--- | :--- |
| Theorem 1.1 (`V2/V4/V5` reductions) | `thm_V2_reduction`, `thm_V4_reduction`, `thm_V5_reduction` | Universal $\mathbb{Z}$-identities |
| Theorem 1.1 (`E1, E2, E3`) | `thm_E1_LDU_identity`, `thm_E1_LDU_nonneg`, `thm_E2_nonneg`, `thm_E3_nonneg` | Universal $\mathbb{Z}$ $LDU$ identity and local positivity |
| Theorem 1.1 (39 conic decomps & 22 basis) | `thm_all_39_conic_decomps`, `thm_all_22_basis_zero_one_TN4` | Supplied integer vectors and 22 basis minors |
| Theorem 1.1 (32 $3\times 3$ tests) | `thm_V8_covers_all_32_3x3_tests` | Complete $\mathcal{V}_8$ coverage of 32 masks |
| Theorem 1.1 ($\mathcal{V}_8$ witnesses) | `thm_witness_V1`, `thm_witness_V3`, `thm_witness_V5`, `thm_witness_V6` | $\mathrm{TN}_4$ check and pass/fail against $\mathcal{V}_8$ |
| Proposition 1.2 ($T_3$ minor) | `thm_T3_det_neg_one` | $\det(T_3) = -1$ |
| Remark 4.1 (Vandermonde separation) | `thm_vandermonde_rank2_separation` | 18 corners pass, $\det(A \circ V_3) = -512$ |
| Theorem 1.4 ($G_3, G_4$ polynomials & enclosures) | `thm_G3_W3_poly`, `thm_G4_V1_poly`..`V6_poly`, `thm_G4_aux_positivity_at_466`, `thm_q3/q4_root_enclosure`, `thm_qdom_lower/upper_bound` | Universal $\mathbb{Z}[q]$-identities and cleared-denominator $\mathbb{Z}$-inequalities |

The symbolic $170$-monomial expansion of $B_4(l,u)$, identification of $E_1,E_2,E_3$, and exhaustive enumeration of all $65{,}536$ binary $4\times 4$ matrices ($2{,}011$ unrestricted $\mathrm{TN}_4$) are verified in zero-float Python (`verify/verify_zero_float.py`); integer-to-real polynomial transfer, Whitney density, all-$n$ induction (Proposition 1.2), the all-$n$ Spectral Parity Law (Theorem 1.3), and the all-$n$ Gaussian bounds (Theorem 1.4(c)) are proved analytically in `paper/main.tex`.
