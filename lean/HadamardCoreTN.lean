/-
  HadamardCoreTN.lean
  Pure-Init Lean 4.36.0 formal verification of the algebraic identities,
  finite conic decompositions, irredundancy witnesses, forbidden submatrix
  certificate, and Gaussian kernel polynomial factorizations and enclosures
  supporting:
    "Resolution of the Crans-Fallat-Johnson Conjecture and All-Dimension
     Structure of the Hadamard Core of Totally Nonnegative Matrices"
  Author: Lluis Eriksson (2026)
  Axiom discipline: pure Init only, kernel-complete constructive proofs,
  all audited theorems use only standard axioms <= {propext, Quot.sound}
  (zero Classical.choice).
-/

namespace HadamardCoreTN

/-! ## Constructive Int Polynomial Normalizer (Zero Classical.choice) -/

/-- Sorted list of variable indices representing a monomial. -/
abbrev Monom := List Nat

def monomInsert (v : Nat) : Monom → Monom
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: monomInsert v xs

def monomMul : Monom → Monom → Monom
  | [], ys => ys
  | x :: xs, ys => monomInsert x (monomMul xs ys)

def monomLt : Monom → Monom → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if y < x then false
    else monomLt xs ys

/-- Normalized multivariate polynomial over Int: sorted by monomLt, nonzero coeffs. -/
abbrev NPoly := List (Monom × Int)

def npInsert (m : Monom) (c : Int) : NPoly → NPoly
  | [] => if c = 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m = m' then
      let s := c + c'
      if s = 0 then rest else (m', s) :: rest
    else if monomLt m m' then
      if c = 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else
      (m', c') :: npInsert m c rest

def npAdd : NPoly → NPoly → NPoly
  | [], q => q
  | (m, c) :: rest, q => npAdd rest (npInsert m c q)

def npNeg : NPoly → NPoly
  | [] => []
  | (m, c) :: rest => (m, -c) :: npNeg rest

def npMulTerm (m : Monom) (c : Int) : NPoly → NPoly
  | [] => []
  | (m', c') :: rest => npInsert (monomMul m m') (c * c') (npMulTerm m c rest)

def npMul : NPoly → NPoly → NPoly
  | [], _ => []
  | (m, c) :: rest, q => npAdd (npMulTerm m c q) (npMul rest q)

def evalMonom (env : Nat → Int) : Monom → Int
  | [] => 1
  | v :: vs => env v * evalMonom env vs

def evalNP (env : Nat → Int) : NPoly → Int
  | [] => 0
  | (m, c) :: rest => c * evalMonom env m + evalNP env rest

theorem evalMonom_insert (env : Nat → Int) (v : Nat) (m : Monom) :
    evalMonom env (monomInsert v m) = env v * evalMonom env m := by
  induction m with
  | nil => rfl
  | cons x xs ih =>
    unfold monomInsert
    split
    · rfl
    · simp only [evalMonom, ih]
      rw [← Int.mul_assoc, Int.mul_comm (env x) (env v), Int.mul_assoc]

theorem evalMonom_mul (env : Nat → Int) (m1 m2 : Monom) :
    evalMonom env (monomMul m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [monomMul, evalMonom]
  | cons x xs ih =>
    simp only [monomMul, evalMonom_insert, ih, evalMonom, Int.mul_assoc]

theorem evalNP_insert (env : Nat → Int) (m : Monom) (c : Int) (p : NPoly) :
    evalNP env (npInsert m c p) = c * evalMonom env m + evalNP env p := by
  induction p with
  | nil =>
    unfold npInsert
    split
    · rename_i hc; subst hc; simp [evalNP]
    · simp [evalNP]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    unfold npInsert
    split
    · rename_i hm; subst hm
      dsimp only
      split
      · rename_i hs
        simp only [evalNP]
        have hsum : c * evalMonom env m + c' * evalMonom env m = 0 := by
          rw [← Int.add_mul, hs, Int.zero_mul]
        omega
      · simp only [evalNP, Int.add_mul]
        omega
    · split
      · split
        · rename_i hc; subst hc; simp [evalNP]
        · simp [evalNP]
      · simp only [evalNP, ih]
        omega

theorem evalNP_add (env : Nat → Int) (p q : NPoly) :
    evalNP env (npAdd p q) = evalNP env p + evalNP env q := by
  induction p generalizing q with
  | nil => simp [npAdd, evalNP]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [npAdd, ih, evalNP_insert, evalNP]
    omega

theorem evalNP_neg (env : Nat → Int) (p : NPoly) :
    evalNP env (npNeg p) = -evalNP env p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [npNeg, evalNP, ih, Int.neg_mul]
    omega

theorem evalNP_mulTerm (env : Nat → Int) (m : Monom) (c : Int) (p : NPoly) :
    evalNP env (npMulTerm m c p) = c * evalMonom env m * evalNP env p := by
  induction p with
  | nil => simp [npMulTerm, evalNP]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [npMulTerm, evalNP_insert, evalMonom_mul, ih, evalNP, Int.mul_add]
    have hterm : c * c' * (evalMonom env m * evalMonom env m')
        = c * evalMonom env m * (c' * evalMonom env m') := by
      rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc c' (evalMonom env m),
          Int.mul_comm c' (evalMonom env m), Int.mul_assoc]
    omega

theorem evalNP_mul (env : Nat → Int) (p q : NPoly) :
    evalNP env (npMul p q) = evalNP env p * evalNP env q := by
  induction p with
  | nil => simp [npMul, evalNP]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [npMul, evalNP_add, evalNP_mulTerm, ih, evalNP, Int.add_mul]

/-- Reflected multivariate ring expression over Int. -/
inductive RExpr where
  | const (c : Int)
  | var (idx : Nat)
  | add (a b : RExpr)
  | sub (a b : RExpr)
  | neg (a : RExpr)
  | mul (a b : RExpr)

def RExpr.eval (env : Nat → Int) : RExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => -(a.eval env)
  | .mul a b => a.eval env * b.eval env

def RExpr.norm : RExpr → NPoly
  | .const c => if c = 0 then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => npAdd a.norm b.norm
  | .sub a b => npAdd a.norm (npNeg b.norm)
  | .neg a => npNeg a.norm
  | .mul a b => npMul a.norm b.norm

theorem RExpr.eval_norm (env : Nat → Int) (e : RExpr) :
    evalNP env e.norm = e.eval env := by
  induction e with
  | const c =>
    unfold RExpr.norm RExpr.eval
    split
    · rename_i hc; subst hc; simp [evalNP]
    · simp [evalNP, evalMonom]
  | var i => simp [RExpr.norm, RExpr.eval, evalNP, evalMonom]
  | add a b iha ihb => simp [RExpr.norm, RExpr.eval, evalNP_add, iha, ihb]
  | sub a b iha ihb =>
    simp only [RExpr.norm, RExpr.eval, evalNP_add, evalNP_neg, iha, ihb]
    omega
  | neg a iha => simp [RExpr.norm, RExpr.eval, evalNP_neg, iha]
  | mul a b iha ihb => simp [RExpr.norm, RExpr.eval, evalNP_mul, iha, ihb]

theorem RExpr.eq_of_norm_eq (env : Nat → Int) (e1 e2 : RExpr)
    (h : e1.norm = e2.norm) : e1.eval env = e2.eval env := by
  rw [← RExpr.eval_norm env e1, ← RExpr.eval_norm env e2, h]

/-- Symbolic 3x3 and 4x4 determinant builders in RExpr. -/
def rdet3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : RExpr) : RExpr :=
  .add
    (.sub
      (.mul a11 (.sub (.mul a22 a33) (.mul a23 a32)))
      (.mul a12 (.sub (.mul a21 a33) (.mul a23 a31))))
    (.mul a13 (.sub (.mul a21 a32) (.mul a22 a31)))

def rdet4
    (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : RExpr) : RExpr :=
  .sub
    (.add
      (.sub
        (.mul a11 (rdet3 a22 a23 a24 a32 a33 a34 a42 a43 a44))
        (.mul a12 (rdet3 a21 a23 a24 a31 a33 a34 a41 a43 a44)))
      (.mul a13 (rdet3 a21 a22 a24 a31 a32 a34 a41 a42 a44)))
    (.mul a14 (rdet3 a21 a22 a23 a31 a32 a33 a41 a42 a43))

def rpow (e : RExpr) : Nat → RExpr
  | 0 => .const 1
  | k + 1 => .mul e (rpow e k)

/-- 3x3 determinant over Int. -/
def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * (a22 * a33 - a23 * a32)
  - a12 * (a21 * a33 - a23 * a31)
  + a13 * (a21 * a32 - a22 * a31)

/-- 4x4 determinant over Int via Laplace expansion along row 1. -/
def det4
    (a11 a12 a13 a14
     a21 a22 a23 a24
     a31 a32 a33 a34
     a41 a42 a43 a44 : Int) : Int :=
  a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44
  - a12 * det3 a21 a23 a24 a31 a33 a34 a41 a43 a44
  + a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44
  - a14 * det3 a21 a22 a23 a31 a32 a33 a41 a42 a43

/-! ## Section 1: Exact Algebraic Reductions of V2, V4, V5 to V1 and 3x3 Minors -/

private def env16 (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : Int) : Nat → Int
  | 0 => a11 | 1 => a12 | 2 => a13 | 3 => a14
  | 4 => a21 | 5 => a22 | 6 => a23 | 7 => a24
  | 8 => a31 | 9 => a32 | 10 => a33 | 11 => a34
  | 12 => a41 | 13 => a42 | 14 => a43 | 15 => a44
  | _ => 0

private def V2_lhs : RExpr :=
  rdet4 (.var 0) (.var 1) (.const 0) (.const 0)
        (.var 4) (.var 5) (.var 6) (.var 7)
        (.var 8) (.var 9) (.var 10) (.var 11)
        (.var 12) (.var 13) (.var 14) (.var 15)

private def V2_rhs : RExpr :=
  .add
    (rdet4 (.var 0) (.var 1) (.const 0) (.const 0)
           (.var 4) (.var 5) (.var 6) (.const 0)
           (.var 8) (.var 9) (.var 10) (.var 11)
           (.var 12) (.var 13) (.var 14) (.var 15))
    (.mul (.var 7) (rdet3 (.var 0) (.var 1) (.const 0) (.var 8) (.var 9) (.var 10) (.var 12) (.var 13) (.var 14)))

/-- Exact identity: det(A o V2) = det(A o V1) + a24 * det(A[134,123] o W3). -/
theorem thm_V2_reduction
    (a11 a12 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : Int) :
    det4 a11 a12 0 0 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44
    = det4 a11 a12 0 0 a21 a22 a23 0 a31 a32 a33 a34 a41 a42 a43 a44
      + a24 * det3 a11 a12 0 a31 a32 a33 a41 a42 a43 :=
  RExpr.eq_of_norm_eq (env16 a11 a12 0 0 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44)
    V2_lhs V2_rhs rfl

private def V4_lhs : RExpr :=
  rdet4 (.var 0) (.var 1) (.var 2) (.const 0)
        (.var 4) (.var 5) (.var 6) (.const 0)
        (.var 8) (.var 9) (.var 10) (.var 11)
        (.var 12) (.var 13) (.var 14) (.var 15)

private def V4_rhs : RExpr :=
  .add
    (rdet4 (.var 0) (.var 1) (.const 0) (.const 0)
           (.var 4) (.var 5) (.var 6) (.const 0)
           (.var 8) (.var 9) (.var 10) (.var 11)
           (.var 12) (.var 13) (.var 14) (.var 15))
    (.mul (.var 2) (rdet3 (.var 4) (.var 5) (.const 0) (.var 8) (.var 9) (.var 11) (.var 12) (.var 13) (.var 15)))

/-- Exact identity: det(A o V4) = det(A o V1) + a13 * det(A[234,124] o W3). -/
theorem thm_V4_reduction
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 a34 a41 a42 a43 a44 : Int) :
    det4 a11 a12 a13 0 a21 a22 a23 0 a31 a32 a33 a34 a41 a42 a43 a44
    = det4 a11 a12 0 0 a21 a22 a23 0 a31 a32 a33 a34 a41 a42 a43 a44
      + a13 * det3 a21 a22 0 a31 a32 a34 a41 a42 a44 :=
  RExpr.eq_of_norm_eq (env16 a11 a12 a13 0 a21 a22 a23 0 a31 a32 a33 a34 a41 a42 a43 a44)
    V4_lhs V4_rhs rfl

private def V5_lhs : RExpr :=
  rdet4 (.var 0) (.var 1) (.var 2) (.const 0)
        (.var 4) (.var 5) (.var 6) (.var 7)
        (.var 8) (.var 9) (.var 10) (.var 11)
        (.var 12) (.var 13) (.var 14) (.var 15)

private def V5_rhs : RExpr :=
  .add
    (rdet4 (.var 0) (.var 1) (.const 0) (.const 0)
           (.var 4) (.var 5) (.var 6) (.var 7)
           (.var 8) (.var 9) (.var 10) (.var 11)
           (.var 12) (.var 13) (.var 14) (.var 15))
    (.mul (.var 2) (rdet3 (.var 4) (.var 5) (.var 7) (.var 8) (.var 9) (.var 11) (.var 12) (.var 13) (.var 15)))

/-- Exact identity: det(A o V5) = det(A o V2) + a13 * det(A[234,124]). -/
theorem thm_V5_reduction
    (a11 a12 a13 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : Int) :
    det4 a11 a12 a13 0 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44
    = det4 a11 a12 0 0 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44
      + a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44 :=
  RExpr.eq_of_norm_eq (env16 a11 a12 a13 0 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44)
    V5_lhs V5_rhs rfl

/-! ## Section 2: Exact Positivity of the Exceptional Monomials E1, E2, E3 -/

/-- The exceptional monomial E1(A) = det(A) + det A[12,12]*det A[34,34] - det A[12,34]*det A[34,12]. -/
def E1_poly
    (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : Int) : Int :=
  det4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44
  + (a11 * a22 - a12 * a21) * (a33 * a44 - a34 * a43)
  - (a13 * a24 - a14 * a23) * (a31 * a42 - a32 * a41)

private def rE1_block_lhs : RExpr :=
  -- Variables: 0..5 = L21,L31,L32,L41,L42,L43; 6..9 = d1,d2,d3,d4; 10..15 = U12,U13,U14,U23,U24,U34
  let L21 := RExpr.var 0; let L31 := RExpr.var 1; let L32 := RExpr.var 2
  let L41 := RExpr.var 3; let L42 := RExpr.var 4; let L43 := RExpr.var 5
  let d1 := RExpr.var 6; let d2 := RExpr.var 7; let d3 := RExpr.var 8; let d4 := RExpr.var 9
  let U12 := RExpr.var 10; let U13 := RExpr.var 11; let U14 := RExpr.var 12
  let U23 := RExpr.var 13; let U24 := RExpr.var 14; let U34 := RExpr.var 15
  let a11 := d1
  let a12 := .mul d1 U12
  let a13 := .mul d1 U13
  let a14 := .mul d1 U14
  let a21 := .mul L21 d1
  let a22 := .add (.mul (.mul L21 d1) U12) d2
  let a23 := .add (.mul (.mul L21 d1) U13) (.mul d2 U23)
  let a24 := .add (.mul (.mul L21 d1) U14) (.mul d2 U24)
  let a31 := .mul L31 d1
  let a32 := .add (.mul (.mul L31 d1) U12) (.mul L32 d2)
  let a33 := .add (.add (.mul (.mul L31 d1) U13) (.mul (.mul L32 d2) U23)) d3
  let a34 := .add (.add (.mul (.mul L31 d1) U14) (.mul (.mul L32 d2) U24)) (.mul d3 U34)
  let a41 := .mul L41 d1
  let a42 := .add (.mul (.mul L41 d1) U12) (.mul L42 d2)
  let a43 := .add (.add (.mul (.mul L41 d1) U13) (.mul (.mul L42 d2) U23)) (.mul L43 d3)
  let a44 := .add (.add (.add (.mul (.mul L41 d1) U14) (.mul (.mul L42 d2) U24)) (.mul (.mul L43 d3) U34)) d4
  .sub
    (.add
      (rdet4 a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44)
      (.mul (.sub (.mul a11 a22) (.mul a12 a21)) (.sub (.mul a33 a44) (.mul a34 a43))))
    (.mul (.sub (.mul a13 a24) (.mul a14 a23)) (.sub (.mul a31 a42) (.mul a32 a41)))

private def rE1_block_rhs : RExpr :=
  let L31 := RExpr.var 1; let L32 := RExpr.var 2
  let L41 := RExpr.var 3; let L42 := RExpr.var 4; let L43 := RExpr.var 5
  let d1 := RExpr.var 6; let d2 := RExpr.var 7; let d3 := RExpr.var 8; let d4 := RExpr.var 9
  let U13 := RExpr.var 11; let U14 := RExpr.var 12
  let U23 := RExpr.var 13; let U24 := RExpr.var 14; let U34 := RExpr.var 15
  .mul (.mul d1 d2)
    (.add
      (.add
        (.add
          (.add
            (.mul (.mul (.const 2) d3) d4)
            (.mul (.mul (.mul d2 d4) L32) U23))
          (.mul (.mul (.mul d1 d4) L31) U13))
        (.mul (.mul (.mul d2 d3) (.sub (.mul L32 L43) L42)) (.sub (.mul U23 U34) U24)))
      (.mul (.mul (.mul d1 d3) (.sub (.mul L31 L43) L41)) (.sub (.mul U13 U34) U14)))

/-- Exact LDU block-minor identity for E1(L D U) over arbitrary unit triangular L, U and diagonal D. -/
theorem thm_E1_LDU_identity
    (L21 L31 L32 L41 L42 L43 d1 d2 d3 d4 U12 U13 U14 U23 U24 U34 : Int) :
    let a11 := d1
    let a12 := d1 * U12
    let a13 := d1 * U13
    let a14 := d1 * U14
    let a21 := L21 * d1
    let a22 := L21 * d1 * U12 + d2
    let a23 := L21 * d1 * U13 + d2 * U23
    let a24 := L21 * d1 * U14 + d2 * U24
    let a31 := L31 * d1
    let a32 := L31 * d1 * U12 + L32 * d2
    let a33 := L31 * d1 * U13 + L32 * d2 * U23 + d3
    let a34 := L31 * d1 * U14 + L32 * d2 * U24 + d3 * U34
    let a41 := L41 * d1
    let a42 := L41 * d1 * U12 + L42 * d2
    let a43 := L41 * d1 * U13 + L42 * d2 * U23 + L43 * d3
    let a44 := L41 * d1 * U14 + L42 * d2 * U24 + L43 * d3 * U34 + d4
    E1_poly a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44
    = d1 * d2 * (
        2 * d3 * d4
        + d2 * d4 * L32 * U23
        + d1 * d4 * L31 * U13
        + d2 * d3 * (L32 * L43 - L42) * (U23 * U34 - U24)
        + d1 * d3 * (L31 * L43 - L41) * (U13 * U34 - U14)) :=
  RExpr.eq_of_norm_eq (env16 L21 L31 L32 L41 L42 L43 d1 d2 d3 d4 U12 U13 U14 U23 U24 U34)
    rE1_block_lhs rE1_block_rhs rfl

/-- Nonnegativity of E1(L D U) from nonnegativity of entries and 2x2 minors of L, U and D >= 0. -/
theorem thm_E1_LDU_nonneg
    (L31 L32 L41 L42 L43 d1 d2 d3 d4 U13 U14 U23 U24 U34 : Int)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hd4 : 0 ≤ d4)
    (hL31 : 0 ≤ L31) (hL32 : 0 ≤ L32) (hU13 : 0 ≤ U13) (hU23 : 0 ≤ U23)
    (hmL23 : 0 ≤ L32 * L43 - L42) (hmU23 : 0 ≤ U23 * U34 - U24)
    (hmL13 : 0 ≤ L31 * L43 - L41) (hmU13 : 0 ≤ U13 * U34 - U14) :
    0 ≤ d1 * d2 * (
        2 * d3 * d4
        + d2 * d4 * L32 * U23
        + d1 * d4 * L31 * U13
        + d2 * d3 * (L32 * L43 - L42) * (U23 * U34 - U24)
        + d1 * d3 * (L31 * L43 - L41) * (U13 * U34 - U14)) := by
  have h0 : 0 ≤ d1 * d2 := Int.mul_nonneg hd1 hd2
  have h1 : 0 ≤ 2 * d3 * d4 := Int.mul_nonneg (Int.mul_nonneg (by omega) hd3) hd4
  have h2 : 0 ≤ d2 * d4 * L32 * U23 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hd2 hd4) hL32) hU23
  have h3 : 0 ≤ d1 * d4 * L31 * U13 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hd1 hd4) hL31) hU13
  have h4 : 0 ≤ d2 * d3 * (L32 * L43 - L42) * (U23 * U34 - U24) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hd2 hd3) hmL23) hmU23
  have h5 : 0 ≤ d1 * d3 * (L31 * L43 - L41) * (U13 * U34 - U14) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hd1 hd3) hmL13) hmU13
  exact Int.mul_nonneg h0 (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h1 h2) h3) h4) h5)

/-- Exceptional monomial E2(A) = E1(A) + a11*det A[234,234] + a11*a22*det A[34,34] >= 0. -/
theorem thm_E2_nonneg
    (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : Int)
    (hE1 : 0 ≤ E1_poly a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44)
    (ha11 : 0 ≤ a11) (ha22 : 0 ≤ a22)
    (hd234 : 0 ≤ det3 a22 a23 a24 a32 a33 a34 a42 a43 a44)
    (hd34 : 0 ≤ a33 * a44 - a34 * a43) :
    0 ≤ E1_poly a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44
        + a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44
        + a11 * a22 * (a33 * a44 - a34 * a43) := by
  have h1 := Int.mul_nonneg ha11 hd234
  have h2 := Int.mul_nonneg (Int.mul_nonneg ha11 ha22) hd34
  omega

/-- Exceptional monomial E3(A) = a11*det A[234,234] + a44*det A[123,123] + det A[14,23]*det A[23,14] >= 0. -/
theorem thm_E3_nonneg
    (a11 a12 a13 a21 a22 a23 a24 a31 a32 a33 a34 a42 a43 a44 : Int)
    (ha11 : 0 ≤ a11) (ha44 : 0 ≤ a44)
    (hd234 : 0 ≤ det3 a22 a23 a24 a32 a33 a34 a42 a43 a44)
    (hd123 : 0 ≤ det3 a11 a12 a13 a21 a22 a23 a31 a32 a33)
    (hd14_23 : 0 ≤ a12 * a43 - a13 * a42)
    (hd23_14 : 0 ≤ a21 * a34 - a24 * a31) :
    0 ≤ a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44
        + a44 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33
        + (a12 * a43 - a13 * a42) * (a21 * a34 - a24 * a31) := by
  have h1 := Int.mul_nonneg ha11 hd234
  have h2 := Int.mul_nonneg ha44 hd123
  have h3 := Int.mul_nonneg hd14_23 hd23_14
  omega

/-! ## Section 3: Kernel-Checked 39 Integer Conic Decompositions, 22 Basis TN4 Matrices,
    Minimal 8-Matrix Coverage, 4 Irredundancy Witnesses, and T3 Obstruction -/

abbrev Mat4 := List (List Int)

def getE (M : Mat4) (i j : Nat) : Int :=
  match M[i]? with
  | some row => match row[j]? with | some v => v | none => 0
  | none => 0

def had4 (A B : Mat4) : Mat4 :=
  (List.range 4).map fun i => (List.range 4).map fun j => getE A i j * getE B i j

def transp4 (M : Mat4) : Mat4 :=
  (List.range 4).map fun i => (List.range 4).map fun j => getE M j i

def det2M (M : Mat4) (r0 r1 c0 c1 : Nat) : Int :=
  getE M r0 c0 * getE M r1 c1 - getE M r0 c1 * getE M r1 c0

def det3M (M : Mat4) (r0 r1 r2 c0 c1 c2 : Nat) : Int :=
  det3 (getE M r0 c0) (getE M r0 c1) (getE M r0 c2)
       (getE M r1 c0) (getE M r1 c1) (getE M r1 c2)
       (getE M r2 c0) (getE M r2 c1) (getE M r2 c2)

def det4M (M : Mat4) : Int :=
  det4 (getE M 0 0) (getE M 0 1) (getE M 0 2) (getE M 0 3)
       (getE M 1 0) (getE M 1 1) (getE M 1 2) (getE M 1 3)
       (getE M 2 0) (getE M 2 1) (getE M 2 2) (getE M 2 3)
       (getE M 3 0) (getE M 3 1) (getE M 3 2) (getE M 3 3)

def pairs4 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def triples4 : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

def isTN4 (M : Mat4) : Bool :=
  ((List.range 4).all fun i => (List.range 4).all fun j => decide (0 ≤ getE M i j))
  && (pairs4.all fun (r0,r1) => pairs4.all fun (c0,c1) => decide (0 ≤ det2M M r0 r1 c0 c1))
  && (triples4.all fun (r0,r1,r2) => triples4.all fun (c0,c1,c2) => decide (0 ≤ det3M M r0 r1 r2 c0 c1 c2))
  && decide (0 ≤ det4M M)

def isZeroOneMinors4 (M : Mat4) : Bool :=
  ((List.range 4).all fun i => (List.range 4).all fun j => let v := getE M i j; decide (v = 0) || decide (v = 1))
  && (pairs4.all fun (r0,r1) => pairs4.all fun (c0,c1) => let v := det2M M r0 r1 c0 c1; decide (v = 0) || decide (v = 1))
  && (triples4.all fun (r0,r1,r2) => triples4.all fun (c0,c1,c2) => let v := det3M M r0 r1 r2 c0 c1 c2; decide (v = 0) || decide (v = 1))
  && (let v := det4M M; decide (v = 0) || decide (v = 1))

def perms4 : List (List Nat) :=
  [[0,1,2,3], [0,1,3,2], [0,2,1,3], [0,2,3,1], [0,3,1,2], [0,3,2,1], [1,0,2,3], [1,0,3,2], [1,2,0,3], [1,2,3,0], [1,3,0,2], [1,3,2,0], [2,0,1,3], [2,0,3,1], [2,1,0,3], [2,1,3,0], [2,3,0,1], [2,3,1,0], [3,0,1,2], [3,0,2,1], [3,1,0,2], [3,1,2,0], [3,2,0,1], [3,2,1,0]]

def permSupport (M : Mat4) : List Int :=
  perms4.map fun p =>
    match p with
    | [c0, c1, c2, c3] =>
      if getE M 0 c0 = 1 ∧ getE M 1 c1 = 1 ∧ getE M 2 c2 = 1 ∧ getE M 3 c3 = 1 then 1 else 0
    | _ => 0

def basisMats : List Mat4 := [
  [[1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1]],
  [[1, 1, 0, 0], [1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1]],
  [[1, 0, 0, 0], [1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1]],
  [[1, 1, 1, 0], [1, 1, 1, 0], [0, 1, 1, 0], [0, 1, 1, 1]],
  [[1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1]],
  [[1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1]],
  [[1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1]],
  [[1, 1, 0, 0], [1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1]],
  [[1, 0, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1]],
  [[1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1], [0, 0, 1, 1]],
  [[1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1]],
  [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1]],
  [[1, 0, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1]],
  [[1, 1, 1, 0], [1, 1, 1, 0], [0, 1, 1, 1], [0, 1, 1, 1]],
  [[1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1]],
  [[1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1]],
  [[1, 0, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]],
  [[1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1], [0, 1, 1, 1]],
  [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1]],
  [[1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]],
  [[1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]],
  [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
]

def basisPVs : List (List Int) := basisMats.map permSupport

def conicDecomps : List (Nat × List Int × List (Nat × Int)) := [
  (0, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(0, 1)]),
  (1, [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(1, 1)]),
  (2, [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(2, 1)]),
  (3, [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(3, 1)]),
  (4, [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(4, 1)]),
  (5, [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(5, 1)]),
  (6, [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(6, 1)]),
  (7, [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(7, 1)]),
  (8, [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(8, 1)]),
  (9, [1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [(9, 1)]),
  (10, [1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(10, 1)]),
  (11, [1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0], [(11, 1)]),
  (12, [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(12, 1)]),
  (13, [1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(13, 1)]),
  (14, [1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(14, 1)]),
  (15, [1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [(15, 1)]),
  (16, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(16, 1)]),
  (17, [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [(17, 1)]),
  (18, [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0], [(18, 1)]),
  (19, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(19, 1)]),
  (20, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [(20, 1)]),
  (21, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [(21, 1)]),
  (22, [2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(2, 1), (5, 1)]),
  (24, [2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(6, 1), (16, 1)]),
  (25, [2, 2, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [(7, 1), (17, 1)]),
  (26, [2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(7, 1), (19, 1)]),
  (28, [2, 2, 2, 0, 2, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0], [(8, 1), (11, 1)]),
  (29, [2, 2, 2, 2, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [(12, 1), (15, 1)]),
  (30, [2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0], [(16, 1), (18, 1)]),
  (31, [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [(16, 1), (20, 1)]),
  (32, [2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1], [(17, 1), (21, 1)]),
  (33, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [(19, 1), (21, 1)]),
  (34, [3, 3, 3, 2, 3, 2, 2, 2, 2, 0, 2, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0], [(10, 1), (16, 1), (18, 1)]),
  (35, [3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [(13, 1), (16, 1), (20, 1)]),
  (36, [3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [(16, 2), (21, 1)]),
  (37, [3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [(16, 1), (21, 2)]),
  (39, [4, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1], [(16, 2), (17, 1), (21, 1)]),
  (40, [4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [(16, 2), (19, 1), (21, 1)]),
  (41, [6, 6, 5, 5, 5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1], [(7, 1), (16, 2), (17, 1), (19, 1), (21, 1)])
]

def addVec (u v : List Int) : List Int := List.zipWith (· + ·) u v
def scaleVec (c : Int) (v : List Int) : List Int := v.map (c * ·)
def zeroVec24 : List Int := List.replicate 24 0

def evalConic (terms : List (Nat × Int)) : List Int :=
  terms.foldl (fun acc (j, w) =>
    match basisPVs[j]? with
    | some pv => addVec acc (scaleVec w pv)
    | none => acc) zeroVec24

def checkAll39Conic : Bool :=
  decide (conicDecomps.length = 39) &&
  conicDecomps.all fun (_, nv, terms) =>
    (terms.all fun (_, w) => decide (0 < w)) && decide (evalConic terms = nv)

theorem thm_all_39_conic_decomps : checkAll39Conic = true := rfl

theorem thm_all_22_basis_zero_one_TN4 :
    (decide (basisMats.length = 22) && basisMats.all isZeroOneMinors4) = true := rfl

def V1 : Mat4 := [[1,1,0,0],[1,1,1,0],[1,1,1,1],[1,1,1,1]]
def V3 : Mat4 := [[1,1,0,0],[1,1,1,1],[1,1,1,1],[0,0,1,1]]
def V5 : Mat4 := [[1,1,1,0],[1,1,1,1],[1,1,1,1],[1,1,1,1]]
def V6 : Mat4 := [[1,1,1,1],[1,1,1,1],[0,0,1,1],[0,0,1,1]]
def V8List : List Mat4 := [V1, transp4 V1, V3, transp4 V3, V5, transp4 V5, V6, transp4 V6]

def sub3MatchesW3 (M : Mat4) (r0 r1 r2 c0 c1 c2 : Nat) : Bool :=
  decide (getE M r0 c0 = 1) && decide (getE M r0 c1 = 1) && decide (getE M r0 c2 = 0) &&
  decide (getE M r1 c0 = 1) && decide (getE M r1 c1 = 1) && decide (getE M r1 c2 = 1) &&
  decide (getE M r2 c0 = 1) && decide (getE M r2 c1 = 1) && decide (getE M r2 c2 = 1)

def sub3MatchesW3T (M : Mat4) (r0 r1 r2 c0 c1 c2 : Nat) : Bool :=
  decide (getE M r0 c0 = 1) && decide (getE M r0 c1 = 1) && decide (getE M r0 c2 = 1) &&
  decide (getE M r1 c0 = 1) && decide (getE M r1 c1 = 1) && decide (getE M r1 c2 = 1) &&
  decide (getE M r2 c0 = 0) && decide (getE M r2 c1 = 1) && decide (getE M r2 c2 = 1)

def V8CoversAll32 : Bool :=
  triples4.all fun (r0,r1,r2) =>
    triples4.all fun (c0,c1,c2) =>
      (V8List.any fun M => sub3MatchesW3 M r0 r1 r2 c0 c1 c2) &&
      (V8List.any fun M => sub3MatchesW3T M r0 r1 r2 c0 c1 c2)

theorem thm_V8_covers_all_32_3x3_tests : V8CoversAll32 = true := rfl

def W_V1 : Mat4 := [[15, 9, 3, 0], [9, 25, 18, 3], [0, 20, 46, 24], [0, 2, 47, 37]]
def W_V3 : Mat4 := [[1, 1, 1, 0], [1, 2, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2]]
def W_V5 : Mat4 := [[0, 1, 1, 1], [0, 1, 2, 2], [0, 0, 1, 1], [0, 0, 0, 0]]
def W_V6 : Mat4 := [[0, 1, 1, 0], [0, 1, 2, 1], [0, 1, 2, 1], [0, 0, 0, 0]]

theorem thm_witness_V1 :
    isTN4 W_V1 = true
    ∧ isTN4 (had4 W_V1 V1) = false
    ∧ det4M (had4 W_V1 V1) = -18084
    ∧ isTN4 (had4 W_V1 (transp4 V1)) = true
    ∧ isTN4 (had4 W_V1 V3) = true
    ∧ isTN4 (had4 W_V1 (transp4 V3)) = true
    ∧ isTN4 (had4 W_V1 V5) = true
    ∧ isTN4 (had4 W_V1 (transp4 V5)) = true
    ∧ isTN4 (had4 W_V1 V6) = true
    ∧ isTN4 (had4 W_V1 (transp4 V6)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem thm_witness_V3 :
    isTN4 W_V3 = true
    ∧ isTN4 (had4 W_V3 V3) = false
    ∧ det4M (had4 W_V3 V3) = -2
    ∧ isTN4 (had4 W_V3 V1) = true
    ∧ isTN4 (had4 W_V3 (transp4 V1)) = true
    ∧ isTN4 (had4 W_V3 (transp4 V3)) = true
    ∧ isTN4 (had4 W_V3 V5) = true
    ∧ isTN4 (had4 W_V3 (transp4 V5)) = true
    ∧ isTN4 (had4 W_V3 V6) = true
    ∧ isTN4 (had4 W_V3 (transp4 V6)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem thm_witness_V5 :
    isTN4 W_V5 = true
    ∧ isTN4 (had4 W_V5 V5) = false
    ∧ isTN4 (had4 W_V5 V1) = true
    ∧ isTN4 (had4 W_V5 (transp4 V1)) = true
    ∧ isTN4 (had4 W_V5 V3) = true
    ∧ isTN4 (had4 W_V5 (transp4 V3)) = true
    ∧ isTN4 (had4 W_V5 (transp4 V5)) = true
    ∧ isTN4 (had4 W_V5 V6) = true
    ∧ isTN4 (had4 W_V5 (transp4 V6)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem thm_witness_V6 :
    isTN4 W_V6 = true
    ∧ isTN4 (had4 W_V6 V6) = false
    ∧ isTN4 (had4 W_V6 V1) = true
    ∧ isTN4 (had4 W_V6 (transp4 V1)) = true
    ∧ isTN4 (had4 W_V6 V3) = true
    ∧ isTN4 (had4 W_V6 (transp4 V3)) = true
    ∧ isTN4 (had4 W_V6 V5) = true
    ∧ isTN4 (had4 W_V6 (transp4 V5)) = true
    ∧ isTN4 (had4 W_V6 (transp4 V6)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 2 single forbidden 3x3 submatrix T3 has determinant -1. -/
theorem thm_T3_det_neg_one : det3 1 1 0 1 1 1 0 1 1 = -1 := rfl

/-! ## Section 4: Exact Gaussian Kernel G3(q), G4(q) Polynomial Identities & Root Enclosures -/

private def env1 (q : Int) : Nat → Int | 0 => q | _ => 0

private def rq : RExpr := .var 0
private def rq2 : RExpr := .mul rq rq
private def rq3 : RExpr := .mul rq2 rq
private def rq4 : RExpr := .mul rq2 rq2
private def rq6 : RExpr := .mul rq4 rq2
private def rq8 : RExpr := .mul rq4 rq4
private def rq9 : RExpr := .mul rq8 rq
private def rq10 : RExpr := .mul rq8 rq2

private def rG3_W3_lhs : RExpr :=
  rdet3 (.const 1) rq (.const 0) rq (.const 1) rq rq4 rq (.const 1)
private def rG3_W3_rhs : RExpr :=
  .mul (.sub (.const 1) rq2) (.sub (.sub (.const 1) rq2) rq4)

theorem thm_G3_W3_poly (q : Int) :
    det3 1 q 0 q 1 q (q * q * (q * q)) q 1 = (1 - q * q) * (1 - q * q - q * q * (q * q)) :=
  RExpr.eq_of_norm_eq (env1 q) rG3_W3_lhs rG3_W3_rhs rfl

private def rG4_V3_lhs : RExpr :=
  rdet4 (.const 1) rq (.const 0) (.const 0)
        rq (.const 1) rq rq4
        rq4 rq (.const 1) rq
        (.const 0) (.const 0) rq (.const 1)
private def rG4_V3_rhs : RExpr :=
  .mul (.mul (.mul (.sub (.const 1) rq2) (.sub (.const 1) rq2))
             (.sub (.sub (.const 1) rq) rq3))
       (.add (.add (.const 1) rq) rq3)

theorem thm_G4_V3_poly (q : Int) :
    let q2 := q * q; let q3 := q2 * q; let q4 := q2 * q2
    det4 1 q 0 0 q 1 q q4 q4 q 1 q 0 0 q 1
    = (1 - q2) * (1 - q2) * (1 - q - q3) * (1 + q + q3) :=
  RExpr.eq_of_norm_eq (env1 q) rG4_V3_lhs rG4_V3_rhs rfl

private def rG4_V1_lhs : RExpr :=
  rdet4 (.const 1) rq (.const 0) (.const 0)
        rq (.const 1) rq (.const 0)
        rq4 rq (.const 1) rq
        rq9 rq4 rq (.const 1)
private def rG4_V1_rhs : RExpr :=
  .mul (.sub (.const 1) rq2)
       (.add (.add (.add (.sub (.sub (.const 1) (.mul (.const 2) rq2)) rq4) rq6) rq8) rq10)

theorem thm_G4_V1_poly (q : Int) :
    let q2 := q * q; let q4 := q2 * q2; let q6 := q4 * q2
    let q8 := q4 * q4; let q9 := q8 * q; let q10 := q8 * q2
    det4 1 q 0 0 q 1 q 0 q4 q 1 q q9 q4 q 1
    = (1 - q2) * (1 - 2 * q2 - q4 + q6 + q8 + q10) :=
  RExpr.eq_of_norm_eq (env1 q) rG4_V1_lhs rG4_V1_rhs rfl

private def rG4_V2_lhs : RExpr :=
  rdet4 (.const 1) rq (.const 0) (.const 0)
        rq (.const 1) rq rq4
        rq4 rq (.const 1) rq
        rq9 rq4 rq (.const 1)
private def rG4_V2_rhs : RExpr :=
  .mul (.mul (.mul (.mul (.sub (.const 1) rq2) (.sub (.const 1) rq2)) (.sub (.const 1) rq2))
             (.add (.const 1) rq2))
       (.sub (.sub (.sub (.const 1) rq2) rq4) rq6)

theorem thm_G4_V2_poly (q : Int) :
    let q2 := q * q; let q4 := q2 * q2; let q6 := q4 * q2
    let q8 := q4 * q4; let q9 := q8 * q
    det4 1 q 0 0 q 1 q q4 q4 q 1 q q9 q4 q 1
    = (1 - q2) * (1 - q2) * (1 - q2) * (1 + q2) * (1 - q2 - q4 - q6) :=
  RExpr.eq_of_norm_eq (env1 q) rG4_V2_lhs rG4_V2_rhs rfl

private def rG4_V5_lhs : RExpr :=
  rdet4 (.const 1) rq rq4 (.const 0)
        rq (.const 1) rq rq4
        rq4 rq (.const 1) rq
        rq9 rq4 rq (.const 1)
private def rG4_V5_rhs : RExpr :=
  .mul (.mul (.mul (.mul (.sub (.const 1) rq2) (.sub (.const 1) rq2)) (.sub (.const 1) rq2))
             (.add (.const 1) rq2))
       (.add (.add (.sub (.sub (.const 1) rq2) rq4) rq8) rq10)

theorem thm_G4_V5_poly (q : Int) :
    let q2 := q * q; let q4 := q2 * q2
    let q8 := q4 * q4; let q9 := q8 * q; let q10 := q8 * q2
    det4 1 q q4 0 q 1 q q4 q4 q 1 q q9 q4 q 1
    = (1 - q2) * (1 - q2) * (1 - q2) * (1 + q2) * (1 - q2 - q4 + q8 + q10) :=
  RExpr.eq_of_norm_eq (env1 q) rG4_V5_lhs rG4_V5_rhs rfl

private def rG4_V6_lhs : RExpr :=
  rdet4 (.const 1) rq rq4 rq9
        rq (.const 1) rq rq4
        (.const 0) (.const 0) (.const 1) rq
        (.const 0) (.const 0) rq (.const 1)
private def rG4_V6_rhs : RExpr :=
  .mul (.sub (.const 1) rq2) (.sub (.const 1) rq2)

theorem thm_G4_V6_poly (q : Int) :
    let q2 := q * q; let q4 := q2 * q2; let q8 := q4 * q4; let q9 := q8 * q
    det4 1 q q4 q9 q 1 q q4 0 0 1 q 0 0 q 1
    = (1 - q2) * (1 - q2) :=
  RExpr.eq_of_norm_eq (env1 q) rG4_V6_lhs rG4_V6_rhs rfl

private def rG4_V4_lhs : RExpr :=
  rdet4 (.const 1) rq rq4 (.const 0)
        rq (.const 1) rq (.const 0)
        rq4 rq (.const 1) rq
        rq9 rq4 rq (.const 1)

theorem thm_G4_V4_poly (q : Int) :
    let q2 := q * q; let q4 := q2 * q2; let q6 := q4 * q2
    let q8 := q4 * q4; let q9 := q8 * q
    det4 1 q q4 0 q 1 q 0 q4 q 1 q q9 q4 q 1
    = (1 - q2) * (1 - q2) * (1 - q2) * (1 + q2) * (1 - q2 - q4 - q6) :=
  RExpr.eq_of_norm_eq (env1 q) rG4_V4_lhs rG4_V2_rhs rfl

/-- Exact integer evaluations proving p1(466/1000) > 0, p2(466/1000) > 0, and (q4_hi)^2 < 466/1000. -/
theorem thm_G4_aux_positivity_at_466 :
    let t : Int := 466
    let d : Int := 1000
    (d^5 - 2 * t * d^4 - t^2 * d^3 + t^3 * d^2 + t^4 * d + t^5 = 21170459740576)
    ∧ (d^3 - t * d^2 - t^2 * d - t^3 = 215649304)
    ∧ ((6823279 : Int)^2 * 1000 < 466 * (10000000 : Int)^2) := by
  decide

/-- Explicit Vandermonde TP_4 separation showing single-corner binary tests do not suffice for rank-2 TN multipliers. -/
def A_vand4 : Mat4 := [[1,1,1,1],[1,2,4,8],[1,4,16,64],[1,8,64,512]]

def cornerNE4 (a b : Nat) : Mat4 :=
  (List.range 4).map fun i => (List.range 4).map fun j =>
    if i < a ∧ j ≥ b then 0 else 1

def all18CornersPass (A : Mat4) : Bool :=
  ([1, 2, 3]).all fun a => ([1, 2, 3]).all fun b =>
    isTN4 (had4 A (cornerNE4 a b)) && isTN4 (had4 A (transp4 (cornerNE4 a b)))

theorem thm_vandermonde_rank2_separation :
    isTN4 A_vand4 = true
    ∧ det4M A_vand4 = 1008
    ∧ all18CornersPass A_vand4 = true
    ∧ det4M (had4 A_vand4 V3) = -512 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact integer polynomial sign-change enclosure for q_4* in (6823278/10^7, 6823279/10^7). -/
theorem thm_q4_root_enclosure :
    (6823278 : Int)^3 + 6823278 * (10000000 : Int)^2 < (10000000 : Int)^3
    ∧ (10000000 : Int)^3 < (6823279 : Int)^3 + 6823279 * (10000000 : Int)^2 := by
  decide

/-- Exact integer enclosure for q_3* in (7861513/10^7, 7861514/10^7) via q^4 + q^2 = 1. -/
theorem thm_q3_root_enclosure :
    (7861513 : Int)^4 + (7861513 : Int)^2 * (10000000 : Int)^2 < (10000000 : Int)^4
    ∧ (10000000 : Int)^4 < (7861514 : Int)^4 + (7861514 : Int)^2 * (10000000 : Int)^2 := by
  decide

/-- Exact integer enclosure for q_dom in (455933/10^6, 455934/10^6) via
    2*(q + q^4 + q^9 + q^16) and rigorous geometric tail bound 2*q^25 / (1 - q^11). -/
theorem thm_qdom_lower_bound :
    let q : Int := 455933
    let d : Int := 1000000
    2 * (q * d^24 + q^4 * d^21 + q^9 * d^16 + q^16 * d^9) * (d^11 - q^11)
    + 2 * q^25 * d^11 < d^25 * (d^11 - q^11) := by
  decide

theorem thm_qdom_upper_bound :
    let q : Int := 455934
    let d : Int := 1000000
    d^16 < 2 * (q * d^15 + q^4 * d^12 + q^9 * d^7 + q^16) := by
  decide

end HadamardCoreTN
