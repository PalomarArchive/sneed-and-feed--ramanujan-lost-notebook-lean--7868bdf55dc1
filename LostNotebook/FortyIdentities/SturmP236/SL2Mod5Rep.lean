/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Exact `SL(2, ZMod 5)` Representation for the Rogers–Ramanujan Vector Modular Form

Constructs the exact 2-dimensional complex representation `rrRep5 : SL(2, ℤ) → Matrix (Fin 2) (Fin 2) ℂ`
factored through `SL(2, ZMod 5)` with entries in `(1 / 5) * ℤ[ζ₅]`, verified over all 120 elements
of `SL(2, ZMod 5)` via kernel `decide` (homomorphism, determinant `1`, unitarity
`Mᵀ * conj(M) = 1`, and conjugation `rep(diag(1, -1) g diag(1, -1)) = conj(rep(g))`).
-/

@[expose] public section

open Complex Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace LostNotebook.FortyIdentities.SturmP236

/-- Elements of `ℤ[ζ₅]` in the basis `(1, ζ₅, ζ₅², ζ₅³)` where `1 + ζ₅ + ζ₅² + ζ₅³ + ζ₅⁴ = 0`. -/
structure Q5 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving DecidableEq

/-- `2 × 2` matrices over `Q5`. -/
structure MatQ5 where
  m00 : Q5
  m01 : Q5
  m10 : Q5
  m11 : Q5
  deriving DecidableEq

def q5Add (x y : Q5) : Q5 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def q5Sub (x y : Q5) : Q5 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def q5Neg (x : Q5) : Q5 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def q5Scale (c : ℤ) (x : Q5) : Q5 :=
  ⟨c * x.c0, c * x.c1, c * x.c2, c * x.c3⟩

def q5MulZ (x : Q5) : Q5 :=
  ⟨-x.c3, x.c0 - x.c3, x.c1 - x.c3, x.c2 - x.c3⟩

def q5MulZPow : ℕ → Q5 → Q5
  | 0, x => x
  | k + 1, x => q5MulZ (q5MulZPow k x)

def q5Mul (x y : Q5) : Q5 :=
  let y1 := q5MulZ y
  let y2 := q5MulZ y1
  let y3 := q5MulZ y2
  q5Add (q5Add (q5Scale x.c0 y) (q5Scale x.c1 y1))
    (q5Add (q5Scale x.c2 y2) (q5Scale x.c3 y3))

def q5Conj (x : Q5) : Q5 :=
  ⟨x.c0 - x.c1, -x.c1, x.c3 - x.c1, x.c2 - x.c1⟩

def q5Zero : Q5 := ⟨0, 0, 0, 0⟩
def q5One : Q5 := ⟨1, 0, 0, 0⟩

def matQ5Mul (A B : MatQ5) : MatQ5 :=
  ⟨q5Add (q5Mul A.m00 B.m00) (q5Mul A.m01 B.m10),
   q5Add (q5Mul A.m00 B.m01) (q5Mul A.m01 B.m11),
   q5Add (q5Mul A.m10 B.m00) (q5Mul A.m11 B.m10),
   q5Add (q5Mul A.m10 B.m01) (q5Mul A.m11 B.m11)⟩

def matQ5Scale (c : ℤ) (A : MatQ5) : MatQ5 :=
  ⟨q5Scale c A.m00, q5Scale c A.m01, q5Scale c A.m10, q5Scale c A.m11⟩

def matQ5Conj (A : MatQ5) : MatQ5 :=
  ⟨q5Conj A.m00, q5Conj A.m01, q5Conj A.m10, q5Conj A.m11⟩

def matQ5Trans (A : MatQ5) : MatQ5 :=
  ⟨A.m00, A.m10, A.m01, A.m11⟩

def matQ5Id : MatQ5 := ⟨q5One, q5Zero, q5Zero, q5One⟩

def matQ5TPow (k : ℕ) : MatQ5 :=
  ⟨q5MulZPow (2 * k % 5) q5One, q5Zero, q5Zero, q5MulZPow (3 * k % 5) q5One⟩

def matQ5Diag (u : ZMod 5) : MatQ5 :=
  match u.val with
  | 1 => ⟨q5One, q5Zero, q5Zero, q5One⟩
  | 2 => ⟨q5Zero, q5Neg q5One, q5One, q5Zero⟩
  | 3 => ⟨q5Zero, q5One, q5Neg q5One, q5Zero⟩
  | _ => ⟨q5Neg q5One, q5Zero, q5Zero, q5Neg q5One⟩

def matQ5S5 : MatQ5 :=
  let sDiag : Q5 := ⟨-1, -2, -3, 1⟩
  let sOff : Q5 := ⟨-2, -4, -1, -3⟩
  ⟨sDiag, sOff, sOff, q5Neg sDiag⟩

def zmod5Inv (u : ZMod 5) : ZMod 5 :=
  match u.val with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

def rep5Mod5 (a b c d : ZMod 5) : MatQ5 :=
  if c = 0 then
    matQ5Scale 5 (matQ5Mul (matQ5Diag a) (matQ5TPow (zmod5Inv a * b).val))
  else
    let ci := zmod5Inv c
    matQ5Mul (matQ5Mul (matQ5TPow (a * ci).val) (matQ5Diag ci))
      (matQ5Mul matQ5S5 (matQ5TPow (ci * d).val))

private lemma rep5Mod5_mul_T : ∀ a b c d : ZMod 5, a * d - b * c = 1 →
    rep5Mod5 a (a + b) c (c + d) = matQ5Mul (rep5Mod5 a b c d) (matQ5TPow 1) := by decide +kernel

private lemma rep5Mod5_mul_S : ∀ a b c d : ZMod 5, a * d - b * c = 1 →
    matQ5Scale 5 (rep5Mod5 b (-a) d (-c)) = matQ5Mul (rep5Mod5 a b c d) matQ5S5 := by decide +kernel

private lemma rep5Mod5_det : ∀ a b c d : ZMod 5, a * d - b * c = 1 →
    let M := rep5Mod5 a b c d
    q5Sub (q5Mul M.m00 M.m11) (q5Mul M.m01 M.m10) = ⟨25, 0, 0, 0⟩ := by decide +kernel

private lemma rep5Mod5_unitary : ∀ a b c d : ZMod 5, a * d - b * c = 1 →
    let M := rep5Mod5 a b c d
    matQ5Mul (matQ5Trans M) (matQ5Conj M) = matQ5Scale 25 matQ5Id := by decide +kernel

private lemma rep5Mod5_conj : ∀ a b c d : ZMod 5, a * d - b * c = 1 →
    rep5Mod5 a (-b) (-c) d = matQ5Conj (rep5Mod5 a b c d) := by decide +kernel

private lemma rep5Mod5_one : rep5Mod5 1 0 0 1 = matQ5Scale 5 matQ5Id := by decide +kernel

/-- Primitive 5th root of unity `ζ₅ = exp(2πi / 5)`. -/
noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

theorem zeta5_pow_five : zeta5 ^ 5 = 1 := by
  rw [zeta5, ← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem zeta5_ne_one : zeta5 ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [zeta5, show 2 * ↑Real.pi * Complex.I / 5 = ↑(2 * Real.pi / 5) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hlt : Real.cos (2 * Real.pi / 5) < 1 := by
    have h1 : 0 < 2 * Real.pi / 5 := by positivity
    have h2 : 2 * Real.pi / 5 < Real.pi := by linarith [Real.pi_pos]
    have hmono := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨h1.le, h2.le⟩ h1
    simpa [Real.cos_zero] using hmono
  linarith

theorem zeta5_cyclotomic : 1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4 = 0 := by
  have hfac : (zeta5 - 1) * (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) = zeta5 ^ 5 - 1 := by
    ring
  rw [zeta5_pow_five, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr zeta5_ne_one)

/-- Evaluate an element of `Q5` at `ζ₅ ∈ ℂ`. -/
noncomputable def q5Eval (x : Q5) : ℂ :=
  (x.c0 : ℂ) + (x.c1 : ℂ) * zeta5 + (x.c2 : ℂ) * zeta5 ^ 2 + (x.c3 : ℂ) * zeta5 ^ 3

lemma q5Eval_zero : q5Eval q5Zero = 0 := by simp [q5Eval, q5Zero]
lemma q5Eval_one : q5Eval q5One = 1 := by simp [q5Eval, q5One]

lemma q5Eval_add (x y : Q5) : q5Eval (q5Add x y) = q5Eval x + q5Eval y := by
  simp only [q5Eval, q5Add, Int.cast_add]; ring

lemma q5Eval_sub (x y : Q5) : q5Eval (q5Sub x y) = q5Eval x - q5Eval y := by
  simp only [q5Eval, q5Sub, Int.cast_sub]; ring

lemma q5Eval_neg (x : Q5) : q5Eval (q5Neg x) = -q5Eval x := by
  simp only [q5Eval, q5Neg, Int.cast_neg]; ring

lemma q5Eval_scale (c : ℤ) (x : Q5) : q5Eval (q5Scale c x) = (c : ℂ) * q5Eval x := by
  simp only [q5Eval, q5Scale, Int.cast_mul]; ring

lemma q5Eval_mulZ (x : Q5) : q5Eval (q5MulZ x) = zeta5 * q5Eval x := by
  simp only [q5Eval, q5MulZ, Int.cast_neg, Int.cast_sub]
  linear_combination -(x.c3 : ℂ) * zeta5_cyclotomic

lemma q5Eval_mulZPow (k : ℕ) (x : Q5) : q5Eval (q5MulZPow k x) = zeta5 ^ k * q5Eval x := by
  induction k with
  | zero => simp [q5MulZPow]
  | succ k ih => rw [q5MulZPow, q5Eval_mulZ, ih, pow_succ']; ring

lemma q5Eval_mul (x y : Q5) : q5Eval (q5Mul x y) = q5Eval x * q5Eval y := by
  dsimp only [q5Mul]
  simp only [q5Eval_add, q5Eval_scale, q5Eval_mulZ]
  dsimp only [q5Eval]
  ring

lemma star_zeta5 : starRingEnd ℂ zeta5 = zeta5 ^ 4 := by
  rw [zeta5, show 2 * ↑Real.pi * Complex.I / 5 = ↑(2 * Real.pi / 5) * Complex.I by push_cast; ring,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_nat_mul]
  have hdiff : (4 : ℕ) * (↑(2 * Real.pi / 5) * Complex.I) - ↑(2 * Real.pi / 5) * -Complex.I =
      2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  have h := congrArg Complex.exp hdiff
  rw [Complex.exp_sub, Complex.exp_two_pi_mul_I] at h
  exact ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp h).symm

lemma q5Eval_conj (x : Q5) : q5Eval (q5Conj x) = starRingEnd ℂ (q5Eval x) := by
  simp only [q5Eval, q5Conj, Int.cast_sub, Int.cast_neg, map_add, map_mul, map_pow,
    map_intCast, star_zeta5]
  have hz8 : (zeta5 ^ 4) ^ 2 = zeta5 ^ 3 := by
    calc (zeta5 ^ 4) ^ 2 = zeta5 ^ 5 * zeta5 ^ 3 := by ring
      _ = zeta5 ^ 3 := by rw [zeta5_pow_five, one_mul]
  have hz12 : (zeta5 ^ 4) ^ 3 = zeta5 ^ 2 := by
    calc (zeta5 ^ 4) ^ 3 = (zeta5 ^ 5) ^ 2 * zeta5 ^ 2 := by ring
      _ = zeta5 ^ 2 := by rw [zeta5_pow_five, one_pow, one_mul]
  rw [hz8, hz12]
  linear_combination -(x.c1 : ℂ) * zeta5_cyclotomic

/-- Evaluate a `5`-scaled `MatQ5` into a `2 × 2` complex matrix `(1 / 5) * q5Eval(M)`. -/
noncomputable def matQ5Eval (M : MatQ5) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![q5Eval M.m00 / 5, q5Eval M.m01 / 5; q5Eval M.m10 / 5, q5Eval M.m11 / 5]

/-- Evaluate an unscaled `MatQ5` into a `2 × 2` complex matrix `q5Eval(M)`. -/
noncomputable def matQ5EvalRaw (M : MatQ5) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![q5Eval M.m00, q5Eval M.m01; q5Eval M.m10, q5Eval M.m11]

lemma matQ5Eval_eq_div (M : MatQ5) : matQ5Eval M = ((5 : ℂ)⁻¹) • matQ5EvalRaw M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matQ5Eval, matQ5EvalRaw, div_eq_inv_mul]

lemma matQ5EvalRaw_mul (A B : MatQ5) :
    matQ5EvalRaw (matQ5Mul A B) = matQ5EvalRaw A * matQ5EvalRaw B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matQ5EvalRaw, matQ5Mul, Matrix.mul_apply, Fin.sum_univ_two, q5Eval_add, q5Eval_mul]

lemma matQ5EvalRaw_scale (c : ℤ) (A : MatQ5) :
    matQ5EvalRaw (matQ5Scale c A) = (c : ℂ) • matQ5EvalRaw A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matQ5EvalRaw, matQ5Scale, q5Eval_scale]

lemma matQ5EvalRaw_id : matQ5EvalRaw matQ5Id = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matQ5EvalRaw, matQ5Id, q5Eval_one, q5Eval_zero]

lemma matQ5EvalRaw_TPow_one : matQ5EvalRaw (matQ5TPow 1) = !![zeta5 ^ 2, 0; 0, zeta5 ^ 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matQ5EvalRaw, matQ5TPow, q5Eval_mulZPow, q5Eval_one, q5Eval_zero]

/-- The `SL(2, ZMod 5)` complex matrix `ρ₅(γ)` attached to `γ ∈ SL(2, ℤ)`. -/
noncomputable def rrRep5 (γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  matQ5Eval (rep5Mod5 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1))

private lemma det_zmod5 (γ : SL(2, ℤ)) :
    (γ 0 0 : ZMod 5) * (γ 1 1 : ZMod 5) - (γ 0 1 : ZMod 5) * (γ 1 0 : ZMod 5) = 1 := by
  have h : (γ.1.det : ZMod 5) = 1 := by simp [γ.2]
  rw [Matrix.det_fin_two] at h
  simpa using h

theorem rrRep5_one : rrRep5 1 = 1 := by
  rw [rrRep5, matQ5Eval_eq_div]
  change ((5 : ℂ)⁻¹) • matQ5EvalRaw (rep5Mod5 1 0 0 1) = 1
  rw [rep5Mod5_one, matQ5EvalRaw_scale, matQ5EvalRaw_id, smul_smul]
  norm_num

theorem rrRep5_mul_T (γ : SL(2, ℤ)) :
    rrRep5 (γ * ModularGroup.T) = rrRep5 γ * !![zeta5 ^ 2, 0; 0, zeta5 ^ 3] := by
  have h := rep5Mod5_mul_T (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_zmod5 γ)
  have harg : rep5Mod5 ((γ * ModularGroup.T) 0 0) ((γ * ModularGroup.T) 0 1)
      ((γ * ModularGroup.T) 1 0) ((γ * ModularGroup.T) 1 1) =
      matQ5Mul (rep5Mod5 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)) (matQ5TPow 1) := by
    simpa [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two] using h
  rw [rrRep5, harg, rrRep5, matQ5Eval_eq_div, matQ5Eval_eq_div, matQ5EvalRaw_mul,
    matQ5EvalRaw_TPow_one, smul_mul_assoc]

theorem rrRep5_mul_S (γ : SL(2, ℤ)) :
    rrRep5 (γ * ModularGroup.S) = rrRep5 γ * matQ5Eval matQ5S5 := by
  have h := rep5Mod5_mul_S (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_zmod5 γ)
  have harg : matQ5Scale 5 (rep5Mod5 ((γ * ModularGroup.S) 0 0) ((γ * ModularGroup.S) 0 1)
      ((γ * ModularGroup.S) 1 0) ((γ * ModularGroup.S) 1 1)) =
      matQ5Mul (rep5Mod5 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)) matQ5S5 := by
    simpa [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two] using h
  have hraw := congrArg matQ5EvalRaw harg
  rw [matQ5EvalRaw_scale, matQ5EvalRaw_mul] at hraw
  rw [rrRep5, rrRep5, matQ5Eval_eq_div, matQ5Eval_eq_div, matQ5Eval_eq_div,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← hraw, smul_smul]
  congr 1; norm_num

theorem rrRep5_T : rrRep5 ModularGroup.T = !![zeta5 ^ 2, 0; 0, zeta5 ^ 3] := by
  simpa [rrRep5_one] using rrRep5_mul_T 1

theorem rrRep5_S : rrRep5 ModularGroup.S = matQ5Eval matQ5S5 := by
  simpa [rrRep5_one] using rrRep5_mul_S 1

theorem rrRep5_det (γ : SL(2, ℤ)) : (rrRep5 γ).det = 1 := by
  have h := rep5Mod5_det (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_zmod5 γ)
  have hev := congrArg q5Eval h
  rw [q5Eval_sub, q5Eval_mul, q5Eval_mul] at hev
  have h25 : q5Eval ⟨25, 0, 0, 0⟩ = (25 : ℂ) := by simp [q5Eval]
  rw [h25] at hev
  rw [rrRep5, matQ5Eval, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hev / 25

theorem rrRep5_mul (γ₁ γ₂ : SL(2, ℤ)) : rrRep5 (γ₁ * γ₂) = rrRep5 γ₁ * rrRep5 γ₂ := by
  have hmem : γ₂ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  revert γ₁
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∀ γ₁, rrRep5 (γ₁ * g) = rrRep5 γ₁ * rrRep5 g) ?_ ?_ ?_ ?_ hmem
  · intro g hg γ₁
    rcases hg with rfl | rfl
    · rw [rrRep5_mul_S, rrRep5_S]
    · rw [rrRep5_mul_T, rrRep5_T]
  · intro γ₁; rw [mul_one, rrRep5_one, mul_one]
  · intro x y _ _ ihx ihy γ₁
    rw [← mul_assoc, ihy, ihx, ihy x, Matrix.mul_assoc]
  · intro x _ ihx γ₁
    have h1 := ihx (γ₁ * x⁻¹)
    rw [inv_mul_cancel_right] at h1
    have h2 := ihx x⁻¹
    rw [inv_mul_cancel, rrRep5_one] at h2
    calc rrRep5 (γ₁ * x⁻¹)
        = rrRep5 (γ₁ * x⁻¹) * 1 := (Matrix.mul_one _).symm
      _ = rrRep5 (γ₁ * x⁻¹) * (rrRep5 x * rrRep5 x⁻¹) := by
          have hinv : rrRep5 x * rrRep5 x⁻¹ = 1 := by
            have hdet : IsUnit (rrRep5 x).det := by rw [rrRep5_det]; exact isUnit_one
            have hunit : IsUnit (rrRep5 x) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
            obtain ⟨u, hu⟩ := hunit
            have hmul : rrRep5 x⁻¹ * (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by rw [hu, ← h2]
            have huinv : rrRep5 x⁻¹ = (u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) := by
              calc rrRep5 x⁻¹ = rrRep5 x⁻¹ * ((u : Matrix (Fin 2) (Fin 2) ℂ) * ↑u⁻¹) := by simp
                _ = (rrRep5 x⁻¹ * ↑u) * ↑u⁻¹ := (Matrix.mul_assoc _ _ _).symm
                _ = ↑u⁻¹ := by rw [hmul, Matrix.one_mul]
            rw [← hu, huinv]; exact u.mul_inv
          rw [hinv]
      _ = (rrRep5 (γ₁ * x⁻¹) * rrRep5 x) * rrRep5 x⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = rrRep5 γ₁ * rrRep5 x⁻¹ := by rw [← h1]

private lemma matQ5Eval_map_conj (M : MatQ5) :
    (matQ5Eval M).map (starRingEnd ℂ) = matQ5Eval (matQ5Conj M) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matQ5Eval, matQ5Conj, q5Eval_conj, map_div₀, map_ofNat]

theorem rrRep5_unitary (γ : SL(2, ℤ)) :
    (rrRep5 γ)ᵀ * (rrRep5 γ).map (starRingEnd ℂ) = 1 := by
  have h := rep5Mod5_unitary (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_zmod5 γ)
  have hraw := congrArg matQ5EvalRaw h
  rw [matQ5EvalRaw_mul, matQ5EvalRaw_scale, matQ5EvalRaw_id] at hraw
  have htr : matQ5EvalRaw (matQ5Trans (rep5Mod5 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1))) =
      (matQ5EvalRaw (rep5Mod5 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)))ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [htr] at hraw
  rw [rrRep5, matQ5Eval_map_conj, matQ5Eval_eq_div, matQ5Eval_eq_div, Matrix.transpose_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, hraw, smul_smul]
  norm_num

theorem rrRep5_eq_of_zmod5_eq {γ₁ γ₂ : SL(2, ℤ)}
    (h00 : (γ₁ 0 0 : ZMod 5) = γ₂ 0 0) (h01 : (γ₁ 0 1 : ZMod 5) = γ₂ 0 1)
    (h10 : (γ₁ 1 0 : ZMod 5) = γ₂ 1 0) (h11 : (γ₁ 1 1 : ZMod 5) = γ₂ 1 1) :
    rrRep5 γ₁ = rrRep5 γ₂ := by
  simp only [rrRep5, h00, h01, h10, h11]

theorem rrRep5_eq_conj_of_zmod5_neg {γ₁ γ₂ : SL(2, ℤ)}
    (h00 : (γ₂ 0 0 : ZMod 5) = γ₁ 0 0) (h01 : (γ₂ 0 1 : ZMod 5) = -(γ₁ 0 1 : ZMod 5))
    (h10 : (γ₂ 1 0 : ZMod 5) = -(γ₁ 1 0 : ZMod 5)) (h11 : (γ₂ 1 1 : ZMod 5) = γ₁ 1 1) :
    rrRep5 γ₂ = (rrRep5 γ₁).map (starRingEnd ℂ) := by
  rw [rrRep5, h00, h01, h10, h11, rep5Mod5_conj _ _ _ _ (det_zmod5 γ₁), rrRep5,
    matQ5Eval_map_conj]

end LostNotebook.FortyIdentities.SturmP236
