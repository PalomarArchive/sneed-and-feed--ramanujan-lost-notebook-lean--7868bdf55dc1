/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm.EtaQuotients
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Exact 2-Dimensional Representation of `SL(2, ℤ / 5ℤ)` over `ℤ[ζ₅][1/5]`

Constructs the faithful 2-dimensional unitary representation `ρ₅ : SL(2, ℤ) → SL(2, ℂ)`
governing the modular transformations of the Rogers–Ramanujan vector `(q^{-1/60} G(q), q^{11/60} H(q))ᵀ`.

Every matrix in `ρ₅(SL(2, ℤ / 5ℤ))` lies in `(1/5) · M₂(ℤ[ζ₅])`. We store `5 · ρ₅(M)` as a
pure-integer `Mat2Z5` via the Bruhat normal form (with **zero** rational arithmetic or division),
verify multiplicativity on the generators `S, T`, unit determinant, and the `J`-conjugation
orthogonality `ρ₅(J M J)ᵀ · ρ₅(M) = I` purely in the Lean kernel (`decide`, zero `native_decide`),
and embed into `ℂ` via `ζ₅ ↦ exp(2πi / 5)`.
-/

@[expose] public section

open Complex Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Real

namespace LostNotebook.FortyIdentities.SturmP237

/-! ### Section 1: Pure-Integer Cyclotomic Ring `Z5 ≅ ℤ[ζ₅]` -/

section Cyclotomic5

/-- Concrete model of `ℤ[ζ₅]` as `c0 + c1 ζ₅ + c2 ζ₅² + c3 ζ₅³` modulo `1 + ζ₅ + ζ₅² + ζ₅³ + ζ₅⁴ = 0`. -/
@[ext]
structure Z5 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving DecidableEq

namespace Z5

def zero : Z5 := ⟨0, 0, 0, 0⟩
def one : Z5 := ⟨1, 0, 0, 0⟩
def ofInt (n : ℤ) : Z5 := ⟨n, 0, 0, 0⟩
def zeta : Z5 := ⟨0, 1, 0, 0⟩
def zeta2 : Z5 := ⟨0, 0, 1, 0⟩
def zeta3 : Z5 := ⟨0, 0, 0, 1⟩
def zeta4 : Z5 := ⟨-1, -1, -1, -1⟩

def add (x y : Z5) : Z5 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg (x : Z5) : Z5 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def sub (x y : Z5) : Z5 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def scale (k : ℤ) (x : Z5) : Z5 :=
  ⟨k * x.c0, k * x.c1, k * x.c2, k * x.c3⟩

/-- Multiplication in `ℤ[ζ₅]` using `ζ₅⁴ = -1 - ζ₅ - ζ₅² - ζ₅³`, `ζ₅⁵ = 1`, `ζ₅⁶ = ζ₅`. -/
def mul (x y : Z5) : Z5 :=
  let r4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let r5 := x.c2 * y.c3 + x.c3 * y.c2
  let r6 := x.c3 * y.c3
  ⟨x.c0 * y.c0 - r4 + r5,
   x.c0 * y.c1 + x.c1 * y.c0 - r4 + r6,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - r4,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 - r4⟩

/-- Primitive 5th root of unity `ζ₅ = exp(2πi / 5)` in `ℂ`. -/
noncomputable def zeta5C : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

theorem zeta5C_pow_five : zeta5C ^ 5 = 1 := by
  rw [zeta5C, ← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem zeta5C_ne_one : zeta5C ≠ 1 := by
  intro h
  rw [zeta5C, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h1 : (1 : ℂ) = 5 * (n : ℂ) := by
    have hmul := congrArg (· * 5) hn
    have hmul' : (2 * ↑Real.pi * Complex.I) * (1 : ℂ) =
        (2 * ↑Real.pi * Complex.I) * (5 * (n : ℂ)) := by
      linear_combination hmul
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 hpi) hI) hmul'
  have h1Z : (1 : ℤ) = 5 * n := by exact_mod_cast h1
  omega

theorem zeta5C_cyclotomic : 1 + zeta5C + zeta5C ^ 2 + zeta5C ^ 3 + zeta5C ^ 4 = 0 := by
  have hfac : (zeta5C - 1) * (1 + zeta5C + zeta5C ^ 2 + zeta5C ^ 3 + zeta5C ^ 4) = 0 := by
    linear_combination zeta5C_pow_five
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr zeta5C_ne_one)

/-- Embedding `ℤ[ζ₅] → ℂ` sending `ζ₅ ↦ exp(2πi / 5)`. -/
noncomputable def toComplex (x : Z5) : ℂ :=
  (x.c0 : ℂ) + (x.c1 : ℂ) * zeta5C + (x.c2 : ℂ) * zeta5C ^ 2 + (x.c3 : ℂ) * zeta5C ^ 3

theorem toComplex_zero : toComplex zero = 0 := by
  simp [toComplex, zero]

theorem toComplex_one : toComplex one = 1 := by
  simp [toComplex, one]

theorem toComplex_ofInt (n : ℤ) : toComplex (ofInt n) = (n : ℂ) := by
  simp [toComplex, ofInt]

theorem toComplex_add (x y : Z5) : toComplex (add x y) = toComplex x + toComplex y := by
  simp only [toComplex, add, Int.cast_add]
  ring

theorem toComplex_neg (x : Z5) : toComplex (neg x) = -toComplex x := by
  simp only [toComplex, neg, Int.cast_neg]
  ring

theorem toComplex_sub (x y : Z5) : toComplex (sub x y) = toComplex x - toComplex y := by
  simp only [toComplex, sub, Int.cast_sub]
  ring

theorem toComplex_scale (k : ℤ) (x : Z5) : toComplex (scale k x) = (k : ℂ) * toComplex x := by
  simp only [toComplex, scale, Int.cast_mul]
  ring

theorem toComplex_mul (x y : Z5) : toComplex (mul x y) = toComplex x * toComplex y := by
  simp only [toComplex, mul, Int.cast_add, Int.cast_sub, Int.cast_mul]
  have h4 : zeta5C ^ 4 = -1 - zeta5C - zeta5C ^ 2 - zeta5C ^ 3 := by
    linear_combination zeta5C_cyclotomic
  have h5 : zeta5C ^ 5 = 1 := zeta5C_pow_five
  have h6 : zeta5C ^ 6 = zeta5C := by linear_combination zeta5C * h5
  linear_combination
    -((x.c1 : ℂ) * (y.c3 : ℂ) + (x.c2 : ℂ) * (y.c2 : ℂ) + (x.c3 : ℂ) * (y.c1 : ℂ)) * h4 -
    ((x.c2 : ℂ) * (y.c3 : ℂ) + (x.c3 : ℂ) * (y.c2 : ℂ)) * h5 -
    ((x.c3 : ℂ) * (y.c3 : ℂ)) * h6

end Z5

end Cyclotomic5

/-! ### Section 2: Scaled Pure-Integer Bruhat Representation on `SL(2, ZMod 5)` -/

section RepSL2ZMod5

/-- Pure-integer 2×2 matrix over `Z5` (fast computable 4-tuple for kernel `decide`). -/
@[ext]
structure Mat2Z5 where
  a : Z5
  b : Z5
  c : Z5
  d : Z5
  deriving DecidableEq

namespace Mat2Z5

def id : Mat2Z5 := ⟨Z5.one, Z5.zero, Z5.zero, Z5.one⟩
def negId : Mat2Z5 := ⟨Z5.neg Z5.one, Z5.zero, Z5.zero, Z5.neg Z5.one⟩

def scale (k : ℤ) (X : Mat2Z5) : Mat2Z5 :=
  ⟨Z5.scale k X.a, Z5.scale k X.b, Z5.scale k X.c, Z5.scale k X.d⟩

def mul (X Y : Mat2Z5) : Mat2Z5 :=
  ⟨Z5.add (Z5.mul X.a Y.a) (Z5.mul X.b Y.c),
   Z5.add (Z5.mul X.a Y.b) (Z5.mul X.b Y.d),
   Z5.add (Z5.mul X.c Y.a) (Z5.mul X.d Y.c),
   Z5.add (Z5.mul X.c Y.b) (Z5.mul X.d Y.d)⟩

def transpose (X : Mat2Z5) : Mat2Z5 := ⟨X.a, X.c, X.b, X.d⟩
def det (X : Mat2Z5) : Z5 := Z5.sub (Z5.mul X.a X.d) (Z5.mul X.b X.c)

/-- `5 · S₅` in `M₂(ℤ[ζ₅])`:
`5 · (-1/√5)(ζ₅ - ζ₅⁴) = (-1, -2, -3, 1)` and `5 · (-1/√5)(ζ₅² - ζ₅³) = (-2, -4, -1, -3)`. -/
def S5x5 : Mat2Z5 :=
  let u : Z5 := ⟨-1, -2, -3, 1⟩
  let v : Z5 := ⟨-2, -4, -1, -3⟩
  ⟨u, v, v, Z5.neg u⟩

/-- Unscaled `T₅ = diag(ζ₅², ζ₅³)` in `M₂(ℤ[ζ₅])`. -/
def T5 : Mat2Z5 := ⟨Z5.zeta2, Z5.zero, Z5.zero, Z5.zeta3⟩

/-- `T₅^k` for `k : ZMod 5` (`T₅^5 = I`). -/
def T5Pow (k : ZMod 5) : Mat2Z5 :=
  match k.val with
  | 0 => id
  | 1 => T5
  | 2 => mul T5 T5
  | 3 => mul (mul T5 T5) T5
  | _ => mul (mul (mul T5 T5) T5) T5

/-- Unscaled diagonal Bruhat image `D(a)` for `a ∈ (ZMod 5)ˣ`. -/
def D5 (a : ZMod 5) : Mat2Z5 :=
  match a.val with
  | 1 => id
  | 2 => ⟨Z5.zero, Z5.neg Z5.one, Z5.one, Z5.zero⟩
  | 3 => ⟨Z5.zero, Z5.one, Z5.neg Z5.one, Z5.zero⟩
  | _ => negId

/-- Explicit inverse in `ZMod 5` (avoids `Nat.gcdA` so kernel `decide` reduces instantly). -/
def inv5 (a : ZMod 5) : ZMod 5 :=
  match a.val with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

/-- Explicit Bruhat normal form for `5 · ρ₅(M)` in `M₂(ℤ[ζ₅])` (zero divisions!):
* If `c = 0`: `5 · (D(a) · T^(a⁻¹ b))`.
* If `c ≠ 0`: `T^(a c⁻¹) · D(c⁻¹) · (5 · S₅) · T^(c⁻¹ d)`. -/
def rho5x5 (a b c d : ZMod 5) : Mat2Z5 :=
  if c = 0 then
    scale 5 (mul (D5 a) (T5Pow (inv5 a * b)))
  else
    mul (mul (mul (T5Pow (a * inv5 c)) (D5 (inv5 c))) S5x5) (T5Pow (inv5 c * d))

/-- Raw complex 2×2 matrix realization of `Mat2Z5` (unscaled). -/
noncomputable def toMatRaw (X : Mat2Z5) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![X.a.toComplex, X.b.toComplex; X.c.toComplex, X.d.toComplex]

theorem toMatRaw_id : id.toMatRaw = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatRaw, id, Z5.toComplex_one, Z5.toComplex_zero]

theorem toMatRaw_scale (k : ℤ) (X : Mat2Z5) :
    (scale k X).toMatRaw = (k : ℂ) • X.toMatRaw := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatRaw, scale, Z5.toComplex_scale]

theorem toMatRaw_mul (X Y : Mat2Z5) : (mul X Y).toMatRaw = X.toMatRaw * Y.toMatRaw := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatRaw, mul, Matrix.mul_apply, Fin.sum_univ_two, Z5.toComplex_add, Z5.toComplex_mul]

theorem toMatRaw_transpose (X : Mat2Z5) : X.transpose.toMatRaw = X.toMatRawᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatRaw, transpose]

theorem toMatRaw_det (X : Mat2Z5) : X.toMatRaw.det = X.det.toComplex := by
  rw [Matrix.det_fin_two]
  simp [toMatRaw, det, Z5.toComplex_sub, Z5.toComplex_mul]

-- Kernel-verified finite identities over all 120 elements of SL(2, ZMod 5) (zero native_decide!)

private lemma rho5x5_one : rho5x5 1 0 0 1 = scale 5 id := by decide
private lemma rho5x5_S : rho5x5 0 (-1) 1 0 = S5x5 := by decide
private lemma rho5x5_T : rho5x5 1 1 0 1 = scale 5 T5 := by decide
private lemma S5x5_det : S5x5.det = Z5.ofInt 25 := by decide
private lemma T5_det : T5.det = Z5.one := by decide
private lemma S5x5_J_conj : mul S5x5.transpose (rho5x5 0 1 (-1) 0) = scale 25 id := by decide
private lemma T5_J_conj : mul T5.transpose (T5Pow 4) = id := by decide

private lemma rho5x5_mul_S_c0 : ∀ a b : ZMod 5, a ≠ 0 →
    scale 5 (rho5x5 b (-a) (inv5 a) 0) = mul (rho5x5 a b 0 (inv5 a)) S5x5 := by decide

private lemma rho5x5_mul_S_cne : ∀ a c d : ZMod 5, c ≠ 0 →
    scale 5 (rho5x5 ((a * d - 1) * inv5 c) (-a) d (-c)) =
      mul (rho5x5 a ((a * d - 1) * inv5 c) c d) S5x5 := by decide

private lemma inv5_mul_self : ∀ a : ZMod 5, a ≠ 0 → a * inv5 a = 1 := by decide
private lemma mul_inv5_self : ∀ a : ZMod 5, a ≠ 0 → inv5 a * a = 1 := by decide

private lemma rho5x5_mul_S (a b c d : ZMod 5) (hdet : a * d - b * c = 1) :
    scale 5 (rho5x5 b (-a) d (-c)) = mul (rho5x5 a b c d) S5x5 := by
  by_cases hc : c = 0
  · subst hc
    have ha : a ≠ 0 := fun h0 ↦ by simp [h0] at hdet; exact (by decide : (0 : ZMod 5) ≠ 1) hdet
    have hd : d = inv5 a := by
      have h1 : a * d = 1 := by simpa using hdet
      calc d = (inv5 a * a) * d := by rw [mul_inv5_self a ha, one_mul]
        _ = inv5 a * (a * d) := by rw [mul_assoc]
        _ = inv5 a := by rw [h1, mul_one]
    subst hd
    simpa using rho5x5_mul_S_c0 a b ha
  · have hb : b = (a * d - 1) * inv5 c := by
      have h1 : b * c = a * d - 1 := by linear_combination -hdet
      calc b = b * (c * inv5 c) := by rw [inv5_mul_self c hc, mul_one]
        _ = (b * c) * inv5 c := by rw [mul_assoc]
        _ = (a * d - 1) * inv5 c := by rw [h1]
    rw [hb]
    exact rho5x5_mul_S_cne a c d hc

private lemma T5Pow_add_one : ∀ k : ZMod 5, T5Pow (k + 1) = mul (T5Pow k) T5 := by decide

private lemma z5_mul_assoc (x y z : Z5) : Z5.mul (Z5.mul x y) z = Z5.mul x (Z5.mul y z) := by
  ext <;> simp [Z5.mul] <;> ring

private lemma z5_mul_add (x y z : Z5) : Z5.mul x (Z5.add y z) = Z5.add (Z5.mul x y) (Z5.mul x z) := by
  ext <;> simp [Z5.mul, Z5.add] <;> ring

private lemma z5_add_mul (x y z : Z5) : Z5.mul (Z5.add x y) z = Z5.add (Z5.mul x z) (Z5.mul y z) := by
  ext <;> simp [Z5.mul, Z5.add] <;> ring

private lemma z5_add_assoc (x y z : Z5) : Z5.add (Z5.add x y) z = Z5.add x (Z5.add y z) := by
  ext <;> simp [Z5.add] <;> ring

private lemma z5_add_comm (x y : Z5) : Z5.add x y = Z5.add y x := by
  ext <;> simp [Z5.add] <;> ring

private lemma z5_scale_mul_left (k : ℤ) (x y : Z5) :
    Z5.mul (Z5.scale k x) y = Z5.scale k (Z5.mul x y) := by
  ext <;> simp [Z5.mul, Z5.scale] <;> ring

private lemma z5_scale_add (k : ℤ) (x y : Z5) :
    Z5.add (Z5.scale k x) (Z5.scale k y) = Z5.scale k (Z5.add x y) := by
  ext <;> simp [Z5.add, Z5.scale] <;> ring

private lemma mat_mul_assoc (X Y Z : Mat2Z5) : mul (mul X Y) Z = mul X (mul Y Z) := by
  apply Mat2Z5.ext <;>
    simp only [mul, z5_add_mul, z5_mul_add, z5_mul_assoc, z5_add_assoc] <;>
    exact congrArg (Z5.add _) (by rw [← z5_add_assoc, z5_add_comm (Z5.mul _ _), z5_add_assoc])

private lemma mat_scale_mul_left (k : ℤ) (X Y : Mat2Z5) :
    mul (scale k X) Y = scale k (mul X Y) := by
  ext <;> simp [mul, scale, z5_scale_mul_left, z5_scale_add]

private lemma rho5x5_mul_T (a b c d : ZMod 5) (hdet : a * d - b * c = 1) :
    rho5x5 a (a + b) c (c + d) = mul (rho5x5 a b c d) T5 := by
  unfold rho5x5
  by_cases hc : c = 0
  · subst hc
    have ha : a ≠ 0 := fun h0 ↦ by simp [h0] at hdet; exact (by decide : (0 : ZMod 5) ≠ 1) hdet
    have hk : inv5 a * (a + b) = inv5 a * b + 1 := by
      rw [mul_add, mul_inv5_self a ha, add_comm]
    simp only [↓reduceIte, hk, T5Pow_add_one, ← mat_mul_assoc, mat_scale_mul_left]
  · have hk : inv5 c * (c + d) = inv5 c * d + 1 := by
      rw [mul_add, mul_inv5_self c hc, add_comm]
    simp only [hc, ↓reduceIte, hk, T5Pow_add_one, ← mat_mul_assoc]

end Mat2Z5

/-! ### Section 3: Lifted Homomorphism `rho5 : SL(2, ℤ) → Matrix (Fin 2) (Fin 2) ℂ` -/

/-- `5 · ρ₅(γ)` factored through `SL(2, ZMod 5)`. -/
def rho5x5SL (γ : SL(2, ℤ)) : Mat2Z5 :=
  Mat2Z5.rho5x5 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)

private lemma det_zmod5 (γ : SL(2, ℤ)) :
    (γ 0 0 : ZMod 5) * (γ 1 1 : ZMod 5) - (γ 0 1 : ZMod 5) * (γ 1 0 : ZMod 5) = 1 := by
  have h : (γ.1.det : ZMod 5) = 1 := by simp [γ.2]
  rw [Matrix.det_fin_two] at h
  simpa using h

/-- The complex 2×2 matrix representation `ρ₅ : SL(2, ℤ) → SL(2, ℂ)`. -/
noncomputable def rho5 (γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((5 : ℂ)⁻¹) • (rho5x5SL γ).toMatRaw

theorem rho5_one : rho5 1 = 1 := by
  rw [rho5, rho5x5SL]
  change ((5 : ℂ)⁻¹) • (Mat2Z5.rho5x5 1 0 0 1).toMatRaw = 1
  rw [Mat2Z5.rho5x5_one, Mat2Z5.toMatRaw_scale, Mat2Z5.toMatRaw_id, smul_smul]
  norm_num

theorem rho5_S : rho5 ModularGroup.S = ((5 : ℂ)⁻¹) • Mat2Z5.S5x5.toMatRaw := by
  rw [rho5, rho5x5SL]
  change ((5 : ℂ)⁻¹) • (Mat2Z5.rho5x5 0 (-1) 1 0).toMatRaw = _
  rw [Mat2Z5.rho5x5_S]

theorem rho5_T : rho5 ModularGroup.T = Mat2Z5.T5.toMatRaw := by
  rw [rho5, rho5x5SL]
  change ((5 : ℂ)⁻¹) • (Mat2Z5.rho5x5 1 1 0 1).toMatRaw = _
  rw [Mat2Z5.rho5x5_T, Mat2Z5.toMatRaw_scale, smul_smul]
  norm_num

private lemma rho5_mul_S (γ : SL(2, ℤ)) :
    rho5 (γ * ModularGroup.S) = rho5 γ * rho5 ModularGroup.S := by
  have h := Mat2Z5.rho5x5_mul_S (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_zmod5 γ)
  have hmat : Mat2Z5.scale 5 (rho5x5SL (γ * ModularGroup.S)) =
      Mat2Z5.mul (rho5x5SL γ) Mat2Z5.S5x5 := by
    simpa [rho5x5SL, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two] using h
  have hC := congrArg Mat2Z5.toMatRaw hmat
  rw [Mat2Z5.toMatRaw_scale, Mat2Z5.toMatRaw_mul] at hC
  rw [rho5, rho5, rho5_S, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hC, smul_smul]
  congr 1; norm_num

private lemma rho5_mul_T (γ : SL(2, ℤ)) :
    rho5 (γ * ModularGroup.T) = rho5 γ * rho5 ModularGroup.T := by
  have h := Mat2Z5.rho5x5_mul_T (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (det_zmod5 γ)
  have hmat : rho5x5SL (γ * ModularGroup.T) = Mat2Z5.mul (rho5x5SL γ) Mat2Z5.T5 := by
    simpa [rho5x5SL, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two] using h
  rw [rho5, rho5, rho5_T, hmat, Mat2Z5.toMatRaw_mul, Matrix.smul_mul]

private lemma rho5_det_S : (rho5 ModularGroup.S).det = 1 := by
  rw [rho5_S, Matrix.det_smul, Fintype.card_fin, Mat2Z5.toMatRaw_det, Mat2Z5.S5x5_det,
    Z5.toComplex_ofInt]
  norm_num

private lemma rho5_det_T : (rho5 ModularGroup.T).det = 1 := by
  rw [rho5_T, Mat2Z5.toMatRaw_det, Mat2Z5.T5_det, Z5.toComplex_one]

/-- `(rho5 γ).det = 1` for all `γ ∈ SL(2, ℤ)` (by induction on `{S, T}`). -/
theorem rho5_det (γ : SL(2, ℤ)) : (rho5 γ).det = 1 := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  have hmul_det : ∀ g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)),
      ∀ γ₁ : SL(2, ℤ), (rho5 (γ₁ * g)).det = (rho5 γ₁).det := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ ↦ ∀ γ₁, (rho5 (γ₁ * g)).det = (rho5 γ₁).det) ?_ ?_ ?_ ?_ hg
    · intro x hx γ₁
      rcases hx with rfl | rfl
      · rw [rho5_mul_S, Matrix.det_mul, rho5_det_S, mul_one]
      · rw [rho5_mul_T, Matrix.det_mul, rho5_det_T, mul_one]
    · intro γ₁; rw [mul_one]
    · intro x y _ _ ihx ihy γ₁; rw [← mul_assoc, ihy, ihx]
    · intro x _ ihx γ₁
      have h1 := ihx (γ₁ * x⁻¹)
      rw [inv_mul_cancel_right] at h1
      exact h1.symm
  have h := hmul_det γ hmem 1
  rw [one_mul, rho5_one, Matrix.det_one] at h
  exact h

/-- `ρ₅ : SL(2, ℤ) → Matrix (Fin 2) (Fin 2) ℂ` is multiplicative on all of `SL(2, ℤ)`. -/
theorem rho5_mul (γ₁ γ₂ : SL(2, ℤ)) : rho5 (γ₁ * γ₂) = rho5 γ₁ * rho5 γ₂ := by
  have hmem : γ₂ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  revert γ₁
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∀ γ₁, rho5 (γ₁ * g) = rho5 γ₁ * rho5 g) ?_ ?_ ?_ ?_ hmem
  · intro g hg γ₁
    rcases hg with rfl | rfl
    · exact rho5_mul_S γ₁
    · exact rho5_mul_T γ₁
  · intro γ₁
    rw [mul_one, rho5_one, Matrix.mul_one]
  · intro x y _ _ ihx ihy γ₁
    rw [← mul_assoc, ihy, ihx, ihy x, Matrix.mul_assoc]
  · intro x _ ihx γ₁
    have h1 := ihx (γ₁ * x⁻¹)
    rw [inv_mul_cancel_right] at h1
    have h2 := ihx x⁻¹
    rw [inv_mul_cancel, rho5_one] at h2
    have hdet : IsUnit (rho5 x).det := by rw [rho5_det]; exact isUnit_one
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (rho5 x)).mpr hdet
    have hleft : rho5 x⁻¹ * (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by rw [hu]; exact h2.symm
    have hinv_eq : rho5 x⁻¹ = ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc rho5 x⁻¹
          = rho5 x⁻¹ * ((u : Matrix (Fin 2) (Fin 2) ℂ) *
              ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = (rho5 x⁻¹ * (u : Matrix (Fin 2) (Fin 2) ℂ)) *
              ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
              rw [Matrix.mul_assoc]
        _ = ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
              rw [hleft, Matrix.one_mul]
    have hcomm : rho5 x * rho5 x⁻¹ = 1 := by
      rw [← hu, hinv_eq, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc rho5 (γ₁ * x⁻¹)
        = rho5 (γ₁ * x⁻¹) * (rho5 x * rho5 x⁻¹) := by rw [hcomm, Matrix.mul_one]
      _ = (rho5 (γ₁ * x⁻¹) * rho5 x) * rho5 x⁻¹ := by rw [Matrix.mul_assoc]
      _ = rho5 γ₁ * rho5 x⁻¹ := by rw [← h1]

/-- If `γ₁ ≡ γ₂ (mod 5)`, then `rho5 γ₁ = rho5 γ₂`. -/
theorem rho5_congr_mod5 {γ₁ γ₂ : SL(2, ℤ)}
    (h00 : (γ₁ 0 0 : ZMod 5) = γ₂ 0 0) (h01 : (γ₁ 0 1 : ZMod 5) = γ₂ 0 1)
    (h10 : (γ₁ 1 0 : ZMod 5) = γ₂ 1 0) (h11 : (γ₁ 1 1 : ZMod 5) = γ₂ 1 1) :
    rho5 γ₁ = rho5 γ₂ := by
  simp only [rho5, rho5x5SL, h00, h01, h10, h11]

/-- `J`-conjugation `[[a, b], [c, d]] ↦ [[a, -b], [-c, d]]` as an automorphism of `SL(2, ℤ)`. -/
def conjJ (γ : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    rw [Matrix.det_fin_two]
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hdet⟩

private lemma conjJ_one : conjJ 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjJ]

private lemma conjJ_mul (γ₁ γ₂ : SL(2, ℤ)) : conjJ (γ₁ * γ₂) = conjJ γ₁ * conjJ γ₂ := by
  apply Subtype.ext
  change (conjJ (γ₁ * γ₂)).1 = (conjJ γ₁).1 * (conjJ γ₂).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma conjJ_inv (γ : SL(2, ℤ)) : conjJ γ⁻¹ = (conjJ γ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← conjJ_mul, inv_mul_cancel, conjJ_one]

/-- `(rho5 γ)ᵀ * rho5 (conjJ γ) = 1` for all `γ ∈ SL(2, ℤ)` (proved by induction on `{S, T}`). -/
theorem rho5_transpose_mul_conjJ (γ : SL(2, ℤ)) : (rho5 γ)ᵀ * rho5 (conjJ γ) = 1 := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  refine Subgroup.closure_induction
    (p := fun g _ ↦ (rho5 g)ᵀ * rho5 (conjJ g) = 1) ?_ ?_ ?_ ?_ hmem
  · intro g hg
    rcases hg with rfl | rfl
    · rw [rho5_S, rho5, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Mat2Z5.toMatRaw_transpose, ← Mat2Z5.toMatRaw_mul]
      have hcs : rho5x5SL (conjJ ModularGroup.S) = Mat2Z5.rho5x5 0 1 (-1) 0 := by
        simp [rho5x5SL, conjJ, ModularGroup.S]
      rw [hcs, Mat2Z5.S5x5_J_conj, Mat2Z5.toMatRaw_scale, Mat2Z5.toMatRaw_id, smul_smul]
      norm_num
    · rw [rho5_T, rho5]
      have hct : rho5x5SL (conjJ ModularGroup.T) = Mat2Z5.scale 5 (Mat2Z5.T5Pow 4) := by
        have h : Mat2Z5.rho5x5 1 (-1) 0 1 = Mat2Z5.scale 5 (Mat2Z5.T5Pow 4) := by decide
        simpa [rho5x5SL, conjJ, ModularGroup.T] using h
      rw [hct, Mat2Z5.toMatRaw_scale, smul_smul, Int.cast_ofNat,
        show (5 : ℂ)⁻¹ * (5 : ℂ) = 1 by norm_num, one_smul,
        ← Mat2Z5.toMatRaw_transpose, ← Mat2Z5.toMatRaw_mul, Mat2Z5.T5_J_conj, Mat2Z5.toMatRaw_id]
  · rw [conjJ_one, rho5_one, Matrix.transpose_one, Matrix.mul_one]
  · intro x y _ _ ihx ihy
    rw [conjJ_mul, rho5_mul, rho5_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (rho5 x)ᵀ, ihx, Matrix.one_mul, ihy]
  · intro x _ ihx
    have hmul : (rho5 x⁻¹)ᵀ * ((rho5 x)ᵀ * rho5 (conjJ x)) * rho5 (conjJ x⁻¹) =
        (rho5 x⁻¹)ᵀ * rho5 (conjJ x⁻¹) := by
      rw [ihx, Matrix.mul_one]
    have h1 : (rho5 x⁻¹)ᵀ * (rho5 x)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← rho5_mul, mul_inv_cancel, rho5_one, Matrix.transpose_one]
    have h2 : rho5 (conjJ x) * rho5 (conjJ x⁻¹) = 1 := by
      rw [← rho5_mul, ← conjJ_mul, mul_inv_cancel, conjJ_one, rho5_one]
    calc (rho5 x⁻¹)ᵀ * rho5 (conjJ x⁻¹)
        = ((rho5 x⁻¹)ᵀ * (rho5 x)ᵀ) * (rho5 (conjJ x) * rho5 (conjJ x⁻¹)) := by
            rw [← hmul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, h2, Matrix.mul_one]

/-- If `γ₂ ≡ J · γ₁ · J (mod 5)` (off-diagonal entries negated mod 5), then
`rho5 γ₁ᵀ * rho5 γ₂ = 1`. -/
theorem rho5_transpose_mul_J_conj {γ₁ γ₂ : SL(2, ℤ)}
    (h00 : (γ₂ 0 0 : ZMod 5) = γ₁ 0 0) (h01 : (γ₂ 0 1 : ZMod 5) = -(γ₁ 0 1 : ZMod 5))
    (h10 : (γ₂ 1 0 : ZMod 5) = -(γ₁ 1 0 : ZMod 5)) (h11 : (γ₂ 1 1 : ZMod 5) = γ₁ 1 1) :
    (rho5 γ₁)ᵀ * rho5 γ₂ = 1 := by
  have heq : rho5 γ₂ = rho5 (conjJ γ₁) := by
    apply rho5_congr_mod5
    · simpa [conjJ] using h00
    · simpa [conjJ] using h01
    · simpa [conjJ] using h10
    · simpa [conjJ] using h11
  rw [heq]
  exact rho5_transpose_mul_conjJ γ₁

/-- Explicit complex values of `rho5 T = diag(ζ₅², ζ₅³)`. -/
theorem rho5_T_entries :
    rho5 ModularGroup.T 0 0 = Z5.zeta5C ^ 2 ∧
    rho5 ModularGroup.T 0 1 = 0 ∧
    rho5 ModularGroup.T 1 0 = 0 ∧
    rho5 ModularGroup.T 1 1 = Z5.zeta5C ^ 3 := by
  rw [rho5_T]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Mat2Z5.toMatRaw, Mat2Z5.T5, Z5.toComplex, Z5.zeta2, Z5.zeta3, Z5.zero]

/-- Explicit complex values of `rho5 S = (-1/√5) [[ζ₅ - ζ₅⁴, ζ₅² - ζ₅³], [ζ₅² - ζ₅³, -(ζ₅ - ζ₅⁴)]]`. -/
theorem rho5_S_entries :
    let z := Z5.zeta5C
    let s5 := z + z ^ 4 - z ^ 2 - z ^ 3
    rho5 ModularGroup.S 0 0 = -(z - z ^ 4) / s5 ∧
    rho5 ModularGroup.S 0 1 = -(z ^ 2 - z ^ 3) / s5 ∧
    rho5 ModularGroup.S 1 0 = -(z ^ 2 - z ^ 3) / s5 ∧
    rho5 ModularGroup.S 1 1 = (z - z ^ 4) / s5 := by
  intro z s5
  let s5Z : Z5 := ⟨-1, 0, -2, -2⟩
  let uZ : Z5 := ⟨-1, -2, -3, 1⟩
  let vZ : Z5 := ⟨-2, -4, -1, -3⟩
  have hcyc : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := Z5.zeta5C_cyclotomic
  have hs5_eq : s5Z.toComplex = s5 := by
    simp only [s5Z, Z5.toComplex, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat,
      zero_mul, add_zero, s5, z]
    linear_combination -hcyc
  have hs5_sq : s5 ^ 2 = 5 := by
    have hmul : Z5.mul s5Z s5Z = Z5.ofInt 5 := by decide
    have hC := congrArg Z5.toComplex hmul
    rw [Z5.toComplex_mul, hs5_eq, Z5.toComplex_ofInt] at hC
    simpa [sq] using hC
  have hs5_ne : s5 ≠ 0 := by
    intro h0; rw [h0] at hs5_sq; norm_num at hs5_sq
  have hz4_eq : Z5.zeta4.toComplex = z ^ 4 := by
    simp only [Z5.zeta4, Z5.toComplex, Int.cast_neg, Int.cast_one, z]
    linear_combination -hcyc
  have hu : (5 : ℂ)⁻¹ * uZ.toComplex = -(z - z ^ 4) / s5 := by
    have hmul : Z5.mul uZ s5Z = Z5.scale (-5) (Z5.sub Z5.zeta Z5.zeta4) := by decide
    have hC := congrArg Z5.toComplex hmul
    rw [Z5.toComplex_mul, hs5_eq, Z5.toComplex_scale, Z5.toComplex_sub, hz4_eq] at hC
    have hzeta : Z5.zeta.toComplex = z := by simp [Z5.zeta, Z5.toComplex, z]
    rw [hzeta] at hC
    rw [eq_div_iff hs5_ne]
    linear_combination (5 : ℂ)⁻¹ * hC
  have hv : (5 : ℂ)⁻¹ * vZ.toComplex = -(z ^ 2 - z ^ 3) / s5 := by
    have hmul : Z5.mul vZ s5Z = Z5.scale (-5) (Z5.sub Z5.zeta2 Z5.zeta3) := by decide
    have hC := congrArg Z5.toComplex hmul
    rw [Z5.toComplex_mul, hs5_eq, Z5.toComplex_scale, Z5.toComplex_sub] at hC
    have hzeta2 : Z5.zeta2.toComplex = z ^ 2 := by simp [Z5.zeta2, Z5.toComplex, z]
    have hzeta3 : Z5.zeta3.toComplex = z ^ 3 := by simp [Z5.zeta3, Z5.toComplex, z]
    rw [hzeta2, hzeta3] at hC
    rw [eq_div_iff hs5_ne]
    linear_combination (5 : ℂ)⁻¹ * hC
  rw [rho5_S]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Mat2Z5.toMatRaw, Mat2Z5.S5x5, uZ] using hu
  · simpa [Mat2Z5.toMatRaw, Mat2Z5.S5x5, vZ] using hv
  · simpa [Mat2Z5.toMatRaw, Mat2Z5.S5x5, vZ] using hv
  · change (5 : ℂ)⁻¹ * (Z5.neg uZ).toComplex = (z - z ^ 4) / s5
    rw [Z5.toComplex_neg, mul_neg, hu, neg_div, neg_neg]

end RepSL2ZMod5

end LostNotebook.FortyIdentities.SturmP237
