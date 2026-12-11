/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Wave3.GeneralizedMockP2

/-!
# Pythagorean `a² + b² = 4` Recurrence Engine for `f_a(q)` (Lost Notebook, Book p. 2)

This module builds the algebraic engine over `ℤ[i][z, z⁻¹]⟦q⟧` used by
`LostNotebook.Wave3.GeneralizedMockP2Pyth` to prove Ramanujan's general Pythagorean identity
(`a² + b² = 4`) for `f_a(q)`:

1. Concrete Gaussian integers `GaussInt` (`ℤ[i]`), the Laurent ring `LG = LaurentPolynomial GaussInt`,
   its scaling/evaluation homomorphisms, and the universal ring `PythRing = ℤ[A, B] / (A² + B² - 4)`
   together with injectivity of `pythToLaurent : PythRing →+* LG`.
2. Coefficient extraction `zCoeff n : LG⟦X⟧ → GaussInt⟦X⟧` and the Jacobi triple products
   `P4Series`, `j4Series`, `jNegIZSeries`.
3. Bilateral decomposition `PhiSeries = ∑_{r ∈ ℤ} uTerm r`, the unified 1-step `z`-difference
   `zCoeff_uTerm_diff`, vanishing of the telescoping defect `deltaU r n = 0`, and the master
   `z`-shift recurrence `zCoeff_PhiSeries_rec`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook
open LostNotebook.MockTheta.ThirdOrderInternal
open LaurentPolynomial (T)
open scoped Polynomial

namespace LostNotebook.Wave3.GeneralizedMockP2

/-! ### Part 1: Gaussian Integers `GaussInt`, Laurent Homomorphisms, and `PythRing` -/

/-- Concrete Gaussian integers `ℤ[i]` (`i² = -1`). -/
@[ext]
structure GaussInt where
  re : ℤ
  im : ℤ

namespace GaussInt

instance : Zero GaussInt := ⟨⟨0, 0⟩⟩
instance : One GaussInt := ⟨⟨1, 0⟩⟩
instance : Add GaussInt := ⟨fun u v ↦ ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg GaussInt := ⟨fun u ↦ ⟨-u.re, -u.im⟩⟩
instance : Sub GaussInt := ⟨fun u v ↦ ⟨u.re - v.re, u.im - v.im⟩⟩
instance : Mul GaussInt := ⟨fun u v ↦ ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re⟩⟩

@[simp] lemma zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] lemma one_re : (1 : GaussInt).re = 1 := rfl
@[simp] lemma one_im : (1 : GaussInt).im = 0 := rfl
@[simp] lemma add_re (u v : GaussInt) : (u + v).re = u.re + v.re := rfl
@[simp] lemma add_im (u v : GaussInt) : (u + v).im = u.im + v.im := rfl
@[simp] lemma neg_re (u : GaussInt) : (-u).re = -u.re := rfl
@[simp] lemma neg_im (u : GaussInt) : (-u).im = -u.im := rfl
@[simp] lemma sub_re (u v : GaussInt) : (u - v).re = u.re - v.re := rfl
@[simp] lemma sub_im (u v : GaussInt) : (u - v).im = u.im - v.im := rfl
@[simp] lemma mul_re (u v : GaussInt) : (u * v).re = u.re * v.re - u.im * v.im := rfl
@[simp] lemma mul_im (u v : GaussInt) : (u * v).im = u.re * v.im + u.im * v.re := rfl

instance : CommRing GaussInt where
  add_assoc u v w := by ext <;> simp <;> ring
  zero_add u := by ext <;> simp
  add_zero u := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext <;> simp
  add_comm u v := by ext <;> simp <;> ring
  mul_assoc u v w := by ext <;> simp <;> ring
  one_mul u := by ext <;> simp
  mul_one u := by ext <;> simp
  left_distrib u v w := by ext <;> simp <;> ring
  right_distrib u v w := by ext <;> simp <;> ring
  zero_mul u := by ext <;> simp
  mul_zero u := by ext <;> simp
  mul_comm u v := by ext <;> simp <;> ring
  sub_eq_add_neg u v := by ext <;> simp [sub_eq_add_neg]

instance : Nontrivial GaussInt := ⟨⟨0, 1, fun h ↦ by have := congrArg GaussInt.re h; simp at this⟩⟩

instance : NoZeroDivisors GaussInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {u v} huv := by
    have hre : u.re * v.re - u.im * v.im = 0 := congrArg GaussInt.re huv
    have him : u.re * v.im + u.im * v.re = 0 := congrArg GaussInt.im huv
    have hnorm : (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) = 0 := by
      have : (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) =
          (u.re * v.re - u.im * v.im) ^ 2 + (u.re * v.im + u.im * v.re) ^ 2 := by ring
      rw [this, hre, him]; ring
    rcases mul_eq_zero.mp hnorm with hu | hv
    · left; ext <;> simp <;> nlinarith
    · right; ext <;> simp <;> nlinarith

instance : IsDomain GaussInt := {}

def I : GaussInt := ⟨0, 1⟩
@[simp] lemma I_re : I.re = 0 := rfl
@[simp] lemma I_im : I.im = 1 := rfl
lemma I_mul_I : I * I = -1 := by ext <;> simp
lemma I_mul_neg_I : I * (-I) = 1 := by ext <;> simp

def iPow (n : ℤ) : GaussInt :=
  match n % 4 with | 0 => 1 | 1 => I | 2 => -1 | _ => -I

lemma iPow_zero : iPow 0 = 1 := rfl
lemma iPow_one : iPow 1 = I := rfl
lemma iPow_neg_one : iPow (-1) = -I := rfl

lemma iPow_add_one (n : ℤ) : iPow (n + 1) = I * iPow n := by
  unfold iPow
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h1 : (n + 1) % 4 = 1 := by omega
    rw [h, h1]; ext <;> simp
  · have h1 : (n + 1) % 4 = 2 := by omega
    rw [h, h1]; ext <;> simp
  · have h1 : (n + 1) % 4 = 3 := by omega
    rw [h, h1]; ext <;> simp
  · have h1 : (n + 1) % 4 = 0 := by omega
    rw [h, h1]; ext <;> simp

lemma iPow_sub_one (n : ℤ) : iPow (n - 1) = (-I) * iPow n := by
  have h := iPow_add_one (n - 1); rw [sub_add_cancel] at h
  calc iPow (n - 1) = (-I) * (I * iPow (n - 1)) := by
        rw [← mul_assoc, mul_comm (-I) I, I_mul_neg_I, one_mul]
    _ = (-I) * iPow n := by rw [← h]

lemma iPow_neg (n : ℤ) : iPow (-n) = (n.negOnePow : GaussInt) * iPow n := by
  induction n using Int.induction_on with
  | zero => simp [iPow_zero]
  | succ k ih =>
    rw [show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring, iPow_sub_one, iPow_add_one, ih,
      Int.negOnePow_add, Int.negOnePow_one]; simp; ring
  | pred k ih =>
    rw [neg_neg] at ih
    rw [show -(-(k : ℤ) - 1) = (k : ℤ) + 1 by ring, iPow_add_one, iPow_sub_one, ih,
      sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_neg,
      Int.negOnePow_one]; simp; ring

lemma iPow_natCast (k : ℕ) : iPow (k : ℤ) = I ^ k := by
  induction k with
  | zero => simp [iPow_zero]
  | succ m ih => rw [Nat.cast_succ, iPow_add_one, ih, pow_succ']

lemma negOnePow_nat (n : ℕ) : (((n : ℤ).negOnePow : ℤ) : GaussInt) = (-1 : GaussInt) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Int.negOnePow_add, Int.negOnePow_one]
    simp [ih, pow_succ]

end GaussInt

abbrev LG := LaurentPolynomial GaussInt

lemma lg_coeff_zero (m : ℤ) : (0 : LG).coeff m = 0 := rfl
lemma lg_coeff_add (p q : LG) (m : ℤ) : (p + q).coeff m = p.coeff m + q.coeff m := rfl
lemma lg_coeff_sub (p q : LG) (m : ℤ) : (p - q).coeff m = p.coeff m - q.coeff m := rfl
lemma lg_coeff_neg (p : LG) (m : ℤ) : (-p).coeff m = -p.coeff m := rfl

lemma lg_coeff_C_mul (a : GaussInt) (p : LG) (m : ℤ) :
    (LaurentPolynomial.C a * p).coeff m = a * p.coeff m := by
  rw [← LaurentPolynomial.smul_eq_C_mul]; rfl

lemma coeff_C_mul_T_gauss (a : GaussInt) (k n : ℤ) :
    (LaurentPolynomial.C a * T k : LG).coeff n = if k = n then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

lemma lg_coeff_C (a : GaussInt) (m : ℤ) :
    (LaurentPolynomial.C a : LG).coeff m = if (0 : ℤ) = m then a else 0 := by
  simpa [LaurentPolynomial.T_zero] using coeff_C_mul_T_gauss a 0 m

lemma lg_coeff_T_mul (n : ℤ) (p : LG) (m : ℤ) :
    (T n * p).coeff m = p.coeff (m - n) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, lg_coeff_add, lg_coeff_add, ihp, ihq]
  | C_mul_T a k =>
    have hmul : (T n : LG) * (LaurentPolynomial.C k * T a) = LaurentPolynomial.C k * T (a + n) := by
      rw [LaurentPolynomial.T_add]; ring
    rw [hmul, coeff_C_mul_T_gauss, coeff_C_mul_T_gauss]
    by_cases h : a + n = m
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma lg_coeff_mul_T (p : LG) (n m : ℤ) :
    (p * T n).coeff m = p.coeff (m - n) := by
  rw [mul_comm, lg_coeff_T_mul]

lemma lg_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LG) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, lg_coeff_add, ih, Finset.sum_insert ha]

noncomputable def laurentUnit (c cInv : GaussInt) (h : c * cInv = 1) (m : ℤ) : LGˣ where
  val := LaurentPolynomial.C c * T m
  inv := LaurentPolynomial.C cInv * T (-m)
  val_inv := by
    calc LaurentPolynomial.C c * T m * (LaurentPolynomial.C cInv * T (-m))
        = LaurentPolynomial.C (c * cInv) * (T m * T (-m)) := by rw [map_mul]; ring
      _ = 1 := by rw [h, map_one, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  inv_val := by
    calc LaurentPolynomial.C cInv * T (-m) * (LaurentPolynomial.C c * T m)
        = LaurentPolynomial.C (c * cInv) * (T (-m) * T m) := by rw [map_mul]; ring
      _ = 1 := by rw [h, map_one, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]

noncomputable def evalOne : LG →+* GaussInt :=
  LaurentPolynomial.eval₂ (RingHom.id GaussInt) 1

noncomputable def laurentHom (c cInv : GaussInt) (h : c * cInv = 1) (m : ℤ) : LG →+* LG :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C (laurentUnit c cInv h m)

lemma laurentHom_one_T (m k : ℤ) :
    laurentHom 1 1 (mul_one 1) m (T k) = T (m * k) := by
  simp only [laurentHom, LaurentPolynomial.eval₂_T]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · change (LaurentPolynomial.C (1 : GaussInt) * T m) ^ n = T (m * n)
    rw [map_one, one_mul, LaurentPolynomial.T_pow, mul_comm]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (LaurentPolynomial.C (1 : GaussInt) * T (-m)) ^ n = T (m * -(n : ℤ))
    rw [map_one, one_mul, LaurentPolynomial.T_pow]; congr 1; ring

lemma laurentHom_negOne_T (k : ℤ) :
    laurentHom (-1) (-1) (by ring) 1 (T k) = LaurentPolynomial.C (k.negOnePow : GaussInt) * T k := by
  simp only [laurentHom, LaurentPolynomial.eval₂_T]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · change (LaurentPolynomial.C (-1 : GaussInt) * T 1) ^ n = _
    rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, mul_one, GaussInt.negOnePow_nat]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (LaurentPolynomial.C (-1 : GaussInt) * T (-1)) ^ n = _
    rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, Int.negOnePow_neg, GaussInt.negOnePow_nat]
    simp

lemma laurentHom_I_T (m k : ℤ) :
    laurentHom GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I m (T k) =
      LaurentPolynomial.C (GaussInt.iPow k) * T (m * k) := by
  simp only [laurentHom, LaurentPolynomial.eval₂_T]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · change (LaurentPolynomial.C GaussInt.I * T m) ^ n = _
    rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, GaussInt.iPow_natCast, mul_comm (n : ℤ) m]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (LaurentPolynomial.C (-GaussInt.I) * T (-m)) ^ n = _
    rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, GaussInt.iPow_neg, GaussInt.iPow_natCast,
      GaussInt.negOnePow_nat, show (-GaussInt.I) ^ n = (-1 : GaussInt) ^ n * GaussInt.I ^ n by
        rw [neg_eq_neg_one_mul, mul_pow],
      show (n : ℤ) * -m = m * -(n : ℤ) by ring]

lemma coeff_laurentHom_scale {c cInv : GaussInt} (h : c * cInv = 1) (f : ℤ → GaussInt)
    (hT : ∀ k, laurentHom c cInv h 1 (T k) = LaurentPolynomial.C (f k) * T k)
    (p : LG) (n : ℤ) : (laurentHom c cInv h 1 p).coeff n = f n * p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, lg_coeff_add, lg_coeff_add, ihp, ihq, mul_add]
  | C_mul_T k a =>
    rw [map_mul, show laurentHom c cInv h 1 (LaurentPolynomial.C a) = LaurentPolynomial.C a by
      simp [laurentHom], hT k,
      show LaurentPolynomial.C a * (LaurentPolynomial.C (f k) * T k) =
        LaurentPolynomial.C (f k * a) * T k by rw [map_mul]; ring,
      coeff_C_mul_T_gauss, coeff_C_mul_T_gauss]
    by_cases hkn : k = n <;> simp [hkn]

noncomputable def aL : LG := -(T 1 + T (-1))
noncomputable def bL : LG := LaurentPolynomial.C (-GaussInt.I) * (T 1 - T (-1))

lemma aL_sq_add_bL_sq : aL ^ 2 + bL ^ 2 = 4 := by
  have hT1 : (T 1 : LG) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hI2 : LaurentPolynomial.C (-GaussInt.I) ^ 2 = (-1 : LG) := by
    rw [← map_pow, sq, neg_mul_neg, GaussInt.I_mul_I, map_neg, map_one]
  unfold aL bL
  calc (-(T 1 + T (-1) : LG)) ^ 2 + (LaurentPolynomial.C (-GaussInt.I) * (T 1 - T (-1))) ^ 2
      = (T 1 ^ 2 + 2 * (T 1 * T (-1)) + T (-1) ^ 2) +
          LaurentPolynomial.C (-GaussInt.I) ^ 2 * (T 1 ^ 2 - 2 * (T 1 * T (-1)) + T (-1) ^ 2) := by ring
    _ = 4 := by rw [hT1, hI2]; ring

/-! ### Part 2: `zCoeff` Extraction and Jacobi Triple Products `P4Series`, `j4Series`, `jNegIZSeries` -/

noncomputable def zCoeff (n : ℤ) (f : LG⟦X⟧) : GaussInt⟦X⟧ :=
  PowerSeries.mk fun d ↦ (f.coeff d).coeff n

@[simp] lemma coeff_zCoeff (n : ℤ) (f : LG⟦X⟧) (d : ℕ) :
    (zCoeff n f).coeff d = (f.coeff d).coeff n := PowerSeries.coeff_mk d _

lemma zCoeff_ext {f g : LG⟦X⟧} (h : ∀ n : ℤ, zCoeff n f = zCoeff n g) : f = g :=
  PowerSeries.ext fun d ↦ AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ by
    simpa only [coeff_zCoeff] using congrArg (PowerSeries.coeff d) (h n))

lemma zCoeff_add (n : ℤ) (f g : LG⟦X⟧) : zCoeff n (f + g) = zCoeff n f + zCoeff n g :=
  PowerSeries.ext fun d ↦ by simp
lemma zCoeff_sub (n : ℤ) (f g : LG⟦X⟧) : zCoeff n (f - g) = zCoeff n f - zCoeff n g :=
  PowerSeries.ext fun d ↦ by simp
lemma zCoeff_neg (n : ℤ) (f : LG⟦X⟧) : zCoeff n (-f) = -zCoeff n f :=
  PowerSeries.ext fun d ↦ by simp
lemma zCoeff_C_T_mul (n k : ℤ) (f : LG⟦X⟧) :
    zCoeff n (PowerSeries.C (T k : LG) * f) = zCoeff (n - k) f :=
  PowerSeries.ext fun d ↦ by
    rw [coeff_zCoeff, coeff_zCoeff, PowerSeries.coeff_C_mul, lg_coeff_T_mul]
lemma zCoeff_map_C_mul (n : ℤ) (c : GaussInt⟦X⟧) (f : LG⟦X⟧) :
    zCoeff n (PowerSeries.map LaurentPolynomial.C c * f) = c * zCoeff n f :=
  PowerSeries.ext fun d ↦ by
    rw [coeff_zCoeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, lg_coeff_sum]
    exact Finset.sum_congr rfl fun kl _ ↦ by
      rw [PowerSeries.coeff_map, lg_coeff_C_mul, coeff_zCoeff]
lemma zCoeff_C_gauss_mul (n : ℤ) (a : GaussInt) (f : LG⟦X⟧) :
    zCoeff n (PowerSeries.C (LaurentPolynomial.C a) * f) = PowerSeries.C a * zCoeff n f :=
  PowerSeries.ext fun d ↦ by simp [lg_coeff_C_mul]
lemma zCoeff_X_pow_mul (n : ℤ) (k : ℕ) (f : LG⟦X⟧) :
    zCoeff n ((X : LG⟦X⟧) ^ k * f) = (X : GaussInt⟦X⟧) ^ k * zCoeff n f :=
  PowerSeries.ext fun d ↦ by
    rw [coeff_zCoeff, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
lemma zCoeff_negSubst (n : ℤ) (f : LG⟦X⟧) :
    zCoeff n (negSubst LG f) = negSubst GaussInt (zCoeff n f) :=
  PowerSeries.ext fun d ↦ by
    rw [coeff_zCoeff, coeff_negSubst, coeff_negSubst, coeff_zCoeff,
      show (-1 : LG) ^ d = LaurentPolynomial.C ((-1 : GaussInt) ^ d) by simp,
      lg_coeff_C_mul]
lemma zCoeff_map_scale {c cInv : GaussInt} (h : c * cInv = 1) (fn : ℤ → GaussInt)
    (hT : ∀ k, laurentHom c cInv h 1 (T k) = LaurentPolynomial.C (fn k) * T k)
    (n : ℤ) (f : LG⟦X⟧) :
    zCoeff n (PowerSeries.map (laurentHom c cInv h 1) f) = PowerSeries.C (fn n) * zCoeff n f :=
  PowerSeries.ext fun d ↦ by
    rw [coeff_zCoeff, PowerSeries.coeff_map, coeff_laurentHom_scale h fn hT, PowerSeries.coeff_C_mul,
      coeff_zCoeff]

noncomputable def P4Series : LG⟦X⟧ :=
  eulerProdPow LG 4 *
    qPochhammerInf (PowerSeries.C (T (-4)) * (X : LG⟦X⟧) ^ 4) (X ^ 4) *
    qPochhammerInf (PowerSeries.C (T 4) * (X : LG⟦X⟧) ^ 4) (X ^ 4)

noncomputable def j4Series : LG⟦X⟧ :=
  eulerProdPow LG 4 *
    qPochhammerInf (PowerSeries.C (T (-4)) * (X : LG⟦X⟧) ^ 4) (X ^ 4) *
    qPochhammerInf (PowerSeries.C (T 4)) (X ^ 4)

lemma j4Series_eq : j4Series = (1 - PowerSeries.C (T 4 : LG)) * P4Series := by
  unfold j4Series P4Series
  rw [qPochhammerInf_shift (a := PowerSeries.C (T 4 : LG)) (by simp : ((X : LG⟦X⟧) ^ 4).constantCoeff = 0)]
  ring

lemma coeff_j4Series (d : ℕ) (n : ℤ) :
    (j4Series.coeff d).coeff n =
      if 4 ∣ n ∧ (2 * (n / 4) * (n / 4 - 1) : ℤ) = d then ((n / 4).negOnePow : GaussInt) else 0 := by
  let ψ : LG →+* LG := laurentHom 1 1 (mul_one 1) (-4)
  have hjtp := congrArg (fun f ↦ (PowerSeries.map ψ f).expand 4 (by decide))
    (jacobi_triple_product (R := GaussInt))
  have hmap : PowerSeries.map ψ (eulerProd LG *
      qPochhammerInf (PowerSeries.C (T 1) * (X : LG⟦X⟧)) X *
      qPochhammerInf (PowerSeries.C (T (-1))) (X : LG⟦X⟧)) =
      eulerProd LG *
        qPochhammerInf (PowerSeries.C (T (-4)) * (X : LG⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T 4)) (X : LG⟦X⟧) := by
    rw [map_mul, map_mul, map_eulerProd, map_qPochhammerInf, map_qPochhammerInf, map_mul,
      PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X,
      show ψ (T 1) = T (-4) by simpa [ψ] using laurentHom_one_T (-4) 1,
      show ψ (T (-1)) = T 4 by simpa [ψ] using laurentHom_one_T (-4) (-1)]
  have hLHS : (PowerSeries.map ψ (eulerProd LG *
      qPochhammerInf (PowerSeries.C (T 1) * (X : LG⟦X⟧)) X *
      qPochhammerInf (PowerSeries.C (T (-1))) (X : LG⟦X⟧))).expand 4 (by decide) = j4Series := by
    rw [hmap, map_mul, map_mul, eulerProd,
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X]
    simp [j4Series, eulerProdPow, PowerSeries.expand_C]
  rw [← hLHS, hjtp]
  have hcoeff_psi : ∀ (p : LG) (k : ℤ), (ψ p).coeff k = if 4 ∣ k then p.coeff (-(k / 4)) else 0 := by
    intro p k
    induction p using LaurentPolynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, lg_coeff_add, lg_coeff_add, ihp, ihq]; split_ifs <;> simp
    | C_mul_T j a =>
      rw [map_mul, show ψ (LaurentPolynomial.C a) = LaurentPolynomial.C a by simp [ψ, laurentHom],
        laurentHom_one_T, coeff_C_mul_T_gauss, coeff_C_mul_T_gauss]
      by_cases h4 : 4 ∣ k
      · rw [ite_eq_left h4]
        have hiff : -4 * j = k ↔ j = -(k / 4) := by omega
        by_cases hj : j = -(k / 4)
        · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj]
        · rw [ite_eq_right (fun h ↦ hj (hiff.mp h)), ite_eq_right hj]
      · rw [ite_eq_right h4]; exact ite_eq_right fun h ↦ h4 ⟨-j, by omega⟩
  by_cases h4d : 4 ∣ d
  · obtain ⟨r, rfl⟩ := h4d
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, hcoeff_psi]
    by_cases h4n : 4 ∣ n
    · rw [ite_eq_left h4n, coeff_jtpSeries_coeff]
      set m := n / 4
      have hiff : triInt (-m) = r ↔ (2 * m * (m - 1) : ℤ) = ((4 * r : ℕ) : ℤ) := by
        have h1 := two_mul_triInt (-m)
        have h2 : (-m) * (-m + 1) = m * (m - 1) := by ring
        have h3 : 2 * m * (m - 1) = 2 * (m * (m - 1)) := by ring
        omega
      by_cases hr : triInt (-m) = r
      · rw [ite_eq_left hr, ite_eq_left ⟨h4n, hiff.mp hr⟩, Int.negOnePow_neg]
      · rw [ite_eq_right hr, ite_eq_right (fun h ↦ hr (hiff.mpr h.2))]
    · rw [ite_eq_right h4n, ite_eq_right (fun h ↦ h4n h.1)]
  · rw [PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ h4d, lg_coeff_zero]
    symm; refine ite_eq_right fun ⟨_, heq⟩ ↦ h4d ?_
    have h2 : 2 ∣ (n / 4) * (n / 4 - 1) := by
      rcases Int.even_or_odd (n / 4) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (t + t - 1), by ring⟩
      · rw [ht]; exact ⟨(2 * t + 1) * t, by ring⟩
    obtain ⟨t, ht⟩ := h2
    have h4t : 2 * (n / 4) * (n / 4 - 1) = 4 * t := by
      calc 2 * (n / 4) * (n / 4 - 1) = 2 * ((n / 4) * (n / 4 - 1)) := by ring
        _ = 2 * (2 * t) := by rw [ht]
        _ = 4 * t := by ring
    exact ⟨t.toNat, by omega⟩

/-- Key `q`-shift identity for `j(z⁴; q⁴)`: `X^{k_+} [z^k] j₄ = -X^{k_-} [z^{k+4}] j₄`. -/
lemma zCoeff_j4Series_shift (k : ℤ) :
    (X : GaussInt⟦X⟧) ^ k.toNat * zCoeff k j4Series =
      -((X : GaussInt⟦X⟧) ^ (-k).toNat * zCoeff (k + 4) j4Series) := by
  refine PowerSeries.ext fun d ↦ ?_
  rw [map_neg, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  by_cases h4 : 4 ∣ k
  · obtain ⟨m, rfl⟩ := h4
    have h4' : 4 ∣ (4 * m + 4) := ⟨m + 1, by ring⟩
    have hd1 : (4 * m) / 4 = m := by omega
    have hd2 : (4 * m + 4) / 4 = m + 1 := by omega
    have hpow : 2 * (m + 1) * (m + 1 - 1) = 2 * m * (m - 1) + 4 * m := by ring
    have hsign : ((m + 1).negOnePow : GaussInt) = -(m.negOnePow : GaussInt) := by
      rw [Int.negOnePow_add, Int.negOnePow_one]; simp
    have hcond : ∀ (a : ℕ),
        (if a ≤ d then (j4Series.coeff (d - a)).coeff (4 * m) else 0) =
          if (2 * m * (m - 1) + (a : ℤ) : ℤ) = d then (m.negOnePow : GaussInt) else 0 := fun a ↦ by
      by_cases had : a ≤ d
      · rw [ite_eq_left had, coeff_j4Series, hd1]
        by_cases he : (2 * m * (m - 1) : ℤ) = ↑(d - a)
        · rw [ite_eq_left ⟨⟨m, rfl⟩, he⟩, ite_eq_left (by omega)]
        · rw [ite_eq_right (fun h ↦ he h.2), ite_eq_right (by omega)]
      · rw [ite_eq_right had]
        symm; refine ite_eq_right fun he ↦ had ?_
        have h2m : 0 ≤ 2 * m * (m - 1) := by
          rcases le_or_gt 0 m with hm | hm
          · rcases eq_or_ne m 0 with rfl | h0
            · norm_num
            · have : 1 ≤ m := by omega
              nlinarith
          · nlinarith
        omega
    have hcond2 : ∀ (a : ℕ),
        (if a ≤ d then (j4Series.coeff (d - a)).coeff (4 * m + 4) else 0) =
          if (2 * (m + 1) * (m + 1 - 1) + (a : ℤ) : ℤ) = d then ((m + 1).negOnePow : GaussInt) else 0 := fun a ↦ by
      by_cases had : a ≤ d
      · rw [ite_eq_left had, coeff_j4Series, hd2]
        by_cases he : (2 * (m + 1) * (m + 1 - 1) : ℤ) = ↑(d - a)
        · rw [ite_eq_left ⟨h4', he⟩, ite_eq_left (by omega)]
        · rw [ite_eq_right (fun h ↦ he h.2), ite_eq_right (by omega)]
      · rw [ite_eq_right had]
        symm; refine ite_eq_right fun he ↦ had ?_
        have h2m : 0 ≤ 2 * (m + 1) * (m + 1 - 1) := by
          rcases le_or_gt (-1) m with hm | hm
          · rcases eq_or_ne (m + 1) 0 with h0 | h0
            · rw [h0]; norm_num
            · have : 1 ≤ m + 1 := by omega
              nlinarith
          · nlinarith
        omega
    simp only [coeff_zCoeff]
    rw [hcond (4 * m).toNat, hcond2 (-(4 * m)).toNat, hpow, hsign]
    have heq : 2 * m * (m - 1) + ((4 * m).toNat : ℤ) =
        2 * m * (m - 1) + 4 * m + ((-(4 * m)).toNat : ℤ) := by omega
    rw [heq]; split_ifs <;> simp
  · have h4' : ¬ 4 ∣ (k + 4) := fun ⟨t, ht⟩ ↦ h4 ⟨t - 1, by omega⟩
    simp only [coeff_zCoeff, coeff_j4Series]
    split_ifs <;> simp_all

/-! ### Part 3: Bilateral Decomposition `uTerm`, Telescoping Defect `deltaU`, and `zCoeff_PhiSeries_rec` -/

noncomputable def PhiSeries : LG⟦X⟧ :=
  PowerSeries.C (T (-1) : LG) *
    (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) *
    P4Series * (eulerProd LG * faMock aL)

/-- Individual `r`-th bilateral summand `U_r` of `PhiSeries`. -/
noncomputable def uTerm (r : ℤ) : LG⟦X⟧ :=
  if r = 0 then
    PowerSeries.C (T (-1) : LG) *
      (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) * P4Series
  else if 0 < r then
    (-1 : LG⟦X⟧) ^ r.toNat * X ^ (r.toNat * (3 * r.toNat + 1) / 2) *
      (PowerSeries.C (T (-1) : LG) * j4Series *
        PowerSeries.invOfUnit (1 - PowerSeries.C (T 1) * X ^ r.toNat) 1)
  else
    -((-1 : LG⟦X⟧) ^ (-r).toNat * X ^ ((-r).toNat * (3 * (-r).toNat + 1) / 2) *
      (PowerSeries.C (T (-2) : LG) * j4Series *
        PowerSeries.invOfUnit (1 - PowerSeries.C (T (-1)) * X ^ (-r).toNat) 1))

private lemma two_mul_pentZ (r : ℤ) : 2 * (r * (3 * r + 1) / 2) = r * (3 * r + 1) := by
  have hev : 2 ∣ r * (3 * r + 1) := by
    rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (3 * (t + t) + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
  exact Int.mul_ediv_cancel' hev

private lemma two_mul_div2_quad (b r : ℤ) (hb : b % 2 = 1) :
    2 * (r * (3 * r + b) / 2) = r * (3 * r + b) := by
  have hev : 2 ∣ r * (3 * r + b) := by
    rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (3 * (t + t) + b), by ring⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      rw [hk]; exact ⟨(2 * t + 1) * (3 * t + k + 2), by ring⟩
  exact Int.mul_ediv_cancel' hev

private lemma two_mul_quad_sub (b r : ℤ) (hb : b % 2 = 1) :
    2 * (r * (3 * r - b) / 2) = r * (3 * r - b) := by
  simpa [sub_eq_add_neg] using two_mul_div2_quad (-b) r (by omega)

/-- Unified difference identity for EVERY `r ∈ ℤ` and `n ∈ ℤ`:
`X^{r_-} [z^n] U_r - X^{r_+} [z^{n-1}] U_r = (-1)^r X^{r(3r+1)/2 + r_-} [z^{n+1}] j₄`. -/
lemma zCoeff_uTerm_diff (r n : ℤ) :
    (X : GaussInt⟦X⟧) ^ (-r).toNat * zCoeff n (uTerm r) -
      X ^ r.toNat * zCoeff (n - 1) (uTerm r) =
    PowerSeries.C (r.negOnePow : GaussInt) *
      X ^ (r * (3 * r + 1) / 2 + (-r).toNat).toNat * zCoeff (n + 1) j4Series := by
  have hpoly : (1 - PowerSeries.C (T 1 : LG)) *
      (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) =
      1 - PowerSeries.C (T 4) := by
    have h2 : PowerSeries.C (T 2 : LG) = PowerSeries.C (T 1 : LG) ^ 2 := by
      rw [← map_pow, LaurentPolynomial.T_pow]; rfl
    have h3 : PowerSeries.C (T 3 : LG) = PowerSeries.C (T 1 : LG) ^ 3 := by
      rw [← map_pow, LaurentPolynomial.T_pow]; rfl
    have h4 : PowerSeries.C (T 4 : LG) = PowerSeries.C (T 1 : LG) ^ 4 := by
      rw [← map_pow, LaurentPolynomial.T_pow]; rfl
    rw [h2, h3, h4]; ring
  by_cases hr0 : r = 0
  · subst hr0
    have hrel : (1 - PowerSeries.C (T 1 : LG)) * uTerm 0 = PowerSeries.C (T (-1) : LG) * j4Series := by
      rw [uTerm, ite_eq_left rfl, j4Series_eq]
      calc (1 - PowerSeries.C (T 1 : LG)) *
            (PowerSeries.C (T (-1)) * (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) * P4Series)
          = PowerSeries.C (T (-1)) * ((1 - PowerSeries.C (T 1)) *
              (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3))) * P4Series := by ring
        _ = _ := by rw [hpoly]; ring
    have hz := congrArg (zCoeff n) hrel
    rw [sub_mul, one_mul, zCoeff_sub, zCoeff_C_T_mul, zCoeff_C_T_mul, sub_neg_eq_add] at hz
    simpa using hz
  · by_cases hrpos : 0 < r
    · set k : ℕ := r.toNat
      have hk : (k : ℤ) = r := Int.toNat_of_nonneg (le_of_lt hrpos)
      have hk0 : k ≠ 0 := by omega
      have hcc : (1 - PowerSeries.C (T 1 : LG) * X ^ k).constantCoeff = 1 := by
        simp [map_pow, zero_pow hk0]
      have hrel : (1 - PowerSeries.C (T 1 : LG) * X ^ k) * uTerm r =
          PowerSeries.C (LaurentPolynomial.C (r.negOnePow : GaussInt)) *
            X ^ (k * (3 * k + 1) / 2) * (PowerSeries.C (T (-1) : LG) * j4Series) := by
        rw [uTerm, ite_eq_right hr0, ite_eq_left hrpos]
        have h1 := mul_invOfUnit_of_eq_one hcc
        have hsign : (-1 : LG⟦X⟧) ^ k = PowerSeries.C (LaurentPolynomial.C (r.negOnePow : GaussInt)) := by
          rw [← hk, GaussInt.negOnePow_nat]; simp
        rw [hsign]
        calc (1 - PowerSeries.C (T 1 : LG) * X ^ k) *
              (PowerSeries.C (LaurentPolynomial.C (r.negOnePow : GaussInt)) *
                X ^ (k * (3 * k + 1) / 2) *
                (PowerSeries.C (T (-1) : LG) * j4Series *
                  PowerSeries.invOfUnit (1 - PowerSeries.C (T 1) * X ^ k) 1))
            = PowerSeries.C (LaurentPolynomial.C (r.negOnePow : GaussInt)) *
                X ^ (k * (3 * k + 1) / 2) * (PowerSeries.C (T (-1) : LG) * j4Series) *
                ((1 - PowerSeries.C (T 1 : LG) * X ^ k) *
                  PowerSeries.invOfUnit (1 - PowerSeries.C (T 1) * X ^ k) 1) := by ring
          _ = _ := by rw [h1, mul_one]
      have hz := congrArg (zCoeff n) hrel
      rw [sub_mul, one_mul, zCoeff_sub, mul_assoc, zCoeff_C_T_mul, zCoeff_X_pow_mul,
        mul_assoc, zCoeff_C_gauss_mul, zCoeff_X_pow_mul, zCoeff_C_T_mul, sub_neg_eq_add] at hz
      have hneg0 : (-r).toNat = 0 := by omega
      have hexp : (r * (3 * r + 1) / 2 + (-r).toNat).toNat = k * (3 * k + 1) / 2 := by
        have h2a := two_mul_pentZ r
        have h2n : 2 ∣ k * (3 * k + 1) := by
          rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
          · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
        have h2b := Nat.mul_div_cancel' h2n
        have hcast : r * (3 * r + 1) = ((k * (3 * k + 1) : ℕ) : ℤ) := by
          rw [← hk]; push_cast; ring
        omega
      rw [hexp, hneg0, pow_zero, one_mul, mul_assoc]; exact hz
    · set s : ℕ := (-r).toNat
      have hs : (s : ℤ) = -r := Int.toNat_of_nonneg (by omega)
      have hs0 : s ≠ 0 := by omega
      have hcc : (1 - PowerSeries.C (T (-1) : LG) * X ^ s).constantCoeff = 1 := by
        simp [map_pow, zero_pow hs0]
      have hrel : (1 - PowerSeries.C (T (-1) : LG) * X ^ s) * uTerm r =
          -(PowerSeries.C (LaurentPolynomial.C (r.negOnePow : GaussInt)) *
            X ^ (s * (3 * s + 1) / 2) * (PowerSeries.C (T (-2) : LG) * j4Series)) := by
        rw [uTerm, ite_eq_right hr0, ite_eq_right hrpos]
        have h1 := mul_invOfUnit_of_eq_one hcc
        have hsign : (-1 : LG⟦X⟧) ^ s = PowerSeries.C (LaurentPolynomial.C (r.negOnePow : GaussInt)) := by
          rw [show r = -(s : ℤ) by omega, Int.negOnePow_neg, GaussInt.negOnePow_nat]; simp
        rw [hsign]
        calc (1 - PowerSeries.C (T (-1) : LG) * X ^ s) *
              -(PowerSeries.C (LaurentPolynomial.C (r.negOnePow : GaussInt)) *
                X ^ (s * (3 * s + 1) / 2) *
                (PowerSeries.C (T (-2) : LG) * j4Series *
                  PowerSeries.invOfUnit (1 - PowerSeries.C (T (-1)) * X ^ s) 1))
            = -(PowerSeries.C (LaurentPolynomial.C (r.negOnePow : GaussInt)) *
                X ^ (s * (3 * s + 1) / 2) * (PowerSeries.C (T (-2) : LG) * j4Series) *
                ((1 - PowerSeries.C (T (-1) : LG) * X ^ s) *
                  PowerSeries.invOfUnit (1 - PowerSeries.C (T (-1)) * X ^ s) 1)) := by ring
          _ = _ := by rw [h1, mul_one]
      have hz := congrArg (zCoeff (n - 1)) hrel
      rw [sub_mul, one_mul, zCoeff_sub, mul_assoc, zCoeff_C_T_mul, zCoeff_X_pow_mul,
        show n - 1 - -1 = n by ring, zCoeff_neg,
        mul_assoc, zCoeff_C_gauss_mul, zCoeff_X_pow_mul, zCoeff_C_T_mul,
        show n - 1 - -2 = n + 1 by ring] at hz
      have hpos0 : r.toNat = 0 := by omega
      have hexp : (r * (3 * r + 1) / 2 + (-r).toNat).toNat = s * (3 * s + 1) / 2 := by
        have h2a := two_mul_pentZ r
        have h2n : 2 ∣ s * (3 * s + 1) := by
          rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
          · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
        have h2b := Nat.mul_div_cancel' h2n
        have hcast : r * (3 * r + 1) + 2 * (s : ℤ) = ((s * (3 * s + 1) : ℕ) : ℤ) := by
          have hsr : r = -(s : ℤ) := by omega
          rw [hsr]; push_cast; ring
        omega
      rw [hpos0, pow_zero, one_mul, hexp, mul_assoc]
      linear_combination -hz

private noncomputable def deltaU (r n : ℤ) : GaussInt⟦X⟧ :=
  (X : GaussInt⟦X⟧) ^ (n.toNat + 1) * zCoeff n (uTerm (r - 1)) -
    X ^ ((-n).toNat + 1) * zCoeff (n + 1) (uTerm r) -
    X ^ (-n).toNat * PowerSeries.C (r.negOnePow : GaussInt) *
      (X ^ (r * (3 * r - 5) / 2 + 1).toNat * zCoeff (n + 5) j4Series +
       X ^ (r * (3 * r - 3) / 2 + 1).toNat * zCoeff (n + 4) j4Series +
       X ^ (r * (3 * r - 1) / 2 + 1).toNat * zCoeff (n + 3) j4Series)

private lemma deltaU_exps (r n q5 q3 q1 p1 p2 : ℤ)
    (hq3 : q3 = q5 + r) (hq1 : q1 = q5 + 2 * r) (hp2 : p2 = q5 + 3 * r) (hp1 : p1 = q5 + 1)
    (hnn0 : 0 ≤ q5 + 1) (hnn1 : 0 ≤ q3 + 1) (hnn2 : 0 ≤ q1 + 1) (hnnp1 : 0 ≤ p1) (hnnp2 : 0 ≤ p2)
    (ind rind : ℕ) (hind : (n ≤ 0 ∧ ind = 1) ∨ (0 < n ∧ ind = 0))
    (hrind : (1 ≤ r ∧ rind = 1) ∨ (r ≤ 0 ∧ rind = 0)) :
    (-r).toNat + ind + (n.toNat + 1) = (-(r - 1)).toNat + (n.toNat + ind + rind) ∧
    r.toNat + ((n - 1).toNat + 1) = (r - 1).toNat + (n.toNat + ind + rind) ∧
    (-r).toNat + ind + ((-n).toNat + 1) = (-r).toNat + ((-(n - 1)).toNat + 1) ∧
    ((-r).toNat + ind) + (-n).toNat + (q3 + 1).toNat = r.toNat + (-(n - 1)).toNat + (q5 + 1).toNat ∧
    ((-r).toNat + ind) + (-n).toNat + (q1 + 1).toNat = r.toNat + (-(n - 1)).toNat + (q3 + 1).toNat ∧
    (-(n - 1)).toNat + 1 + (p2 + (-r).toNat).toNat = r.toNat + (-(n - 1)).toNat + (q1 + 1).toNat ∧
    (-(n + 1)).toNat ≤ ((-r).toNat + ind) + (-n).toNat + (q5 + 1).toNat ∧
    (n.toNat + ind + rind) + (p1 + (-(r - 1)).toNat).toNat =
      (n + 1).toNat + (((-r).toNat + ind) + (-n).toNat + (q5 + 1).toNat - (-(n + 1)).toNat) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hind with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hrind with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases hind with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hrind with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases hind with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases hind with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases hind with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases hind with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases hind with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases hind with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hrind with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma deltaU_step (r n : ℤ) :
    (X : GaussInt⟦X⟧) ^ ((-r).toNat + if n ≤ 0 then 1 else 0) * deltaU r n =
      X ^ r.toNat * deltaU r (n - 1) := by
  have hU1 := zCoeff_uTerm_diff (r - 1) n
  have hU2 := zCoeff_uTerm_diff r (n + 1)
  rw [add_sub_cancel_right] at hU2
  have hj := zCoeff_j4Series_shift (n + 1)
  rw [show n + 1 + 4 = n + 5 by ring] at hj
  have hsign1 : ((r - 1).negOnePow : GaussInt) = -(r.negOnePow : GaussInt) := by
    rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one]; simp
  set q5 : ℤ := r * (3 * r - 5) / 2
  set q3 : ℤ := r * (3 * r - 3) / 2
  set q1 : ℤ := r * (3 * r - 1) / 2
  set p1 : ℤ := (r - 1) * (3 * (r - 1) + 1) / 2
  set p2 : ℤ := r * (3 * r + 1) / 2
  have he0 : 2 * q5 = r * (3 * r - 5) := two_mul_quad_sub 5 r (by omega)
  have he1 : 2 * q3 = r * (3 * r - 3) := two_mul_quad_sub 3 r (by omega)
  have he2 : 2 * q1 = r * (3 * r - 1) := two_mul_quad_sub 1 r (by omega)
  have hp1 : 2 * p1 = (r - 1) * (3 * (r - 1) + 1) := two_mul_pentZ (r - 1)
  have hp2 : 2 * p2 = r * (3 * r + 1) := two_mul_pentZ r
  have hq3_eq : q3 = q5 + r := by linarith
  have hq1_eq : q1 = q5 + 2 * r := by linarith
  have hp2_eq : p2 = q5 + 3 * r := by linarith
  have hp1_eq : p1 = q5 + 1 := by linarith
  have hnn0 : 0 ≤ q5 + 1 := by
    rcases le_or_gt r 0 with hr | hr
    · nlinarith
    · rcases eq_or_ne r 1 with rfl | hr1
      · norm_num [q5]
      · have : 2 ≤ r := by omega
        nlinarith
  have hnn1 : 0 ≤ q3 + 1 := by
    rcases le_or_gt r 0 with hr | hr
    · nlinarith
    · rcases eq_or_ne r 1 with rfl | hr1
      · norm_num [q3]
      · have : 2 ≤ r := by omega
        nlinarith
  have hnn2 : 0 ≤ q1 + 1 := by rcases le_or_gt r 0 with hr | hr <;> nlinarith
  have hnn_p1 : 0 ≤ p1 := by omega
  have hnn_p2 : 0 ≤ p2 := by rcases le_or_gt 0 r with hr | hr <;> nlinarith
  set ind : ℕ := if n ≤ 0 then 1 else 0
  have hind : (n ≤ 0 ∧ ind = 1) ∨ (0 < n ∧ ind = 0) := by
    by_cases hn : n ≤ 0
    · left; exact ⟨hn, ite_eq_left hn⟩
    · right; exact ⟨by omega, ite_eq_right hn⟩
  set rind : ℕ := if 1 ≤ r then 1 else 0
  have hrind : (1 ≤ r ∧ rind = 1) ∨ (r ≤ 0 ∧ rind = 0) := by
    by_cases hr : 1 ≤ r
    · left; exact ⟨hr, ite_eq_left hr⟩
    · right; exact ⟨by omega, ite_eq_right hr⟩
  obtain ⟨hE_u1, hE_u1', hE_u2, htel1, htel2, htel3, hsub_le, htel0⟩ :=
    deltaU_exps r n q5 q3 q1 p1 p2 hq3_eq hq1_eq hp2_eq hp1_eq hnn0 hnn1 hnn2 hnn_p1 hnn_p2 ind rind hind hrind
  have htel0' : (-(n + 1)).toNat +
        (((-r).toNat + ind) + (-n).toNat + (q5 + 1).toNat - (-(n + 1)).toNat) =
      ((-r).toNat + ind) + (-n).toNat + (q5 + 1).toNat := Nat.add_sub_cancel' hsub_le
  set c : GaussInt⟦X⟧ := PowerSeries.C (r.negOnePow : GaussInt)
  set j2 := zCoeff (n + 2) j4Series
  set j3 := zCoeff (n + 3) j4Series
  set j4 := zCoeff (n + 4) j4Series
  set j5 := zCoeff (n + 5) j4Series
  set M0 := ((-r).toNat + ind) + (-n).toNat + (q5 + 1).toNat - (-(n + 1)).toNat
  have hJ5 : (X : GaussInt⟦X⟧) ^ (n.toNat + ind + rind) *
      (PowerSeries.C ((r - 1).negOnePow : GaussInt) *
        X ^ (p1 + (-(r - 1)).toNat).toNat * zCoeff (n + 1) j4Series) =
      c * X ^ (((-r).toNat + ind) + (-n).toNat + (q5 + 1).toNat) * j5 := by
    rw [hsign1, map_neg]
    calc (X : GaussInt⟦X⟧) ^ (n.toNat + ind + rind) *
          (-c * X ^ (p1 + (-(r - 1)).toNat).toNat * zCoeff (n + 1) j4Series)
        = -c * (X ^ ((n.toNat + ind + rind) + (p1 + (-(r - 1)).toNat).toNat) * zCoeff (n + 1) j4Series) := by
          rw [pow_add]; ring
      _ = -c * (X ^ M0 * (X ^ (n + 1).toNat * zCoeff (n + 1) j4Series)) := by
          rw [htel0, pow_add]; ring
      _ = c * ((X ^ M0 * X ^ (-(n + 1)).toNat) * j5) := by rw [hj]; ring
      _ = _ := by rw [← pow_add, add_comm M0, htel0']; ring
  unfold deltaU
  rw [show n - 1 + 1 = n by ring, show n - 1 + 5 = n + 4 by ring,
    show n - 1 + 4 = n + 3 by ring, show n - 1 + 3 = n + 2 by ring]
  apply sub_eq_zero.mp
  calc (X : GaussInt⟦X⟧) ^ ((-r).toNat + ind) *
        (X ^ (n.toNat + 1) * zCoeff n (uTerm (r - 1)) -
          X ^ ((-n).toNat + 1) * zCoeff (n + 1) (uTerm r) -
          X ^ (-n).toNat * c * (X ^ (q5 + 1).toNat * j5 +
            X ^ (q3 + 1).toNat * j4 +
            X ^ (q1 + 1).toNat * j3)) -
      X ^ r.toNat *
        (X ^ ((n - 1).toNat + 1) * zCoeff (n - 1) (uTerm (r - 1)) -
          X ^ ((-(n - 1)).toNat + 1) * zCoeff n (uTerm r) -
          X ^ (-(n - 1)).toNat * c * (X ^ (q5 + 1).toNat * j4 +
            X ^ (q3 + 1).toNat * j3 +
            X ^ (q1 + 1).toNat * j2))
      = X ^ (n.toNat + ind + rind) *
          (X ^ (-(r - 1)).toNat * zCoeff n (uTerm (r - 1)) -
            X ^ (r - 1).toNat * zCoeff (n - 1) (uTerm (r - 1))) -
        X ^ ((-(n - 1)).toNat + 1) *
          (X ^ (-r).toNat * zCoeff (n + 1) (uTerm r) - X ^ r.toNat * zCoeff n (uTerm r)) -
        c * X ^ (((-r).toNat + ind) + (-n).toNat + (q5 + 1).toNat) * j5 -
        c * (X ^ (((-r).toNat + ind) + (-n).toNat + (q3 + 1).toNat) -
             X ^ (r.toNat + (-(n - 1)).toNat + (q5 + 1).toNat)) * j4 -
        c * (X ^ (((-r).toNat + ind) + (-n).toNat + (q1 + 1).toNat) -
             X ^ (r.toNat + (-(n - 1)).toNat + (q3 + 1).toNat)) * j3 +
        c * X ^ (r.toNat + (-(n - 1)).toNat + (q1 + 1).toNat) * j2 := by
        have hP1 : (X : GaussInt⟦X⟧) ^ ((-r).toNat + ind) * X ^ (n.toNat + 1) =
            X ^ (n.toNat + ind + rind) * X ^ (-(r - 1)).toNat := by
          rw [← pow_add, hE_u1, add_comm, pow_add]
        have hP2 : (X : GaussInt⟦X⟧) ^ r.toNat * X ^ ((n - 1).toNat + 1) =
            X ^ (n.toNat + ind + rind) * X ^ (r - 1).toNat := by
          rw [← pow_add, hE_u1', add_comm, pow_add]
        have hP3 : (X : GaussInt⟦X⟧) ^ ((-r).toNat + ind) * X ^ ((-n).toNat + 1) =
            X ^ ((-(n - 1)).toNat + 1) * X ^ (-r).toNat := by
          rw [← pow_add, hE_u2, add_comm, pow_add]
        have h_exp : ∀ a b e : ℕ, (X : GaussInt⟦X⟧) ^ (a + b + e) = X ^ a * X ^ b * X ^ e :=
          fun a b e ↦ by rw [pow_add, pow_add]
        rw [h_exp, h_exp, h_exp, h_exp, h_exp, h_exp]
        linear_combination
          zCoeff n (uTerm (r - 1)) * hP1 - zCoeff (n - 1) (uTerm (r - 1)) * hP2 -
          zCoeff (n + 1) (uTerm r) * hP3
    _ = 0 := by
        rw [show n + 1 + 1 = n + 2 by ring] at hU2
        rw [hU1, hU2, hJ5, htel1, htel2, sub_self, sub_self]
        rw [show X ^ ((-(n - 1)).toNat + 1) * (c * X ^ (p2 + (-r).toNat).toNat * j2) =
          c * X ^ (((-(n - 1)).toNat + 1) + (p2 + (-r).toNat).toNat) * j2 by
          rw [pow_add]; ring, htel3]
        ring

private lemma zCoeff_vanish_low (f : LG⟦X⟧) (d : ℕ) :
    ∃ M : ℤ, ∀ m ≤ M, ∀ e ≤ d, (zCoeff m f).coeff e = 0 := by
  induction d with
  | zero =>
    by_cases hs : (f.coeff 0).coeff.support.Nonempty
    · refine ⟨(f.coeff 0).coeff.support.min' hs - 1, fun m hm e he ↦ ?_⟩
      rw [Nat.le_zero.mp he, coeff_zCoeff]
      by_contra hne
      have := Finset.min'_le _ m (Finsupp.mem_support_iff.mpr hne); omega
    · exact ⟨0, fun m _ e he ↦ by
        rw [Nat.le_zero.mp he, coeff_zCoeff]; by_contra hne
        exact hs ⟨m, Finsupp.mem_support_iff.mpr hne⟩⟩
  | succ d' ih =>
    obtain ⟨M1, hM1⟩ := ih
    by_cases hs : (f.coeff (d' + 1)).coeff.support.Nonempty
    · refine ⟨min M1 ((f.coeff (d' + 1)).coeff.support.min' hs - 1), fun m hm e he ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le he with hlt | rfl
      · exact hM1 m (le_trans hm (min_le_left _ _)) e (Nat.lt_succ_iff.mp hlt)
      · rw [coeff_zCoeff]; by_contra hne
        have := Finset.min'_le _ m (Finsupp.mem_support_iff.mpr hne)
        have := le_trans hm (min_le_right _ _); omega
    · refine ⟨M1, fun m hm e he ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le he with hlt | rfl
      · exact hM1 m hm e (Nat.lt_succ_iff.mp hlt)
      · rw [coeff_zCoeff]; by_contra hne
        exact hs ⟨m, Finsupp.mem_support_iff.mpr hne⟩

private lemma zCoeff_vanish_high (f : LG⟦X⟧) (d : ℕ) :
    ∃ M : ℤ, ∀ m ≥ M, ∀ e ≤ d, (zCoeff m f).coeff e = 0 := by
  induction d with
  | zero =>
    by_cases hs : (f.coeff 0).coeff.support.Nonempty
    · refine ⟨(f.coeff 0).coeff.support.max' hs + 1, fun m hm e he ↦ ?_⟩
      rw [Nat.le_zero.mp he, coeff_zCoeff]; by_contra hne
      have := Finset.le_max' _ m (Finsupp.mem_support_iff.mpr hne); omega
    · exact ⟨0, fun m _ e he ↦ by
        rw [Nat.le_zero.mp he, coeff_zCoeff]; by_contra hne
        exact hs ⟨m, Finsupp.mem_support_iff.mpr hne⟩⟩
  | succ d' ih =>
    obtain ⟨M1, hM1⟩ := ih
    by_cases hs : (f.coeff (d' + 1)).coeff.support.Nonempty
    · refine ⟨max M1 ((f.coeff (d' + 1)).coeff.support.max' hs + 1), fun m hm e he ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le he with hlt | rfl
      · exact hM1 m (le_trans (le_max_left _ _) hm) e (Nat.lt_succ_iff.mp hlt)
      · rw [coeff_zCoeff]; by_contra hne
        have := Finset.le_max' _ m (Finsupp.mem_support_iff.mpr hne)
        have := le_trans (le_max_right _ _) hm; omega
    · refine ⟨M1, fun m hm e he ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le he with hlt | rfl
      · exact hM1 m hm e (Nat.lt_succ_iff.mp hlt)
      · rw [coeff_zCoeff]; by_contra hne
        exact hs ⟨m, Finsupp.mem_support_iff.mpr hne⟩

private lemma deltaU_eq_zero (r n : ℤ) : deltaU r n = 0 := by
  have hX_cancel : ∀ (k : ℕ) (f g : GaussInt⟦X⟧), X ^ k * f = X ^ k * g → f = g := fun k f g h ↦ by
    refine PowerSeries.ext fun d ↦ ?_
    have hc := congrArg (PowerSeries.coeff (k + d)) h
    simpa [PowerSeries.coeff_X_pow_mul'] using hc
  by_cases hr : 1 ≤ r
  · have hup : ∀ k : ℤ, ∀ d : ℕ, (∀ e ≤ d, (deltaU r (k - 1)).coeff e = 0) →
        ∀ e ≤ d, (deltaU r k).coeff e = 0 := by
      intro k d hk e he
      have hst := deltaU_step r k
      have hneg0 : (-r).toNat = 0 := by omega
      rw [hneg0, zero_add] at hst
      by_cases hk0 : k ≤ 0
      · rw [ite_eq_left hk0, show r.toNat = 1 + (r.toNat - 1) by omega, pow_add, mul_assoc] at hst
        have hcan := hX_cancel 1 _ _ hst
        rw [hcan, PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · exact hk _ (by omega)
        · rfl
      · rw [ite_eq_right hk0, pow_zero, one_mul] at hst
        rw [hst, PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · exact hk _ (by omega)
        · rfl
    refine PowerSeries.ext fun d ↦ ?_
    obtain ⟨M0, hM0⟩ := zCoeff_vanish_low (uTerm (r - 1)) d
    set M := min (min M0 (-(d : ℤ) - 2)) n
    have hbase : ∀ e ≤ d, (deltaU r M).coeff e = 0 := by
      intro e he
      unfold deltaU
      have hnegM : d < (-M).toNat := by omega
      rw [map_sub, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      have h1 : (if M.toNat + 1 ≤ e then (zCoeff M (uTerm (r - 1))).coeff (e - (M.toNat + 1)) else 0) = 0 := by
        split_ifs with hle
        · exact hM0 M (le_trans (min_le_left _ _) (min_le_left _ _)) _ (by omega)
        · rfl
      have h2 : (if (-M).toNat + 1 ≤ e then (zCoeff (M + 1) (uTerm r)).coeff (e - ((-M).toNat + 1)) else 0) = 0 :=
        ite_eq_right (by omega)
      have h3 : ((X : GaussInt⟦X⟧) ^ (-M).toNat * PowerSeries.C (r.negOnePow : GaussInt) *
          (X ^ (r * (3 * r - 5) / 2 + 1).toNat * zCoeff (M + 5) j4Series +
           X ^ (r * (3 * r - 3) / 2 + 1).toNat * zCoeff (M + 4) j4Series +
           X ^ (r * (3 * r - 1) / 2 + 1).toNat * zCoeff (M + 3) j4Series)).coeff e = 0 := by
        rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
      rw [h1, h2, h3, sub_zero, sub_zero]
    have hstep_nat : ∀ t : ℕ, ∀ e ≤ d, (deltaU r (M + t)).coeff e = 0 := by
      intro t
      induction t with
      | zero => simpa using hbase
      | succ t ih =>
        intro e he
        refine hup (M + ((t + 1 : ℕ) : ℤ)) d ?_ e he
        rw [show M + ((t + 1 : ℕ) : ℤ) - 1 = M + (t : ℤ) by push_cast; omega]
        exact ih
    have hmn : n = M + (n - M).toNat := by omega
    rw [hmn]
    exact hstep_nat (n - M).toNat d (le_refl d)
  · have hdown : ∀ k : ℤ, ∀ d : ℕ, (∀ e ≤ d, (deltaU r k).coeff e = 0) →
        ∀ e ≤ d, (deltaU r (k - 1)).coeff e = 0 := by
      intro k d hk e he
      have hst := deltaU_step r k
      have hr0 : r.toNat = 0 := by omega
      rw [hr0, pow_zero, one_mul] at hst
      rw [← hst, PowerSeries.coeff_X_pow_mul']
      by_cases hle : (-r).toNat + (if k ≤ 0 then 1 else 0) ≤ e
      · rw [ite_eq_left hle]; exact hk _ (by omega)
      · exact ite_eq_right hle
    refine PowerSeries.ext fun d ↦ ?_
    obtain ⟨M1, hM1⟩ := zCoeff_vanish_high (uTerm r) d
    obtain ⟨M2, hM2⟩ := zCoeff_vanish_high j4Series d
    set M := max (max (max M1 M2) ((d : ℤ) + 2)) n
    have hbase : ∀ e ≤ d, (deltaU r M).coeff e = 0 := by
      intro e he
      unfold deltaU
      have hposM : d < M.toNat + 1 := by omega
      have hnegM : (-M).toNat = 0 := by omega
      rw [map_sub, map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), zero_sub,
        PowerSeries.coeff_X_pow_mul']
      have h2 : (if (-M).toNat + 1 ≤ e then (zCoeff (M + 1) (uTerm r)).coeff (e - ((-M).toNat + 1)) else 0) = 0 := by
        split_ifs with hle
        · exact hM1 (M + 1) (by omega) _ (by omega)
        · rfl
      have h3 : ((X : GaussInt⟦X⟧) ^ (-M).toNat * PowerSeries.C (r.negOnePow : GaussInt) *
          (X ^ (r * (3 * r - 5) / 2 + 1).toNat * zCoeff (M + 5) j4Series +
           X ^ (r * (3 * r - 3) / 2 + 1).toNat * zCoeff (M + 4) j4Series +
           X ^ (r * (3 * r - 1) / 2 + 1).toNat * zCoeff (M + 3) j4Series)).coeff e = 0 := by
        rw [hnegM, pow_zero, one_mul, PowerSeries.coeff_C_mul, map_add, map_add,
          PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
        have ht5 : (if (r * (3 * r - 5) / 2 + 1).toNat ≤ e then
            (zCoeff (M + 5) j4Series).coeff (e - (r * (3 * r - 5) / 2 + 1).toNat) else 0) = 0 := by
          split_ifs with hle
          · exact hM2 (M + 5) (by omega) _ (by omega)
          · rfl
        have ht4 : (if (r * (3 * r - 3) / 2 + 1).toNat ≤ e then
            (zCoeff (M + 4) j4Series).coeff (e - (r * (3 * r - 3) / 2 + 1).toNat) else 0) = 0 := by
          split_ifs with hle
          · exact hM2 (M + 4) (by omega) _ (by omega)
          · rfl
        have ht3 : (if (r * (3 * r - 1) / 2 + 1).toNat ≤ e then
            (zCoeff (M + 3) j4Series).coeff (e - (r * (3 * r - 1) / 2 + 1).toNat) else 0) = 0 := by
          split_ifs with hle
          · exact hM2 (M + 3) (by omega) _ (by omega)
          · rfl
        rw [ht5, ht4, ht3, add_zero, add_zero, mul_zero]
      rw [h2, h3]; simp
    have hstep_nat : ∀ t : ℕ, ∀ e ≤ d, (deltaU r (M - t)).coeff e = 0 := by
      intro t
      induction t with
      | zero => simpa using hbase
      | succ t ih =>
        intro e he
        refine hdown (M - t) d ih e he |> fun h ↦ ?_
        rwa [show M - ((t + 1 : ℕ) : ℤ) = M - (t : ℤ) - 1 by push_cast; omega]
    have hmn : n = M - (M - n).toNat := by omega
    rw [hmn]
    exact hstep_nat (M - n).toNat d (le_refl d)

private lemma sum_Icc_symm {A : Type*} [AddCommMonoid A] (M : ℕ) (f : ℤ → A) :
    ∑ r ∈ Finset.Icc (-(M : ℤ)) M, f r =
      f 0 + ∑ s ∈ Finset.range M, (f ((s : ℤ) + 1) + f (-((s : ℤ) + 1))) := by
  rw [Finset.sum_add_distrib]
  have hp : ∑ s ∈ Finset.range M, f ((s : ℤ) + 1) = ∑ r ∈ Finset.Icc (1 : ℤ) M, f r :=
    Finset.sum_bij (fun s _ ↦ (s : ℤ) + 1)
      (fun s hs ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hs; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ ⟨(r - 1).toNat, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega), by
        have := Finset.mem_Icc.mp hr; omega⟩) (fun _ _ ↦ rfl)
  have hn : ∑ s ∈ Finset.range M, f (-((s : ℤ) + 1)) = ∑ r ∈ Finset.Icc (-(M : ℤ)) (-1), f r :=
    Finset.sum_bij (fun s _ ↦ -((s : ℤ) + 1))
      (fun s hs ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hs; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ ⟨(-r - 1).toNat, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega), by
        have := Finset.mem_Icc.mp hr; omega⟩) (fun _ _ ↦ rfl)
  rw [hp, hn]
  have hu : Finset.Icc (-(M : ℤ)) M = insert (0 : ℤ) (Finset.Icc (1 : ℤ) M ∪ Finset.Icc (-(M : ℤ)) (-1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  rw [hu, Finset.sum_insert (by simp), Finset.sum_union (by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega)]

private lemma PhiSeries_eq_uTerm_sum :
    PhiSeries = uTerm 0 + psSum (fun s ↦ uTerm ((s : ℤ) + 1) + uTerm (-((s : ℤ) + 1))) := by
  unfold PhiSeries
  rw [eulerProd_mul_faMock aL, mul_add, mul_one]
  congr 1
  set pre : LG⟦X⟧ := uTerm 0
  have hord : ∀ s k, k < s →
      ((-1 : LG⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) * (1 + X ^ (s + 1)) *
        PowerSeries.invOfUnit (1 + PowerSeries.C aL * X ^ (s + 1) + X ^ (2 * (s + 1))) 1).coeff k = 0 := by
    intro s k hk
    rw [show (-1 : LG⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) * (1 + X ^ (s + 1)) *
        PowerSeries.invOfUnit (1 + PowerSeries.C aL * X ^ (s + 1) + X ^ (2 * (s + 1))) 1 =
      ((-1 : LG⟦X⟧) ^ (s + 1) * (1 + X ^ (s + 1)) *
        PowerSeries.invOfUnit (1 + PowerSeries.C aL * X ^ (s + 1) + X ^ (2 * (s + 1))) 1) *
        X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) by ring]
    have hge : 2 * (k + 1) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  rw [show PowerSeries.C (T (-1) : LG) *
      (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) * P4Series = pre by
    simp [pre, uTerm], ← mul_assoc, ← psSum_mul_left (pre * PowerSeries.C (2 + aL)) hord]
  refine psSum_congr fun s ↦ ?_
  set t : LG⟦X⟧ := (X : LG⟦X⟧) ^ (s + 1)
  have ht0 : t.constantCoeff = 0 := by simp [t, map_pow, zero_pow (Nat.succ_ne_zero s)]
  have hT1C : PowerSeries.C (T 1 : LG) * PowerSeries.C (T (-1) : LG) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  have hfac : 1 + PowerSeries.C aL * t + (X : LG⟦X⟧) ^ (2 * (s + 1)) =
      (1 - PowerSeries.C (T 1 : LG) * t) * (1 - PowerSeries.C (T (-1) : LG) * t) := by
    rw [show (X : LG⟦X⟧) ^ (2 * (s + 1)) = t ^ 2 by simp only [t, ← pow_mul, mul_comm],
      aL, map_neg, map_add]
    linear_combination -t ^ 2 * hT1C
  have hpf : PowerSeries.C (2 + aL) * (1 + t) *
      PowerSeries.invOfUnit (1 + PowerSeries.C aL * t + (X : LG⟦X⟧) ^ (2 * (s + 1))) 1 =
      (1 - PowerSeries.C (T 1 : LG)) * PowerSeries.invOfUnit (1 - PowerSeries.C (T 1) * t) 1 +
      (1 - PowerSeries.C (T (-1) : LG)) * PowerSeries.invOfUnit (1 - PowerSeries.C (T (-1)) * t) 1 := by
    have hcc1 : (1 - PowerSeries.C (T 1 : LG) * t).constantCoeff = 1 := by simp [ht0]
    have hcc2 : (1 - PowerSeries.C (T (-1) : LG) * t).constantCoeff = 1 := by simp [ht0]
    have hcc12 : ((1 - PowerSeries.C (T 1 : LG) * t) * (1 - PowerSeries.C (T (-1) : LG) * t)).constantCoeff = 1 := by
      rw [map_mul, hcc1, hcc2, mul_one]
    rw [hfac]
    apply (isUnit_of_constantCoeff_eq_one hcc12).mul_left_cancel
    have h1 := mul_invOfUnit_of_eq_one hcc1
    have h2 := mul_invOfUnit_of_eq_one hcc2
    have h12 := mul_invOfUnit_of_eq_one hcc12
    have hC2a : PowerSeries.C (2 + aL) =
        (1 - PowerSeries.C (T 1 : LG)) + (1 - PowerSeries.C (T (-1) : LG)) := by
      simp only [aL, map_add, map_neg, map_ofNat]; ring
    calc (1 - PowerSeries.C (T 1 : LG) * t) * (1 - PowerSeries.C (T (-1) : LG) * t) *
          (PowerSeries.C (2 + aL) * (1 + t) *
            PowerSeries.invOfUnit ((1 - PowerSeries.C (T 1 : LG) * t) * (1 - PowerSeries.C (T (-1) : LG) * t)) 1)
        = PowerSeries.C (2 + aL) * (1 + t) *
            (((1 - PowerSeries.C (T 1 : LG) * t) * (1 - PowerSeries.C (T (-1) : LG) * t)) *
              PowerSeries.invOfUnit ((1 - PowerSeries.C (T 1 : LG) * t) * (1 - PowerSeries.C (T (-1) : LG) * t)) 1) := by ring
      _ = ((1 - PowerSeries.C (T 1 : LG)) + (1 - PowerSeries.C (T (-1) : LG))) * (1 + t) := by
          rw [h12, mul_one, hC2a]
      _ = (1 - PowerSeries.C (T 1 : LG)) * (1 - PowerSeries.C (T (-1) : LG) * t) +
          (1 - PowerSeries.C (T (-1) : LG)) * (1 - PowerSeries.C (T 1 : LG) * t) := by
          linear_combination -2 * t * hT1C
      _ = (1 - PowerSeries.C (T 1 : LG)) *
            ((1 - PowerSeries.C (T 1 : LG) * t) * PowerSeries.invOfUnit (1 - PowerSeries.C (T 1 : LG) * t) 1) *
            (1 - PowerSeries.C (T (-1) : LG) * t) +
          (1 - PowerSeries.C (T (-1) : LG)) *
            ((1 - PowerSeries.C (T (-1) : LG) * t) * PowerSeries.invOfUnit (1 - PowerSeries.C (T (-1) : LG) * t) 1) *
            (1 - PowerSeries.C (T 1 : LG) * t) := by rw [h1, h2, mul_one, mul_one]
      _ = _ := by ring
  have hpre1 : pre * (1 - PowerSeries.C (T 1 : LG)) = PowerSeries.C (T (-1) : LG) * j4Series := by
    rw [j4Series_eq]
    have hpoly : (1 + PowerSeries.C (T 1 : LG) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) *
        (1 - PowerSeries.C (T 1)) = 1 - PowerSeries.C (T 4) := by
      have h2 : PowerSeries.C (T 2 : LG) = PowerSeries.C (T 1 : LG) ^ 2 := by rw [← map_pow, LaurentPolynomial.T_pow]; rfl
      have h3 : PowerSeries.C (T 3 : LG) = PowerSeries.C (T 1 : LG) ^ 3 := by rw [← map_pow, LaurentPolynomial.T_pow]; rfl
      have h4 : PowerSeries.C (T 4 : LG) = PowerSeries.C (T 1 : LG) ^ 4 := by rw [← map_pow, LaurentPolynomial.T_pow]; rfl
      rw [h2, h3, h4]; ring
    dsimp only [pre]; rw [uTerm, ite_eq_left rfl]
    calc PowerSeries.C (T (-1) : LG) *
          (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) * P4Series *
          (1 - PowerSeries.C (T 1))
        = PowerSeries.C (T (-1) : LG) *
            ((1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) *
              (1 - PowerSeries.C (T 1))) * P4Series := by ring
      _ = _ := by rw [hpoly]; ring
  have hpre2 : pre * (1 - PowerSeries.C (T (-1) : LG)) = -(PowerSeries.C (T (-2) : LG) * j4Series) := by
    have hrel : 1 - PowerSeries.C (T (-1) : LG) = -PowerSeries.C (T (-1) : LG) * (1 - PowerSeries.C (T 1 : LG)) := by
      linear_combination -hT1C
    have hT2 : PowerSeries.C (T (-1) : LG) * PowerSeries.C (T (-1) : LG) = PowerSeries.C (T (-2) : LG) := by
      rw [← map_mul, ← LaurentPolynomial.T_add]; rfl
    calc pre * (1 - PowerSeries.C (T (-1) : LG))
        = -PowerSeries.C (T (-1) : LG) * (pre * (1 - PowerSeries.C (T 1 : LG))) := by rw [hrel]; ring
      _ = -(PowerSeries.C (T (-1) : LG) * PowerSeries.C (T (-1) : LG) * j4Series) := by rw [hpre1]; ring
      _ = -(PowerSeries.C (T (-2) : LG) * j4Series) := by rw [hT2]
  have hu_pos : uTerm ((s : ℤ) + 1) = (-1 : LG⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
      (PowerSeries.C (T (-1) : LG) * j4Series * PowerSeries.invOfUnit (1 - PowerSeries.C (T 1) * t) 1) := by
    rw [uTerm, ite_eq_right (by omega), ite_eq_left (by omega)]
    simp [show ((s : ℤ) + 1).toNat = s + 1 by omega, t]
  have hu_neg : uTerm (-((s : ℤ) + 1)) = -((-1 : LG⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
      (PowerSeries.C (T (-2) : LG) * j4Series * PowerSeries.invOfUnit (1 - PowerSeries.C (T (-1)) * t) 1)) := by
    rw [uTerm, ite_eq_right (by omega), ite_eq_right (by omega)]; simp [t]
  rw [hu_pos, hu_neg]
  calc pre * PowerSeries.C (2 + aL) *
        ((-1 : LG⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) * (1 + t) *
          PowerSeries.invOfUnit (1 + PowerSeries.C aL * t + X ^ (2 * (s + 1))) 1)
      = (-1 : LG⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
          (pre * (PowerSeries.C (2 + aL) * (1 + t) *
            PowerSeries.invOfUnit (1 + PowerSeries.C aL * t + X ^ (2 * (s + 1))) 1)) := by ring
    _ = (-1 : LG⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
          (pre * (1 - PowerSeries.C (T 1 : LG)) * PowerSeries.invOfUnit (1 - PowerSeries.C (T 1) * t) 1 +
           pre * (1 - PowerSeries.C (T (-1) : LG)) * PowerSeries.invOfUnit (1 - PowerSeries.C (T (-1)) * t) 1) := by
          rw [hpf]; ring
    _ = _ := by rw [hpre1, hpre2]; ring

private lemma coeff_pent_Icc_eq_eulerProd {d M e : ℕ} (hM : d + 3 ≤ M) (he : e ≤ d) :
    (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      PowerSeries.C (r.negOnePow : GaussInt) * (X : GaussInt⟦X⟧) ^ (r * (3 * r - 1) / 2).toNat).coeff e =
    (eulerProd GaussInt).coeff e := by
  have heul := eulerProdPow_eq_pentagonal_psSum (R := GaussInt) (k := 1) (by decide)
  simp only [eulerProdPow, pow_one] at heul
  have hord_p : ∀ (s j : ℕ), j < s →
      ((-1 : GaussInt⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) - 1) / 2) * (1 + X ^ (s + 1))).coeff j = 0 := by
    intro s j hj
    rw [show (-1 : GaussInt⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) - 1) / 2) * (1 + X ^ (s + 1)) =
      ((-1 : GaussInt⟦X⟧) ^ (s + 1) * (1 + X ^ (s + 1))) * X ^ ((s + 1) * (3 * (s + 1) - 1) / 2) by ring]
    have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
    have : 2 * (j + 1) ≤ (s + 1) * (3 * s + 2) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by rw [h3]; omega)
  rw [show eulerProd GaussInt = qPochhammerInf X X from rfl, heul, map_add,
    coeff_psSum_eq_sum hord_p (N := M) (by omega), map_sum, map_sum, sum_Icc_symm M]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
    have h2n : 2 ∣ (s + 1) * (3 * s + 2) := by
      rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (3 * s + 2), by ring⟩
      · have hs_eq : s = 2 * t := by omega
        rw [hs_eq]; exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
    have h2b := Nat.mul_div_cancel' h2n
    have he1 : (((s : ℤ) + 1) * (3 * ((s : ℤ) + 1) - 1) / 2).toNat = (s + 1) * (3 * (s + 1) - 1) / 2 := by
      have h2a := two_mul_quad_sub 1 ((s : ℤ) + 1) (by omega)
      have hcast : ((s : ℤ) + 1) * (3 * ((s : ℤ) + 1) - 1) = (((s + 1) * (3 * s + 2) : ℕ) : ℤ) := by
        push_cast; ring
      rw [h3]; omega
    have he2 : ((-((s : ℤ) + 1)) * (3 * (-((s : ℤ) + 1)) - 1) / 2).toNat =
        (s + 1) * (3 * (s + 1) - 1) / 2 + (s + 1) := by
      have h2a := two_mul_quad_sub 1 (-((s : ℤ) + 1)) (by omega)
      have hcast : (-((s : ℤ) + 1)) * (3 * (-((s : ℤ) + 1)) - 1) =
          (((s + 1) * (3 * s + 2) : ℕ) : ℤ) + 2 * ((s + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h3]; omega
    rw [he1, he2, Int.negOnePow_neg, show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) by omega,
      GaussInt.negOnePow_nat, show (-1 : GaussInt⟦X⟧) ^ (s + 1) = PowerSeries.C ((-1 : GaussInt) ^ (s + 1)) by simp,
      show PowerSeries.C ((-1 : GaussInt) ^ (s + 1)) *
          X ^ ((s + 1) * (3 * (s + 1) - 1) / 2) * (1 + X ^ (s + 1)) =
        PowerSeries.C ((-1 : GaussInt) ^ (s + 1)) * X ^ ((s + 1) * (3 * (s + 1) - 1) / 2) +
        PowerSeries.C ((-1 : GaussInt) ^ (s + 1)) * X ^ ((s + 1) * (3 * (s + 1) - 1) / 2 + (s + 1)) by
        rw [pow_add]; ring,
      map_add]

private lemma coeff_pent_e2_Icc {d M e : ℕ} (hM : d + 3 ≤ M) (he : e ≤ d) :
    (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      PowerSeries.C (r.negOnePow : GaussInt) * (X : GaussInt⟦X⟧) ^ (r * (3 * r - 1) / 2 + 1).toNat).coeff e =
    (X * eulerProd GaussInt).coeff e := by
  have hpow : ∀ r : ℤ, (X : GaussInt⟦X⟧) ^ (r * (3 * r - 1) / 2 + 1).toNat =
      X * X ^ (r * (3 * r - 1) / 2).toNat := fun r ↦ by
    have h2 := two_mul_quad_sub 1 r (by omega)
    have hnn : 0 ≤ r * (3 * r - 1) / 2 := by
      rcases le_or_gt 0 r with hr | hr
      · rcases eq_or_ne r 0 with rfl | h0
        · norm_num
        · have : 1 ≤ r := by omega
          nlinarith
      · nlinarith
    rw [show (r * (3 * r - 1) / 2 + 1).toNat = (r * (3 * r - 1) / 2).toNat + 1 by omega, pow_succ']
  simp_rw [hpow, show ∀ r : ℤ, PowerSeries.C (r.negOnePow : GaussInt) *
    (X * X ^ (r * (3 * r - 1) / 2).toNat) =
    X * (PowerSeries.C (r.negOnePow : GaussInt) * X ^ (r * (3 * r - 1) / 2).toNat) by intro r; ring]
  rw [← Finset.mul_sum]
  cases e with
  | zero => simp
  | succ e' => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_pent_Icc_eq_eulerProd hM (by omega)]

private lemma coeff_pent_e1_Icc {d M e : ℕ} (hM : d + 3 ≤ M) (he : e ≤ d) :
    (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      PowerSeries.C (r.negOnePow : GaussInt) * (X : GaussInt⟦X⟧) ^ (r * (3 * r - 3) / 2 + 1).toNat).coeff e = 0 := by
  classical
  rw [map_sum]
  have hsym : ∀ r : ℤ, (1 - r) * (3 * (1 - r) - 3) / 2 = r * (3 * r - 3) / 2 := fun r ↦ by
    have h2a := two_mul_quad_sub 3 r (by omega)
    have h2b := two_mul_quad_sub 3 (1 - r) (by omega)
    linarith
  have hrb_aux : ∀ r : ℤ, (r * (3 * r - 3) / 2 + 1).toNat = e → |r| ≤ (d : ℤ) + 1 := fun r heq ↦ by
    have h2a := two_mul_quad_sub 3 r (by omega)
    have hnn : 0 ≤ r * (3 * r - 3) / 2 + 1 := by
      rcases le_or_gt r 0 with h | h
      · nlinarith
      · rcases eq_or_ne r 1 with rfl | h1
        · norm_num
        · have : 2 ≤ r := by omega
          nlinarith
    have hle : r * (3 * r - 3) / 2 + 1 ≤ d := by omega
    rcases le_or_gt 0 r with h | h
    · rw [abs_of_nonneg h]
      rcases eq_or_ne r 0 with rfl | h0
      · omega
      · rcases eq_or_ne r 1 with rfl | h1
        · omega
        · have : 2 ≤ r := by omega
          nlinarith
    · rw [abs_of_neg h]; nlinarith
  have hneg : (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      (PowerSeries.C (r.negOnePow : GaussInt) * (X : GaussInt⟦X⟧) ^ (r * (3 * r - 3) / 2 + 1).toNat).coeff e) =
    -(∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      (PowerSeries.C (r.negOnePow : GaussInt) * (X : GaussInt⟦X⟧) ^ (r * (3 * r - 3) / 2 + 1).toNat).coeff e) := by
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [← Finset.sum_filter_ne_zero]
    conv_rhs => rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_bij (fun r _ ↦ 1 - r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hr ⊢
      have heq : (r * (3 * r - 3) / 2 + 1).toNat = e := by
        by_contra hne; exact hr.2 (by rw [ite_eq_right (Ne.symm hne), mul_zero])
      have hrb := hrb_aux r heq
      refine ⟨Finset.mem_Icc.mpr (by have := abs_le.mp hrb; omega), ?_⟩
      rw [hsym r, heq, ite_eq_left rfl, mul_one, show 1 - r = 1 + -r by ring,
        Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_neg]
      simp
    · intro _ _ _ _ h; omega
    · intro r hr
      rw [Finset.mem_filter] at hr
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hr
      have heq : (r * (3 * r - 3) / 2 + 1).toNat = e := by
        by_contra hne; exact hr.2 (by rw [ite_eq_right (Ne.symm hne), mul_zero, neg_zero])
      have hrb := hrb_aux r heq
      refine ⟨1 - r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by have := abs_le.mp hrb; omega), ?_⟩, by omega⟩
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hsym r, heq, ite_eq_left rfl, mul_one,
        show 1 - r = 1 + -r by ring, Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_neg]
      simp only [Units.val_neg, Int.cast_neg, neg_mul, one_mul, neg_ne_zero]
      intro h0; exact hr.2 (by rw [h0, zero_mul, neg_zero])
    · intro r _
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_X_pow, hsym r, show 1 - r = 1 + -r by ring,
        Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_neg]; simp; split_ifs <;> ring
  have h2 : (2 : GaussInt) * (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      (PowerSeries.C (r.negOnePow : GaussInt) *
        (X : GaussInt⟦X⟧) ^ (r * (3 * r - 3) / 2 + 1).toNat).coeff e) = 0 := by
    linear_combination hneg
  have h2ne : (2 : GaussInt) ≠ 0 := fun h ↦ by
    have := congrArg GaussInt.re h
    change (2 : ℤ) = 0 at this
    omega
  exact (mul_eq_zero.mp h2).resolve_left h2ne

private lemma coeff_pent_e0_Icc {d M e : ℕ} (hM : d + 3 ≤ M) (he : e ≤ d) :
    (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      PowerSeries.C (r.negOnePow : GaussInt) * (X : GaussInt⟦X⟧) ^ (r * (3 * r - 5) / 2 + 1).toNat).coeff e =
    (-(eulerProd GaussInt)).coeff e := by
  rw [map_neg, ← coeff_pent_Icc_eq_eulerProd hM he, map_sum, map_sum, ← Finset.sum_neg_distrib]
  have hsh : ∀ r : ℤ, ((1 - r) * (3 * (1 - r) - 5) / 2 + 1).toNat = (r * (3 * r - 1) / 2).toNat := by
    intro r
    have h2a := two_mul_quad_sub 5 (1 - r) (by omega)
    have h2b := two_mul_quad_sub 1 r (by omega)
    have hpoly : (1 - r) * (3 * (1 - r) - 5) + 2 = r * (3 * r - 1) := by ring
    omega
  have hvan : ∀ r : ℤ, (M : ℤ) ≤ |r| →
      (PowerSeries.C (r.negOnePow : GaussInt) * (X : GaussInt⟦X⟧) ^ (r * (3 * r - 1) / 2).toNat).coeff e = 0 := by
    intro r hr
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have h2b := two_mul_quad_sub 1 r (by omega)
    have hltZ : (e : ℤ) < r * (3 * r - 1) / 2 := by
      rcases le_or_gt 0 r with h | h
      · have : (M : ℤ) ≤ r := by rwa [abs_of_nonneg h] at hr
        nlinarith
      · have : (M : ℤ) ≤ -r := by rwa [abs_of_neg h] at hr
        nlinarith
    have hlt : e < (r * (3 * r - 1) / 2).toNat := by omega
    rw [ite_eq_right (Nat.ne_of_lt hlt), mul_zero]
  have hre : ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      (PowerSeries.C (r.negOnePow : GaussInt) * (X : GaussInt⟦X⟧) ^ (r * (3 * r - 5) / 2 + 1).toNat).coeff e =
      ∑ r ∈ Finset.Icc (1 - (M : ℤ)) (1 + M),
        -((PowerSeries.C (r.negOnePow : GaussInt) * (X : GaussInt⟦X⟧) ^ (r * (3 * r - 1) / 2).toNat).coeff e) :=
    Finset.sum_bij (fun r _ ↦ 1 - r)
      (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ ⟨1 - r, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega), by omega⟩)
      (fun r _ ↦ by
        have := hsh (1 - r); rw [sub_sub_cancel] at this
        rw [this, show 1 - r = 1 + -r by ring, Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_neg]; simp)
  rw [hre]
  have hsub1 : Finset.Icc (1 - (M : ℤ)) (1 + M) = insert (1 + (M : ℤ)) (Finset.Icc (1 - (M : ℤ)) M) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsub2 : Finset.Icc (-(M : ℤ)) M = insert (-(M : ℤ)) (Finset.Icc (1 - (M : ℤ)) M) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsub1, hsub2, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    hvan (1 + (M : ℤ)) (by rw [abs_of_nonneg (by omega)]; omega),
    hvan (-(M : ℤ)) (by rw [abs_of_nonpos (by omega)]; omega), neg_zero, zero_add]

/-- **Master `z`-Shift Recurrence for `PhiSeries`**:
`X^{n_+ + 1} [z^n] Φ - X^{n_- + 1} [z^{n+1}] Φ = X^{n_-} (q; q)_∞ (X [z^{n+3}] j₄ - [z^{n+5}] j₄)`. -/
lemma zCoeff_PhiSeries_rec (n : ℤ) :
    (X : GaussInt⟦X⟧) ^ (n.toNat + 1) * zCoeff n PhiSeries -
      X ^ ((-n).toNat + 1) * zCoeff (n + 1) PhiSeries =
    X ^ (-n).toNat * eulerProd GaussInt *
      (X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series) := by
  refine PowerSeries.ext fun d ↦ ?_
  set M : ℕ := d + 3
  have hu_van : ∀ r : ℤ, (M : ℤ) ≤ |r| → ∀ e ≤ d, (uTerm r).coeff e = 0 := by
    intro r hr e he
    have hr0 : r ≠ 0 := by intro h; subst h; simp only [abs_zero] at hr; omega
    by_cases hrpos : 0 < r
    · rw [uTerm, ite_eq_right hr0, ite_eq_left hrpos]
      set tail := PowerSeries.C (T (-1) : LG) * j4Series *
        PowerSeries.invOfUnit (1 - PowerSeries.C (T 1) * X ^ r.toNat) 1
      rw [show (-1 : LG⟦X⟧) ^ r.toNat * X ^ (r.toNat * (3 * r.toNat + 1) / 2) * tail =
        ((-1 : LG⟦X⟧) ^ r.toNat * tail) * X ^ (r.toNat * (3 * r.toNat + 1) / 2) by ring]
      have hMd : e + 3 ≤ r.toNat := by have := abs_of_pos hrpos; omega
      have hge : 2 * (e + 1) ≤ r.toNat * (3 * r.toNat + 1) := by nlinarith
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
    · rw [uTerm, ite_eq_right hr0, ite_eq_right hrpos, map_neg]
      set tail := PowerSeries.C (T (-2) : LG) * j4Series *
        PowerSeries.invOfUnit (1 - PowerSeries.C (T (-1)) * X ^ (-r).toNat) 1
      rw [show (-1 : LG⟦X⟧) ^ (-r).toNat * X ^ ((-r).toNat * (3 * (-r).toNat + 1) / 2) * tail =
        ((-1 : LG⟦X⟧) ^ (-r).toNat * tail) * X ^ ((-r).toNat * (3 * (-r).toNat + 1) / 2) by ring]
      have hMd : e + 3 ≤ (-r).toNat := by have := abs_of_neg (by omega : r < 0); omega
      have hge : 2 * (e + 1) ≤ (-r).toNat * (3 * (-r).toNat + 1) := by nlinarith
      rw [coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega), neg_zero]
  have hPhi_trunc : ∀ k : ℤ, ∀ e ≤ d,
      (zCoeff k PhiSeries).coeff e = ∑ r ∈ Finset.Icc (-(M : ℤ)) M, (zCoeff k (uTerm r)).coeff e := by
    intro k e he
    rw [PhiSeries_eq_uTerm_sum, zCoeff_add, map_add]
    have hord_u : ∀ (s j : ℕ), j < s → (uTerm ((s : ℤ) + 1) + uTerm (-((s : ℤ) + 1))).coeff j = 0 := by
      intro s j hj
      rw [map_add]
      have h1 : (uTerm ((s : ℤ) + 1)).coeff j = 0 := by
        rw [uTerm, ite_eq_right (by omega), ite_eq_left (by omega)]
        have hs1 : ((s : ℤ) + 1).toNat = s + 1 := by omega
        rw [hs1]
        set tail := PowerSeries.C (T (-1) : LG) * j4Series *
          PowerSeries.invOfUnit (1 - PowerSeries.C (T 1) * X ^ (s + 1)) 1
        rw [show (-1 : LG⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) * tail =
          ((-1 : LG⟦X⟧) ^ (s + 1) * tail) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) by ring]
        have : 2 * (j + 1) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
      have h2 : (uTerm (-((s : ℤ) + 1))).coeff j = 0 := by
        rw [uTerm, ite_eq_right (by omega), ite_eq_right (by omega), map_neg]
        have hs1 : (-(-((s : ℤ) + 1))).toNat = s + 1 := by omega
        rw [hs1]
        set tail := PowerSeries.C (T (-2) : LG) * j4Series *
          PowerSeries.invOfUnit (1 - PowerSeries.C (T (-1)) * X ^ (s + 1)) 1
        rw [show (-1 : LG⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) * tail =
          ((-1 : LG⟦X⟧) ^ (s + 1) * tail) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) by ring]
        have : 2 * (j + 1) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
        rw [coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega), neg_zero]
      rw [h1, h2, add_zero]
    rw [coeff_zCoeff, coeff_zCoeff, coeff_psSum_eq_sum hord_u (N := M) (by omega), map_sum, lg_coeff_sum]
    simp_rw [map_add, lg_coeff_add, ← coeff_zCoeff]
    exact (sum_Icc_symm M (fun r ↦ (zCoeff k (uTerm r)).coeff e)).symm
  have hsum0 : (∑ r ∈ Finset.Icc (-(M : ℤ)) M, deltaU r n).coeff d = 0 := by
    rw [Finset.sum_eq_zero fun r _ ↦ deltaU_eq_zero r n, map_zero]
  have hS1 : (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      (X : GaussInt⟦X⟧) ^ (n.toNat + 1) * zCoeff n (uTerm (r - 1))).coeff d =
      ((X : GaussInt⟦X⟧) ^ (n.toNat + 1) * zCoeff n PhiSeries).coeff d := by
    rw [← Finset.mul_sum, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [map_sum, hPhi_trunc n _ (by omega)]
      have hre : ∑ r ∈ Finset.Icc (-(M : ℤ)) M, (zCoeff n (uTerm (r - 1))).coeff (d - (n.toNat + 1)) =
          ∑ r ∈ Finset.Icc (-(M : ℤ) - 1) (M - 1), (zCoeff n (uTerm r)).coeff (d - (n.toNat + 1)) :=
        Finset.sum_bij (fun r _ ↦ r - 1)
          (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega))
          (fun _ _ _ _ h ↦ by omega)
          (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega), by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hre]
      have hsub1 : Finset.Icc (-(M : ℤ) - 1) (M - 1) = insert (-(M : ℤ) - 1) (Finset.Icc (-(M : ℤ)) (M - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub2 : Finset.Icc (-(M : ℤ)) M = insert (M : ℤ) (Finset.Icc (-(M : ℤ)) (M - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub1, hsub2, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        coeff_zCoeff, coeff_zCoeff,
        hu_van (-(M : ℤ) - 1) (by rw [abs_of_neg (by omega)]; omega) _ (by omega),
        hu_van (M : ℤ) (by rw [abs_of_nonneg (by omega)]) _ (by omega), lg_coeff_zero, zero_add]
    · rfl
  have hS2 : (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      (X : GaussInt⟦X⟧) ^ ((-n).toNat + 1) * zCoeff (n + 1) (uTerm r)).coeff d =
      ((X : GaussInt⟦X⟧) ^ ((-n).toNat + 1) * zCoeff (n + 1) PhiSeries).coeff d := by
    rw [← Finset.mul_sum, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [map_sum, hPhi_trunc (n + 1) _ (by omega)]
    · rfl
  set P5 : GaussInt⟦X⟧ := ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
    PowerSeries.C (r.negOnePow : GaussInt) * X ^ (r * (3 * r - 5) / 2 + 1).toNat
  set P4 : GaussInt⟦X⟧ := ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
    PowerSeries.C (r.negOnePow : GaussInt) * X ^ (r * (3 * r - 3) / 2 + 1).toNat
  set P3 : GaussInt⟦X⟧ := ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
    PowerSeries.C (r.negOnePow : GaussInt) * X ^ (r * (3 * r - 1) / 2 + 1).toNat
  have hsum_expand : ∑ r ∈ Finset.Icc (-(M : ℤ)) M, deltaU r n =
      (∑ r ∈ Finset.Icc (-(M : ℤ)) M, X ^ (n.toNat + 1) * zCoeff n (uTerm (r - 1))) -
      (∑ r ∈ Finset.Icc (-(M : ℤ)) M, X ^ ((-n).toNat + 1) * zCoeff (n + 1) (uTerm r)) -
      X ^ (-n).toNat *
        (P5 * zCoeff (n + 5) j4Series + P4 * zCoeff (n + 4) j4Series + P3 * zCoeff (n + 3) j4Series) := by
    have hpt : ∀ r : ℤ, deltaU r n =
        X ^ (n.toNat + 1) * zCoeff n (uTerm (r - 1)) -
        X ^ ((-n).toNat + 1) * zCoeff (n + 1) (uTerm r) -
        (X ^ (-n).toNat * ((PowerSeries.C (r.negOnePow : GaussInt) * X ^ (r * (3 * r - 5) / 2 + 1).toNat) * zCoeff (n + 5) j4Series) +
         X ^ (-n).toNat * ((PowerSeries.C (r.negOnePow : GaussInt) * X ^ (r * (3 * r - 3) / 2 + 1).toNat) * zCoeff (n + 4) j4Series) +
         X ^ (-n).toNat * ((PowerSeries.C (r.negOnePow : GaussInt) * X ^ (r * (3 * r - 1) / 2 + 1).toNat) * zCoeff (n + 3) j4Series)) :=
      fun r ↦ by unfold deltaU; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hsum_expand, map_sub, map_sub, hS1, hS2] at hsum0
  have hS3 : (X ^ (-n).toNat *
      (P5 * zCoeff (n + 5) j4Series + P4 * zCoeff (n + 4) j4Series + P3 * zCoeff (n + 3) j4Series)).coeff d =
      (X ^ (-n).toNat * eulerProd GaussInt *
        (X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series)).coeff d := by
    rw [show X ^ (-n).toNat * eulerProd GaussInt * (X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series) =
      X ^ (-n).toNat * ((-(eulerProd GaussInt)) * zCoeff (n + 5) j4Series +
        (0 : GaussInt⟦X⟧) * zCoeff (n + 4) j4Series +
        (X * eulerProd GaussInt) * zCoeff (n + 3) j4Series) by ring]
    refine coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun e he ↦ ?_
    simp only [map_add]
    congr 1; congr 1
    · exact coeff_mul_eq_of_forall_coeff_eq (fun k hk ↦ coeff_pent_e0_Icc (le_refl M) (by omega)) (fun _ _ ↦ rfl)
    · exact coeff_mul_eq_of_forall_coeff_eq (fun k hk ↦ by rw [coeff_pent_e1_Icc (le_refl M) (by omega), map_zero]) (fun _ _ ↦ rfl)
    · exact coeff_mul_eq_of_forall_coeff_eq (fun k hk ↦ coeff_pent_e2_Icc (le_refl M) (by omega)) (fun _ _ ↦ rfl)
  rw [hS3] at hsum0
  rw [map_sub]; exact sub_eq_zero.mp hsum0

end LostNotebook.Wave3.GeneralizedMockP2
