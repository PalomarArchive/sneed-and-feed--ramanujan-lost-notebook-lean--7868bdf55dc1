/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.RamanujanTheta
public import LostNotebook.MockTheta.ThirdOrder.Helpers
public import Mathlib.Analysis.Real.Sqrt

/-!
# Generalized Third-Order Mock Theta Family `f_a(q)` (Lost Notebook, Book p. 2)

This module formalizes Ramanujan's two parametric identities for the generalized 3rd-order mock
theta series
$$f_a(q) := 1 + \sum_{n=1}^{\infty} \frac{q^{n^2}}{\prod_{k=1}^n (1 + a q^k + q^{2k})}$$
and the companion infinite product
$$P_a(q) := \prod_{k=1}^{\infty} (1 + a q^k + q^{2k})$$
from page 2 of Ramanujan's Lost Notebook (Andrews & Berndt, Part V, Ch. 2):

1. **Cubic Family (`a² + a b + b² = 3`)**: over any commutative ring `R`,
   $$(a + 1) f_{-a}(q) + (b + 1) f_{-b}(q) - (a + b - 1) f_{a+b}(q)
     = 3 \frac{(q^3; q^3)_\infty^2}{(q; q)_\infty P_{a b (a + b)}(q^3)},$$
   instantiated at `(a, b) = (2/7, 11/7)` for **`LN_p002_pt_fa_cubic`**.

2. **Pythagorean Family (`a² + b² = 4`)**: over any commutative ring `R` (in cleared form, and
   divided by `4` when `2` is invertible),
   $$\frac{b - a + 2}{4} f_a(-q) + \frac{b + a + 2}{4} f_{-a}(-q) - \frac{b}{2} f_b(q)
     = \frac{(q^4; q^4)_\infty}{(-q; q^2)_\infty} \frac{P_{-b}(q)}{P_{a^2 b^2 - 2}(q^4)},$$
   instantiated at `(a, b) = (6/5, 8/5)` for **`LN_p002_pt_fa_pyth`** and at `(a, b) = (1, √3)`
   for **`LN_p002_pt_fa_sqrt3`**.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook
open LostNotebook.MockTheta.ThirdOrderInternal
open scoped Polynomial

namespace LostNotebook.Wave3.GeneralizedMockP2

/-! ### Part 1: Core Definitions `faMock` and `faProdInf` -/

section Defs

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Finite quadratic denominator product `∏_{k=1}^n (1 + a q^k + q^{2k})`. -/
noncomputable def faProd (a : R) (n : ℕ) : R⟦X⟧ :=
  ∏ k ∈ Finset.range n, (1 + PowerSeries.C a * (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1)))

private lemma constantCoeff_quadTerm (a : R) {q : R⟦X⟧} (hq : q.constantCoeff = 0) (k : ℕ) :
    (1 + PowerSeries.C a * q ^ (k + 1) + q ^ (2 * (k + 1))).constantCoeff = 1 := by
  simp [map_pow, hq, zero_pow (Nat.succ_ne_zero k), zero_pow (by omega : 2 * (k + 1) ≠ 0)]

lemma constantCoeff_faProd (a : R) (n : ℕ) : (faProd a n).constantCoeff = 1 := by
  rw [faProd, map_prod]
  exact Finset.prod_eq_one fun k _ ↦ constantCoeff_quadTerm a PowerSeries.constantCoeff_X k

lemma faProd_succ (a : R) (n : ℕ) :
    faProd a (n + 1) =
      faProd a n * (1 + PowerSeries.C a * (X : R⟦X⟧) ^ (n + 1) + X ^ (2 * (n + 1))) :=
  Finset.prod_range_succ _ n

lemma map_faProd (φ : R →+* S) (a : R) (n : ℕ) :
    PowerSeries.map φ (faProd a n) = faProd (φ a) n := by
  simp [faProd, map_prod]

/-- Ramanujan's generalized 3rd-order mock theta series from Book p. 2:
`f_a(q) = 1 + ∑_{n ≥ 1} q^{n²} / ∏_{k=1}^n (1 + a q^k + q^{2k})`. -/
noncomputable def faMock (a : R) : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) * PowerSeries.invOfUnit (faProd a n) 1

/-- Infinite quadratic product `P_a(q) = ∏_{k=1}^∞ (1 + a q^k + q^{2k})`, defined coefficientwise
by stabilization of `faProd a N` at `N = d`. -/
noncomputable def faProdInf (a : R) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ (faProd a d).coeff d

private lemma coeff_faProd_succ_eq {a : R} {N d : ℕ} (hd : d ≤ N) :
    (faProd a (N + 1)).coeff d = (faProd a N).coeff d := by
  rw [faProd_succ,
    show 1 + PowerSeries.C a * (X : R⟦X⟧) ^ (N + 1) + X ^ (2 * (N + 1)) =
      1 - (-(PowerSeries.C a + X ^ (N + 1))) * X ^ (N + 1) by
      rw [show 2 * (N + 1) = (N + 1) + (N + 1) by omega, pow_add]; ring]
  exact coeff_mul_one_sub_mul_pow_eq PowerSeries.constantCoeff_X (by omega)

lemma coeff_faProd_eq_coeff_faProdInf (a : R) {N d : ℕ} (hd : d ≤ N) :
    (faProd a N).coeff d = (faProdInf a).coeff d := by
  induction N with
  | zero => obtain rfl := Nat.le_zero.mp hd; simp [faProdInf]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hd with rfl | hlt
    · simp [faProdInf]
    · rw [coeff_faProd_succ_eq (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]

lemma constantCoeff_faProdInf (a : R) : (faProdInf a).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, faProdInf, PowerSeries.coeff_mk]
  simp [faProd]

lemma map_faProdInf (φ : R →+* S) (a : R) :
    PowerSeries.map φ (faProdInf a) = faProdInf (φ a) := by
  refine PowerSeries.ext fun d ↦ ?_
  rw [PowerSeries.coeff_map, faProdInf, PowerSeries.coeff_mk, faProdInf, PowerSeries.coeff_mk,
    ← PowerSeries.coeff_map, map_faProd]

lemma map_faMock (φ : R →+* S) (a : R) :
    PowerSeries.map φ (faMock a) = faMock (φ a) := by
  rw [faMock, faMock, map_psSum]
  exact psSum_congr fun n ↦ by
    rw [map_mul, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one φ (constantCoeff_faProd a n),
      map_faProd]

/-- Factorization `faProd (-(z + w)) n = (z q; q)_n * (w q; q)_n` whenever `z * w = 1`. -/
lemma faProd_eq_qPochhammer_mul {z w : R} (hzw : z * w = 1) (n : ℕ) :
    faProd (-(z + w)) n =
      qPochhammer (PowerSeries.C z * (X : R⟦X⟧)) X n *
        qPochhammer (PowerSeries.C w * (X : R⟦X⟧)) X n := by
  unfold faProd qPochhammer
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hzwC : PowerSeries.C z * PowerSeries.C w = (1 : R⟦X⟧) := by rw [← map_mul, hzw, map_one]
  rw [show (X : R⟦X⟧) ^ (2 * (k + 1)) = (X ^ (k + 1)) ^ 2 by rw [← pow_mul, mul_comm],
    show (X : R⟦X⟧) ^ (k + 1) = X * X ^ k from pow_succ' _ _, map_neg, map_add]
  linear_combination -(X * X ^ k) ^ 2 * hzwC

/-- Infinite product factorization `faProdInf (-(z + w)) = (z q; q)_∞ * (w q; q)_∞` when `z w = 1`. -/
lemma faProdInf_eq_qPochhammerInf_mul {z w : R} (hzw : z * w = 1) :
    faProdInf (-(z + w)) =
      qPochhammerInf (PowerSeries.C z * (X : R⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C w * (X : R⟦X⟧)) X := by
  ext d
  rw [← coeff_faProd_eq_coeff_faProdInf (-(z + w)) (Nat.le_succ d),
    faProd_eq_qPochhammer_mul hzw (d + 1)]
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun k hk ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega))
    (fun k hk ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega))

end Defs

/-! ### Part 2: Universal Quadratic Ring Extension `QuadExt R a` (`z² + a z + 1 = 0`) -/

section QuadraticExtension

/-- Concrete commutative ring extension `R[ζ] / (ζ² + a ζ + 1)` represented as pairs `x + y ζ`.
The canonical inclusion `R →+* QuadExt R a` is always injective over any `CommRing R`. -/
@[ext]
structure QuadExt (R : Type*) [CommRing R] (a : R) where
  re : R
  im : R

namespace QuadExt

variable {R : Type*} [CommRing R] {a : R}

instance : Zero (QuadExt R a) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt R a) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt R a) := ⟨fun u v ↦ ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg (QuadExt R a) := ⟨fun u ↦ ⟨-u.re, -u.im⟩⟩
instance : Sub (QuadExt R a) := ⟨fun u v ↦ ⟨u.re - v.re, u.im - v.im⟩⟩
instance : Mul (QuadExt R a) :=
  ⟨fun u v ↦ ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re - a * u.im * v.im⟩⟩

@[simp] lemma zero_re : (0 : QuadExt R a).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadExt R a).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadExt R a).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadExt R a).im = 0 := rfl
@[simp] lemma add_re (u v : QuadExt R a) : (u + v).re = u.re + v.re := rfl
@[simp] lemma add_im (u v : QuadExt R a) : (u + v).im = u.im + v.im := rfl
@[simp] lemma neg_re (u : QuadExt R a) : (-u).re = -u.re := rfl
@[simp] lemma neg_im (u : QuadExt R a) : (-u).im = -u.im := rfl
@[simp] lemma sub_re (u v : QuadExt R a) : (u - v).re = u.re - v.re := rfl
@[simp] lemma sub_im (u v : QuadExt R a) : (u - v).im = u.im - v.im := rfl
@[simp] lemma mul_re (u v : QuadExt R a) : (u * v).re = u.re * v.re - u.im * v.im := rfl
@[simp] lemma mul_im (u v : QuadExt R a) :
    (u * v).im = u.re * v.im + u.im * v.re - a * u.im * v.im := rfl

instance : CommRing (QuadExt R a) where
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

/-- Canonical ring embedding `R →+* QuadExt R a`, `x ↦ ⟨x, 0⟩`. -/
def ofBase (a : R) : R →+* QuadExt R a where
  toFun x := ⟨x, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

lemma ofBase_injective (a : R) : Function.Injective (ofBase a) := fun _ _ h ↦ congrArg QuadExt.re h

/-- The root `ζ = ⟨0, 1⟩` of `ζ² + a ζ + 1 = 0`. -/
def zeta (a : R) : QuadExt R a := ⟨0, 1⟩

/-- The conjugate root `ζ⁻¹ = -ζ - a = ⟨-a, -1⟩`. -/
def zetaInv (a : R) : QuadExt R a := ⟨-a, -1⟩

lemma zeta_mul_zetaInv (a : R) : zeta a * zetaInv a = 1 := by ext <;> simp [zeta, zetaInv]

lemma neg_zeta_add_zetaInv (a : R) : -(zeta a + zetaInv a) = ofBase a a := by
  ext <;> simp [zeta, zetaInv, ofBase]

lemma one_sub_zeta_mul (a : R) :
    (1 - zeta a) * (1 - zetaInv a) = ofBase a (2 + a) := by
  ext
  · simp [zeta, zetaInv, ofBase]; ring
  · simp [zeta, zetaInv, ofBase]

end QuadExt

end QuadraticExtension

/-! ### Part 3: Universal Master Appell–Lerch & Product–Lambert Identities for `f_a(q)` -/

section UniversalFa

variable {R : Type*} [CommRing R]

private lemma quadExt_lambert_eq (a : R) {qR : R⟦X⟧} (hqR : qR.constantCoeff = 0)
    (e : ℕ → ℕ) (he : ∀ s, s < e s) :
    let φ := QuadExt.ofBase a
    let q := PowerSeries.map φ qR
    let z : (QuadExt R a)⟦X⟧ := PowerSeries.C (QuadExt.zeta a)
    let w : (QuadExt R a)⟦X⟧ := PowerSeries.C (QuadExt.zetaInv a) * q
    (1 - z) * (q - w) *
      psSum (fun s ↦ (-1 : (QuadExt R a)⟦X⟧) ^ (s + 1) * q ^ (e s - 1) * (1 + q ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1) =
    PowerSeries.C (φ (2 + a)) *
      PowerSeries.map φ (psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * qR ^ (e s) * (1 + qR ^ (s + 1)) *
        PowerSeries.invOfUnit (1 + PowerSeries.C a * qR ^ (s + 1) + qR ^ (2 * (s + 1))) 1)) := by
  intro φ q z w
  have hq0 : q.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hqR, map_zero]
  have hzzC : PowerSeries.C (QuadExt.zeta a) * PowerSeries.C (QuadExt.zetaInv a) =
      (1 : (QuadExt R a)⟦X⟧) := by rw [← map_mul, QuadExt.zeta_mul_zetaInv, map_one]
  have hpre : (1 - z) * (q - w) = PowerSeries.C (φ (2 + a)) * q := by
    rw [show (1 : (QuadExt R a)⟦X⟧) - z = PowerSeries.C (1 - QuadExt.zeta a) by simp [z],
      show q - w = PowerSeries.C (1 - QuadExt.zetaInv a) * q by simp [w]; ring,
      ← mul_assoc, ← map_mul, QuadExt.one_sub_zeta_mul]
  have hord : ∀ s d, d < s →
      ((-1 : (QuadExt R a)⟦X⟧) ^ (s + 1) * q ^ (e s - 1) * (1 + q ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hlt : d < e s - 1 := by have := he s; omega
    rw [show (-1 : (QuadExt R a)⟦X⟧) ^ (s + 1) * q ^ (e s - 1) * (1 + q ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1 =
      ((-1) ^ (s + 1) * (1 + q ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1) * q ^ (e s - 1) by ring]
    exact coeff_mul_pow_eq_zero_of_lt hq0 hlt
  rw [hpre, mul_assoc, ← psSum_mul_left q hord, map_psSum]
  congr 1
  refine psSum_congr fun s ↦ ?_
  have hden : (1 - z * q ^ (s + 1)) * (1 - w * q ^ s) =
      1 + PowerSeries.C (φ a) * q ^ (s + 1) + q ^ (2 * (s + 1)) := by
    rw [show w * q ^ s = PowerSeries.C (QuadExt.zetaInv a) * q ^ (s + 1) by
        simp only [w, mul_assoc, ← pow_succ'],
      show q ^ (2 * (s + 1)) = (q ^ (s + 1)) ^ 2 by rw [← pow_mul, mul_comm],
      ← QuadExt.neg_zeta_add_zetaInv a, map_neg, map_add]
    linear_combination (q ^ (s + 1)) ^ 2 * hzzC
  have hmapden : PowerSeries.map φ (1 + PowerSeries.C a * qR ^ (s + 1) + qR ^ (2 * (s + 1))) =
      1 + PowerSeries.C (φ a) * q ^ (s + 1) + q ^ (2 * (s + 1)) := by
    simp [q, PowerSeries.map_C]
  have hexp : q * q ^ (e s - 1) = q ^ (e s) := by
    rw [← pow_succ', show e s - 1 + 1 = e s by have := he s; omega]
  simp only [hden, map_mul, map_pow, map_neg, map_one, map_add,
    map_invOfUnit_of_eq_one φ (constantCoeff_quadTerm a hqR s), hmapden]
  linear_combination (-1 : (QuadExt R a)⟦X⟧) ^ (s + 1) * (1 + q ^ (s + 1)) *
    PowerSeries.invOfUnit (1 + PowerSeries.C (φ a) * q ^ (s + 1) + q ^ (2 * (s + 1))) 1 * hexp

/-- **Universal Appell–Lerch Master Identity for `f_a(q)`** over any commutative ring `R` and
any parameter `a : R`:
$$(q; q)_\infty f_a(q) = 1 + (2 + a) \sum_{r=1}^{\infty}
  \frac{(-1)^r q^{r(3r+1)/2} (1 + q^r)}{1 + a q^r + q^{2r}}.$$ -/
theorem eulerProd_mul_faMock (a : R) :
    eulerProd R * faMock a =
      1 + PowerSeries.C (2 + a) *
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
          (1 + X ^ (s + 1)) *
          PowerSeries.invOfUnit (1 + PowerSeries.C a * X ^ (s + 1) + X ^ (2 * (s + 1))) 1) := by
  let φ := QuadExt.ofBase a
  apply PowerSeries.map_injective φ (QuadExt.ofBase_injective a)
  rw [map_mul, map_eulerProd, map_faMock, map_add, map_one, map_mul, PowerSeries.map_C]
  set z : (QuadExt R a)⟦X⟧ := PowerSeries.C (QuadExt.zeta a)
  set w : (QuadExt R a)⟦X⟧ := PowerSeries.C (QuadExt.zetaInv a) * (X : (QuadExt R a)⟦X⟧)
  have hzw : z * w = (X : (QuadExt R a)⟦X⟧) := by
    simp only [z, w, ← mul_assoc, ← map_mul, QuadExt.zeta_mul_zetaInv, map_one, one_mul]
  have hunit : IsBaileyPair (1 : (QuadExt R a)⟦X⟧) X (unitBaileyAlphaQ X) unitBaileyBetaQ := by
    simpa using isBaileyPair_unit_expand (R := QuadExt R a) (k := 1) (by decide)
  have hm := universalMaster (by simp [w] : w.constantCoeff = 0) PowerSeries.constantCoeff_X hzw hunit
  have hLHS : eulerProd (QuadExt R a) * faMock (φ a) =
      qPochhammerInf X X *
        psSum (fun n ↦ (X : (QuadExt R a)⟦X⟧) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer (z * X) X n * qPochhammer w X n) 1) := by
    rw [show eulerProd (QuadExt R a) = qPochhammerInf X X from rfl, faMock]
    congr 1
    exact psSum_congr fun n ↦ by
      rw [← QuadExt.neg_zeta_add_zetaInv a, faProd_eq_qPochhammer_mul (QuadExt.zeta_mul_zetaInv a) n]
  rw [hLHS, hm]
  congr 1
  simpa using quadExt_lambert_eq a PowerSeries.constantCoeff_X
    (fun s ↦ (s + 1) * (3 * (s + 1) + 1) / 2) (fun s ↦ by
      have : 2 * (s + 1) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
      omega)

/-- **Universal Product–Lambert Identity for `P_a(q^k)`** over any commutative ring `R`, any
`k ≥ 1`, and any parameter `a : R`:
$$(q^k; q^k)_\infty^2 = P_a(q^k) \left(1 + (2 + a) \sum_{r=1}^{\infty}
  \frac{(-1)^r q^{k r(r+1)/2} (1 + q^{k r})}{1 + a q^{k r} + q^{2 k r}}\right).$$ -/
theorem eulerProdPow_sq_eq_faProdInf_mul_lambert {k : ℕ} (hk : k ≠ 0) (a : R) :
    eulerProdPow R k ^ 2 =
      (faProdInf a).expand k hk *
        (1 + PowerSeries.C (2 + a) *
          psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (s + 2) / 2) *
            (1 + ((X : R⟦X⟧) ^ k) ^ (s + 1)) *
            PowerSeries.invOfUnit
              (1 + PowerSeries.C a * ((X : R⟦X⟧) ^ k) ^ (s + 1) + ((X : R⟦X⟧) ^ k) ^ (2 * (s + 1))) 1)) := by
  let φ := QuadExt.ofBase a
  apply PowerSeries.map_injective φ (QuadExt.ofBase_injective a)
  set q : (QuadExt R a)⟦X⟧ := (X : (QuadExt R a)⟦X⟧) ^ k
  have hq0 : q.constantCoeff = 0 := by simp [q, map_pow, zero_pow hk]
  set z : (QuadExt R a)⟦X⟧ := PowerSeries.C (QuadExt.zeta a)
  set w : (QuadExt R a)⟦X⟧ := PowerSeries.C (QuadExt.zetaInv a) * q
  have hzw : z * w = q := by
    simp only [z, w, ← mul_assoc, ← map_mul, QuadExt.zeta_mul_zetaInv, map_one, one_mul]
  have hlim := universalLimit (by simp [w, hq0]) hq0 hzw (isBaileyPair_unit_expand (R := QuadExt R a) hk)
  have hLHS : PowerSeries.map φ (eulerProdPow R k ^ 2) = qPochhammerInf q q ^ 2 := by
    rw [map_pow, eulerProdPow, map_qPochhammerInf, map_pow, PowerSeries.map_X]
  have hP : PowerSeries.map φ ((faProdInf a).expand k hk) =
      qPochhammerInf (z * q) q * qPochhammerInf w q := by
    have hmap_exp : PowerSeries.map φ ((faProdInf a).expand k hk) =
        (PowerSeries.map φ (faProdInf a)).expand k hk := by
      refine PowerSeries.ext fun d ↦ ?_
      by_cases hdiv : k ∣ d
      · obtain ⟨m, rfl⟩ := hdiv
        simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
      · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]
    rw [hmap_exp, map_faProdInf, ← QuadExt.neg_zeta_add_zetaInv a,
      faProdInf_eq_qPochhammerInf_mul (QuadExt.zeta_mul_zetaInv a), map_mul,
      expand_qPochhammerInf hk PowerSeries.constantCoeff_X,
      expand_qPochhammerInf hk PowerSeries.constantCoeff_X]
    simp [z, w, q, PowerSeries.expand_C]
  rw [hLHS, map_mul, hP, hlim, map_add, map_one, map_mul, PowerSeries.map_C]
  congr 2
  simpa [q] using quadExt_lambert_eq a (qR := (X : R⟦X⟧) ^ k) (by simp [map_pow, zero_pow hk])
    (fun s ↦ (s + 1) * (s + 2) / 2) (fun s ↦ by
      have : 2 * (s + 1) ≤ (s + 1) * (s + 2) := by nlinarith
      omega)

end UniversalFa

/-! ### Part 4: General Cubic Family (`a² + a b + b² = 3`) and `LN_p002_pt_fa_cubic` -/

section CubicFamily

variable {R : Type*} [CommRing R]

private lemma cubic_denom_prod {a b : R} (hab : a ^ 2 + a * b + b ^ 2 = 3) (t : R⟦X⟧) :
    (1 + PowerSeries.C (-a) * t + t ^ 2) * (1 + PowerSeries.C (-b) * t + t ^ 2) *
      (1 + PowerSeries.C (a + b) * t + t ^ 2) =
    1 + PowerSeries.C (a * b * (a + b)) * t ^ 3 + t ^ 6 := by
  have hC : PowerSeries.C a ^ 2 + PowerSeries.C a * PowerSeries.C b + PowerSeries.C b ^ 2 =
      (3 : R⟦X⟧) := by
    rw [← map_pow, ← map_mul, ← map_pow, ← map_add, ← map_add, hab, map_ofNat]
  simp only [map_neg, map_add, map_mul]
  linear_combination -(t ^ 2 + t ^ 4) * hC

private lemma cubic_numer_sum {a b : R} (hab : a ^ 2 + a * b + b ^ 2 = 3) (t : R⟦X⟧) :
    PowerSeries.C ((a + 1) * (2 - a)) *
        ((1 + PowerSeries.C (-b) * t + t ^ 2) * (1 + PowerSeries.C (a + b) * t + t ^ 2)) +
      PowerSeries.C ((b + 1) * (2 - b)) *
        ((1 + PowerSeries.C (-a) * t + t ^ 2) * (1 + PowerSeries.C (a + b) * t + t ^ 2)) -
      PowerSeries.C ((a + b - 1) * (2 + (a + b))) *
        ((1 + PowerSeries.C (-a) * t + t ^ 2) * (1 + PowerSeries.C (-b) * t + t ^ 2)) =
    3 * PowerSeries.C (2 + a * b * (a + b)) * (t * (1 - t + t ^ 2)) := by
  have hC : PowerSeries.C a ^ 2 + PowerSeries.C a * PowerSeries.C b + PowerSeries.C b ^ 2 =
      (3 : R⟦X⟧) := by
    rw [← map_pow, ← map_mul, ← map_pow, ← map_add, ← map_add, hab, map_ofNat]
  simp only [map_neg, map_add, map_sub, map_mul, map_ofNat, map_one]
  linear_combination (-2 + 2 * t - 6 * t ^ 2 + 2 * t ^ 3 - 2 * t ^ 4) * hC

/-- **General Parametric Cubic `f_a(q)` Theorem (Cleared Form)** (Lost Notebook, Book p. 2):
for any commutative ring `R` and any `a, b : R` with `a² + a b + b² = 3`,
$$(q; q)_\infty P_{ab(a+b)}(q^3) \Big((a + 1) f_{-a}(q) + (b + 1) f_{-b}(q) - (a + b - 1) f_{a+b}(q)\Big)
  = 3 (q^3; q^3)_\infty^2.$$ -/
theorem fa_cubic_general_cleared {a b : R} (hab : a ^ 2 + a * b + b ^ 2 = 3) :
    eulerProd R * (faProdInf (a * b * (a + b))).expand 3 (by decide) *
      (PowerSeries.C (a + 1) * faMock (-a) + PowerSeries.C (b + 1) * faMock (-b) -
        PowerSeries.C (a + b - 1) * faMock (a + b)) =
    3 * eulerProdPow R 3 ^ 2 := by
  let L : R → ℕ → R⟦X⟧ := fun c s ↦
    (-1 : R⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) * (1 + X ^ (s + 1)) *
      PowerSeries.invOfUnit (1 + PowerSeries.C c * X ^ (s + 1) + X ^ (2 * (s + 1))) 1
  let G : ℕ → R⟦X⟧ := fun s ↦
    (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 3) ^ ((s + 1) * (s + 2) / 2) *
      (1 + ((X : R⟦X⟧) ^ 3) ^ (s + 1)) *
      PowerSeries.invOfUnit
        (1 + PowerSeries.C (a * b * (a + b)) * ((X : R⟦X⟧) ^ 3) ^ (s + 1) +
          ((X : R⟦X⟧) ^ 3) ^ (2 * (s + 1))) 1
  have hordL : ∀ c s d, d < s → (L c s).coeff d = 0 := fun c s d hd ↦ by
    rw [show L c s = ((-1 : R⟦X⟧) ^ (s + 1) * (1 + X ^ (s + 1)) *
      PowerSeries.invOfUnit (1 + PowerSeries.C c * X ^ (s + 1) + X ^ (2 * (s + 1))) 1) *
      X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) by dsimp only [L]; ring]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by
      have : 2 * (d + 1) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
      omega)
  have hordG : ∀ s d, d < s → (G s).coeff d = 0 := fun s d hd ↦ by
    rw [show G s = ((-1 : R⟦X⟧) ^ (s + 1) * (1 + ((X : R⟦X⟧) ^ 3) ^ (s + 1)) *
      PowerSeries.invOfUnit (1 + PowerSeries.C (a * b * (a + b)) * ((X : R⟦X⟧) ^ 3) ^ (s + 1) +
        ((X : R⟦X⟧) ^ 3) ^ (2 * (s + 1))) 1) *
      ((X : R⟦X⟧) ^ 3) ^ ((s + 1) * (s + 2) / 2) by dsimp only [G]; ring]
    exact coeff_mul_pow_eq_zero_of_lt (by simp) (by
      have : 2 * (d + 1) ≤ (s + 1) * (s + 2) := by nlinarith
      omega)
  have hLHS_lambert :
      eulerProd R * (PowerSeries.C (a + 1) * faMock (-a) + PowerSeries.C (b + 1) * faMock (-b) -
        PowerSeries.C (a + b - 1) * faMock (a + b)) =
      3 * (1 + PowerSeries.C (2 + a * b * (a + b)) * psSum G) := by
    rw [show eulerProd R * (PowerSeries.C (a + 1) * faMock (-a) + PowerSeries.C (b + 1) * faMock (-b) -
        PowerSeries.C (a + b - 1) * faMock (a + b)) =
      PowerSeries.C (a + 1) * (eulerProd R * faMock (-a)) +
      PowerSeries.C (b + 1) * (eulerProd R * faMock (-b)) -
      PowerSeries.C (a + b - 1) * (eulerProd R * faMock (a + b)) by ring,
      eulerProd_mul_faMock (-a), eulerProd_mul_faMock (-b), eulerProd_mul_faMock (a + b)]
    change PowerSeries.C (a + 1) * (1 + PowerSeries.C (2 + -a) * psSum (L (-a))) +
        PowerSeries.C (b + 1) * (1 + PowerSeries.C (2 + -b) * psSum (L (-b))) -
        PowerSeries.C (a + b - 1) * (1 + PowerSeries.C (2 + (a + b)) * psSum (L (a + b))) = _
    have hsplit :
        PowerSeries.C (a + 1) * (1 + PowerSeries.C (2 + -a) * psSum (L (-a))) +
          PowerSeries.C (b + 1) * (1 + PowerSeries.C (2 + -b) * psSum (L (-b))) -
          PowerSeries.C (a + b - 1) * (1 + PowerSeries.C (2 + (a + b)) * psSum (L (a + b))) =
        3 + (PowerSeries.C ((a + 1) * (2 - a)) * psSum (L (-a)) +
          PowerSeries.C ((b + 1) * (2 - b)) * psSum (L (-b)) -
          PowerSeries.C ((a + b - 1) * (2 + (a + b))) * psSum (L (a + b))) := by
      simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, map_one]; ring
    rw [hsplit, show (3 : R⟦X⟧) * (1 + PowerSeries.C (2 + a * b * (a + b)) * psSum G) =
        3 + (3 * PowerSeries.C (2 + a * b * (a + b))) * psSum G by ring,
      ← psSum_mul_left _ (hordL (-a)), ← psSum_mul_left _ (hordL (-b)),
      ← psSum_mul_left _ (hordL (a + b)), ← psSum_mul_left _ hordG,
      ← psSum_add, ← psSum_sub]
    congr 1
    refine psSum_congr fun s ↦ ?_
    set t : R⟦X⟧ := (X : R⟦X⟧) ^ (s + 1)
    set da : R⟦X⟧ := 1 + PowerSeries.C (-a) * t + t ^ 2
    set db : R⟦X⟧ := 1 + PowerSeries.C (-b) * t + t ^ 2
    set dc : R⟦X⟧ := 1 + PowerSeries.C (a + b) * t + t ^ 2
    set D : R⟦X⟧ := 1 + PowerSeries.C (a * b * (a + b)) * t ^ 3 + t ^ 6
    have hcc_t : t.constantCoeff = 0 := by simp [t, map_pow, zero_pow (Nat.succ_ne_zero s)]
    have hcc_da : da.constantCoeff = 1 := by simp [da, hcc_t]
    have hcc_db : db.constantCoeff = 1 := by simp [db, hcc_t]
    have hcc_dc : dc.constantCoeff = 1 := by simp [dc, hcc_t]
    have hcc_D : D.constantCoeff = 1 := by simp [D, hcc_t]
    have hprod : da * db * dc = D := cubic_denom_prod hab t
    have hexp : (s + 1) * (3 * (s + 1) + 1) / 2 + (s + 1) = 3 * ((s + 1) * (s + 2) / 2) := by
      have h2a : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
      have h2b : 2 ∣ (s + 1) * (3 * (s + 1) + 1) := by
        rcases Nat.even_or_odd (s + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (3 * (m + m) + 1), by rw [hm]; ring⟩
        · exact ⟨(2 * m + 1) * (3 * m + 2), by rw [hm]; ring⟩
      have : (s + 1) * (3 * (s + 1) + 1) + 2 * (s + 1) = 3 * ((s + 1) * (s + 2)) := by ring
      omega
    have hpow : (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) * t =
        ((X : R⟦X⟧) ^ 3) ^ ((s + 1) * (s + 2) / 2) := by
      simp only [t, ← pow_add, ← pow_mul, hexp]
    dsimp only [L, G]
    rw [show (X : R⟦X⟧) ^ (2 * (s + 1)) = t ^ 2 by simp only [t, ← pow_mul, mul_comm],
      show ((X : R⟦X⟧) ^ 3) ^ (s + 1) = t ^ 3 by simp only [t, ← pow_mul, mul_comm],
      show ((X : R⟦X⟧) ^ 3) ^ (2 * (s + 1)) = t ^ 6 by simp only [t, ← pow_mul]; congr 1; ring]
    apply (isUnit_of_constantCoeff_eq_one hcc_D).mul_left_cancel
    have hDa : D * PowerSeries.invOfUnit da 1 = db * dc := by
      rw [← hprod]; linear_combination (db * dc) * mul_invOfUnit_of_eq_one hcc_da
    have hDb : D * PowerSeries.invOfUnit db 1 = da * dc := by
      rw [← hprod]; linear_combination (da * dc) * mul_invOfUnit_of_eq_one hcc_db
    have hDc : D * PowerSeries.invOfUnit dc 1 = da * db := by
      rw [← hprod]; linear_combination (da * db) * mul_invOfUnit_of_eq_one hcc_dc
    have hDD : D * PowerSeries.invOfUnit D 1 = 1 := mul_invOfUnit_of_eq_one hcc_D
    have hnum := cubic_numer_sum hab t
    linear_combination
      (-1 : R⟦X⟧) ^ (s + 1) * X ^ ((s + 1) * (3 * (s + 1) + 1) / 2) * (1 + t) *
        (PowerSeries.C ((a + 1) * (2 - a)) * hDa + PowerSeries.C ((b + 1) * (2 - b)) * hDb -
          PowerSeries.C ((a + b - 1) * (2 + (a + b))) * hDc + hnum) +
      3 * PowerSeries.C (2 + a * b * (a + b)) * (-1 : R⟦X⟧) ^ (s + 1) * (1 + t ^ 3) * hpow -
      3 * PowerSeries.C (2 + a * b * (a + b)) * (-1 : R⟦X⟧) ^ (s + 1) *
        ((X : R⟦X⟧) ^ 3) ^ ((s + 1) * (s + 2) / 2) * (1 + t ^ 3) * hDD
  calc eulerProd R * (faProdInf (a * b * (a + b))).expand 3 (by decide) *
        (PowerSeries.C (a + 1) * faMock (-a) + PowerSeries.C (b + 1) * faMock (-b) -
          PowerSeries.C (a + b - 1) * faMock (a + b))
      = (faProdInf (a * b * (a + b))).expand 3 (by decide) *
          (eulerProd R * (PowerSeries.C (a + 1) * faMock (-a) + PowerSeries.C (b + 1) * faMock (-b) -
            PowerSeries.C (a + b - 1) * faMock (a + b))) := by ring
    _ = 3 * ((faProdInf (a * b * (a + b))).expand 3 (by decide) *
          (1 + PowerSeries.C (2 + a * b * (a + b)) * psSum G)) := by rw [hLHS_lambert]; ring
    _ = 3 * eulerProdPow R 3 ^ 2 := by
        rw [← eulerProdPow_sq_eq_faProdInf_mul_lambert (k := 3) (by decide) (a * b * (a + b))]

/-- **General Parametric Cubic `f_a(q)` Theorem** (Lost Notebook, Book p. 2):
for any commutative ring `R` and any `a, b : R` with `a² + a b + b² = 3`,
$$(a + 1) f_{-a}(q) + (b + 1) f_{-b}(q) - (a + b - 1) f_{a+b}(q)
  = 3 \frac{(q^3; q^3)_\infty^2}{(q; q)_\infty P_{ab(a+b)}(q^3)}.$$ -/
theorem fa_cubic_general {a b : R} (hab : a ^ 2 + a * b + b ^ 2 = 3) :
    PowerSeries.C (a + 1) * faMock (-a) + PowerSeries.C (b + 1) * faMock (-b) -
        PowerSeries.C (a + b - 1) * faMock (a + b) =
      3 * eulerProdPow R 3 ^ 2 *
        PowerSeries.invOfUnit
          (eulerProd R * (faProdInf (a * b * (a + b))).expand 3 (by decide)) 1 := by
  have hcc : (eulerProd R * (faProdInf (a * b * (a + b))).expand 3 (by decide)).constantCoeff = 1 := by
    rw [map_mul, constantCoeff_eulerProd, PowerSeries.constantCoeff_expand,
      constantCoeff_faProdInf, one_mul]
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  rw [fa_cubic_general_cleared hab]
  linear_combination -(3 * eulerProdPow R 3 ^ 2) * mul_invOfUnit_of_eq_one hcc

/-- Catalog ID: LN_p002_pt_fa_cubic
Lost Notebook, Book p. 2 (bottom formula): cubic generalized 3rd-order mock theta identity for
`a² + a b + b² = 3`, instantiated at `(a, b) = (2/7, 11/7)` over `ℚ`:
$$\frac{9}{7} f_{-2/7}(q) + \frac{18}{7} f_{-11/7}(q) - \frac{6}{7} f_{13/7}(q)
  = 3 \frac{(q^3; q^3)_\infty^2}{(q; q)_\infty \prod_{k=1}^\infty (1 + \frac{286}{343} q^{3k} + q^{6k})}.$$ -/
theorem LN_p002_pt_fa_cubic :
    PowerSeries.C ((2 / 7 : ℚ) + 1) * faMock (-(2 / 7 : ℚ)) +
        PowerSeries.C ((11 / 7 : ℚ) + 1) * faMock (-(11 / 7 : ℚ)) -
        PowerSeries.C ((2 / 7 : ℚ) + 11 / 7 - 1) * faMock ((2 / 7 : ℚ) + 11 / 7) =
      3 * eulerProdPow ℚ 3 ^ 2 *
        PowerSeries.invOfUnit
          (eulerProd ℚ *
            (faProdInf ((2 / 7 : ℚ) * (11 / 7) * ((2 / 7) + 11 / 7))).expand 3 (by decide)) 1 :=
  fa_cubic_general (by norm_num)

end CubicFamily

end LostNotebook.Wave3.GeneralizedMockP2
