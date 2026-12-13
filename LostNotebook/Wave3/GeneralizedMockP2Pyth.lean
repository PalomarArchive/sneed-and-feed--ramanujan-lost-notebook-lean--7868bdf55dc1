/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Wave3.GeneralizedMockP2
public import LostNotebook.Wave3.GeneralizedMockP2PythEngine

/-!
# Pythagorean `a² + b² = 4` Generalized Mock Theta Identities (Lost Notebook, Book p. 2)

Using the bilateral recurrence engine in `LostNotebook.Wave3.GeneralizedMockP2PythEngine`,
this module proves Ramanujan's general parametric Pythagorean identity for `f_a(q)` (`a² + b² = 4`)
over any commutative ring (in cleared form `fa_pyth_general_cleared`) and over any field with
`2 ≠ 0` (`fa_pyth_general`), and instantiates the remaining two Book p. 2 catalog entries:

- **`LN_p002_pt_fa_pyth`**: `(a, b) = (6/5, 8/5)` over `ℚ`
- **`LN_p002_pt_fa_sqrt3`**: `(a, b) = (1, √3)` over `ℝ`
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook
open LostNotebook.MockTheta.ThirdOrderInternal
open LaurentPolynomial (T)
open scoped Polynomial

namespace LostNotebook.Wave3.GeneralizedMockP2

/-! ### Universal Pythagorean Ring `PythRing = ℤ[A, B] / (A² + B² - 4)` -/

/-- Universal commutative ring `ℤ[A, B] / (A² + B² - 4)` represented as pairs `p(A) + B q(A)`. -/
@[ext]
structure PythRing where
  p : Polynomial ℤ
  q : Polynomial ℤ

namespace PythRing

noncomputable instance : Zero PythRing := ⟨⟨0, 0⟩⟩
noncomputable instance : One PythRing := ⟨⟨1, 0⟩⟩
noncomputable instance : Add PythRing := ⟨fun u v ↦ ⟨u.p + v.p, u.q + v.q⟩⟩
noncomputable instance : Neg PythRing := ⟨fun u ↦ ⟨-u.p, -u.q⟩⟩
noncomputable instance : Sub PythRing := ⟨fun u v ↦ ⟨u.p - v.p, u.q - v.q⟩⟩
noncomputable instance : Mul PythRing :=
  ⟨fun u v ↦ ⟨u.p * v.p + (4 - Polynomial.X ^ 2) * (u.q * v.q), u.p * v.q + u.q * v.p⟩⟩

@[simp] lemma zero_p : (0 : PythRing).p = 0 := rfl
@[simp] lemma zero_q : (0 : PythRing).q = 0 := rfl
@[simp] lemma one_p : (1 : PythRing).p = 1 := rfl
@[simp] lemma one_q : (1 : PythRing).q = 0 := rfl
@[simp] lemma add_p (u v : PythRing) : (u + v).p = u.p + v.p := rfl
@[simp] lemma add_q (u v : PythRing) : (u + v).q = u.q + v.q := rfl
@[simp] lemma neg_p (u : PythRing) : (-u).p = -u.p := rfl
@[simp] lemma neg_q (u : PythRing) : (-u).q = -u.q := rfl
@[simp] lemma sub_p (u v : PythRing) : (u - v).p = u.p - v.p := rfl
@[simp] lemma sub_q (u v : PythRing) : (u - v).q = u.q - v.q := rfl
@[simp] lemma mul_p (u v : PythRing) :
    (u * v).p = u.p * v.p + (4 - Polynomial.X ^ 2) * (u.q * v.q) := rfl
@[simp] lemma mul_q (u v : PythRing) : (u * v).q = u.p * v.q + u.q * v.p := rfl

noncomputable instance : CommRing PythRing where
  add_assoc u v w := by apply PythRing.ext <;> simp <;> ring
  zero_add u := by apply PythRing.ext <;> simp
  add_zero u := by apply PythRing.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by apply PythRing.ext <;> simp
  add_comm u v := by apply PythRing.ext <;> simp <;> ring
  mul_assoc u v w := by apply PythRing.ext <;> simp <;> ring
  one_mul u := by apply PythRing.ext <;> simp
  mul_one u := by apply PythRing.ext <;> simp
  left_distrib u v w := by apply PythRing.ext <;> simp <;> ring
  right_distrib u v w := by apply PythRing.ext <;> simp <;> ring
  zero_mul u := by apply PythRing.ext <;> simp
  mul_zero u := by apply PythRing.ext <;> simp
  mul_comm u v := by apply PythRing.ext <;> simp <;> ring
  sub_eq_add_neg u v := by apply PythRing.ext <;> simp [sub_eq_add_neg]

noncomputable def A : PythRing := ⟨Polynomial.X, 0⟩
noncomputable def B : PythRing := ⟨0, 1⟩

noncomputable def eval {R : Type*} [CommRing R] (a b : R) (hab : a ^ 2 + b ^ 2 = 4) : PythRing →+* R where
  toFun u := u.p.eval₂ (Int.castRingHom R) a + b * u.q.eval₂ (Int.castRingHom R) a
  map_one' := by simp
  map_mul' u v := by
    simp only [mul_p, mul_q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
    linear_combination -(u.q.eval₂ (Int.castRingHom R) a * v.q.eval₂ (Int.castRingHom R) a) * hab
  map_zero' := by simp
  map_add' u v := by simp [Polynomial.eval₂_add]; ring

lemma eval_A {R : Type*} [CommRing R] (a b : R) (hab : a ^ 2 + b ^ 2 = 4) :
    eval a b hab A = a := by simp [eval, A]
lemma eval_B {R : Type*} [CommRing R] (a b : R) (hab : a ^ 2 + b ^ 2 = 4) :
    eval a b hab B = b := by simp [eval, B]

end PythRing

noncomputable def pythToLaurent : PythRing →+* LG :=
  PythRing.eval aL bL aL_sq_add_bL_sq

private lemma map_negSubst {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (negSubst R f) = negSubst S (PowerSeries.map φ f) :=
  PowerSeries.ext fun d ↦ by simp [PowerSeries.coeff_map, coeff_negSubst]

private lemma map_expand {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (f.expand k hk) = (PowerSeries.map φ f).expand k hk := by
  refine PowerSeries.ext fun d ↦ ?_
  by_cases hd : k ∣ d
  · obtain ⟨m, rfl⟩ := hd
    simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hd]

private lemma constantCoeff_negSubst_eulerProd (R : Type*) [CommRing R] :
    (negSubst R (eulerProd R)).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProd]

private lemma coeff_aL_pow_gt (k : ℕ) {n : ℤ} (hn : (k : ℤ) < n) : (aL ^ k).coeff n = 0 := by
  induction k generalizing n with
  | zero => rw [pow_zero, ← map_one LaurentPolynomial.C, lg_coeff_C]; exact ite_eq_right (by omega)
  | succ m ih =>
    rw [show aL ^ (m + 1) = -(aL ^ m * T 1 + aL ^ m * T (-1)) by rw [pow_succ, aL]; ring,
      lg_coeff_neg, lg_coeff_add, lg_coeff_mul_T, lg_coeff_mul_T, ih (by omega), ih (by omega)]
    simp

private lemma coeff_aL_pow_self (k : ℕ) : (aL ^ k).coeff (k : ℤ) = (-1 : GaussInt) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Nat.cast_zero, ← map_one LaurentPolynomial.C, lg_coeff_C, ite_eq_left rfl]
  | succ m ih =>
    rw [show aL ^ (m + 1) = -(aL ^ m * T 1 + aL ^ m * T (-1)) by rw [pow_succ, aL]; ring,
      lg_coeff_neg, lg_coeff_add, lg_coeff_mul_T, lg_coeff_mul_T,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, ih, coeff_aL_pow_gt m (by omega),
      add_zero, pow_succ]; ring

private lemma eval_aL_eq_zero {p : Polynomial ℤ} (hp : p.eval₂ (Int.castRingHom LG) aL = 0) : p = 0 := by
  by_contra hne
  set d := p.natDegree
  have hlc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hev : (p.eval₂ (Int.castRingHom LG) aL).coeff (d : ℤ) = (-1 : GaussInt) ^ d * (p.coeff d : GaussInt) := by
    rw [Polynomial.eval₂_eq_sum_range, lg_coeff_sum, Finset.sum_eq_single d]
    · rw [show (Int.castRingHom LG) (p.coeff d) = LaurentPolynomial.C (p.coeff d : GaussInt) by simp,
        lg_coeff_C_mul, coeff_aL_pow_self]; ring
    · intro k hk hkd
      rw [show (Int.castRingHom LG) (p.coeff k) = LaurentPolynomial.C (p.coeff k : GaussInt) by simp,
        lg_coeff_C_mul, coeff_aL_pow_gt k (by have := Finset.mem_range.mp hk; omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  rw [hp, lg_coeff_zero] at hev
  have hcast : (p.coeff d : GaussInt) = 0 := by
    have h1 : (-1 : GaussInt) ^ d * ((-1 : GaussInt) ^ d * (p.coeff d : GaussInt)) = (p.coeff d : GaussInt) := by
      rw [← mul_assoc, ← mul_pow]; simp
    rw [← h1, ← hev, mul_zero]
  have hint : ∀ z : ℤ, (z : GaussInt).re = z := fun z ↦ by
    induction z using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [Int.cast_add, Int.cast_one, GaussInt.add_re, GaussInt.one_re, ih]
    | pred k ih => rw [Int.cast_sub, Int.cast_one, GaussInt.sub_re, GaussInt.one_re, ih]
  exact hlc (by have := congrArg GaussInt.re hcast; rwa [hint, GaussInt.zero_re] at this)

lemma pythToLaurent_injective : Function.Injective pythToLaurent := by
  intro u v huv
  suffices hz : ∀ w : PythRing, pythToLaurent w = 0 → w = 0 from
    sub_eq_zero.mp (hz (u - v) (by rw [map_sub, huv, sub_self]))
  intro w hw
  dsimp only [pythToLaurent, PythRing.eval, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hw
  set invZ := laurentHom 1 1 (mul_one 1) (-1)
  have hinv_a : invZ aL = aL := by simp only [invZ, aL, map_neg, map_add, laurentHom_one_T]; norm_num; ring
  have hinv_b : invZ bL = -bL := by
    simp only [invZ, bL, map_mul, show invZ (LaurentPolynomial.C (-GaussInt.I)) =
      LaurentPolynomial.C (-GaussInt.I) by simp [invZ, laurentHom], map_sub, laurentHom_one_T]; norm_num; ring
  have hinv_eval : ∀ p : Polynomial ℤ, invZ (p.eval₂ (Int.castRingHom LG) aL) = p.eval₂ (Int.castRingHom LG) aL :=
    fun p ↦ by rw [Polynomial.hom_eval₂, hinv_a]; congr 1; exact RingHom.ext_int _ _
  have hw2 : w.p.eval₂ (Int.castRingHom LG) aL - bL * w.q.eval₂ (Int.castRingHom LG) aL = 0 := by
    have h := congrArg invZ hw
    rw [map_add, map_mul, map_zero, hinv_eval, hinv_eval, hinv_b] at h; linear_combination h
  have h2ne : (2 : LG) ≠ 0 := fun h ↦ by
    have := congrArg (fun x : LG ↦ (x.coeff 0).re) h
    rw [show (2 : LG) = LaurentPolynomial.C (2 : GaussInt) by rw [map_ofNat], lg_coeff_C, ite_eq_left rfl,
      lg_coeff_zero, GaussInt.zero_re] at this
    exact absurd this (by decide)
  have hp0 : w.p.eval₂ (Int.castRingHom LG) aL = 0 :=
    (mul_eq_zero.mp (by linear_combination hw + hw2 : (2 : LG) * _ = 0)).resolve_left h2ne
  have hbne : bL ≠ 0 := fun h ↦ by
    have := congrArg (fun x : LG ↦ (x.coeff 1).im) h
    rw [bL, mul_sub, lg_coeff_sub, coeff_C_mul_T_gauss, coeff_C_mul_T_gauss, ite_eq_left rfl,
      ite_eq_right (by omega), sub_zero, lg_coeff_zero, GaussInt.zero_im] at this
    exact absurd this (by decide)
  have hq0 : w.q.eval₂ (Int.castRingHom LG) aL = 0 :=
    (mul_eq_zero.mp (by linear_combination hw - hp0 : bL * _ = 0)).resolve_left hbne
  exact PythRing.ext (eval_aL_eq_zero hp0) (eval_aL_eq_zero hq0)

private noncomputable def jNegIZSeries : LG⟦X⟧ :=
  eulerProd LG *
    qPochhammerInf (PowerSeries.C (LaurentPolynomial.C GaussInt.I * T (-1)) * (X : LG⟦X⟧)) X *
    qPochhammerInf (PowerSeries.C (LaurentPolynomial.C (-GaussInt.I) * T 1)) (X : LG⟦X⟧)

private lemma zCoeff_jNegIZSeries (n : ℤ) :
    zCoeff n jNegIZSeries =
      PowerSeries.C (GaussInt.iPow n) * (X : GaussInt⟦X⟧) ^ (triInt (-n)) := by
  let ψ : LG →+* LG := laurentHom GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I (-1)
  have hjtp := congrArg (PowerSeries.map ψ) (jacobi_triple_product (R := GaussInt))
  have hLHS : PowerSeries.map ψ (eulerProd LG *
      qPochhammerInf (PowerSeries.C (T 1) * (X : LG⟦X⟧)) X *
      qPochhammerInf (PowerSeries.C (T (-1))) (X : LG⟦X⟧)) = jNegIZSeries := by
    rw [map_mul, map_mul, map_eulerProd, map_qPochhammerInf, map_qPochhammerInf, map_mul,
      PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X,
      show ψ (T 1) = LaurentPolynomial.C GaussInt.I * T (-1) by
        simpa [ψ, GaussInt.iPow_one] using laurentHom_I_T (-1) 1,
      show ψ (T (-1)) = LaurentPolynomial.C (-GaussInt.I) * T 1 by
        simpa [ψ, GaussInt.iPow_neg_one] using laurentHom_I_T (-1) (-1)]; rfl
  rw [← hLHS, hjtp]
  have hcoeff_psi : ∀ (p : LG) (k : ℤ), (ψ p).coeff k = GaussInt.iPow (-k) * p.coeff (-k) := by
    intro p k
    induction p using LaurentPolynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, lg_coeff_add, lg_coeff_add, ihp, ihq, mul_add]
    | C_mul_T j a =>
      rw [map_mul, show ψ (LaurentPolynomial.C a) = LaurentPolynomial.C a by simp [ψ, laurentHom],
        laurentHom_I_T, show LaurentPolynomial.C a * (LaurentPolynomial.C (GaussInt.iPow j) * T (-1 * j)) =
          LaurentPolynomial.C (GaussInt.iPow j * a) * T (-j) by rw [map_mul]; simp; ring,
        coeff_C_mul_T_gauss, coeff_C_mul_T_gauss]
      by_cases hjk : j = -k
      · subst hjk; simp
      · simp [hjk, show -j ≠ k by omega]
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_zCoeff, PowerSeries.coeff_map, hcoeff_psi, coeff_jtpSeries_coeff,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hd : triInt (-n) = d
  · rw [ite_eq_left hd, ite_eq_left hd.symm, mul_one, GaussInt.iPow_neg, Int.negOnePow_neg]
    have hsq : ((n.negOnePow : GaussInt) * (n.negOnePow : GaussInt)) = 1 := by
      rw [← Int.cast_mul]; norm_cast; simp
    linear_combination GaussInt.iPow n * hsq
  · rw [ite_eq_right hd, ite_eq_right (Ne.symm hd), mul_zero, mul_zero]

private noncomputable def HSeries : LG⟦X⟧ :=
  PowerSeries.C (LaurentPolynomial.C (GaussInt.mk (-1) 1)) *
      PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 * negSubst LG PhiSeries +
    PowerSeries.C (LaurentPolynomial.C (GaussInt.mk 1 1)) *
      PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 *
      negSubst LG (PowerSeries.map (laurentHom (-1) (-1) (by ring) 1) PhiSeries) +
    PowerSeries.C (LaurentPolynomial.C (GaussInt.mk 0 2)) *
      PowerSeries.invOfUnit (eulerProd LG) 1 *
      PowerSeries.map (laurentHom GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I 1) PhiSeries

private lemma HSeries_eq_smul_jNegIZ :
    HSeries = PowerSeries.map LaurentPolynomial.C (zCoeff 0 HSeries) * jNegIZSeries := by
  have hcc_e : (eulerProd GaussInt).constantCoeff = 1 := constantCoeff_eulerProd GaussInt
  have hcc_ne : (negSubst GaussInt (eulerProd GaussInt)).constantCoeff = 1 :=
    constantCoeff_negSubst_eulerProd GaussInt
  have hinv_map_e : PowerSeries.invOfUnit (eulerProd LG) 1 =
      PowerSeries.map LaurentPolynomial.C (PowerSeries.invOfUnit (eulerProd GaussInt) 1) := by
    rw [map_invOfUnit_of_eq_one LaurentPolynomial.C hcc_e, map_eulerProd]
  have hinv_map_ne : PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 =
      PowerSeries.map LaurentPolynomial.C (PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1) := by
    rw [map_invOfUnit_of_eq_one LaurentPolynomial.C hcc_ne, map_negSubst, map_eulerProd]
  have hrec : ∀ n : ℤ,
      (X : GaussInt⟦X⟧) ^ (n.toNat + 1) * zCoeff n HSeries +
        PowerSeries.C GaussInt.I * X ^ ((-n).toNat + 1) * zCoeff (n + 1) HSeries = 0 := by
    intro n
    have hzH : ∀ k : ℤ, zCoeff k HSeries =
        PowerSeries.C (GaussInt.mk (-1) 1) *
          PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
          negSubst GaussInt (zCoeff k PhiSeries) +
        PowerSeries.C (GaussInt.mk 1 1 * (k.negOnePow : GaussInt)) *
          PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
          negSubst GaussInt (zCoeff k PhiSeries) +
        PowerSeries.C (GaussInt.mk 0 2 * GaussInt.iPow k) *
          PowerSeries.invOfUnit (eulerProd GaussInt) 1 * zCoeff k PhiSeries := fun k ↦ by
      unfold HSeries
      rw [zCoeff_add, zCoeff_add, hinv_map_ne, hinv_map_e, mul_assoc, mul_assoc, mul_assoc,
        zCoeff_C_gauss_mul, zCoeff_C_gauss_mul, zCoeff_C_gauss_mul,
        zCoeff_map_C_mul, zCoeff_map_C_mul, zCoeff_map_C_mul,
        zCoeff_negSubst, zCoeff_negSubst,
        zCoeff_map_scale (by ring) (fun j ↦ (j.negOnePow : GaussInt)) laurentHom_negOne_T,
        zCoeff_map_scale GaussInt.I_mul_neg_I GaussInt.iPow (fun j ↦ by simpa using laurentHom_I_T 1 j),
        map_mul, negSubst_C, map_mul, map_mul]; ring
    have hP := zCoeff_PhiSeries_rec n
    have hPn := congrArg (negSubst GaussInt) hP
    simp only [map_sub, map_mul, map_pow, negSubst_X] at hPn
    have hJneg : ∀ k : ℤ, negSubst GaussInt (zCoeff k j4Series) = zCoeff k j4Series := fun k ↦
      PowerSeries.ext fun d ↦ by
        rw [coeff_negSubst, coeff_zCoeff, coeff_j4Series]
        split_ifs with hc
        · have : (2 * ((k / 4) * (k / 4 - 1)) : ℤ) = d := by linarith [hc.2]
          have h2d : Even d := ⟨((k / 4) * (k / 4 - 1)).toNat, by omega⟩
          rw [h2d.neg_one_pow, one_mul]
        · simp
    rw [hJneg, hJneg] at hPn
    set A1 := PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
      negSubst GaussInt (zCoeff n PhiSeries)
    set A2 := PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
      negSubst GaussInt (zCoeff (n + 1) PhiSeries)
    set B1 := PowerSeries.invOfUnit (eulerProd GaussInt) 1 * zCoeff n PhiSeries
    set B2 := PowerSeries.invOfUnit (eulerProd GaussInt) 1 * zCoeff (n + 1) PhiSeries
    have hR1 : (X : GaussInt⟦X⟧) ^ (n.toNat + 1) * B1 - X ^ ((-n).toNat + 1) * B2 =
        X ^ (-n).toNat * (X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series) := by
      have hm := congrArg (fun f ↦ PowerSeries.invOfUnit (eulerProd GaussInt) 1 * f) hP
      linear_combination hm +
        (X ^ (-n).toNat * (X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series)) *
          invOfUnit_mul_of_eq_one hcc_e
    have hR2 : (-X : GaussInt⟦X⟧) ^ (n.toNat + 1) * A1 - (-X) ^ ((-n).toNat + 1) * A2 =
        (-X) ^ (-n).toNat * (-X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series) := by
      have hm := congrArg (fun f ↦ PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 * f) hPn
      linear_combination hm +
        ((-X) ^ (-n).toNat * (-X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series)) *
          invOfUnit_mul_of_eq_one hcc_ne
    have hpow_neg : ∀ m : ℕ, (-X : GaussInt⟦X⟧) ^ m = PowerSeries.C ((-1 : GaussInt) ^ m) * X ^ m :=
      fun m ↦ by rw [show (-X : GaussInt⟦X⟧) = PowerSeries.C (-1 : GaussInt) * X by simp, mul_pow, ← map_pow]
    have hpar_pos : (-1 : GaussInt) ^ n.toNat = (n.negOnePow : GaussInt) * (-1 : GaussInt) ^ (-n).toNat := by
      rw [← GaussInt.negOnePow_nat n.toNat, ← GaussInt.negOnePow_nat (-n).toNat, ← Int.cast_mul,
        ← Units.val_mul, ← Int.negOnePow_add, show (n.toNat : ℤ) = n + (-n).toNat by omega]
    have hR2' : PowerSeries.C (n.negOnePow : GaussInt) * (X ^ (n.toNat + 1) * A1) -
          X ^ ((-n).toNat + 1) * A2 =
        X ^ (-n).toNat * (X * zCoeff (n + 3) j4Series + zCoeff (n + 5) j4Series) := by
      rw [hpow_neg, hpow_neg, hpow_neg] at hR2
      have hmul := congrArg (fun f ↦ PowerSeries.C (-((-1 : GaussInt) ^ (-n).toNat)) * f) hR2
      have hsq : (-1 : GaussInt) ^ (-n).toNat * (-1 : GaussInt) ^ (-n).toNat = 1 := by
        rw [← mul_pow]; simp
      have hC1 : PowerSeries.C (-((-1 : GaussInt) ^ (-n).toNat)) *
          PowerSeries.C ((-1 : GaussInt) ^ (n.toNat + 1)) = PowerSeries.C (n.negOnePow : GaussInt) := by
        rw [← map_mul]; congr 1; rw [pow_succ, hpar_pos]; linear_combination (n.negOnePow : GaussInt) * hsq
      have hC2 : PowerSeries.C (-((-1 : GaussInt) ^ (-n).toNat)) *
          PowerSeries.C ((-1 : GaussInt) ^ ((-n).toNat + 1)) = 1 := by
        rw [← map_mul, ← map_one PowerSeries.C]; congr 1; rw [pow_succ]; linear_combination hsq
      have hC3 : PowerSeries.C (-((-1 : GaussInt) ^ (-n).toNat)) *
          PowerSeries.C ((-1 : GaussInt) ^ (-n).toNat) = -1 := by
        rw [← map_mul, ← map_one PowerSeries.C, ← map_neg]; congr 1; linear_combination -hsq
      linear_combination hmul - (X ^ (n.toNat + 1) * A1) * hC1 + (X ^ ((-n).toNat + 1) * A2) * hC2 +
        (X ^ (-n).toNat * (-X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series)) * hC3
    set s : GaussInt := (n.negOnePow : GaussInt)
    set u : GaussInt := GaussInt.iPow n
    set α : GaussInt := GaussInt.mk 1 1 + GaussInt.mk (-1) 1 * s
    have hs2 : s * s = 1 := by rw [← Int.cast_mul]; norm_cast; simp
    have hA1 : PowerSeries.C (GaussInt.mk (-1) 1) + PowerSeries.C (GaussInt.mk 1 1 * s) =
        PowerSeries.C α * PowerSeries.C s := by
      rw [← map_add, ← map_mul]; congr 1; linear_combination -GaussInt.mk (-1) 1 * hs2
    have hA2 : PowerSeries.C GaussInt.I *
        (PowerSeries.C (GaussInt.mk (-1) 1) + PowerSeries.C (GaussInt.mk 1 1 * (s * -1))) =
        -PowerSeries.C α := by
      rw [← map_add, ← map_mul, ← map_neg]; congr 1; ext <;> simp [α]; ring
    have hB2 : PowerSeries.C GaussInt.I * PowerSeries.C (GaussInt.mk 0 2 * (GaussInt.I * u)) =
        -PowerSeries.C (GaussInt.mk 0 2 * u) := by
      rw [← map_mul, ← map_neg]; congr 1; ext <;> simp
    have hj_zero : ∀ k : ℤ, ¬ 4 ∣ k → zCoeff k j4Series = 0 := fun k hk ↦
      PowerSeries.ext fun d ↦ by rw [coeff_zCoeff, coeff_j4Series, ite_eq_right (fun h ↦ hk h.1), map_zero]
    have h3 : PowerSeries.C (GaussInt.mk 0 2 * u + α) * zCoeff (n + 3) j4Series = 0 := by
      by_cases h4 : 4 ∣ (n + 3)
      · have hs1 : s = -1 := by
          obtain ⟨t, ht⟩ : ∃ t, n = 4 * t + 1 := ⟨n / 4, by omega⟩
          dsimp only [s]; rw [ht, Int.negOnePow_odd _ ⟨2 * t, by ring⟩]; simp
        have hu1 : u = GaussInt.I := by
          dsimp only [u]; unfold GaussInt.iPow; rw [show n % 4 = 1 by omega]; rfl
        rw [show GaussInt.mk 0 2 * u + α = 0 by dsimp only [α]; rw [hs1, hu1]; ext <;> simp, map_zero, zero_mul]
      · rw [hj_zero _ h4, mul_zero]
    have h5 : PowerSeries.C (α - GaussInt.mk 0 2 * u) * zCoeff (n + 5) j4Series = 0 := by
      by_cases h4 : 4 ∣ (n + 5)
      · have hs1 : s = -1 := by
          obtain ⟨t, ht⟩ : ∃ t, n = 4 * t + 3 := ⟨n / 4, by omega⟩
          dsimp only [s]; rw [ht, Int.negOnePow_odd _ ⟨2 * t + 1, by ring⟩]; simp
        have hu1 : u = -GaussInt.I := by
          dsimp only [u]; unfold GaussInt.iPow; rw [show n % 4 = 3 by omega]; rfl
        rw [show α - GaussInt.mk 0 2 * u = 0 by dsimp only [α]; rw [hs1, hu1]; ext <;> simp, map_zero, zero_mul]
      · rw [hj_zero _ h4, mul_zero]
    rw [hzH n, hzH (n + 1), GaussInt.iPow_add_one, Int.negOnePow_add, Int.negOnePow_one,
      Units.val_mul, Int.cast_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    have hC3 : PowerSeries.C (GaussInt.mk 0 2 * u + α) =
        PowerSeries.C (GaussInt.mk 0 2 * u) + PowerSeries.C α := map_add _ _ _
    have hC5 : PowerSeries.C (α - GaussInt.mk 0 2 * u) =
        PowerSeries.C α - PowerSeries.C (GaussInt.mk 0 2 * u) := map_sub _ _ _
    linear_combination PowerSeries.C (GaussInt.mk 0 2 * u) * hR1 + PowerSeries.C α * hR2' +
      (X ^ (n.toNat + 1) * A1) * hA1 + (X ^ ((-n).toNat + 1) * A2) * hA2 +
      (X ^ ((-n).toNat + 1) * B2) * hB2 +
      X ^ (-n).toNat * X * (h3 - zCoeff (n + 3) j4Series * hC3) +
      X ^ (-n).toNat * (h5 - zCoeff (n + 5) j4Series * hC5)
  have hX_cancel : ∀ (k : ℕ) (f g : GaussInt⟦X⟧), X ^ k * f = X ^ k * g → f = g := fun k f g h ↦
    PowerSeries.ext fun d ↦ by
      simpa [PowerSeries.coeff_X_pow_mul'] using congrArg (PowerSeries.coeff (k + d)) h
  apply zCoeff_ext
  intro n
  rw [zCoeff_map_C_mul, zCoeff_jNegIZSeries]
  induction n using Int.induction_on with
  | zero => simp [GaussInt.iPow_zero, triInt]
  | succ k ih =>
    have hr := hrec (k : ℤ)
    rw [show (-(k : ℤ)).toNat + 1 = 1 by omega, show (k : ℤ).toNat + 1 = 1 + k by omega,
      pow_add, pow_one, mul_assoc] at hr
    have hcan : X ^ k * zCoeff (k : ℤ) HSeries + PowerSeries.C GaussInt.I * zCoeff ((k : ℤ) + 1) HSeries = 0 :=
      hX_cancel 1 _ _ (by rw [pow_one, mul_zero]; linear_combination hr)
    have hsol : zCoeff ((k : ℤ) + 1) HSeries = PowerSeries.C GaussInt.I * X ^ k * zCoeff (k : ℤ) HSeries := by
      have hm := congrArg (fun f ↦ PowerSeries.C GaussInt.I * f) hcan
      rw [mul_zero, mul_add, ← mul_assoc (PowerSeries.C GaussInt.I) (PowerSeries.C GaussInt.I),
        ← map_mul, GaussInt.I_mul_I, map_neg, map_one] at hm
      linear_combination -hm
    have htri : triInt (-((k : ℤ) + 1)) = k + triInt (-(k : ℤ)) := by
      have := two_mul_triInt (-((k : ℤ) + 1)); have := two_mul_triInt (-(k : ℤ)); zify; linarith
    rw [hsol, ih, GaussInt.iPow_add_one, map_mul, htri, pow_add]; ring
  | pred k ih =>
    have hr := hrec (-(k : ℤ) - 1)
    rw [show (-(k : ℤ) - 1).toNat + 1 = 1 by omega, show (-(-(k : ℤ) - 1)).toNat + 1 = 1 + (k + 1) by omega,
      sub_add_cancel, pow_add, pow_one, mul_assoc] at hr
    have hcan : zCoeff (-(k : ℤ) - 1) HSeries +
        PowerSeries.C GaussInt.I * (X ^ (k + 1) * zCoeff (-(k : ℤ)) HSeries) = 0 :=
      hX_cancel 1 _ _ (by rw [pow_one, mul_zero]; linear_combination hr)
    have htri : triInt (-(-(k : ℤ) - 1)) = k + 1 + triInt (-(-(k : ℤ))) := by
      have := two_mul_triInt (-(-(k : ℤ) - 1)); have := two_mul_triInt (-(-(k : ℤ))); zify; linarith
    rw [show zCoeff (-(k : ℤ) - 1) HSeries =
        PowerSeries.C (-GaussInt.I) * X ^ (k + 1) * zCoeff (-(k : ℤ)) HSeries by
        rw [map_neg]; linear_combination hcan,
      ih, GaussInt.iPow_sub_one, map_mul, htri, pow_add]; ring

private lemma map_pyth_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : R) :
    (PowerSeries.map φ (ramanujanChi R * (faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide) *
        (PowerSeries.C (b - a + 2) * negSubst R (faMock a) +
         PowerSeries.C (b + a + 2) * negSubst R (faMock (-a)) -
         PowerSeries.C (2 * b) * faMock b)) =
      PowerSeries.map φ (4 * eulerProdPow R 4 * faProdInf (-b))) ↔
    (ramanujanChi S * (faProdInf (φ a ^ 2 * φ b ^ 2 - 2)).expand 4 (by decide) *
        (PowerSeries.C (φ b - φ a + 2) * negSubst S (faMock (φ a)) +
         PowerSeries.C (φ b + φ a + 2) * negSubst S (faMock (-φ a)) -
         PowerSeries.C (2 * φ b) * faMock (φ b)) =
      4 * eulerProdPow S 4 * faProdInf (-φ b)) := by
  simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, PowerSeries.map_C,
    map_ramanujanChi, map_expand, map_faProdInf, map_negSubst, map_faMock, map_eulerProdPow]

/-- **General Parametric Pythagorean `f_a(q)` Theorem (Cleared Form)** (Lost Notebook, Book p. 2):
for any commutative ring `R` and any `a, b : R` with `a² + b² = 4`,
$$(-q; q^2)_\infty P_{a^2 b^2 - 2}(q^4)
    \bigl((b - a + 2) f_a(-q) + (b + a + 2) f_{-a}(-q) - 2 b\, f_b(q)\bigr)
  = 4 (q^4; q^4)_\infty P_{-b}(q).$$ -/
theorem fa_pyth_general_cleared {R : Type*} [CommRing R] {a b : R} (hab : a ^ 2 + b ^ 2 = 4) :
    ramanujanChi R * (faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide) *
      (PowerSeries.C (b - a + 2) * negSubst R (faMock a) +
       PowerSeries.C (b + a + 2) * negSubst R (faMock (-a)) -
       PowerSeries.C (2 * b) * faMock b) =
    4 * eulerProdPow R 4 * faProdInf (-b) := by
  suffices hL :
      ramanujanChi LG * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide) *
        (PowerSeries.C (bL - aL + 2) * negSubst LG (faMock aL) +
         PowerSeries.C (bL + aL + 2) * negSubst LG (faMock (-aL)) -
         PowerSeries.C (2 * bL) * faMock bL) =
      4 * eulerProdPow LG 4 * faProdInf (-bL) by
    have hP : ramanujanChi PythRing * (faProdInf (PythRing.A ^ 2 * PythRing.B ^ 2 - 2)).expand 4 (by decide) *
        (PowerSeries.C (PythRing.B - PythRing.A + 2) * negSubst PythRing (faMock PythRing.A) +
         PowerSeries.C (PythRing.B + PythRing.A + 2) * negSubst PythRing (faMock (-PythRing.A)) -
         PowerSeries.C (2 * PythRing.B) * faMock PythRing.B) =
      4 * eulerProdPow PythRing 4 * faProdInf (-PythRing.B) := by
      apply PowerSeries.map_injective pythToLaurent pythToLaurent_injective
      rw [map_pyth_eq, show pythToLaurent PythRing.A = aL from PythRing.eval_A _ _ _,
        show pythToLaurent PythRing.B = bL from PythRing.eval_B _ _ _]
      exact hL
    have hev := (map_pyth_eq (PythRing.eval a b hab) PythRing.A PythRing.B).mp
      (congrArg (PowerSeries.map (PythRing.eval a b hab)) hP)
    simpa only [PythRing.eval_A, PythRing.eval_B] using hev
  have hT1 : (T 1 : LG) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hI2 : LaurentPolynomial.C GaussInt.I ^ 2 = (-1 : LG) := by
    rw [← map_pow, sq, GaussInt.I_mul_I, map_neg, map_one]
  have hP4_neg : negSubst LG P4Series = P4Series := by
    have h4 : P4Series = (eulerProd LG *
        qPochhammerInf (PowerSeries.C (T (-4)) * (X : LG⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T 4) * (X : LG⟦X⟧)) X).expand (2 * 2) (by decide) := by
      simp only [P4Series, eulerProdPow, eulerProd, map_mul,
        expand_qPochhammerInf (k := 4) (by decide) PowerSeries.constantCoeff_X,
        PowerSeries.expand_X, PowerSeries.expand_C]
    rw [h4]
    exact negSubst_expand_two_mul LG (k := 2) (by decide) _
  have hP4_scale : ∀ (c cInv : GaussInt) (hc : c * cInv = 1) (fn : ℤ → GaussInt),
      (∀ k, laurentHom c cInv hc 1 (T k) = LaurentPolynomial.C (fn k) * T k) →
      fn 4 = 1 → fn (-4) = 1 →
      PowerSeries.map (laurentHom c cInv hc 1) P4Series = P4Series := fun c cInv hc fn hT h4 hm4 ↦ by
    simp only [P4Series, map_mul, map_eulerProdPow, map_qPochhammerInf, map_pow, PowerSeries.map_C,
      PowerSeries.map_X, hT 4, hT (-4), h4, hm4, map_one, one_mul]
  have hP4_fa : P4Series = eulerProdPow LG 4 * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide) := by
    have hab4 : aL ^ 2 * bL ^ 2 - 2 = -(T 4 + T (-4) : LG) := by
      have hT4 : (T 1 : LG) ^ 4 = T 4 := by rw [LaurentPolynomial.T_pow]; rfl
      have hTm4 : (T (-1) : LG) ^ 4 = T (-4) := by rw [LaurentPolynomial.T_pow]; rfl
      unfold aL bL; rw [map_neg]
      linear_combination ((T 1 : LG) ^ 4 - 2 * (T 1 * T (-1)) ^ 2 + T (-1) ^ 4) * hI2 +
        (2 * (T 1 * T (-1) + 1)) * hT1 - hT4 - hTm4
    have hT4_mul : (T 4 : LG) * T (-4) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    rw [hab4, faProdInf_eq_qPochhammerInf_mul hT4_mul, map_mul,
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X]
    simp only [P4Series, map_mul, PowerSeries.expand_C, PowerSeries.expand_X]; ring
  have hH_lhs : HSeries =
      PowerSeries.C (LaurentPolynomial.C GaussInt.I * (1 + LaurentPolynomial.C GaussInt.I * T 1)) *
      P4Series *
      (PowerSeries.C (bL - aL + 2) * negSubst LG (faMock aL) +
       PowerSeries.C (bL + aL + 2) * negSubst LG (faMock (-aL)) -
       PowerSeries.C (2 * bL) * faMock bL) := by
    have hcc_eL := constantCoeff_eulerProd LG
    have hcc_neL := constantCoeff_negSubst_eulerProd LG
    have hterm1 : PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 * negSubst LG PhiSeries =
        PowerSeries.C (T (-1) : LG) *
          (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) * P4Series *
          negSubst LG (faMock aL) := by
      unfold PhiSeries
      simp only [map_mul, map_add, map_one, negSubst_C, hP4_neg]
      linear_combination (PowerSeries.C (T (-1) : LG) *
        (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) * P4Series *
        negSubst LG (faMock aL)) * invOfUnit_mul_of_eq_one hcc_neL
    have hterm2 : PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 *
        negSubst LG (PowerSeries.map (laurentHom (-1) (-1) (by ring) 1) PhiSeries) =
        -(PowerSeries.C (T (-1) : LG) *
          (1 - PowerSeries.C (T 1) + PowerSeries.C (T 2) - PowerSeries.C (T 3)) * P4Series *
          negSubst LG (faMock (-aL))) := by
      have hsc_a : laurentHom (-1) (-1) (by ring) 1 aL = -aL := by
        simp only [aL, map_neg, map_add, laurentHom_negOne_T]; norm_num; ring
      have hsc_P4 := hP4_scale (-1) (-1) (by ring) (fun k ↦ (k.negOnePow : GaussInt))
        laurentHom_negOne_T (by norm_num) (by norm_num)
      unfold PhiSeries
      simp only [map_mul, map_add, map_one, PowerSeries.map_C, map_eulerProd, map_faMock,
        hsc_P4, hsc_a, laurentHom_negOne_T, negSubst_C, hP4_neg]
      have hT_simp :
          PowerSeries.C (LaurentPolynomial.C (((-1 : ℤ).negOnePow : GaussInt))) * PowerSeries.C (T (-1)) *
            (1 + PowerSeries.C (LaurentPolynomial.C (((1 : ℤ).negOnePow : GaussInt))) * PowerSeries.C (T 1) +
              PowerSeries.C (LaurentPolynomial.C (((2 : ℤ).negOnePow : GaussInt))) * PowerSeries.C (T 2) +
              PowerSeries.C (LaurentPolynomial.C (((3 : ℤ).negOnePow : GaussInt))) * PowerSeries.C (T 3)) =
          -(PowerSeries.C (T (-1) : LG) *
            (1 - PowerSeries.C (T 1) + PowerSeries.C (T 2) - PowerSeries.C (T 3))) := by
        rw [show ((-1 : ℤ).negOnePow : GaussInt) = -1 by rw [Int.negOnePow_odd _ ⟨-1, by ring⟩]; simp,
          show ((1 : ℤ).negOnePow : GaussInt) = -1 by rw [Int.negOnePow_odd _ ⟨0, by ring⟩]; simp,
          show ((2 : ℤ).negOnePow : GaussInt) = 1 by rw [Int.negOnePow_even _ ⟨1, by ring⟩]; simp,
          show ((3 : ℤ).negOnePow : GaussInt) = -1 by rw [Int.negOnePow_odd _ ⟨1, by ring⟩]; simp]
        simp only [map_neg, map_one]; ring
      rw [hT_simp]
      linear_combination -(PowerSeries.C (T (-1) : LG) *
        (1 - PowerSeries.C (T 1) + PowerSeries.C (T 2) - PowerSeries.C (T 3)) * P4Series *
        negSubst LG (faMock (-aL))) * invOfUnit_mul_of_eq_one hcc_neL
    have hterm3 : PowerSeries.invOfUnit (eulerProd LG) 1 *
        PowerSeries.map (laurentHom GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I 1) PhiSeries =
        PowerSeries.C (LaurentPolynomial.C (-GaussInt.I) * T (-1)) *
          (1 + PowerSeries.C (LaurentPolynomial.C GaussInt.I * T 1) - PowerSeries.C (T 2) -
            PowerSeries.C (LaurentPolynomial.C GaussInt.I * T 3)) * P4Series * faMock bL := by
      have hsc_a : laurentHom GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I 1 aL = bL := by
        simp only [aL, bL, map_neg, map_add, laurentHom_I_T, GaussInt.iPow_one, GaussInt.iPow_neg_one,
          mul_neg, mul_one, map_neg]; ring
      have hsc_P4 := hP4_scale GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I GaussInt.iPow
        (fun j ↦ by simpa using laurentHom_I_T 1 j) rfl rfl
      unfold PhiSeries
      simp only [map_mul, map_add, map_one, PowerSeries.map_C, map_eulerProd, map_faMock,
        hsc_P4, hsc_a, laurentHom_I_T]
      have hT_simp :
          PowerSeries.C (LaurentPolynomial.C (GaussInt.iPow (-1))) * PowerSeries.C (T (1 * -1)) *
            (1 + PowerSeries.C (LaurentPolynomial.C (GaussInt.iPow 1)) * PowerSeries.C (T (1 * 1)) +
              PowerSeries.C (LaurentPolynomial.C (GaussInt.iPow 2)) * PowerSeries.C (T (1 * 2)) +
              PowerSeries.C (LaurentPolynomial.C (GaussInt.iPow 3)) * PowerSeries.C (T (1 * 3))) =
          PowerSeries.C (LaurentPolynomial.C (-GaussInt.I)) * PowerSeries.C (T (-1)) *
            (1 + PowerSeries.C (LaurentPolynomial.C GaussInt.I) * PowerSeries.C (T 1) - PowerSeries.C (T 2) -
              PowerSeries.C (LaurentPolynomial.C GaussInt.I) * PowerSeries.C (T 3)) := by
        rw [GaussInt.iPow_neg_one, GaussInt.iPow_one, show GaussInt.iPow 2 = -1 from rfl,
          show GaussInt.iPow 3 = -GaussInt.I from rfl]
        simp only [one_mul, mul_neg, mul_one, map_neg, map_one]; ring
      rw [hT_simp]
      linear_combination (PowerSeries.C (LaurentPolynomial.C (-GaussInt.I)) * PowerSeries.C (T (-1)) *
        (1 + PowerSeries.C (LaurentPolynomial.C GaussInt.I) * PowerSeries.C (T 1) - PowerSeries.C (T 2) -
          PowerSeries.C (LaurentPolynomial.C GaussInt.I) * PowerSeries.C (T 3)) * P4Series * faMock bL) *
        invOfUnit_mul_of_eq_one hcc_eL
    have h2 : (T 2 : LG) = T 1 ^ 2 := by rw [LaurentPolynomial.T_pow]; rfl
    have h3 : (T 3 : LG) = T 1 ^ 3 := by rw [LaurentPolynomial.T_pow]; rfl
    have hp1 : LaurentPolynomial.C (GaussInt.mk (-1) 1) * T (-1) * (1 + T 1 + T 2 + T 3) =
        LaurentPolynomial.C GaussInt.I * (1 + LaurentPolynomial.C GaussInt.I * T 1) * (bL - aL + 2) := by
      have hm : LaurentPolynomial.C (GaussInt.mk (-1) 1) = (-1 : LG) + LaurentPolynomial.C GaussInt.I := by
        rw [show GaussInt.mk (-1) 1 = -1 + GaussInt.I by ext <;> simp, map_add, map_neg, map_one]
      have hfac : bL - aL + 2 = T (-1) * ((1 + LaurentPolynomial.C GaussInt.I) + 2 * T 1 +
          (1 - LaurentPolynomial.C GaussInt.I) * T 1 ^ 2) := by
        unfold aL bL; rw [map_neg]; linear_combination (-(1 - LaurentPolynomial.C GaussInt.I) * T 1 - 2) * hT1
      rw [h2, h3, hm, hfac]
      linear_combination (-T (-1) * (1 + (1 + LaurentPolynomial.C GaussInt.I) * T 1 + T 1 ^ 2 +
        (1 - LaurentPolynomial.C GaussInt.I) * T 1 ^ 3)) * hI2
    have hp2 : -(LaurentPolynomial.C (GaussInt.mk 1 1) * T (-1) * (1 - T 1 + T 2 - T 3)) =
        LaurentPolynomial.C GaussInt.I * (1 + LaurentPolynomial.C GaussInt.I * T 1) * (bL + aL + 2) := by
      have hm : LaurentPolynomial.C (GaussInt.mk 1 1) = (1 : LG) + LaurentPolynomial.C GaussInt.I := by
        rw [show GaussInt.mk 1 1 = 1 + GaussInt.I by ext <;> simp, map_add, map_one]
      have hfac : bL + aL + 2 = T (-1) * ((-1 + LaurentPolynomial.C GaussInt.I) + 2 * T 1 +
          (-1 - LaurentPolynomial.C GaussInt.I) * T 1 ^ 2) := by
        unfold aL bL; rw [map_neg]; linear_combination ((1 + LaurentPolynomial.C GaussInt.I) * T 1 - 2) * hT1
      rw [h2, h3, hm, hfac]
      linear_combination (T (-1) * (-1 + (1 - LaurentPolynomial.C GaussInt.I) * T 1 - T 1 ^ 2 +
        (1 + LaurentPolynomial.C GaussInt.I) * T 1 ^ 3)) * hI2
    have hp3 : LaurentPolynomial.C (GaussInt.mk 0 2) * (LaurentPolynomial.C (-GaussInt.I) * T (-1)) *
        (1 + LaurentPolynomial.C GaussInt.I * T 1 - T 2 - LaurentPolynomial.C GaussInt.I * T 3) =
        -(LaurentPolynomial.C GaussInt.I * (1 + LaurentPolynomial.C GaussInt.I * T 1) * (2 * bL)) := by
      have hm : LaurentPolynomial.C (GaussInt.mk 0 2) = 2 * LaurentPolynomial.C GaussInt.I := by
        rw [show GaussInt.mk 0 2 = (1 + 1) * GaussInt.I by ext <;> simp, map_mul, map_add, map_one]; ring
      have hfac : 2 * bL = T (-1) * (2 * LaurentPolynomial.C GaussInt.I * (1 - T 1 ^ 2)) := by
        unfold bL; rw [map_neg]; linear_combination (2 * LaurentPolynomial.C GaussInt.I * T 1) * hT1
      rw [h2, h3, hm, hfac, map_neg]
      linear_combination (2 * T (-1) * (-1 - LaurentPolynomial.C GaussInt.I * T 1 + T 1 ^ 2 +
        LaurentPolynomial.C GaussInt.I * T 1 ^ 3) +
        2 * T (-1) * (1 - T 1 ^ 2) * (1 + LaurentPolynomial.C GaussInt.I * T 1)) * hI2
    rw [show HSeries =
        PowerSeries.C (LaurentPolynomial.C (GaussInt.mk (-1) 1)) *
          (PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 * negSubst LG PhiSeries) +
        PowerSeries.C (LaurentPolynomial.C (GaussInt.mk 1 1)) *
          (PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 *
            negSubst LG (PowerSeries.map (laurentHom (-1) (-1) (by ring) 1) PhiSeries)) +
        PowerSeries.C (LaurentPolynomial.C (GaussInt.mk 0 2)) *
          (PowerSeries.invOfUnit (eulerProd LG) 1 *
            PowerSeries.map (laurentHom GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I 1) PhiSeries) by
        unfold HSeries; ring, hterm1, hterm2, hterm3]
    have hC_p1 := congrArg PowerSeries.C hp1
    have hC_p2 := congrArg PowerSeries.C hp2
    have hC_p3 := congrArg PowerSeries.C hp3
    simp only [map_mul, map_add, map_sub, map_neg, map_one, map_ofNat] at hC_p1 hC_p2 hC_p3 ⊢
    linear_combination (P4Series * negSubst LG (faMock aL)) * hC_p1 +
      (P4Series * negSubst LG (faMock (-aL))) * hC_p2 +
      (P4Series * faMock bL) * hC_p3
  have heval_h0 : zCoeff 0 HSeries * negSubst GaussInt (eulerProd GaussInt) *
      eulerProd GaussInt * qPochhammerInf (-((X : GaussInt⟦X⟧) ^ 2)) (X ^ 2) =
      PowerSeries.C (GaussInt.mk 0 4) * eulerProdPow GaussInt 4 ^ 3 := by
    have hev := congrArg (PowerSeries.map evalOne) HSeries_eq_smul_jNegIZ
    have hmap_C : PowerSeries.map evalOne (PowerSeries.map LaurentPolynomial.C (zCoeff 0 HSeries)) =
        zCoeff 0 HSeries := PowerSeries.ext fun d ↦ by simp [PowerSeries.coeff_map, evalOne]
    have hev_j : PowerSeries.map evalOne jNegIZSeries =
        PowerSeries.C (GaussInt.mk 1 1) * eulerProd GaussInt *
          qPochhammerInf (-((X : GaussInt⟦X⟧) ^ 2)) (X ^ 2) := by
      unfold jNegIZSeries
      rw [qPochhammerInf_shift (a := PowerSeries.C (LaurentPolynomial.C (-GaussInt.I) * T 1))
        PowerSeries.constantCoeff_X]
      simp only [map_mul, map_sub, map_one, map_eulerProd, map_qPochhammerInf, PowerSeries.map_C,
        PowerSeries.map_X, evalOne, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
        RingHom.id_apply, one_zpow, Units.val_one, map_one, mul_one]
      have h1I : (1 : GaussInt⟦X⟧) - PowerSeries.C (-GaussInt.I) = PowerSeries.C (GaussInt.mk 1 1) := by
        rw [← map_one PowerSeries.C, ← map_sub]; congr 1
      have hpair : qPochhammerInf (PowerSeries.C GaussInt.I * (X : GaussInt⟦X⟧)) X *
          qPochhammerInf (PowerSeries.C (-GaussInt.I) * (X : GaussInt⟦X⟧)) X =
          qPochhammerInf (-((X : GaussInt⟦X⟧) ^ 2)) (X ^ 2) := by
        have h := qPochhammerInf_neg_mul (a := PowerSeries.C GaussInt.I * (X : GaussInt⟦X⟧))
          PowerSeries.constantCoeff_X
        rw [show (PowerSeries.C GaussInt.I * (X : GaussInt⟦X⟧)) ^ 2 = -(X ^ 2) by
          rw [mul_pow, ← map_pow, sq, GaussInt.I_mul_I, map_neg, map_one]; ring] at h
        simpa only [map_neg, neg_mul] using h
      rw [h1I, ← hpair]; ring
    have hev_H : PowerSeries.map evalOne HSeries =
        PowerSeries.C (GaussInt.mk (-4) 4) *
          PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
          eulerProdPow GaussInt 4 ^ 3 := by
      have hev_P4 : PowerSeries.map evalOne P4Series = eulerProdPow GaussInt 4 ^ 3 := by
        simp only [P4Series, map_mul, map_eulerProdPow, map_qPochhammerInf, map_pow, PowerSeries.map_C,
          PowerSeries.map_X, evalOne, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, map_one, one_mul]
        rw [show qPochhammerInf ((X : GaussInt⟦X⟧) ^ 4) (X ^ 4) = eulerProdPow GaussInt 4 from rfl]; ring
      have hev_fa2 : eulerProd GaussInt * faMock (-2 : GaussInt) = 1 := by
        have hdur := euler_durfee_square (R := GaussInt) (k := 1) (by decide)
        simp only [eulerProdPow, pow_one] at hdur
        change eulerProd GaussInt * _ = 1 at hdur
        rw [← hdur]; congr 1
        refine psSum_congr fun n ↦ ?_
        congr 2
        simpa [sq, show -((1 : GaussInt) + 1) = -2 by ring] using
          faProd_eq_qPochhammer_mul (z := (1 : GaussInt)) (w := 1) (mul_one 1) n
      have hev_a : evalOne aL = -2 := by
        simp only [aL, evalOne, map_neg, map_add, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]; ring
      have hev_b : evalOne bL = 0 := by
        simp only [bL, evalOne, map_mul, map_sub, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
          one_zpow, Units.val_one, sub_self, mul_zero]
      have hcc_ne := constantCoeff_negSubst_eulerProd GaussInt
      have hneg_fa2 : negSubst GaussInt (faMock (-2 : GaussInt)) =
          PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 := by
        have hn := congrArg (negSubst GaussInt) hev_fa2
        rw [map_mul, map_one] at hn
        exact (isUnit_of_constantCoeff_eq_one hcc_ne).mul_left_cancel
          (hn.trans (mul_invOfUnit_of_eq_one hcc_ne).symm)
      have hev_c1 : evalOne (LaurentPolynomial.C GaussInt.I * (1 + LaurentPolynomial.C GaussInt.I * T 1)) =
          GaussInt.mk (-1) 1 := by
        simp only [evalOne, map_mul, map_add, map_one, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
          RingHom.id_apply, one_zpow, Units.val_one, mul_one]; ext <;> simp
      rw [hH_lhs, map_mul (PowerSeries.map evalOne), map_mul (PowerSeries.map evalOne),
        map_sub (PowerSeries.map evalOne), map_add (PowerSeries.map evalOne),
        map_mul (PowerSeries.map evalOne), map_mul (PowerSeries.map evalOne),
        map_mul (PowerSeries.map evalOne), PowerSeries.map_C, PowerSeries.map_C,
        PowerSeries.map_C, PowerSeries.map_C, hev_P4, map_negSubst, map_negSubst,
        map_faMock, map_faMock, map_faMock, hev_c1, map_add evalOne, map_sub evalOne,
        map_add evalOne, map_add evalOne, map_neg evalOne, map_mul evalOne, map_ofNat evalOne,
        hev_a, hev_b, hneg_fa2, show (0 : GaussInt) + -2 + 2 = 0 by ring,
        mul_zero, map_zero, zero_mul, zero_mul, add_zero, sub_zero]
      have hmul4 : PowerSeries.C (GaussInt.mk (-1) 1) * PowerSeries.C (0 - (-2 : GaussInt) + 2) =
          PowerSeries.C (GaussInt.mk (-4) 4) := by rw [← map_mul]; congr 1
      linear_combination (PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
        eulerProdPow GaussInt 4 ^ 3) * hmul4
    rw [map_mul, hmap_C, hev_j, hev_H] at hev
    have hm := congrArg (fun f ↦ negSubst GaussInt (eulerProd GaussInt) * f) hev
    have h1I_fac : PowerSeries.C (GaussInt.mk (-4) 4) =
        PowerSeries.C (GaussInt.mk 1 1) * PowerSeries.C (GaussInt.mk 0 4) := by
      rw [← map_mul]; congr 1
    have hnz : (PowerSeries.C (GaussInt.mk 1 1) : GaussInt⟦X⟧) ≠ 0 := fun h ↦ by
      have := congrArg (fun f ↦ (f.constantCoeff).re) h; simp at this
    apply mul_left_cancel₀ hnz
    linear_combination -hm + (PowerSeries.C (GaussInt.mk (-4) 4) * eulerProdPow GaussInt 4 ^ 3) *
      mul_invOfUnit_of_eq_one (constantCoeff_negSubst_eulerProd GaussInt) +
      eulerProdPow GaussInt 4 ^ 3 * h1I_fac
  have hj_fa : jNegIZSeries =
      PowerSeries.C (1 + LaurentPolynomial.C GaussInt.I * T 1) * eulerProd LG * faProdInf (-bL) := by
    have hnb : -bL = -(LaurentPolynomial.C GaussInt.I * T (-1) + LaurentPolynomial.C (-GaussInt.I) * T 1) := by
      unfold bL; rw [map_neg]; ring
    have hprod1 : (LaurentPolynomial.C GaussInt.I * T (-1) : LG) * (LaurentPolynomial.C (-GaussInt.I) * T 1) = 1 := by
      rw [show (LaurentPolynomial.C GaussInt.I * T (-1) : LG) * (LaurentPolynomial.C (-GaussInt.I) * T 1) =
        LaurentPolynomial.C (GaussInt.I * (-GaussInt.I)) * (T (-1) * T 1) by rw [map_mul]; ring,
        GaussInt.I_mul_neg_I, map_one, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
    unfold jNegIZSeries
    rw [qPochhammerInf_shift (a := PowerSeries.C (LaurentPolynomial.C (-GaussInt.I) * T 1))
      PowerSeries.constantCoeff_X, hnb, faProdInf_eq_qPochhammerInf_mul hprod1,
      show (1 : LG⟦X⟧) - PowerSeries.C (LaurentPolynomial.C (-GaussInt.I) * T 1) =
        PowerSeries.C (1 + LaurentPolynomial.C GaussInt.I * T 1) by
        simp only [map_add, map_one, map_mul, map_neg]; ring]
    ring
  have hneg_eul : negSubst LG (eulerProd LG) * qPochhammerInf (-((X : LG⟦X⟧) ^ 2)) (X ^ 2) =
      ramanujanChi LG * eulerProdPow LG 4 := by
    have hsplit := congrArg (negSubst LG) (eulerProd_split_even_odd LG)
    rw [map_mul, negSubst_qPochhammerInf, negSubst_X, map_pow, negSubst_X, neg_sq,
      show qPochhammerInf (-X : LG⟦X⟧) (X ^ 2) = ramanujanChi LG from rfl] at hsplit
    have hne2 : negSubst LG (eulerProdPow LG 2) = eulerProdPow LG 2 := by
      rw [eulerProdPow, negSubst_qPochhammerInf, map_pow, negSubst_X, neg_sq]
    have h24 : eulerProdPow LG 2 * qPochhammerInf (-((X : LG⟦X⟧) ^ 2)) (X ^ 2) = eulerProdPow LG 4 := by
      have h := qPochhammerInf_neg_mul (a := (X : LG⟦X⟧) ^ 2) (q := X ^ 2) (by simp)
      simpa only [eulerProdPow, ← pow_mul] using h
    rw [hsplit, hne2, mul_assoc, h24]
  have hmain := HSeries_eq_smul_jNegIZ
  conv_lhs at hmain => rw [hH_lhs, hP4_fa]
  conv_rhs at hmain => rw [hj_fa]
  have hnz_1I : (PowerSeries.C (1 + LaurentPolynomial.C GaussInt.I * T 1) : LG⟦X⟧) ≠ 0 := fun h ↦ by
    have := congrArg (fun f ↦ ((f.constantCoeff).coeff 0).re) h
    rw [PowerSeries.constantCoeff_C, lg_coeff_add, ← map_one LaurentPolynomial.C, lg_coeff_C,
      coeff_C_mul_T_gauss, ite_eq_left rfl, ite_eq_right (by omega), add_zero,
      PowerSeries.constantCoeff_zero, lg_coeff_zero, GaussInt.zero_re] at this
    exact absurd this (by decide)
  have hcan1 :
      PowerSeries.C (LaurentPolynomial.C GaussInt.I) *
        (eulerProdPow LG 4 * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide)) *
        (PowerSeries.C (bL - aL + 2) * negSubst LG (faMock aL) +
         PowerSeries.C (bL + aL + 2) * negSubst LG (faMock (-aL)) -
         PowerSeries.C (2 * bL) * faMock bL) =
      PowerSeries.map LaurentPolynomial.C (zCoeff 0 HSeries) * eulerProd LG * faProdInf (-bL) := by
    apply mul_left_cancel₀ hnz_1I
    rw [map_mul PowerSeries.C (LaurentPolynomial.C GaussInt.I)] at hmain
    linear_combination hmain
  have hmul_ne := congrArg (fun f ↦ negSubst LG (eulerProd LG) *
      qPochhammerInf (-((X : LG⟦X⟧) ^ 2)) (X ^ 2) * f) hcan1
  have heval_L := congrArg (PowerSeries.map LaurentPolynomial.C) heval_h0
  simp only [map_mul, map_pow, map_negSubst, map_eulerProd, map_eulerProdPow, map_qPochhammerInf,
    map_neg, PowerSeries.map_C, PowerSeries.map_X] at heval_L
  have hI_eq : PowerSeries.C (LaurentPolynomial.C (GaussInt.mk 0 4)) =
      PowerSeries.C (LaurentPolynomial.C GaussInt.I) * (4 : LG⟦X⟧) := by
    rw [show GaussInt.mk 0 4 = GaussInt.I * (1 + 1 + 1 + 1) by ext <;> simp]
    simp only [map_mul, map_add, map_one]; ring
  have hnz_I : (PowerSeries.C (LaurentPolynomial.C GaussInt.I) : LG⟦X⟧) ≠ 0 := fun h ↦ by
    have := congrArg (fun f ↦ ((f.constantCoeff).coeff 0).im) h
    rw [PowerSeries.constantCoeff_C, lg_coeff_C, ite_eq_left rfl, PowerSeries.constantCoeff_zero,
      GaussInt.I_im, lg_coeff_zero, GaussInt.zero_im] at this
    exact absurd this (by decide)
  have hunit4 : IsUnit (eulerProdPow LG 4 ^ 2) := (isUnit_eulerProdPow LG (by decide)).pow 2
  apply hunit4.mul_left_cancel
  apply mul_left_cancel₀ hnz_I
  linear_combination
    -(PowerSeries.C (LaurentPolynomial.C GaussInt.I) *
      (eulerProdPow LG 4 * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide)) *
      (PowerSeries.C (bL - aL + 2) * negSubst LG (faMock aL) +
       PowerSeries.C (bL + aL + 2) * negSubst LG (faMock (-aL)) -
       PowerSeries.C (2 * bL) * faMock bL)) * hneg_eul +
    hmul_ne + faProdInf (-bL) * heval_L + eulerProdPow LG 4 ^ 3 * faProdInf (-bL) * hI_eq

/-- **General Parametric Pythagorean `f_a(q)` Theorem (Field Form)** (Lost Notebook, Book p. 2):
for any field `K` with `2 ≠ 0` and any `a, b : K` with `a² + b² = 4`,
$$\frac{b - a + 2}{4} f_a(-q) + \frac{b + a + 2}{4} f_{-a}(-q) - \frac{b}{2} f_b(q)
  = \frac{(q^4; q^4)_\infty}{(-q; q^2)_\infty} \frac{P_{-b}(q)}{P_{a^2 b^2 - 2}(q^4)}.$$ -/
theorem fa_pyth_general {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K} (hab : a ^ 2 + b ^ 2 = 4) :
    PowerSeries.C ((b - a + 2) / 4) * negSubst K (faMock a) +
        PowerSeries.C ((b + a + 2) / 4) * negSubst K (faMock (-a)) -
        PowerSeries.C (b / 2) * faMock b =
      eulerProdPow K 4 * PowerSeries.invOfUnit (ramanujanChi K) 1 *
        faProdInf (-b) *
        PowerSeries.invOfUnit ((faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide)) 1 := by
  have h4 : (4 : K) ≠ 0 := by
    intro h; exact h2 (mul_self_eq_zero.mp (by linear_combination h : (2 : K) * 2 = 0))
  have hcc1 : (ramanujanChi K).constantCoeff = 1 := constantCoeff_ramanujanChi K
  have hcc2 : ((faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_faProdInf]
  have hunit : IsUnit (PowerSeries.C (4 : K) * (ramanujanChi K *
      (faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide))) :=
    (isUnit_iff_ne_zero.mpr h4).map PowerSeries.C |>.mul
      ((isUnit_of_constantCoeff_eq_one hcc1).mul (isUnit_of_constantCoeff_eq_one hcc2))
  apply hunit.mul_left_cancel
  have hc1 : PowerSeries.C (4 : K) * PowerSeries.C ((b - a + 2) / 4) = PowerSeries.C (b - a + 2) := by
    rw [← map_mul, mul_div_cancel₀ _ h4]
  have hc2 : PowerSeries.C (4 : K) * PowerSeries.C ((b + a + 2) / 4) = PowerSeries.C (b + a + 2) := by
    rw [← map_mul, mul_div_cancel₀ _ h4]
  have hc3 : PowerSeries.C (4 : K) * PowerSeries.C (b / 2) = PowerSeries.C (2 * b) := by
    rw [← map_mul]; congr 1; field_simp [h2]; ring
  rw [show PowerSeries.C (4 : K) * (ramanujanChi K * (faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide)) *
      (PowerSeries.C ((b - a + 2) / 4) * negSubst K (faMock a) +
       PowerSeries.C ((b + a + 2) / 4) * negSubst K (faMock (-a)) -
       PowerSeries.C (b / 2) * faMock b) =
    ramanujanChi K * (faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide) *
      ((PowerSeries.C (4 : K) * PowerSeries.C ((b - a + 2) / 4)) * negSubst K (faMock a) +
       (PowerSeries.C (4 : K) * PowerSeries.C ((b + a + 2) / 4)) * negSubst K (faMock (-a)) -
       (PowerSeries.C (4 : K) * PowerSeries.C (b / 2)) * faMock b) by ring,
    hc1, hc2, hc3, fa_pyth_general_cleared hab, map_ofNat]
  linear_combination
    -(4 * eulerProdPow K 4 * faProdInf (-b)) * mul_invOfUnit_of_eq_one hcc1 -
    (4 * eulerProdPow K 4 * faProdInf (-b) *
      (ramanujanChi K * PowerSeries.invOfUnit (ramanujanChi K) 1)) * mul_invOfUnit_of_eq_one hcc2

/-- Catalog ID: LN_p002_pt_fa_pyth
Lost Notebook, Book p. 2 (fourth formula): Pythagorean generalized 3rd-order mock theta identity
for `a² + b² = 4`, instantiated at `(a, b) = (6/5, 8/5)` over `ℚ`:
$$\frac{3}{5} f_{6/5}(-q) + \frac{6}{5} f_{-6/5}(-q) - \frac{4}{5} f_{8/5}(q)
  = \frac{(q^4; q^4)_\infty}{(-q; q^2)_\infty}
    \frac{\prod_{k=1}^\infty (1 - \frac{8}{5} q^k + q^{2k})}
         {\prod_{k=1}^\infty (1 + \frac{1054}{625} q^{4k} + q^{8k})}.$$ -/
theorem LN_p002_pt_fa_pyth :
    PowerSeries.C (((8 / 5 : ℚ) - 6 / 5 + 2) / 4) * negSubst ℚ (faMock (6 / 5 : ℚ)) +
        PowerSeries.C (((8 / 5 : ℚ) + 6 / 5 + 2) / 4) * negSubst ℚ (faMock (-(6 / 5 : ℚ))) -
        PowerSeries.C ((8 / 5 : ℚ) / 2) * faMock (8 / 5 : ℚ) =
      eulerProdPow ℚ 4 * PowerSeries.invOfUnit (ramanujanChi ℚ) 1 *
        faProdInf (-(8 / 5 : ℚ)) *
        PowerSeries.invOfUnit
          ((faProdInf ((6 / 5 : ℚ) ^ 2 * (8 / 5 : ℚ) ^ 2 - 2)).expand 4 (by decide)) 1 :=
  fa_pyth_general (by norm_num) (by norm_num)

/-- Catalog ID: LN_p002_pt_fa_sqrt3
Lost Notebook, Book p. 2: radical mock-theta specialization of the `a² + b² = 4` theorem at
`(a, b) = (1, √3)` over `ℝ`, linking `γ₆(-q) = f_1(-q)`, `χ₃(-q) = f_{-1}(-q)`, and `f_{√3}(q)`:
$$\frac{\sqrt{3} + 1}{4} f_1(-q) + \frac{\sqrt{3} + 3}{4} f_{-1}(-q) - \frac{\sqrt{3}}{2} f_{\sqrt{3}}(q)
  = \frac{(q^4; q^4)_\infty}{(-q; q^2)_\infty}
    \frac{\prod_{k=1}^\infty (1 - \sqrt{3} q^k + q^{2k})}
         {\prod_{k=1}^\infty (1 + q^{4k} + q^{8k})}.$$ -/
theorem LN_p002_pt_fa_sqrt3 :
    PowerSeries.C ((Real.sqrt 3 - 1 + 2) / 4) * negSubst ℝ (faMock (1 : ℝ)) +
        PowerSeries.C ((Real.sqrt 3 + 1 + 2) / 4) * negSubst ℝ (faMock (-1 : ℝ)) -
        PowerSeries.C (Real.sqrt 3 / 2) * faMock (Real.sqrt 3) =
      eulerProdPow ℝ 4 * PowerSeries.invOfUnit (ramanujanChi ℝ) 1 *
        faProdInf (-Real.sqrt 3) *
        PowerSeries.invOfUnit ((faProdInf (1 : ℝ)).expand 4 (by decide)) 1 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hab : (1 : ℝ) ^ 2 + (Real.sqrt 3) ^ 2 = 4 := by rw [hsq]; norm_num
  have hparam : (1 : ℝ) ^ 2 * (Real.sqrt 3) ^ 2 - 2 = 1 := by rw [hsq]; norm_num
  simpa only [hparam] using fa_pyth_general (K := ℝ) (by norm_num) hab

end LostNotebook.Wave3.GeneralizedMockP2
