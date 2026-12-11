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
    have hb2 : b ^ 2 = 4 - a ^ 2 := by linear_combination hab
    rw [← hb2]; ring
  map_zero' := by simp
  map_add' u v := by simp [Polynomial.eval₂_add]; ring

lemma eval_A {R : Type*} [CommRing R] (a b : R) (hab : a ^ 2 + b ^ 2 = 4) :
    eval a b hab A = a := by simp [eval, A]
lemma eval_B {R : Type*} [CommRing R] (a b : R) (hab : a ^ 2 + b ^ 2 = 4) :
    eval a b hab B = b := by simp [eval, B]

end PythRing

noncomputable def pythToLaurent : PythRing →+* LG :=
  PythRing.eval aL bL aL_sq_add_bL_sq

private lemma coeff_aL_pow_gt (k : ℕ) {n : ℤ} (hn : (k : ℤ) < n) : (aL ^ k).coeff n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, ← map_one LaurentPolynomial.C, lg_coeff_C]
    exact ite_eq_right (by omega)
  | succ m ih =>
    rw [show aL ^ (m + 1) = -(aL ^ m * T 1 + aL ^ m * T (-1)) by rw [pow_succ, aL]; ring,
      lg_coeff_neg, lg_coeff_add, lg_coeff_mul_T, lg_coeff_mul_T,
      ih (by omega), ih (by omega)]; simp

private lemma coeff_aL_pow_self (k : ℕ) : (aL ^ k).coeff (k : ℤ) = (-1 : GaussInt) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, ← map_one LaurentPolynomial.C, lg_coeff_C, ite_eq_left rfl]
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
    · have hC : (Int.castRingHom LG) (p.coeff d) = LaurentPolynomial.C (p.coeff d : GaussInt) := by
        simp
      rw [hC, lg_coeff_C_mul, coeff_aL_pow_self]; ring
    · intro k hk hkd
      have hC : (Int.castRingHom LG) (p.coeff k) = LaurentPolynomial.C (p.coeff k : GaussInt) := by
        simp
      rw [hC, lg_coeff_C_mul, coeff_aL_pow_gt k (by have := Finset.mem_range.mp hk; omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  rw [hp, lg_coeff_zero] at hev
  have hcast : (p.coeff d : GaussInt) = 0 := by
    have h1 : (-1 : GaussInt) ^ d * ((-1 : GaussInt) ^ d * (p.coeff d : GaussInt)) = (p.coeff d : GaussInt) := by
      rw [← mul_assoc, ← mul_pow]; simp
    rw [← h1, ← hev, mul_zero]
  have hnat : ∀ k : ℕ, (k : GaussInt).re = (k : ℤ) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.cast_succ, GaussInt.add_re, ih]; simp
  have hint : ∀ z : ℤ, (z : GaussInt).re = z := fun z ↦ by
    cases z with
    | ofNat k => exact hnat k
    | negSucc k => rw [Int.cast_negSucc, GaussInt.neg_re, Nat.cast_succ, GaussInt.add_re, hnat]; simp; omega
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
    have h2c : ((2 : LG).coeff 0).re = 2 := by
      rw [show (2 : LG) = LaurentPolynomial.C (2 : GaussInt) by rw [map_ofNat], lg_coeff_C, ite_eq_left rfl]
      rfl
    rw [h2c, lg_coeff_zero, GaussInt.zero_re] at this; norm_num at this
  have hp0 : w.p.eval₂ (Int.castRingHom LG) aL = 0 :=
    (mul_eq_zero.mp (by linear_combination hw + hw2 : (2 : LG) * _ = 0)).resolve_left h2ne
  have hbne : bL ≠ 0 := fun h ↦ by
    have := congrArg (fun x : LG ↦ (x.coeff 1).im) h
    have hbc : (bL.coeff 1).im = -1 := by
      rw [bL, mul_sub, lg_coeff_sub, coeff_C_mul_T_gauss, coeff_C_mul_T_gauss,
        ite_eq_left rfl, ite_eq_right (by omega), sub_zero]; rfl
    rw [hbc, lg_coeff_zero, GaussInt.zero_im] at this; norm_num at this
  have hq0 : w.q.eval₂ (Int.castRingHom LG) aL = 0 :=
    (mul_eq_zero.mp (by linear_combination hw - hp0 : bL * _ = 0)).resolve_left hbne
  apply PythRing.ext
  · exact eval_aL_eq_zero hp0
  · exact eval_aL_eq_zero hq0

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
      · have hne : -j ≠ k := by omega
        simp [hjk, hne]
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_zCoeff, PowerSeries.coeff_map, hcoeff_psi, coeff_jtpSeries_coeff,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hd : triInt (-n) = d
  · rw [ite_eq_left hd, ite_eq_left hd.symm, mul_one, GaussInt.iPow_neg, Int.negOnePow_neg]
    have hsq : ((n.negOnePow : GaussInt) * (n.negOnePow : GaussInt)) = 1 := by
      rw [← Int.cast_mul]; norm_cast; simp
    calc ((n.negOnePow : GaussInt) * GaussInt.iPow n) * (n.negOnePow : GaussInt)
        = ((n.negOnePow : GaussInt) * (n.negOnePow : GaussInt)) * GaussInt.iPow n := by ring
      _ = GaussInt.iPow n := by rw [hsq, one_mul]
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
  have hcc_ne : (negSubst GaussInt (eulerProd GaussInt)).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, hcc_e]
  have hinv_map_e : PowerSeries.invOfUnit (eulerProd LG) 1 =
      PowerSeries.map LaurentPolynomial.C (PowerSeries.invOfUnit (eulerProd GaussInt) 1) := by
    rw [map_invOfUnit_of_eq_one LaurentPolynomial.C hcc_e, map_eulerProd]
  have hinv_map_ne : PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 =
      PowerSeries.map LaurentPolynomial.C (PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1) := by
    rw [map_invOfUnit_of_eq_one LaurentPolynomial.C hcc_ne]
    congr 1
    rw [show eulerProd LG = PowerSeries.map LaurentPolynomial.C (eulerProd GaussInt) from
      (map_eulerProd (f := LaurentPolynomial.C)).symm]
    exact PowerSeries.ext fun d ↦ by
      rw [PowerSeries.coeff_map, coeff_negSubst, coeff_negSubst, PowerSeries.coeff_map, map_mul,
        map_pow, map_neg, map_one]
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
        map_mul, negSubst_C, map_mul, map_mul]
      ring
    have hP := zCoeff_PhiSeries_rec n
    have hPn := congrArg (negSubst GaussInt) hP
    simp only [map_sub, map_mul, map_pow, negSubst_X] at hPn
    have hJneg : ∀ k : ℤ, negSubst GaussInt (zCoeff k j4Series) = zCoeff k j4Series := fun k ↦ by
      refine PowerSeries.ext fun d ↦ ?_
      rw [coeff_negSubst, coeff_zCoeff, coeff_j4Series]
      split_ifs with hc
      · have h2d : Even d := by
          have : (2 * ((k / 4) * (k / 4 - 1)) : ℤ) = d := by linarith [hc.2]
          exact ⟨((k / 4) * (k / 4 - 1)).toNat, by omega⟩
        rw [h2d.neg_one_pow, one_mul]
      · simp
    rw [hJneg, hJneg] at hPn
    have hE1 : PowerSeries.invOfUnit (eulerProd GaussInt) 1 * eulerProd GaussInt = 1 :=
      invOfUnit_mul_of_eq_one hcc_e
    have hE2 : PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
        negSubst GaussInt (eulerProd GaussInt) = 1 := invOfUnit_mul_of_eq_one hcc_ne
    have hR1 : (X : GaussInt⟦X⟧) ^ (n.toNat + 1) *
          (PowerSeries.invOfUnit (eulerProd GaussInt) 1 * zCoeff n PhiSeries) -
        X ^ ((-n).toNat + 1) *
          (PowerSeries.invOfUnit (eulerProd GaussInt) 1 * zCoeff (n + 1) PhiSeries) =
        X ^ (-n).toNat * (X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series) := by
      have hm := congrArg (fun f ↦ PowerSeries.invOfUnit (eulerProd GaussInt) 1 * f) hP
      calc _ = PowerSeries.invOfUnit (eulerProd GaussInt) 1 *
            (X ^ (n.toNat + 1) * zCoeff n PhiSeries - X ^ ((-n).toNat + 1) * zCoeff (n + 1) PhiSeries) := by ring
        _ = (PowerSeries.invOfUnit (eulerProd GaussInt) 1 * eulerProd GaussInt) *
            (X ^ (-n).toNat * (X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series)) := by rw [hm]; ring
        _ = _ := by rw [hE1, one_mul]
    have hR2 : (-X : GaussInt⟦X⟧) ^ (n.toNat + 1) *
          (PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
            negSubst GaussInt (zCoeff n PhiSeries)) -
        (-X) ^ ((-n).toNat + 1) *
          (PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
            negSubst GaussInt (zCoeff (n + 1) PhiSeries)) =
        (-X) ^ (-n).toNat * (-X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series) := by
      have hm := congrArg (fun f ↦ PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 * f) hPn
      calc _ = PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
            ((-X) ^ (n.toNat + 1) * negSubst GaussInt (zCoeff n PhiSeries) -
              (-X) ^ ((-n).toNat + 1) * negSubst GaussInt (zCoeff (n + 1) PhiSeries)) := by ring
        _ = (PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
              negSubst GaussInt (eulerProd GaussInt)) *
            ((-X) ^ (-n).toNat * (-X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series)) := by rw [hm]; ring
        _ = _ := by rw [hE2, one_mul]
    have hpow_neg : ∀ m : ℕ, (-X : GaussInt⟦X⟧) ^ m = PowerSeries.C ((-1 : GaussInt) ^ m) * X ^ m :=
      fun m ↦ by rw [show (-X : GaussInt⟦X⟧) = PowerSeries.C (-1 : GaussInt) * X by simp, mul_pow, ← map_pow]
    have hpar_pos : (-1 : GaussInt) ^ n.toNat = (n.negOnePow : GaussInt) * (-1 : GaussInt) ^ (-n).toNat := by
      have h1 : ((-1 : GaussInt) ^ n.toNat) = ((n.toNat : ℤ).negOnePow : GaussInt) :=
        (GaussInt.negOnePow_nat n.toNat).symm
      have h2 : ((-1 : GaussInt) ^ (-n).toNat) = (((-n).toNat : ℤ).negOnePow : GaussInt) :=
        (GaussInt.negOnePow_nat (-n).toNat).symm
      rw [h1, h2, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
        show (n.toNat : ℤ) = n + (-n).toNat by omega]
    have hR2' : PowerSeries.C ((n.negOnePow : GaussInt)) *
          (X ^ (n.toNat + 1) * (PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
            negSubst GaussInt (zCoeff n PhiSeries))) -
        X ^ ((-n).toNat + 1) * (PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
            negSubst GaussInt (zCoeff (n + 1) PhiSeries)) =
        X ^ (-n).toNat * (X * zCoeff (n + 3) j4Series + zCoeff (n + 5) j4Series) := by
      rw [hpow_neg, hpow_neg, hpow_neg] at hR2
      have hmul := congrArg (fun f ↦ PowerSeries.C (-((-1 : GaussInt) ^ (-n).toNat)) * f) hR2
      have hsq : (-1 : GaussInt) ^ (-n).toNat * (-1 : GaussInt) ^ (-n).toNat = 1 := by
        rw [← mul_pow]; simp
      have h1 : -((-1 : GaussInt) ^ (-n).toNat) * (-1 : GaussInt) ^ (n.toNat + 1) = (n.negOnePow : GaussInt) := by
        rw [pow_succ, hpar_pos]
        calc -((-1 : GaussInt) ^ (-n).toNat) * ((n.negOnePow : GaussInt) * (-1 : GaussInt) ^ (-n).toNat * -1)
            = (n.negOnePow : GaussInt) * ((-1 : GaussInt) ^ (-n).toNat * (-1 : GaussInt) ^ (-n).toNat) := by ring
          _ = _ := by rw [hsq, mul_one]
      have h2 : -((-1 : GaussInt) ^ (-n).toNat) * (-1 : GaussInt) ^ ((-n).toNat + 1) = 1 := by
        rw [pow_succ]
        calc -((-1 : GaussInt) ^ (-n).toNat) * ((-1 : GaussInt) ^ (-n).toNat * -1)
            = (-1 : GaussInt) ^ (-n).toNat * (-1 : GaussInt) ^ (-n).toNat := by ring
          _ = 1 := hsq
      have h3 : -((-1 : GaussInt) ^ (-n).toNat) * (-1 : GaussInt) ^ (-n).toNat = -1 := by
        rw [neg_mul, hsq]
      have hC1 : PowerSeries.C (-((-1 : GaussInt) ^ (-n).toNat)) *
          PowerSeries.C ((-1 : GaussInt) ^ (n.toNat + 1)) = PowerSeries.C (n.negOnePow : GaussInt) := by
        rw [← map_mul, h1]
      have hC2 : PowerSeries.C (-((-1 : GaussInt) ^ (-n).toNat)) *
          PowerSeries.C ((-1 : GaussInt) ^ ((-n).toNat + 1)) = 1 := by
        rw [← map_mul, h2, map_one]
      have hC3 : PowerSeries.C (-((-1 : GaussInt) ^ (-n).toNat)) *
          PowerSeries.C ((-1 : GaussInt) ^ (-n).toNat) = -1 := by
        rw [← map_mul, h3, map_neg, map_one]
      linear_combination hmul -
        (X ^ (n.toNat + 1) * (PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
          negSubst GaussInt (zCoeff n PhiSeries))) * hC1 +
        (X ^ ((-n).toNat + 1) * (PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
          negSubst GaussInt (zCoeff (n + 1) PhiSeries))) * hC2 +
        (X ^ (-n).toNat * (-X * zCoeff (n + 3) j4Series - zCoeff (n + 5) j4Series)) * hC3
    rw [hzH n, hzH (n + 1), GaussInt.iPow_add_one, Int.negOnePow_add, Int.negOnePow_one,
      Units.val_mul, Int.cast_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    set A1 := PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
      negSubst GaussInt (zCoeff n PhiSeries)
    set A2 := PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
      negSubst GaussInt (zCoeff (n + 1) PhiSeries)
    set B1 := PowerSeries.invOfUnit (eulerProd GaussInt) 1 * zCoeff n PhiSeries
    set B2 := PowerSeries.invOfUnit (eulerProd GaussInt) 1 * zCoeff (n + 1) PhiSeries
    have hj_zero : ∀ k : ℤ, ¬ 4 ∣ k → zCoeff k j4Series = 0 := fun k hk ↦
      PowerSeries.ext fun d ↦ by rw [coeff_zCoeff, coeff_j4Series, ite_eq_right (fun h ↦ hk h.1), map_zero]
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · have hz3 := hj_zero (n + 3) (by omega)
      have hz5 := hj_zero (n + 5) (by omega)
      have hnp : (n.negOnePow : GaussInt) = 1 := by
        obtain ⟨t, ht⟩ : ∃ t, n = 4 * t := ⟨n / 4, by omega⟩
        rw [ht, Int.negOnePow_even _ ⟨2 * t, by ring⟩]; simp
      have hip : GaussInt.iPow n = 1 := by unfold GaussInt.iPow; rw [hm]; rfl
      simp only [hz3, hz5, mul_zero, sub_zero, add_zero] at hR1 hR2'
      rw [hnp] at hR2' ⊢
      rw [map_one] at hR2'
      rw [hip]
      simp only [mul_one]
      have hm1 : PowerSeries.C (GaussInt.mk (-1) 1) + PowerSeries.C (GaussInt.mk 1 1) =
          PowerSeries.C (GaussInt.mk 0 2) := by rw [← map_add]; congr 1
      have hm2 : PowerSeries.C GaussInt.I * (PowerSeries.C (GaussInt.mk (-1) 1) +
          PowerSeries.C (GaussInt.mk 1 1 * (1 * -1))) = -PowerSeries.C (GaussInt.mk 0 2) := by
        rw [← map_add, ← map_mul, ← map_neg]; congr 1
      have hm3 : PowerSeries.C GaussInt.I * PowerSeries.C (GaussInt.mk 0 2 * GaussInt.I) =
          -PowerSeries.C (GaussInt.mk 0 2) := by
        rw [← map_mul, ← map_neg]; congr 1
      linear_combination PowerSeries.C (GaussInt.mk 0 2) * hR1 + PowerSeries.C (GaussInt.mk 0 2) * hR2' +
        (X ^ (n.toNat + 1) * A1) * hm1 + (X ^ ((-n).toNat + 1) * A2) * hm2 +
        (X ^ ((-n).toNat + 1) * B2) * hm3
    · have hz5 := hj_zero (n + 5) (by omega)
      have hnp : (n.negOnePow : GaussInt) = -1 := by
        obtain ⟨t, ht⟩ : ∃ t, n = 4 * t + 1 := ⟨n / 4, by omega⟩
        rw [ht, Int.negOnePow_odd _ ⟨2 * t, by ring⟩]; simp
      have hip : GaussInt.iPow n = GaussInt.I := by unfold GaussInt.iPow; rw [hm]; rfl
      simp only [hz5, sub_zero, add_zero] at hR1 hR2'
      rw [hnp] at hR2' ⊢
      rw [map_neg, map_one] at hR2'
      rw [hip]
      have hm1 : PowerSeries.C (GaussInt.mk (-1) 1) + PowerSeries.C (GaussInt.mk 1 1 * -1) =
          PowerSeries.C (GaussInt.mk (-2) 0) := by rw [← map_add]; congr 1
      have hm2 : PowerSeries.C GaussInt.I * (PowerSeries.C (GaussInt.mk (-1) 1) +
          PowerSeries.C (GaussInt.mk 1 1 * (-1 * -1))) = -PowerSeries.C (GaussInt.mk 2 0) := by
        rw [← map_add, ← map_mul, ← map_neg]; congr 1
      have hm3 : PowerSeries.C (GaussInt.mk 0 2 * GaussInt.I) = PowerSeries.C (GaussInt.mk (-2) 0) := by
        congr 1
      have hm4 : PowerSeries.C GaussInt.I * PowerSeries.C (GaussInt.mk 0 2 * (GaussInt.I * GaussInt.I)) =
          -PowerSeries.C (GaussInt.mk (-2) 0) := by
        rw [← map_mul, ← map_neg]; congr 1
      have hm5 : PowerSeries.C (GaussInt.mk (-2) 0) + PowerSeries.C (GaussInt.mk 2 0) = 0 := by
        rw [← map_add, show GaussInt.mk (-2) 0 + GaussInt.mk 2 0 = 0 by rfl, map_zero]
      linear_combination PowerSeries.C (GaussInt.mk (-2) 0) * hR1 + PowerSeries.C (GaussInt.mk 2 0) * hR2' +
        (X ^ (n.toNat + 1) * A1) * hm1 + (X ^ ((-n).toNat + 1) * A2) * hm2 +
        (X ^ (n.toNat + 1) * B1) * hm3 + (X ^ ((-n).toNat + 1) * B2) * hm4 +
        (X ^ (n.toNat + 1) * A1) * hm5 +
        (X ^ (-n).toNat * (X * zCoeff (n + 3) j4Series)) * hm5
    · have hz3 := hj_zero (n + 3) (by omega)
      have hz5 := hj_zero (n + 5) (by omega)
      have hnp : (n.negOnePow : GaussInt) = 1 := by
        obtain ⟨t, ht⟩ : ∃ t, n = 4 * t + 2 := ⟨n / 4, by omega⟩
        rw [ht, Int.negOnePow_even _ ⟨2 * t + 1, by ring⟩]; simp
      have hip : GaussInt.iPow n = -1 := by unfold GaussInt.iPow; rw [hm]; rfl
      simp only [hz3, hz5, mul_zero, sub_zero, add_zero] at hR1 hR2'
      rw [hnp] at hR2' ⊢
      rw [map_one] at hR2'
      rw [hip]
      have hm1 : PowerSeries.C (GaussInt.mk (-1) 1) + PowerSeries.C (GaussInt.mk 1 1 * 1) =
          PowerSeries.C (GaussInt.mk 0 2) := by rw [← map_add]; congr 1
      have hm2 : PowerSeries.C GaussInt.I * (PowerSeries.C (GaussInt.mk (-1) 1) +
          PowerSeries.C (GaussInt.mk 1 1 * (1 * -1))) = -PowerSeries.C (GaussInt.mk 0 2) := by
        rw [← map_add, ← map_mul, ← map_neg]; congr 1
      have hm3 : PowerSeries.C (GaussInt.mk 0 2 * -1) = -PowerSeries.C (GaussInt.mk 0 2) := by
        rw [← map_neg]; congr 1
      have hm4 : PowerSeries.C GaussInt.I * PowerSeries.C (GaussInt.mk 0 2 * (GaussInt.I * -1)) =
          PowerSeries.C (GaussInt.mk 0 2) := by
        rw [← map_mul]; congr 1
      linear_combination (-PowerSeries.C (GaussInt.mk 0 2)) * hR1 + PowerSeries.C (GaussInt.mk 0 2) * hR2' +
        (X ^ (n.toNat + 1) * A1) * hm1 + (X ^ ((-n).toNat + 1) * A2) * hm2 +
        (X ^ (n.toNat + 1) * B1) * hm3 + (X ^ ((-n).toNat + 1) * B2) * hm4
    · have hz3 := hj_zero (n + 3) (by omega)
      have hnp : (n.negOnePow : GaussInt) = -1 := by
        obtain ⟨t, ht⟩ : ∃ t, n = 4 * t + 3 := ⟨n / 4, by omega⟩
        rw [ht, Int.negOnePow_odd _ ⟨2 * t + 1, by ring⟩]; simp
      have hip : GaussInt.iPow n = -GaussInt.I := by unfold GaussInt.iPow; rw [hm]; rfl
      simp only [hz3, mul_zero, zero_sub, zero_add] at hR1 hR2'
      rw [hnp] at hR2' ⊢
      rw [map_neg, map_one] at hR2'
      rw [hip]
      have hm1 : PowerSeries.C (GaussInt.mk (-1) 1) + PowerSeries.C (GaussInt.mk 1 1 * -1) =
          PowerSeries.C (GaussInt.mk (-2) 0) := by rw [← map_add]; congr 1
      have hm2 : PowerSeries.C GaussInt.I * (PowerSeries.C (GaussInt.mk (-1) 1) +
          PowerSeries.C (GaussInt.mk 1 1 * (-1 * -1))) = -PowerSeries.C (GaussInt.mk 2 0) := by
        rw [← map_add, ← map_mul, ← map_neg]; congr 1
      have hm3 : PowerSeries.C (GaussInt.mk 0 2 * -GaussInt.I) = PowerSeries.C (GaussInt.mk 2 0) := by
        congr 1
      have hm4 : PowerSeries.C GaussInt.I * PowerSeries.C (GaussInt.mk 0 2 * (GaussInt.I * -GaussInt.I)) =
          -PowerSeries.C (GaussInt.mk 2 0) := by
        rw [← map_mul, ← map_neg]; congr 1
      have hm5 : PowerSeries.C (GaussInt.mk (-2) 0) + PowerSeries.C (GaussInt.mk 2 0) = 0 := by
        rw [← map_add, show GaussInt.mk (-2) 0 + GaussInt.mk 2 0 = 0 by rfl, map_zero]
      linear_combination PowerSeries.C (GaussInt.mk 2 0) * hR1 + PowerSeries.C (GaussInt.mk 2 0) * hR2' +
        (X ^ (n.toNat + 1) * A1) * hm1 + (X ^ ((-n).toNat + 1) * A2) * hm2 +
        (X ^ (n.toNat + 1) * B1) * hm3 + (X ^ ((-n).toNat + 1) * B2) * hm4 +
        (X ^ (n.toNat + 1) * A1) * hm5
  have hX_cancel : ∀ (k : ℕ) (f g : GaussInt⟦X⟧), X ^ k * f = X ^ k * g → f = g := fun k f g h ↦
    PowerSeries.ext fun d ↦ by
      have hc := congrArg (PowerSeries.coeff (k + d)) h; simpa [PowerSeries.coeff_X_pow_mul'] using hc
  apply zCoeff_ext
  intro n
  rw [zCoeff_map_C_mul, zCoeff_jNegIZSeries]
  induction n using Int.induction_on with
  | zero => simp [GaussInt.iPow_zero, triInt]
  | succ k ih =>
    have hr := hrec (k : ℤ)
    have h1 : (-(k : ℤ)).toNat + 1 = 1 := by omega
    have h2 : (k : ℤ).toNat + 1 = 1 + k := by omega
    rw [h1, h2, pow_add, pow_one, mul_assoc] at hr
    have hcan : X ^ k * zCoeff (k : ℤ) HSeries + PowerSeries.C GaussInt.I * zCoeff ((k : ℤ) + 1) HSeries = 0 := by
      apply hX_cancel 1; rw [pow_one, mul_zero]; linear_combination hr
    have hsol : zCoeff ((k : ℤ) + 1) HSeries = PowerSeries.C GaussInt.I * X ^ k * zCoeff (k : ℤ) HSeries := by
      have hm := congrArg (fun f ↦ PowerSeries.C GaussInt.I * f) hcan
      rw [mul_zero, mul_add, ← mul_assoc (PowerSeries.C GaussInt.I) (PowerSeries.C GaussInt.I),
        ← map_mul, GaussInt.I_mul_I, map_neg, map_one] at hm
      linear_combination -hm
    rw [hsol, ih, GaussInt.iPow_add_one, map_mul]
    have htri : triInt (-((k : ℤ) + 1)) = k + triInt (-(k : ℤ)) := by
      have h1 := two_mul_triInt (-((k : ℤ) + 1))
      have h2 := two_mul_triInt (-(k : ℤ))
      zify; linarith
    rw [htri, pow_add]; ring
  | pred k ih =>
    have hr := hrec (-(k : ℤ) - 1)
    have h1 : (-(k : ℤ) - 1).toNat + 1 = 1 := by omega
    have h2 : (-(-(k : ℤ) - 1)).toNat + 1 = 1 + (k + 1) := by omega
    rw [h1, h2, sub_add_cancel, pow_add, pow_one, mul_assoc] at hr
    have hcan : zCoeff (-(k : ℤ) - 1) HSeries +
        PowerSeries.C GaussInt.I * (X ^ (k + 1) * zCoeff (-(k : ℤ)) HSeries) = 0 := by
      apply hX_cancel 1; rw [pow_one, mul_zero]; linear_combination hr
    rw [show zCoeff (-(k : ℤ) - 1) HSeries =
        PowerSeries.C (-GaussInt.I) * X ^ (k + 1) * zCoeff (-(k : ℤ)) HSeries by
        rw [map_neg]; linear_combination hcan,
      ih, GaussInt.iPow_sub_one, map_mul]
    have htri : triInt (-(-(k : ℤ) - 1)) = k + 1 + triInt (-(-(k : ℤ))) := by
      have h1 := two_mul_triInt (-(-(k : ℤ) - 1))
      have h2 := two_mul_triInt (-(-(k : ℤ)))
      zify; linarith
    rw [htri, pow_add]; ring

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
      have hmap_exp : ∀ c : PythRing,
          PowerSeries.map pythToLaurent ((faProdInf c).expand 4 (by decide)) =
            (faProdInf (pythToLaurent c)).expand 4 (by decide) := fun c ↦ by
        rw [← map_faProdInf pythToLaurent c]
        refine PowerSeries.ext fun d ↦ ?_
        by_cases h4 : 4 ∣ d
        · obtain ⟨m, rfl⟩ := h4
          rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
        · rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ h4, map_zero,
            PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ h4]
      have hmap_neg : ∀ f : PythRing⟦X⟧,
          PowerSeries.map pythToLaurent (negSubst PythRing f) = negSubst LG (PowerSeries.map pythToLaurent f) := fun f ↦
        PowerSeries.ext fun d ↦ by simp [PowerSeries.coeff_map, coeff_negSubst]
      conv_lhs =>
        rw [map_mul (PowerSeries.map pythToLaurent), map_mul (PowerSeries.map pythToLaurent),
          map_sub (PowerSeries.map pythToLaurent), map_add (PowerSeries.map pythToLaurent),
          map_mul (PowerSeries.map pythToLaurent), map_mul (PowerSeries.map pythToLaurent),
          map_mul (PowerSeries.map pythToLaurent),
          PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C, map_ramanujanChi,
          hmap_exp, hmap_neg, hmap_neg, map_faMock, map_faMock, map_faMock]
      conv_rhs =>
        rw [map_mul (PowerSeries.map pythToLaurent), map_mul (PowerSeries.map pythToLaurent),
          map_ofNat, map_eulerProdPow, map_faProdInf]
      have hA : pythToLaurent PythRing.A = aL := PythRing.eval_A _ _ _
      have hB : pythToLaurent PythRing.B = bL := PythRing.eval_B _ _ _
      simp only [map_add pythToLaurent, map_sub pythToLaurent, map_neg pythToLaurent,
        map_mul pythToLaurent, map_pow pythToLaurent, map_ofNat pythToLaurent, hA, hB]
      exact hL
    have hev := congrArg (PowerSeries.map (PythRing.eval a b hab)) hP
    have hmap_exp : ∀ c : PythRing,
        PowerSeries.map (PythRing.eval a b hab) ((faProdInf c).expand 4 (by decide)) =
          (faProdInf (PythRing.eval a b hab c)).expand 4 (by decide) := fun c ↦ by
      rw [← map_faProdInf (PythRing.eval a b hab) c]
      refine PowerSeries.ext fun d ↦ ?_
      by_cases h4 : 4 ∣ d
      · obtain ⟨m, rfl⟩ := h4
        rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
      · rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ h4, map_zero,
          PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ h4]
    have hmap_neg : ∀ f : PythRing⟦X⟧,
        PowerSeries.map (PythRing.eval a b hab) (negSubst PythRing f) =
          negSubst R (PowerSeries.map (PythRing.eval a b hab) f) := fun f ↦
      PowerSeries.ext fun d ↦ by simp [PowerSeries.coeff_map, coeff_negSubst]
    conv_lhs at hev =>
      rw [map_mul (PowerSeries.map (PythRing.eval a b hab)), map_mul (PowerSeries.map (PythRing.eval a b hab)),
        map_sub (PowerSeries.map (PythRing.eval a b hab)), map_add (PowerSeries.map (PythRing.eval a b hab)),
        map_mul (PowerSeries.map (PythRing.eval a b hab)), map_mul (PowerSeries.map (PythRing.eval a b hab)),
        map_mul (PowerSeries.map (PythRing.eval a b hab)),
        PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C, map_ramanujanChi,
        hmap_exp, hmap_neg, hmap_neg, map_faMock, map_faMock, map_faMock]
    conv_rhs at hev =>
      rw [map_mul (PowerSeries.map (PythRing.eval a b hab)), map_mul (PowerSeries.map (PythRing.eval a b hab)),
        map_ofNat, map_eulerProdPow, map_faProdInf]
    simp only [map_add (PythRing.eval a b hab), map_sub (PythRing.eval a b hab),
      map_neg (PythRing.eval a b hab), map_mul (PythRing.eval a b hab),
      map_pow (PythRing.eval a b hab), map_ofNat (PythRing.eval a b hab),
      PythRing.eval_A, PythRing.eval_B] at hev
    exact hev
  have hT1 : (T 1 : LG) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hP4_neg : negSubst LG P4Series = P4Series := by
    refine PowerSeries.ext fun d ↦ ?_
    rw [coeff_negSubst]
    have h4 : P4Series = (eulerProd LG *
        qPochhammerInf (PowerSeries.C (T (-4)) * (X : LG⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T 4) * (X : LG⟦X⟧)) X).expand 4 (by decide) := by
      simp only [P4Series, eulerProdPow, eulerProd, map_mul,
        expand_qPochhammerInf (k := 4) (by decide) PowerSeries.constantCoeff_X,
        PowerSeries.expand_X, PowerSeries.expand_C]
    rw [h4]
    by_cases hd : 4 ∣ d
    · obtain ⟨m, rfl⟩ := hd
      have hev : Even (4 * m) := ⟨2 * m, by ring⟩
      rw [hev.neg_one_pow, one_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ hd, mul_zero]
  have hP4_scale : ∀ (c cInv : GaussInt) (hc : c * cInv = 1) (fn : ℤ → GaussInt),
      (∀ k, laurentHom c cInv hc 1 (T k) = LaurentPolynomial.C (fn k) * T k) →
      fn 4 = 1 → fn (-4) = 1 →
      PowerSeries.map (laurentHom c cInv hc 1) P4Series = P4Series := by
    intro c cInv hc fn hT h4 hm4
    simp only [P4Series, map_mul, map_eulerProdPow, map_qPochhammerInf, map_pow, PowerSeries.map_C,
      PowerSeries.map_X, hT 4, hT (-4), h4, hm4, map_one, one_mul]
  have hP4_fa : P4Series = eulerProdPow LG 4 * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide) := by
    have hab4 : aL ^ 2 * bL ^ 2 - 2 = -(T 4 + T (-4) : LG) := by
      have hI2 : LaurentPolynomial.C (-GaussInt.I) ^ 2 = (-1 : LG) := by
        rw [← map_pow, sq, neg_mul_neg, GaussInt.I_mul_I, map_neg, map_one]
      have hT4 : (T 1 : LG) ^ 4 = T 4 := by rw [LaurentPolynomial.T_pow]; rfl
      have hTm4 : (T (-1) : LG) ^ 4 = T (-4) := by rw [LaurentPolynomial.T_pow]; rfl
      unfold aL bL
      calc (-(T 1 + T (-1) : LG)) ^ 2 * (LaurentPolynomial.C (-GaussInt.I) * (T 1 - T (-1))) ^ 2 - 2
          = LaurentPolynomial.C (-GaussInt.I) ^ 2 *
              ((T 1 : LG) ^ 4 - 2 * (T 1 * T (-1)) ^ 2 + (T (-1)) ^ 4) - 2 := by ring
        _ = -(T 4 + T (-4) : LG) := by rw [hI2, hT1, hT4, hTm4]; ring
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
    have hcc_eL : (eulerProd LG).constantCoeff = 1 := constantCoeff_eulerProd LG
    have hcc_neL : (negSubst LG (eulerProd LG)).constantCoeff = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, hcc_eL]
    have hterm1 : PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 * negSubst LG PhiSeries =
        PowerSeries.C (T (-1) : LG) *
          (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) * P4Series *
          negSubst LG (faMock aL) := by
      unfold PhiSeries
      simp only [map_mul, map_add, map_one, negSubst_C, hP4_neg]
      calc PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 *
            (PowerSeries.C (T (-1) : LG) *
              (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) * P4Series *
              (negSubst LG (eulerProd LG) * negSubst LG (faMock aL)))
          = (PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 * negSubst LG (eulerProd LG)) *
              (PowerSeries.C (T (-1) : LG) *
                (1 + PowerSeries.C (T 1) + PowerSeries.C (T 2) + PowerSeries.C (T 3)) * P4Series *
                negSubst LG (faMock aL)) := by ring
        _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_neL, one_mul]
    have hterm2 : PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 *
        negSubst LG (PowerSeries.map (laurentHom (-1) (-1) (by ring) 1) PhiSeries) =
        -(PowerSeries.C (T (-1) : LG) *
          (1 - PowerSeries.C (T 1) + PowerSeries.C (T 2) - PowerSeries.C (T 3)) * P4Series *
          negSubst LG (faMock (-aL))) := by
      have hsc_a : laurentHom (-1) (-1) (by ring) 1 aL = -aL := by
        simp only [aL, map_neg, map_add, laurentHom_negOne_T]; norm_num; ring
      have hsc_P4 : PowerSeries.map (laurentHom (-1) (-1) (by ring) 1) P4Series = P4Series :=
        hP4_scale (-1) (-1) (by ring) (fun k ↦ (k.negOnePow : GaussInt)) laurentHom_negOne_T
          (by norm_num) (by norm_num)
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
        have hm1 : ((-1 : ℤ).negOnePow : GaussInt) = -1 := by
          rw [Int.negOnePow_odd _ ⟨-1, by ring⟩]; simp
        have h1 : ((1 : ℤ).negOnePow : GaussInt) = -1 := by
          rw [Int.negOnePow_odd _ ⟨0, by ring⟩]; simp
        have h2 : ((2 : ℤ).negOnePow : GaussInt) = 1 := by
          rw [Int.negOnePow_even _ ⟨1, by ring⟩]; simp
        have h3 : ((3 : ℤ).negOnePow : GaussInt) = -1 := by
          rw [Int.negOnePow_odd _ ⟨1, by ring⟩]; simp
        rw [hm1, h1, h2, h3]
        simp only [map_neg, map_one]; ring
      rw [hT_simp]
      calc PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 *
            (-(PowerSeries.C (T (-1) : LG) *
                (1 - PowerSeries.C (T 1) + PowerSeries.C (T 2) - PowerSeries.C (T 3))) * P4Series *
              (negSubst LG (eulerProd LG) * negSubst LG (faMock (-aL))))
          = -(PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 * negSubst LG (eulerProd LG)) *
              (PowerSeries.C (T (-1) : LG) *
                (1 - PowerSeries.C (T 1) + PowerSeries.C (T 2) - PowerSeries.C (T 3)) * P4Series *
                negSubst LG (faMock (-aL))) := by ring
        _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_neL]; ring
    have hterm3 : PowerSeries.invOfUnit (eulerProd LG) 1 *
        PowerSeries.map (laurentHom GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I 1) PhiSeries =
        PowerSeries.C (LaurentPolynomial.C (-GaussInt.I) * T (-1)) *
          (1 + PowerSeries.C (LaurentPolynomial.C GaussInt.I * T 1) - PowerSeries.C (T 2) -
            PowerSeries.C (LaurentPolynomial.C GaussInt.I * T 3)) * P4Series * faMock bL := by
      have hsc_a : laurentHom GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I 1 aL = bL := by
        simp only [aL, bL, map_neg, map_add, laurentHom_I_T, GaussInt.iPow_one, GaussInt.iPow_neg_one,
          mul_neg, mul_one, map_neg]; ring
      have hsc_P4 : PowerSeries.map (laurentHom GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I 1) P4Series =
          P4Series :=
        hP4_scale GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I GaussInt.iPow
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
        have hi2 : GaussInt.iPow 2 = -1 := rfl
        have hi3 : GaussInt.iPow 3 = -GaussInt.I := rfl
        rw [GaussInt.iPow_neg_one, GaussInt.iPow_one, hi2, hi3]
        simp only [one_mul, mul_neg, mul_one, map_neg, map_one]; ring
      rw [hT_simp]
      calc PowerSeries.invOfUnit (eulerProd LG) 1 *
            (PowerSeries.C (LaurentPolynomial.C (-GaussInt.I)) * PowerSeries.C (T (-1)) *
              (1 + PowerSeries.C (LaurentPolynomial.C GaussInt.I) * PowerSeries.C (T 1) - PowerSeries.C (T 2) -
                PowerSeries.C (LaurentPolynomial.C GaussInt.I) * PowerSeries.C (T 3)) * P4Series *
              (eulerProd LG * faMock bL))
          = (PowerSeries.invOfUnit (eulerProd LG) 1 * eulerProd LG) *
              (PowerSeries.C (LaurentPolynomial.C (-GaussInt.I)) * PowerSeries.C (T (-1)) *
                (1 + PowerSeries.C (LaurentPolynomial.C GaussInt.I) * PowerSeries.C (T 1) - PowerSeries.C (T 2) -
                  PowerSeries.C (LaurentPolynomial.C GaussInt.I) * PowerSeries.C (T 3)) * P4Series * faMock bL) := by ring
        _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_eL, one_mul]
    have hp1 : LaurentPolynomial.C (GaussInt.mk (-1) 1) * T (-1) * (1 + T 1 + T 2 + T 3) =
        LaurentPolynomial.C GaussInt.I * (1 + LaurentPolynomial.C GaussInt.I * T 1) * (bL - aL + 2) := by
      have h2 : (T 2 : LG) = T 1 ^ 2 := by rw [LaurentPolynomial.T_pow]; rfl
      have h3 : (T 3 : LG) = T 1 ^ 3 := by rw [LaurentPolynomial.T_pow]; rfl
      have hI2 : LaurentPolynomial.C GaussInt.I ^ 2 = (-1 : LG) := by
        rw [← map_pow, sq, GaussInt.I_mul_I, map_neg, map_one]
      have hfac : bL - aL + 2 = T (-1) * ((1 + LaurentPolynomial.C GaussInt.I) + 2 * T 1 +
          (1 - LaurentPolynomial.C GaussInt.I) * T 1 ^ 2) := by
        unfold aL bL; rw [map_neg]
        linear_combination (-(1 - LaurentPolynomial.C GaussInt.I) * T 1 - 2) * hT1
      have hm : LaurentPolynomial.C (GaussInt.mk (-1) 1) = (-1 : LG) + LaurentPolynomial.C GaussInt.I := by
        rw [show GaussInt.mk (-1) 1 = -1 + GaussInt.I by ext <;> simp, map_add, map_neg, map_one]
      rw [h2, h3, hm, hfac]
      linear_combination (-T (-1) * (1 + (1 + LaurentPolynomial.C GaussInt.I) * T 1 + T 1 ^ 2 +
        (1 - LaurentPolynomial.C GaussInt.I) * T 1 ^ 3)) * hI2
    have hp2 : -(LaurentPolynomial.C (GaussInt.mk 1 1) * T (-1) * (1 - T 1 + T 2 - T 3)) =
        LaurentPolynomial.C GaussInt.I * (1 + LaurentPolynomial.C GaussInt.I * T 1) * (bL + aL + 2) := by
      have h2 : (T 2 : LG) = T 1 ^ 2 := by rw [LaurentPolynomial.T_pow]; rfl
      have h3 : (T 3 : LG) = T 1 ^ 3 := by rw [LaurentPolynomial.T_pow]; rfl
      have hI2 : LaurentPolynomial.C GaussInt.I ^ 2 = (-1 : LG) := by
        rw [← map_pow, sq, GaussInt.I_mul_I, map_neg, map_one]
      have hfac : bL + aL + 2 = T (-1) * ((-1 + LaurentPolynomial.C GaussInt.I) + 2 * T 1 +
          (-1 - LaurentPolynomial.C GaussInt.I) * T 1 ^ 2) := by
        unfold aL bL; rw [map_neg]
        linear_combination ((1 + LaurentPolynomial.C GaussInt.I) * T 1 - 2) * hT1
      have hm : LaurentPolynomial.C (GaussInt.mk 1 1) = (1 : LG) + LaurentPolynomial.C GaussInt.I := by
        rw [show GaussInt.mk 1 1 = 1 + GaussInt.I by ext <;> simp, map_add, map_one]
      rw [h2, h3, hm, hfac]
      linear_combination (T (-1) * (-1 + (1 - LaurentPolynomial.C GaussInt.I) * T 1 - T 1 ^ 2 +
        (1 + LaurentPolynomial.C GaussInt.I) * T 1 ^ 3)) * hI2
    have hp3 : LaurentPolynomial.C (GaussInt.mk 0 2) * (LaurentPolynomial.C (-GaussInt.I) * T (-1)) *
        (1 + LaurentPolynomial.C GaussInt.I * T 1 - T 2 - LaurentPolynomial.C GaussInt.I * T 3) =
        -(LaurentPolynomial.C GaussInt.I * (1 + LaurentPolynomial.C GaussInt.I * T 1) * (2 * bL)) := by
      have h2 : (T 2 : LG) = T 1 ^ 2 := by rw [LaurentPolynomial.T_pow]; rfl
      have h3 : (T 3 : LG) = T 1 ^ 3 := by rw [LaurentPolynomial.T_pow]; rfl
      have hI2 : LaurentPolynomial.C GaussInt.I ^ 2 = (-1 : LG) := by
        rw [← map_pow, sq, GaussInt.I_mul_I, map_neg, map_one]
      have hfac : 2 * bL = T (-1) * (2 * LaurentPolynomial.C GaussInt.I * (1 - T 1 ^ 2)) := by
        unfold bL; rw [map_neg]
        linear_combination (2 * LaurentPolynomial.C GaussInt.I * T 1) * hT1
      have hm : LaurentPolynomial.C (GaussInt.mk 0 2) = 2 * LaurentPolynomial.C GaussInt.I := by
        rw [show GaussInt.mk 0 2 = (1 + 1) * GaussInt.I by ext <;> simp, map_mul, map_add, map_one]; ring
      rw [h2, h3, hm, hfac, map_neg]
      linear_combination (2 * T (-1) * (-1 - LaurentPolynomial.C GaussInt.I * T 1 + T 1 ^ 2 +
        LaurentPolynomial.C GaussInt.I * T 1 ^ 3) +
        2 * T (-1) * (1 - T 1 ^ 2) * (1 + LaurentPolynomial.C GaussInt.I * T 1)) * hI2
    have hH_re : HSeries =
        PowerSeries.C (LaurentPolynomial.C (GaussInt.mk (-1) 1)) *
          (PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 * negSubst LG PhiSeries) +
        PowerSeries.C (LaurentPolynomial.C (GaussInt.mk 1 1)) *
          (PowerSeries.invOfUnit (negSubst LG (eulerProd LG)) 1 *
            negSubst LG (PowerSeries.map (laurentHom (-1) (-1) (by ring) 1) PhiSeries)) +
        PowerSeries.C (LaurentPolynomial.C (GaussInt.mk 0 2)) *
          (PowerSeries.invOfUnit (eulerProd LG) 1 *
            PowerSeries.map (laurentHom GaussInt.I (-GaussInt.I) GaussInt.I_mul_neg_I 1) PhiSeries) := by
      unfold HSeries; ring
    rw [hH_re, hterm1, hterm2, hterm3]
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
        zCoeff 0 HSeries := by
      refine PowerSeries.ext fun d ↦ ?_; simp [PowerSeries.coeff_map, evalOne]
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
        refine PowerSeries.ext fun d ↦ ?_
        rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf (by simp : ((X : GaussInt⟦X⟧) ^ 2).constantCoeff = 0)
          (Nat.lt_succ_self d)]
        have hmul : (qPochhammerInf (PowerSeries.C GaussInt.I * (X : GaussInt⟦X⟧)) X *
            qPochhammerInf (PowerSeries.C (-GaussInt.I) * (X : GaussInt⟦X⟧)) X).coeff d =
            (qPochhammer (PowerSeries.C GaussInt.I * (X : GaussInt⟦X⟧)) X (d + 1) *
              qPochhammer (PowerSeries.C (-GaussInt.I) * (X : GaussInt⟦X⟧)) X (d + 1)).coeff d :=
          coeff_mul_eq_of_forall_coeff_eq
            (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)).symm)
            (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)).symm)
        rw [hmul]; congr 1
        unfold qPochhammer; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hI2 : PowerSeries.C GaussInt.I * PowerSeries.C (-GaussInt.I) = (1 : GaussInt⟦X⟧) := by
          rw [← map_mul, GaussInt.I_mul_neg_I, map_one]
        have hx : ((X : GaussInt⟦X⟧) * X ^ k) ^ 2 = X ^ 2 * (X ^ 2) ^ k := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
        calc (1 - PowerSeries.C GaussInt.I * X * X ^ k) * (1 - PowerSeries.C (-GaussInt.I) * X * X ^ k)
            = 1 + (PowerSeries.C GaussInt.I * PowerSeries.C (-GaussInt.I)) * ((X * X ^ k) ^ 2) := by
              rw [map_neg]; ring
          _ = 1 - -((X : GaussInt⟦X⟧) ^ 2) * (X ^ 2) ^ k := by rw [hI2, one_mul, hx]; ring
      rw [h1I]; calc eulerProd GaussInt * qPochhammerInf (PowerSeries.C GaussInt.I * X) X *
          (PowerSeries.C (GaussInt.mk 1 1) * qPochhammerInf (PowerSeries.C (-GaussInt.I) * X) X)
          = PowerSeries.C (GaussInt.mk 1 1) * eulerProd GaussInt *
              (qPochhammerInf (PowerSeries.C GaussInt.I * X) X *
                qPochhammerInf (PowerSeries.C (-GaussInt.I) * X) X) := by ring
        _ = _ := by rw [hpair]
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
        congr 2; unfold faProd qPochhammer
        rw [sq, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have h1 : (X : GaussInt⟦X⟧) ^ (2 * (k + 1)) = (X ^ (k + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
        have h2 : (X : GaussInt⟦X⟧) * X ^ k = X ^ (k + 1) := (pow_succ' _ _).symm
        rw [h1, h2, map_neg, map_ofNat]; ring
      have hev_neg : ∀ f : LG⟦X⟧,
          PowerSeries.map evalOne (negSubst LG f) = negSubst GaussInt (PowerSeries.map evalOne f) := fun f ↦
        PowerSeries.ext fun d ↦ by simp [PowerSeries.coeff_map, coeff_negSubst]
      have hev_a : evalOne aL = -2 := by
        simp only [aL, evalOne, map_neg, map_add, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]; ring
      have hev_b : evalOne bL = 0 := by
        simp only [bL, evalOne, map_mul, map_sub, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
          one_zpow, Units.val_one, sub_self, mul_zero]
      rw [hH_lhs, map_mul (PowerSeries.map evalOne), map_mul (PowerSeries.map evalOne),
        map_sub (PowerSeries.map evalOne), map_add (PowerSeries.map evalOne),
        map_mul (PowerSeries.map evalOne), map_mul (PowerSeries.map evalOne),
        map_mul (PowerSeries.map evalOne), PowerSeries.map_C,
        PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C, hev_P4, hev_neg, hev_neg,
        map_faMock, map_faMock, map_faMock, map_add evalOne, map_sub evalOne, map_add evalOne,
        map_add evalOne, map_neg evalOne, map_ofNat evalOne,
        hev_a, hev_b]
      have hcc_ne : (negSubst GaussInt (eulerProd GaussInt)).constantCoeff = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
          PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProd]
      have hneg_fa2 : negSubst GaussInt (faMock (-2 : GaussInt)) =
          PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 := by
        have hn := congrArg (negSubst GaussInt) hev_fa2
        rw [map_mul, map_one] at hn
        exact (isUnit_of_constantCoeff_eq_one hcc_ne).mul_left_cancel
          (hn.trans (mul_invOfUnit_of_eq_one hcc_ne).symm)
      rw [hneg_fa2]
      have hev_c1 : evalOne (LaurentPolynomial.C GaussInt.I * (1 + LaurentPolynomial.C GaussInt.I * T 1)) =
          GaussInt.mk (-1) 1 := by
        simp only [evalOne, map_mul, map_add, map_one, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
          RingHom.id_apply, one_zpow, Units.val_one, mul_one]; ext <;> simp
      have hmul4 : PowerSeries.C (GaussInt.mk (-1) 1) * (PowerSeries.C (0 - (-2 : GaussInt) + 2)) =
          PowerSeries.C (GaussInt.mk (-4) 4) := by
        rw [← map_mul]; congr 1
      have h02 : (0 : GaussInt) + (-2) + 2 = 0 := by ring
      have h2b : evalOne (2 * bL) = 0 := by rw [map_mul, map_ofNat, hev_b, mul_zero]
      rw [hev_c1, h02, h2b, map_zero, zero_mul, zero_mul, add_zero, sub_zero]
      calc PowerSeries.C (GaussInt.mk (-1) 1) * eulerProdPow GaussInt 4 ^ 3 *
            (PowerSeries.C (0 - -2 + 2) * PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1)
          = (PowerSeries.C (GaussInt.mk (-1) 1) * PowerSeries.C (0 - -2 + 2)) *
              PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
              eulerProdPow GaussInt 4 ^ 3 := by ring
        _ = _ := by rw [hmul4]
    rw [map_mul, hmap_C, hev_j, hev_H] at hev
    have hcc_ne : (negSubst GaussInt (eulerProd GaussInt)).constantCoeff = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProd]
    have hm := congrArg (fun f ↦ negSubst GaussInt (eulerProd GaussInt) * f) hev
    have hcan := mul_invOfUnit_of_eq_one hcc_ne
    have h1I_fac : GaussInt.mk (-4) 4 = GaussInt.mk 1 1 * GaussInt.mk 0 4 := by ext <;> simp
    have hnz : (PowerSeries.C (GaussInt.mk 1 1) : GaussInt⟦X⟧) ≠ 0 := fun h ↦ by
      have := congrArg (fun f ↦ (f.constantCoeff).re) h; simp at this
    have hmul_eq : PowerSeries.C (GaussInt.mk 1 1) *
        (zCoeff 0 HSeries * negSubst GaussInt (eulerProd GaussInt) *
          eulerProd GaussInt * qPochhammerInf (-((X : GaussInt⟦X⟧) ^ 2)) (X ^ 2)) =
        PowerSeries.C (GaussInt.mk 1 1) *
          (PowerSeries.C (GaussInt.mk 0 4) * eulerProdPow GaussInt 4 ^ 3) := by
      calc PowerSeries.C (GaussInt.mk 1 1) *
            (zCoeff 0 HSeries * negSubst GaussInt (eulerProd GaussInt) *
              eulerProd GaussInt * qPochhammerInf (-((X : GaussInt⟦X⟧) ^ 2)) (X ^ 2))
          = negSubst GaussInt (eulerProd GaussInt) *
              (zCoeff 0 HSeries * (PowerSeries.C (GaussInt.mk 1 1) * eulerProd GaussInt *
                qPochhammerInf (-((X : GaussInt⟦X⟧) ^ 2)) (X ^ 2))) := by ring
        _ = negSubst GaussInt (eulerProd GaussInt) *
              (PowerSeries.C (GaussInt.mk (-4) 4) *
                PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1 *
                eulerProdPow GaussInt 4 ^ 3) := by rw [← hm]
        _ = (negSubst GaussInt (eulerProd GaussInt) *
              PowerSeries.invOfUnit (negSubst GaussInt (eulerProd GaussInt)) 1) *
              (PowerSeries.C (GaussInt.mk 1 1 * GaussInt.mk 0 4) * eulerProdPow GaussInt 4 ^ 3) := by
            rw [← h1I_fac]; ring
        _ = _ := by rw [hcan, one_mul, map_mul]; ring
    exact mul_left_cancel₀ hnz hmul_eq
  have hj_fa : jNegIZSeries =
      PowerSeries.C (1 + LaurentPolynomial.C GaussInt.I * T 1) * eulerProd LG * faProdInf (-bL) := by
    have hnb : -bL = -(LaurentPolynomial.C GaussInt.I * T (-1) + LaurentPolynomial.C (-GaussInt.I) * T 1) := by
      unfold bL; rw [map_neg]; ring
    have hprod1 : (LaurentPolynomial.C GaussInt.I * T (-1) : LG) * (LaurentPolynomial.C (-GaussInt.I) * T 1) = 1 := by
      calc (LaurentPolynomial.C GaussInt.I * T (-1) : LG) * (LaurentPolynomial.C (-GaussInt.I) * T 1)
          = LaurentPolynomial.C (GaussInt.I * (-GaussInt.I)) * (T (-1) * T 1) := by rw [map_mul]; ring
        _ = 1 := by rw [GaussInt.I_mul_neg_I, map_one, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
    unfold jNegIZSeries
    rw [qPochhammerInf_shift (a := PowerSeries.C (LaurentPolynomial.C (-GaussInt.I) * T 1))
      PowerSeries.constantCoeff_X, hnb, faProdInf_eq_qPochhammerInf_mul hprod1]
    have h1p : (1 : LG⟦X⟧) - PowerSeries.C (LaurentPolynomial.C (-GaussInt.I) * T 1) =
        PowerSeries.C (1 + LaurentPolynomial.C GaussInt.I * T 1) := by
      simp only [map_add, map_one, map_mul, map_neg]; ring
    rw [h1p]; ring
  have hneg_eul : negSubst LG (eulerProd LG) * qPochhammerInf (-((X : LG⟦X⟧) ^ 2)) (X ^ 2) =
      ramanujanChi LG * eulerProdPow LG 4 := by
    have hsplit := congrArg (negSubst LG) (eulerProd_split_even_odd LG)
    rw [map_mul, negSubst_qPochhammerInf, negSubst_X, map_pow, negSubst_X, neg_sq,
      show qPochhammerInf (-X : LG⟦X⟧) (X ^ 2) = ramanujanChi LG from rfl] at hsplit
    have hne2 : negSubst LG (eulerProdPow LG 2) = eulerProdPow LG 2 := by
      rw [eulerProdPow, negSubst_qPochhammerInf, map_pow, negSubst_X, neg_sq]
    have h24 : eulerProdPow LG 2 * qPochhammerInf (-((X : LG⟦X⟧) ^ 2)) (X ^ 2) = eulerProdPow LG 4 := by
      refine PowerSeries.ext fun d ↦ ?_
      have h1 := coeff_qPochhammer_eq_coeff_qPochhammerInf (by simp : ((X : LG⟦X⟧) ^ 4).constantCoeff = 0)
        (a := (X : LG⟦X⟧) ^ 4) (Nat.lt_succ_self d)
      conv_rhs => rw [eulerProdPow, ← h1]
      have hmul : (eulerProdPow LG 2 * qPochhammerInf (-((X : LG⟦X⟧) ^ 2)) (X ^ 2)).coeff d =
          (qPochhammer ((X : LG⟦X⟧) ^ 2) (X ^ 2) (d + 1) *
            qPochhammer (-((X : LG⟦X⟧) ^ 2)) (X ^ 2) (d + 1)).coeff d :=
        coeff_mul_eq_of_forall_coeff_eq
          (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf (by simp) (by omega)).symm)
          (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf (by simp) (by omega)).symm)
      rw [hmul]; congr 1
      unfold qPochhammer; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hx : ((X : LG⟦X⟧) ^ 2 * (X ^ 2) ^ k) ^ 2 = X ^ 4 * (X ^ 4) ^ k := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          show 2 * 2 = 4 by rfl, show 2 * (k * 2) = 4 * k by ring]
      calc (1 - (X : LG⟦X⟧) ^ 2 * (X ^ 2) ^ k) * (1 - -((X : LG⟦X⟧) ^ 2) * (X ^ 2) ^ k)
          = 1 - ((X : LG⟦X⟧) ^ 2 * (X ^ 2) ^ k) ^ 2 := by ring
        _ = 1 - (X : LG⟦X⟧) ^ 4 * (X ^ 4) ^ k := by rw [hx]
    rw [hsplit, hne2, mul_assoc, h24]
  have hmain := HSeries_eq_smul_jNegIZ
  conv_lhs at hmain => rw [hH_lhs, hP4_fa]
  conv_rhs at hmain => rw [hj_fa]
  have hnz_1I : (PowerSeries.C (1 + LaurentPolynomial.C GaussInt.I * T 1) : LG⟦X⟧) ≠ 0 := fun h ↦ by
    have := congrArg (fun f ↦ ((f.constantCoeff).coeff 0).re) h
    have h0 : (((1 + LaurentPolynomial.C GaussInt.I * T 1 : LG).coeff 0)).re = 1 := by
      rw [lg_coeff_add, ← map_one LaurentPolynomial.C, lg_coeff_C, coeff_C_mul_T_gauss,
        ite_eq_left rfl, ite_eq_right (by omega), add_zero]; rfl
    rw [PowerSeries.constantCoeff_C, h0, PowerSeries.constantCoeff_zero] at this
    change (1 : ℤ) = ((0 : LG).coeff 0).re at this
    rw [lg_coeff_zero, GaussInt.zero_re] at this
    norm_num at this
  have hcan1 :
      PowerSeries.C (LaurentPolynomial.C GaussInt.I) *
        (eulerProdPow LG 4 * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide)) *
        (PowerSeries.C (bL - aL + 2) * negSubst LG (faMock aL) +
         PowerSeries.C (bL + aL + 2) * negSubst LG (faMock (-aL)) -
         PowerSeries.C (2 * bL) * faMock bL) =
      PowerSeries.map LaurentPolynomial.C (zCoeff 0 HSeries) * eulerProd LG * faProdInf (-bL) := by
    apply mul_left_cancel₀ hnz_1I
    calc PowerSeries.C (1 + LaurentPolynomial.C GaussInt.I * T 1) * _
        = PowerSeries.C (LaurentPolynomial.C GaussInt.I * (1 + LaurentPolynomial.C GaussInt.I * T 1)) *
            (eulerProdPow LG 4 * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide)) *
            (PowerSeries.C (bL - aL + 2) * negSubst LG (faMock aL) +
             PowerSeries.C (bL + aL + 2) * negSubst LG (faMock (-aL)) -
             PowerSeries.C (2 * bL) * faMock bL) := by
          rw [map_mul PowerSeries.C (LaurentPolynomial.C GaussInt.I)]; ring
      _ = PowerSeries.map LaurentPolynomial.C (zCoeff 0 HSeries) *
            (PowerSeries.C (1 + LaurentPolynomial.C GaussInt.I * T 1) * eulerProd LG * faProdInf (-bL)) := hmain
      _ = _ := by ring
  have hmul_ne := congrArg (fun f ↦ negSubst LG (eulerProd LG) *
      qPochhammerInf (-((X : LG⟦X⟧) ^ 2)) (X ^ 2) * f) hcan1
  have heval_L := congrArg (PowerSeries.map LaurentPolynomial.C) heval_h0
  simp only [map_mul, map_pow, map_eulerProd, map_eulerProdPow, map_qPochhammerInf, map_neg,
    PowerSeries.map_C, PowerSeries.map_X] at heval_L
  have hmap_ne_e : PowerSeries.map LaurentPolynomial.C (negSubst GaussInt (eulerProd GaussInt)) =
      negSubst LG (eulerProd LG) := by
    rw [show eulerProd LG = PowerSeries.map LaurentPolynomial.C (eulerProd GaussInt) from
      (map_eulerProd (f := LaurentPolynomial.C)).symm]
    exact PowerSeries.ext fun d ↦ by
      rw [PowerSeries.coeff_map, coeff_negSubst, coeff_negSubst, PowerSeries.coeff_map, map_mul,
        map_pow, map_neg, map_one]
  rw [hmap_ne_e] at heval_L
  have hI_eq : PowerSeries.C (LaurentPolynomial.C (GaussInt.mk 0 4)) =
      PowerSeries.C (LaurentPolynomial.C GaussInt.I) * (4 : LG⟦X⟧) := by
    rw [show GaussInt.mk 0 4 = GaussInt.I * (1 + 1 + 1 + 1) by ext <;> simp]
    simp only [map_mul, map_add, map_one]; ring
  have hfull :
      (PowerSeries.C (LaurentPolynomial.C GaussInt.I) * eulerProdPow LG 4 ^ 2) *
        (ramanujanChi LG * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide) *
          (PowerSeries.C (bL - aL + 2) * negSubst LG (faMock aL) +
           PowerSeries.C (bL + aL + 2) * negSubst LG (faMock (-aL)) -
           PowerSeries.C (2 * bL) * faMock bL)) =
      (PowerSeries.C (LaurentPolynomial.C GaussInt.I) * eulerProdPow LG 4 ^ 2) *
        (4 * eulerProdPow LG 4 * faProdInf (-bL)) := by
    calc (PowerSeries.C (LaurentPolynomial.C GaussInt.I) * eulerProdPow LG 4 ^ 2) * _
        = PowerSeries.C (LaurentPolynomial.C GaussInt.I) *
            (ramanujanChi LG * eulerProdPow LG 4) *
            (eulerProdPow LG 4 * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide)) *
            (PowerSeries.C (bL - aL + 2) * negSubst LG (faMock aL) +
             PowerSeries.C (bL + aL + 2) * negSubst LG (faMock (-aL)) -
             PowerSeries.C (2 * bL) * faMock bL) := by ring
      _ = negSubst LG (eulerProd LG) * qPochhammerInf (-((X : LG⟦X⟧) ^ 2)) (X ^ 2) *
            (PowerSeries.C (LaurentPolynomial.C GaussInt.I) *
              (eulerProdPow LG 4 * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide)) *
              (PowerSeries.C (bL - aL + 2) * negSubst LG (faMock aL) +
               PowerSeries.C (bL + aL + 2) * negSubst LG (faMock (-aL)) -
               PowerSeries.C (2 * bL) * faMock bL)) := by rw [← hneg_eul]; ring
      _ = (PowerSeries.map LaurentPolynomial.C (zCoeff 0 HSeries) *
            negSubst LG (eulerProd LG) * eulerProd LG *
            qPochhammerInf (-((X : LG⟦X⟧) ^ 2)) (X ^ 2)) * faProdInf (-bL) := by
          rw [hmul_ne]; ring
      _ = (PowerSeries.C (LaurentPolynomial.C (GaussInt.mk 0 4)) * eulerProdPow LG 4 ^ 3) *
            faProdInf (-bL) := by rw [heval_L]
      _ = _ := by rw [hI_eq]; ring
  have hnz_I : (PowerSeries.C (LaurentPolynomial.C GaussInt.I) : LG⟦X⟧) ≠ 0 := fun h ↦ by
    have := congrArg (fun f ↦ ((f.constantCoeff).coeff 0).im) h
    rw [PowerSeries.constantCoeff_C, lg_coeff_C, ite_eq_left rfl, PowerSeries.constantCoeff_zero,
      GaussInt.I_im] at this
    change (1 : ℤ) = ((0 : LG).coeff 0).im at this
    rw [lg_coeff_zero, GaussInt.zero_im] at this
    norm_num at this
  have hunit4 : IsUnit (eulerProdPow LG 4 ^ 2) :=
    (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp))).pow 2
  have hfull' : PowerSeries.C (LaurentPolynomial.C GaussInt.I) *
        (eulerProdPow LG 4 ^ 2 *
          (ramanujanChi LG * (faProdInf (aL ^ 2 * bL ^ 2 - 2)).expand 4 (by decide) *
            (PowerSeries.C (bL - aL + 2) * negSubst LG (faMock aL) +
             PowerSeries.C (bL + aL + 2) * negSubst LG (faMock (-aL)) -
             PowerSeries.C (2 * bL) * faMock bL))) =
      PowerSeries.C (LaurentPolynomial.C GaussInt.I) *
        (eulerProdPow LG 4 ^ 2 * (4 * eulerProdPow LG 4 * faProdInf (-bL))) := by
    calc _ = (PowerSeries.C (LaurentPolynomial.C GaussInt.I) * eulerProdPow LG 4 ^ 2) * _ := by ring
      _ = (PowerSeries.C (LaurentPolynomial.C GaussInt.I) * eulerProdPow LG 4 ^ 2) * _ := hfull
      _ = _ := by ring
  exact hunit4.mul_left_cancel (mul_left_cancel₀ hnz_I hfull')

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
    intro h; apply h2; have : (2 : K) * 2 = 0 := by linear_combination h
    exact (mul_self_eq_zero.mp this)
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
  calc PowerSeries.C (4 : K) * (ramanujanChi K * (faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide)) *
        (PowerSeries.C ((b - a + 2) / 4) * negSubst K (faMock a) +
         PowerSeries.C ((b + a + 2) / 4) * negSubst K (faMock (-a)) -
         PowerSeries.C (b / 2) * faMock b)
      = ramanujanChi K * (faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide) *
          ((PowerSeries.C (4 : K) * PowerSeries.C ((b - a + 2) / 4)) * negSubst K (faMock a) +
           (PowerSeries.C (4 : K) * PowerSeries.C ((b + a + 2) / 4)) * negSubst K (faMock (-a)) -
           (PowerSeries.C (4 : K) * PowerSeries.C (b / 2)) * faMock b) := by ring
    _ = 4 * eulerProdPow K 4 * faProdInf (-b) := by
        rw [hc1, hc2, hc3, fa_pyth_general_cleared hab]
    _ = PowerSeries.C (4 : K) * eulerProdPow K 4 * faProdInf (-b) *
          (ramanujanChi K * PowerSeries.invOfUnit (ramanujanChi K) 1) *
          ((faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide) *
            PowerSeries.invOfUnit ((faProdInf (a ^ 2 * b ^ 2 - 2)).expand 4 (by decide)) 1) := by
        rw [mul_invOfUnit_of_eq_one hcc1, mul_invOfUnit_of_eq_one hcc2, map_ofNat]; ring
    _ = _ := by ring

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
