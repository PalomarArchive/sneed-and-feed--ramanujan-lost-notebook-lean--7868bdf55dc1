/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra
public import LostNotebook.MockTheta.SixthOrder.HeineHom
public import LostNotebook.MockTheta.SixthOrder.LovejoyBailey

/-!
# Sixth-Order Relations `LN_p013_mt6_01` and `LN_p013_mt6_04` via Lovejoy (2009), Eq. (1.6)

Proves the master 1-parameter identity (for `s ∈ R` with `s² = 1`):
`(X; X)_∞ · X · ∑_{n ≥ 0} (-X)^n (X; X²)_n / (-s X; X)_n = (s X; X)_∞ · (X · ρ₆(-X) + s · ψ₆(X²))`,
via one call to `andrews_heine_A1_hom` and two calls to `andrews_heine_A3_hom`.
Specializing to `s = -1` (combined with `lovejoy_1_8`) yields **`LN_p013_mt6_01`**, and
specializing to `s = 1` yields `X · λ₆(X) = X · ρ₆(-X) + ψ₆(X²)`, which together with
`LN_p013_mt6_01` yields **`LN_p013_mt6_04`**.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

section LovejoyOdd

variable {R : Type*} [CommRing R]

lemma qPochhammer_even_odd_split (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer a q (2 * n) = qPochhammer a (q ^ 2) n * qPochhammer (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      qPochhammer_succ, qPochhammer_succ, ih, qPochhammer_succ, qPochhammer_succ, ← pow_mul]
    have h1 : a * q ^ (2 * n + 1) = a * q * q ^ (2 * n) := by rw [pow_succ]; ring
    rw [h1]; ring

lemma qPochhammerInf_even_odd_split {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q = qPochhammerInf a (q ^ 2) * qPochhammerInf (a * q) (q ^ 2) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  ext d
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := 2 * (d + 1)) (by omega),
    qPochhammer_even_odd_split]
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
    (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))

lemma qPochhammer_mod3_split (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer a q (3 * n) =
      qPochhammer a (q ^ 3) n * qPochhammer (a * q) (q ^ 3) n * qPochhammer (a * q ^ 2) (q ^ 3) n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring,
      qPochhammer_succ, qPochhammer_succ, qPochhammer_succ, ih,
      qPochhammer_succ, qPochhammer_succ, qPochhammer_succ, ← pow_mul]
    have h1 : a * q ^ (3 * n + 1) = a * q * q ^ (3 * n) := by rw [pow_succ]; ring
    have h2 : a * q ^ (3 * n + 1 + 1) = a * q ^ 2 * q ^ (3 * n) := by
      rw [pow_succ, pow_succ]; ring
    rw [h1, h2]; ring

lemma qPochhammerInf_mod3_split {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q =
      qPochhammerInf a (q ^ 3) * qPochhammerInf (a * q) (q ^ 3) * qPochhammerInf (a * q ^ 2) (q ^ 3) := by
  have hq3 : (q ^ 3).constantCoeff = 0 := by simp [hq]
  ext d
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := 3 * (d + 1)) (by omega),
    qPochhammer_mod3_split]
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun s hs ↦ coeff_mul_eq_of_forall_coeff_eq
      (fun t ht ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega))
      (fun t ht ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega)))
    (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega))

lemma qPochhammerHom_zero_left (c q : R⟦X⟧) (m : ℕ) :
    qPochhammerHom (0 : R⟦X⟧) c q m = (-c) ^ m * q ^ (m * (m - 1) / 2) := by
  induction m with
  | zero => simp [qPochhammerHom]
  | succ m ih =>
    rw [qPochhammerHom_succ, ih, zero_sub, pow_succ]
    have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      have h1 : 2 ∣ m * (m - 1) := by
        cases m with
        | zero => simp
        | succ k => rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
      have h2 : 2 ∣ (m + 1) * m := by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
      have e1 := Nat.mul_div_cancel' h1
      have e2 := Nat.mul_div_cancel' h2
      cases m with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel] at e1 ⊢; nlinarith
    rw [Nat.add_sub_cancel, htri, pow_add]; ring

lemma qPochhammerHom_zero_right (b q : R⟦X⟧) (m : ℕ) :
    qPochhammerHom b (0 : R⟦X⟧) q m = b ^ m := by
  induction m with
  | zero => simp [qPochhammerHom]
  | succ m ih => rw [qPochhammerHom_succ, ih, zero_mul, sub_zero, pow_succ]

lemma qPochhammerHom_mul_factor (t a q : R⟦X⟧) (n : ℕ) :
    qPochhammerHom t (t * a) q n = t ^ n * qPochhammer a q n := by
  induction n with
  | zero => simp [qPochhammerHom, qPochhammer]
  | succ n ih =>
    rw [qPochhammerHom_succ, qPochhammer_succ, ih, pow_succ]
    ring

lemma euler_odd_distinct (R : Type*) [CommRing R] :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X = 1 := by
  have h1 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) =
      qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X := by
    have h := (qPochhammerInf_sq_eq_mul_neg (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X).symm
    exact h
  have h2 : qPochhammerInf (X : R⟦X⟧) X =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) := by
    have h := qPochhammerInf_even_odd_split (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X
    rw [show (X : R⟦X⟧) * X = X ^ 2 by ring] at h; exact h
  have hcc : (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  calc qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
        (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X)
      = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2)) *
        qPochhammerInf (-X : R⟦X⟧) X := by ring
    _ = qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X := by rw [← h2]
    _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * 1 := by rw [← h1, mul_one]

private lemma qPochhammer_neg_X_even_split (n : ℕ) :
    qPochhammer (X : R⟦X⟧) (-X) (2 * n) =
      qPochhammer (X : R⟦X⟧) (X ^ 2) n * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n := by
  have h := qPochhammer_even_odd_split (X : R⟦X⟧) (-X) n
  have hsq : (-X : R⟦X⟧) ^ 2 = X ^ 2 := by ring
  have hmul : (X : R⟦X⟧) * (-X) = -(X ^ 2) := by ring
  rw [hsq, hmul] at h; exact h

/-- Even-part transformation in Lovejoy (1.6) via `andrews_heine_A3_hom` with
`(b, c, q, t, u) = (0, X, -X, X², -X³)`:
`(X; X)_∞ (-X²; X²)_∞ · ∑_{k ≥ 0} X^{2k} (-X; X²)_k / ((X; X)_{2k} (-X²; X²)_k) = (-X; X²)_∞ · ρ₆(-X)`. -/
private lemma lovejoy_1_6_even_part (R : Type*) [CommRing R] :
    qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) *
        psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * negSubst R (rho6 R) := by
  have hA3 := andrews_heine_A3_hom (b := (0 : R⟦X⟧)) (c := (X : R⟦X⟧)) (q := (-X : R⟦X⟧))
    (t := (X : R⟦X⟧) ^ 2) (u := -(X : R⟦X⟧) ^ 3)
    (by simp) PowerSeries.constantCoeff_X (by simp) (by simp) (by simp)
  have hnegX_sq : (-X : R⟦X⟧) ^ 2 = X ^ 2 := by ring
  rw [hnegX_sq, qPochhammerInf_zero_left] at hA3
  have hL_pref : qPochhammerInf (X : R⟦X⟧) (-X) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) =
      qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) := by
    have h1 := qPochhammerInf_even_odd_split (a := (X : R⟦X⟧)) (q := (-X : R⟦X⟧)) (by simp)
    rw [hnegX_sq, show (X : R⟦X⟧) * (-X) = -(X ^ 2) by ring] at h1
    have h2 := qPochhammerInf_even_odd_split (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧)) PowerSeries.constantCoeff_X
    rw [show (X : R⟦X⟧) * X = X ^ 2 by ring] at h2
    rw [h1, h2]; ring
  have hL_sum : psSum (fun n ↦ qPochhammerHom ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 3) (X ^ 2) n *
        qPochhammer (0 : R⟦X⟧) (-X) (2 * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n *
          qPochhammer (X : R⟦X⟧) (-X) (2 * n)) 1) =
      psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
        PowerSeries.invOfUnit
          (qPochhammer (X : R⟦X⟧) X (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by
    refine psSum_congr fun k ↦ ?_
    have hhom : qPochhammerHom ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 3) (X ^ 2) k =
        (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-X : R⟦X⟧) (X ^ 2) k := by
      have h := qPochhammerHom_mul_factor ((X : R⟦X⟧) ^ 2) (-X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) k
      rw [show (X : R⟦X⟧) ^ 2 * (-X) = -(X ^ 3) by ring, ← pow_mul] at h
      exact h
    have hden : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k * qPochhammer (X : R⟦X⟧) (-X) (2 * k) =
        qPochhammer (X : R⟦X⟧) X (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k := by
      rw [qPochhammer_neg_X_even_split, qPochhammer_even_odd_split (X : R⟦X⟧) X k,
        show (X : R⟦X⟧) * X = X ^ 2 by ring]; ring
    rw [hhom, qPochhammer_zero_left, mul_one, hden]
  have hR_shift : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
      (1 + X) * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2) := by
    have h := qPochhammerInf_shift (a := (-X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)
    rw [show (1 : R⟦X⟧) - (-X) = 1 + X by ring, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring] at h
    exact h
  have hR_sum : psSum (fun m ↦ qPochhammerHom (0 : R⟦X⟧) (X : R⟦X⟧) (-X) m *
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (-X) m *
          qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) m) 1) =
      (1 + X) * negSubst R (rho6 R) := by
    unfold rho6
    have hneg_ps : negSubst R (psSum fun n ↦ (X : R⟦X⟧) ^ triNat n * qPochhammer (-X : R⟦X⟧) X n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) =
        psSum fun n ↦ negSubst R ((X : R⟦X⟧) ^ triNat n * qPochhammer (-X : R⟦X⟧) X n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) := by
      ext d
      rw [coeff_negSubst, coeff_psSum, coeff_psSum, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (coeff_negSubst R _ d).symm
    have hord_neg_rho : ∀ n d, d < n →
        (negSubst R ((X : R⟦X⟧) ^ triNat n * qPochhammer (-X : R⟦X⟧) X n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1)).coeff d = 0 := by
      intro n d hd
      rw [coeff_negSubst,
        show (X : R⟦X⟧) ^ triNat n * qPochhammer (-X : R⟦X⟧) X n *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 =
          (qPochhammer (-X : R⟦X⟧) X n *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) * X ^ triNat n by ring,
        coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by have := two_mul_triNat n; nlinarith),
        mul_zero]
    rw [hneg_ps, ← psSum_mul_left _ hord_neg_rho]
    refine psSum_congr fun m ↦ ?_
    rw [qPochhammerHom_zero_left]
    have hneg_term : negSubst R ((X : R⟦X⟧) ^ triNat m * qPochhammer (-X : R⟦X⟧) X m *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1) =
        (-X : R⟦X⟧) ^ triNat m * qPochhammer (X : R⟦X⟧) (-X) m *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1)) 1 := by
      have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X _
      have hp1 : negSubst R (qPochhammer (-X : R⟦X⟧) X m) = qPochhammer (X : R⟦X⟧) (-X) m := by
        simp [qPochhammer, map_prod, negSubst_X, sub_eq_add_neg]
      have hp2 : negSubst R (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) =
          qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1) := by
        simp [qPochhammer, map_prod, negSubst_X, hnegX_sq]
      have hinv_neg : negSubst R (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1) =
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1)) 1 := by
        have hcc' : (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp) _
        apply (isUnit_of_constantCoeff_eq_one hcc').mul_left_cancel
        rw [← hp2, ← map_mul, mul_invOfUnit_of_eq_one hcc, map_one, hp2, mul_invOfUnit_of_eq_one hcc']
      rw [map_mul, map_mul, map_pow, negSubst_X, hp1, hinv_neg]
    rw [hneg_term]
    have hpoch_shift : qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1) =
        (1 + X) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) m := by
      rw [qPochhammer_succ', show (1 : R⟦X⟧) - (-X) = 1 + X by ring,
        show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring]
    have hsq_m : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m =
        qPochhammer (X : R⟦X⟧) (-X) m * qPochhammer (-X : R⟦X⟧) (-X) m := by
      have h := qPochhammer_sq_eq_mul_neg (a := (X : R⟦X⟧)) (q := (-X : R⟦X⟧)) m
      rw [hnegX_sq] at h; exact h.symm
    have htri_eq : m + m * (m - 1) / 2 = triNat m := by
      have h1 : 2 ∣ m * (m - 1) := by
        cases m with
        | zero => simp
        | succ k => rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
      have e1 := Nat.mul_div_cancel' h1
      have e2 := two_mul_triNat m
      cases m with
      | zero => simp [triNat]
      | succ k => rw [Nat.add_sub_cancel] at e1 ⊢; nlinarith
    have hcc_den : (qPochhammer (-X : R⟦X⟧) (-X) m *
        qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0)]
    apply (isUnit_of_constantCoeff_eq_one hcc_den).mul_right_cancel
    have hcc1 : (qPochhammer (-X : R⟦X⟧) (-X) m *
        qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) m).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp : (-(X : R⟦X⟧) ^ 3).constantCoeff = 0)]
    have hcc2 : (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) _
    have hcan1 := invOfUnit_mul_of_eq_one hcc1
    have hcan2 := invOfUnit_mul_of_eq_one hcc2
    calc (-X : R⟦X⟧) ^ m * (-X) ^ (m * (m - 1) / 2) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (-X) m *
            qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) m) 1 *
          (qPochhammer (-X : R⟦X⟧) (-X) m * qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1))
        = (-X : R⟦X⟧) ^ (m + m * (m - 1) / 2) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m * (1 + X) *
          (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (-X) m *
            qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) m) 1 *
            (qPochhammer (-X : R⟦X⟧) (-X) m * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) m)) := by
          rw [hpoch_shift, pow_add]; ring
      _ = (1 + X) * (-X : R⟦X⟧) ^ triNat m * qPochhammer (X : R⟦X⟧) (-X) m *
          qPochhammer (-X : R⟦X⟧) (-X) m := by rw [hcan1, mul_one, htri_eq, hsq_m]; ring
      _ = (1 + X) * ((-X : R⟦X⟧) ^ triNat m * qPochhammer (X : R⟦X⟧) (-X) m *
          (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1)) 1 *
            qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1))) *
          qPochhammer (-X : R⟦X⟧) (-X) m := by rw [hcan2, mul_one]; ring
      _ = _ := by ring
  rw [hL_pref, hL_sum, one_mul, hR_sum, ← mul_assoc, mul_comm (qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2)),
    ← hR_shift] at hA3
  exact hA3

/-- Odd-part transformation in Lovejoy (1.6) via `andrews_heine_A3_hom` with
`(b, c, q, t, u) = (X², -X⁴, X², 0, X⁶)`:
`(X; X)_∞ (-X³; X²)_∞ · X² · ∑_{k ≥ 0} X^{2k} (-X²; X²)_k / ((X; X)_{2k+1} (-X³; X²)_k)`
`= (-X²; X²)_∞ · ψ₆(X²)`. -/
private lemma lovejoy_1_6_odd_part (R : Type*) [CommRing R] :
    qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2) *
        (X ^ 2 * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (2 * k + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1)) =
      qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) * (psi6 R).expand 2 (by decide) := by
  have hA3 := andrews_heine_A3_hom (b := (X : R⟦X⟧) ^ 2) (c := -(X : R⟦X⟧) ^ 4)
    (q := (X : R⟦X⟧) ^ 2) (t := (0 : R⟦X⟧)) (u := (X : R⟦X⟧) ^ 6)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have hq2_sq : ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 := by ring
  rw [hq2_sq, qPochhammerInf_zero_left, mul_one] at hA3
  have hA3' := congrArg (fun f ↦ (X : R⟦X⟧) ^ 2 * f) hA3
  have hshift_m2 : qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) =
      (1 + X ^ 2) * qPochhammerInf (-(X : R⟦X⟧) ^ 4) (X ^ 2) := by
    have h := qPochhammerInf_shift (a := -(X : R⟦X⟧) ^ 2) (q := (X : R⟦X⟧) ^ 2) (by simp)
    rw [show (1 : R⟦X⟧) - -(X ^ 2) = 1 + X ^ 2 by ring,
      show (-(X : R⟦X⟧) ^ 2) * X ^ 2 = -(X ^ 4) by ring] at h
    exact h
  have hL_eq : (X : R⟦X⟧) ^ 2 * (qPochhammerInf (-(X : R⟦X⟧) ^ 4) (X ^ 2) *
      psSum (fun n ↦ qPochhammerHom (0 : R⟦X⟧) ((X : R⟦X⟧) ^ 6) (X ^ 4) n *
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n *
          qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n)) 1)) =
      qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) * (psi6 R).expand 2 (by decide) := by
    have hpsi_exp : (psi6 R).expand 2 (by decide) =
        psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (2 * ((n + 1) * (n + 1))) *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
          PowerSeries.invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)) 1 := by
      unfold psi6
      have hord : ∀ n d, d < n →
          ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1).coeff d = 0 := by
        intro n d hd
        rw [show (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
              qPochhammer (X : R⟦X⟧) (X ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1 =
            ((-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1) *
              X ^ ((n + 1) * (n + 1)) by ring]
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
      have hterm : ∀ n, ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1).expand 2 (by decide) =
          (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (2 * ((n + 1) * (n + 1))) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
            PowerSeries.invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)) 1 := fun n ↦ by
        have hcc : (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp) _
        have hexp_inv : (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1).expand 2 (by decide) =
            PowerSeries.invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)) 1 := by
          have hcc2 : (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)).constantCoeff = 1 :=
            constantCoeff_qPochhammer_eq_one (by simp) _
          apply (isUnit_of_constantCoeff_eq_one hcc2).mul_left_cancel
          have hpe : (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)).expand 2 (by decide) =
              qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1) := by
            simp [qPochhammer, map_prod, PowerSeries.expand_X]
          rw [← hpe, ← map_mul, mul_invOfUnit_of_eq_one hcc, map_one, hpe, mul_invOfUnit_of_eq_one hcc2]
        rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X,
          ← pow_mul, hexp_inv]
        congr 2
        simp only [qPochhammer, map_prod, map_sub, map_one, map_mul, map_pow, PowerSeries.expand_X, ← pow_mul]
        exact Finset.prod_congr rfl fun k _ ↦ by rw [show 2 * (2 * k) = 4 * k by ring]
      ext d
      by_cases h2 : 2 ∣ d
      · obtain ⟨k, rfl⟩ := h2
        rw [PowerSeries.coeff_expand_mul, coeff_psSum, coeff_psSum, map_sum, map_sum]
        symm
        refine (Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ 2 * k + 1)) ?_).symm.trans
          (Finset.sum_congr rfl fun n _ ↦ by rw [← hterm n, PowerSeries.coeff_expand_mul])
        intro n _ hnot
        rw [Finset.mem_range, not_lt] at hnot
        rw [← hterm n, PowerSeries.coeff_expand_mul]
        exact hord n k (by omega)
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, coeff_psSum, map_sum]; symm
        exact Finset.sum_eq_zero fun n _ ↦ by
          rw [← hterm n, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2]
    set S_L : R⟦X⟧ := psSum (fun n ↦ qPochhammerHom (0 : R⟦X⟧) ((X : R⟦X⟧) ^ 6) (X ^ 4) n *
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n *
          qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n)) 1)
    set S_R : R⟦X⟧ := psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (2 * ((n + 1) * (n + 1))) *
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)) 1
    rw [hshift_m2, hpsi_exp,
      show (X : R⟦X⟧) ^ 2 * (qPochhammerInf (-(X : R⟦X⟧) ^ 4) (X ^ 2) * S_L) =
        qPochhammerInf (-(X : R⟦X⟧) ^ 4) (X ^ 2) * (X ^ 2 * S_L) by ring,
      show (1 + (X : R⟦X⟧) ^ 2) * qPochhammerInf (-(X : R⟦X⟧) ^ 4) (X ^ 2) * S_R =
        qPochhammerInf (-(X : R⟦X⟧) ^ 4) (X ^ 2) * ((1 + X ^ 2) * S_R) by ring]
    congr 1; dsimp only [S_L, S_R]
    have hord_SL : ∀ n d, d < n →
        (qPochhammerHom (0 : R⟦X⟧) ((X : R⟦X⟧) ^ 6) (X ^ 4) n *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n *
            qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n)) 1).coeff d = 0 := by
      intro n d hd
      rw [qPochhammerHom_zero_left,
        show (-(X : R⟦X⟧) ^ 6) ^ n * ((X : R⟦X⟧) ^ 4) ^ (n * (n - 1) / 2) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n *
              qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n)) 1 =
          (((X : R⟦X⟧) ^ 4) ^ (n * (n - 1) / 2) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n *
              qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n)) 1) * (-(X ^ 6)) ^ n by ring]
      exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
    have hord_SR : ∀ n d, d < n →
        ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (2 * ((n + 1) * (n + 1))) *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
          PowerSeries.invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)) 1).coeff d = 0 := by
      intro n d hd
      rw [show (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (2 * ((n + 1) * (n + 1))) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
            PowerSeries.invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)) 1 =
          ((-1 : R⟦X⟧) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
            PowerSeries.invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)) 1) *
            X ^ (2 * ((n + 1) * (n + 1))) by ring]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
    rw [← psSum_mul_left _ hord_SL, ← psSum_mul_left _ hord_SR]
    refine psSum_congr fun n ↦ ?_
    rw [qPochhammerHom_zero_left]
    have hpoch_num : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n) =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n := by
      have h := qPochhammer_even_odd_split ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) n
      rw [hq2_sq, show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by ring] at h; exact h
    have hpoch_m2 : qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1) =
        (1 + X ^ 2) * qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n) := by
      rw [qPochhammer_succ', show (1 : R⟦X⟧) - -(X ^ 2) = 1 + X ^ 2 by ring,
        show (-(X : R⟦X⟧) ^ 2) * X ^ 2 = -(X ^ 4) by ring]
    have hexp : 2 + 6 * n + 4 * (n * (n - 1) / 2) = 2 * ((n + 1) * (n + 1)) := by
      have h1 : 2 ∣ n * (n - 1) := by
        cases n with
        | zero => simp
        | succ k => rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
      have e1 := Nat.mul_div_cancel' h1
      cases n with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel] at e1 ⊢; nlinarith
    have hcc_den : (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n *
        qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp : (-(X : R⟦X⟧) ^ 2).constantCoeff = 0)]
    apply (isUnit_of_constantCoeff_eq_one hcc_den).mul_right_cancel
    have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n *
        qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp : (-(X : R⟦X⟧) ^ 4).constantCoeff = 0)]
    have hcc2 : (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) _
    have hcan1 := invOfUnit_mul_of_eq_one hcc1
    have hcan2 := invOfUnit_mul_of_eq_one hcc2
    have hpow_neg : (-(X : R⟦X⟧) ^ 6) ^ n = (-1 : R⟦X⟧) ^ n * X ^ (6 * n) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    calc (X : R⟦X⟧) ^ 2 * ((-(X : R⟦X⟧) ^ 6) ^ n * ((X : R⟦X⟧) ^ 4) ^ (n * (n - 1) / 2) *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n *
            qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n)) 1) *
          (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1))
        = (-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2 * X ^ (6 * n) * X ^ (4 * (n * (n - 1) / 2))) *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n) * (1 + X ^ 2) *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n *
            qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n)) 1 *
            (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n * qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n))) := by
          rw [hpow_neg, ← pow_mul, hpoch_m2]; ring
      _ = (1 + X ^ 2) * ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (2 * ((n + 1) * (n + 1))) *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n := by
          rw [hcan1, mul_one, ← pow_add, ← pow_add, hexp, hpoch_num]; ring
      _ = (1 + X ^ 2) * ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (2 * ((n + 1) * (n + 1))) *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
          (PowerSeries.invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)) 1 *
            qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1))) *
          qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n := by rw [hcan2, mul_one]
      _ = _ := by ring
  -- Now simplify RHS of `hA3'` = `(X; X)_∞ (-X³; X²)_∞ * (X² * odd_sum)`
  have hR_pref : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
      (1 - X) = qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2) := by
    have hcc : (1 + (X : R⟦X⟧)).constantCoeff = 1 := by simp
    apply (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel
    have hshift24 : (1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
      have h := (qPochhammerInf_shift (a := (X : R⟦X⟧) ^ 2) (q := (X : R⟦X⟧) ^ 4) (by simp)).symm
      rw [show (X : R⟦X⟧) ^ 2 * X ^ 4 = X ^ 6 by ring] at h; exact h
    have hsq24 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) =
        qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) := by
      have h := (qPochhammerInf_sq_eq_mul_neg (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)).symm
      rw [hq2_sq] at h; exact h
    have hshift_m1 : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
        (1 + X) * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2) := by
      have h := qPochhammerInf_shift (a := (-X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)
      rw [show (1 : R⟦X⟧) - (-X) = 1 + X by ring, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring] at h
      exact h
    have heul : qPochhammerInf (X : R⟦X⟧) X =
        qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) := by
      have h := qPochhammerInf_even_odd_split (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X
      rw [show (X : R⟦X⟧) * X = X ^ 2 by ring] at h; exact h
    calc qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
          (1 - X) * (1 + X)
        = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
          ((1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4)) := by ring
      _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ((1 + X) * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2))) := by
          rw [hshift24, hsq24, hshift_m1]
      _ = _ := by rw [heul]; ring
  have hR_sum : psSum (fun m ↦ qPochhammerHom ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 4) (X ^ 2) m *
        qPochhammer (0 : R⟦X⟧) (X ^ 4) m *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) m) 1) =
      (1 - X) * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
        PowerSeries.invOfUnit
          (qPochhammer (X : R⟦X⟧) X (2 * k + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1) := by
    have hord_odd : ∀ n d, d < n →
        ((X : R⟦X⟧) ^ (2 * n) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (2 * n + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) n) 1).coeff d = 0 := by
      intro n d hd
      rw [show (X : R⟦X⟧) ^ (2 * n) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (2 * n + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) n) 1 =
          (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (2 * n + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) n) 1) *
            X ^ (2 * n) by ring]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
    rw [← psSum_mul_left _ hord_odd]
    refine psSum_congr fun k ↦ ?_
    rw [qPochhammer_zero_left, mul_one]
    have hhom : qPochhammerHom ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 4) (X ^ 2) k =
        (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k := by
      have h := qPochhammerHom_mul_factor ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) k
      rw [show (X : R⟦X⟧) ^ 2 * (-(X ^ 2)) = -(X ^ 4) by ring, ← pow_mul] at h; exact h
    have hden_eq : qPochhammer (X : R⟦X⟧) X (2 * k + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k =
        (1 - X) * (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) k) := by
      have hodd : qPochhammer (X : R⟦X⟧) X (2 * k + 1) =
          (1 - X) * qPochhammer ((X : R⟦X⟧) ^ 2) X (2 * k) := by
        rw [qPochhammer_succ', show (X : R⟦X⟧) * X = X ^ 2 by ring]
      have hsp := qPochhammer_even_odd_split ((X : R⟦X⟧) ^ 2) (X : R⟦X⟧) k
      rw [show (X : R⟦X⟧) ^ 2 * X = X ^ 3 by ring] at hsp
      have hsq3 : qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) k * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k =
          qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) k := by
        have h := qPochhammer_sq_eq_mul_neg (a := (X : R⟦X⟧) ^ 3) (q := (X : R⟦X⟧) ^ 2) k
        rw [show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring, hq2_sq] at h; exact h
      rw [hodd, hsp]
      calc (1 - X) * (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) k) *
            qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k
          = (1 - X) * (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
            (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) k * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k)) := by ring
        _ = _ := by rw [hsq3]
    have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
        qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) k).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 6).constantCoeff = 0)]
    have hcc2 : (qPochhammer (X : R⟦X⟧) X (2 * k + 1) *
        qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X,
        constantCoeff_qPochhammer_eq_one (by simp : (-(X : R⟦X⟧) ^ 3).constantCoeff = 0)]
    apply (isUnit_of_constantCoeff_eq_one hcc2).mul_right_cancel
    rw [hhom]
    calc (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
            qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) k) 1 *
          (qPochhammer (X : R⟦X⟧) X (2 * k + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k)
        = (1 - X) * ((X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k) *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
            qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) k) 1 *
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) k)) := by
          rw [hden_eq]; ring
      _ = (1 - X) * ((X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
          (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k + 1) *
            qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1 *
            (qPochhammer (X : R⟦X⟧) X (2 * k + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k))) := by
          rw [invOfUnit_mul_of_eq_one hcc1, invOfUnit_mul_of_eq_one hcc2]; ring
      _ = _ := by ring
  rw [hL_eq, hR_sum] at hA3'
  symm
  calc qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) * (psi6 R).expand 2 (by decide)
      = (X : R⟦X⟧) ^ 2 * (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
          ((1 - X) * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (2 * k + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1))) := hA3'
    _ = (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) * (1 - X)) *
          (X ^ 2 * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (2 * k + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1)) := by ring
    _ = _ := by rw [hR_pref]

/-- **Master Lovejoy (1.6) identity** at `x = q`, `a = s` (`s² = 1`) over any commutative ring `R`:
`(X; X)_∞ · X · ∑_{n ≥ 0} (-X)^n (X; X²)_n / (-s X; X)_n = (s X; X)_∞ · (X · ρ₆(-X) + s · ψ₆(X²))`. -/
theorem lovejoy_1_6_master (s : R) (hs : s ^ 2 = 1) :
    qPochhammerInf (X : R⟦X⟧) X * X *
        psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * X) X n) 1) =
      qPochhammerInf (PowerSeries.C s * X) X *
        (X * negSubst R (rho6 R) + PowerSeries.C s * (psi6 R).expand 2 (by decide)) := by
  have hs2 : PowerSeries.C s ^ 2 = (1 : R⟦X⟧) := by rw [← map_pow, hs, map_one]
  have hA1 := andrews_heine_A1_hom (b := PowerSeries.C s * (X : R⟦X⟧)) (c := (0 : R⟦X⟧))
    (q := (X : R⟦X⟧)) (t := (-X : R⟦X⟧)) (u := -(X : R⟦X⟧) ^ 2)
    (by simp) (by simp) PowerSeries.constantCoeff_X (by simp) (by simp)
  rw [qPochhammerInf_zero_left, one_mul,
    show (-X : R⟦X⟧) * X = -(X ^ 2) by ring,
    show (-(X : R⟦X⟧) ^ 2) * X = -(X ^ 3) by ring] at hA1
  -- Simplify LHS sum of `hA1`
  have hL_sum : psSum (fun n ↦ qPochhammerHom (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 2) (X ^ 2) n *
        qPochhammer (PowerSeries.C s * X) X n *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n *
          qPochhammer (0 : R⟦X⟧) X n) 1) =
      psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * X) X n) 1) := by
    refine psSum_congr fun n ↦ ?_
    rw [qPochhammer_zero_left, mul_one]
    have hhom : qPochhammerHom (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 2) (X ^ 2) n =
        (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n := by
      have h := qPochhammerHom_mul_factor (-X : R⟦X⟧) (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) n
      rw [show (-X : R⟦X⟧) * X = -(X ^ 2) by ring] at h; exact h
    have hsq_s : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n =
        qPochhammer (PowerSeries.C s * X) X n * qPochhammer (-PowerSeries.C s * X) X n := by
      have h := qPochhammer_sq_eq_mul_neg (a := PowerSeries.C s * (X : R⟦X⟧)) (q := (X : R⟦X⟧)) n
      rw [show (PowerSeries.C s * (X : R⟦X⟧)) ^ 2 = PowerSeries.C s ^ 2 * X ^ 2 by ring,
        hs2, one_mul, show -(PowerSeries.C s * (X : R⟦X⟧)) = -PowerSeries.C s * X by ring] at h
      exact h.symm
    have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) _
    have hcc2 : (qPochhammer (-PowerSeries.C s * X) X n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) _
    apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
    rw [hhom]
    calc (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n * qPochhammer (PowerSeries.C s * X) X n *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n
        = (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n * qPochhammer (PowerSeries.C s * X) X n := by
          rw [mul_assoc, invOfUnit_mul_of_eq_one hcc1, mul_one]
      _ = (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
          (PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * X) X n) 1 *
            qPochhammer (-PowerSeries.C s * X) X n) *
          qPochhammer (PowerSeries.C s * X) X n := by rw [invOfUnit_mul_of_eq_one hcc2, mul_one]
      _ = _ := by rw [hsq_s]; ring
  -- Simplify even and odd RHS sums of `hA1`
  have hEv_sum : psSum (fun k ↦ qPochhammerHom (PowerSeries.C s * X) (0 : R⟦X⟧) X (2 * k) *
        qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k) *
          qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k) *
          qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by
    refine psSum_congr fun k ↦ ?_
    rw [qPochhammerHom_zero_right, mul_pow, pow_mul, hs2, one_pow, one_mul]
  have hOd_sum : psSum (fun k ↦ qPochhammerHom (PowerSeries.C s * X) (0 : R⟦X⟧) X (2 * k + 1) *
        qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k + 1) *
          qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1) =
      PowerSeries.C s * X * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) *
        qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k + 1) *
          qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1) := by
    have hord_od : ∀ n d, d < n →
        ((X : R⟦X⟧) ^ (2 * n) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (2 * n + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) n) 1).coeff d = 0 := by
      intro n d hd
      rw [show (X : R⟦X⟧) ^ (2 * n) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (2 * n + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) n) 1 =
          (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (2 * n + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) n) 1) *
            X ^ (2 * n) by ring]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
    rw [← psSum_mul_left _ hord_od]
    refine psSum_congr fun k ↦ ?_
    rw [qPochhammerHom_zero_right, pow_succ, mul_pow, pow_mul, hs2, one_pow, one_mul]
    ring
  rw [hL_sum, hEv_sum, hOd_sum] at hA1
  -- Multiply `hA1` by `(X; X)_∞ * X` and substitute `lovejoy_1_6_even_part` and `lovejoy_1_6_odd_part`!
  have hA1' := congrArg (fun f ↦ qPochhammerInf (X : R⟦X⟧) X * X * f) hA1
  have hEv := lovejoy_1_6_even_part R
  have hOd := lovejoy_1_6_odd_part R
  have hcc_neg : (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
      qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammerInf_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0),
      constantCoeff_qPochhammerInf_eq_one (by simp : (-(X : R⟦X⟧) ^ 2).constantCoeff = 0)]
  apply (isUnit_of_constantCoeff_eq_one hcc_neg).mul_left_cancel
  calc (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2)) *
        (qPochhammerInf (X : R⟦X⟧) X * X *
          psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * X) X n) 1))
      = qPochhammerInf (X : R⟦X⟧) X * X *
          (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) *
            psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * X) X n) 1)) := by ring
    _ = qPochhammerInf (PowerSeries.C s * X) X * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) * X *
          (qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) *
            psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k) *
                qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) +
        qPochhammerInf (PowerSeries.C s * X) X * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
          PowerSeries.C s *
          (qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2) *
            (X ^ 2 * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k + 1) *
                qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1))) := by rw [hA1']; ring
    _ = (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2)) *
          (qPochhammerInf (PowerSeries.C s * X) X *
            (X * negSubst R (rho6 R) + PowerSeries.C s * (psi6 R).expand 2 (by decide))) := by
          rw [hEv, hOd]; ring

/-- Elementary theta product identity: `(X; X²)_∞ · ψ(X³) = f(-X, -X⁵)`. -/
private lemma chiNeg_mul_psi3_eq_fTheta_neg15 (R : Type*) [CommRing R] :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (ramanujanPsi R).expand 3 (by decide) =
      fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) := by
  have hpsi : ramanujanPsi R * qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) := by
    rw [mul_comm, ramanujanPsi_mul_qPochhammerInf R, eulerProdPow]
  have hpsi3 : (ramanujanPsi R).expand 3 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) =
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hpsi
    have he1 : (qPochhammerInf (X : R⟦X⟧) (X ^ 2)).expand 3 (by decide) =
        qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) := by
      rw [expand_qPochhammerInf' 3 (by decide) (by simp), PowerSeries.expand_X, map_pow, PowerSeries.expand_X, ← pow_mul]
    have he2 : (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2)).expand 3 (by decide) =
        qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6) := by
      rw [expand_qPochhammerInf' 3 (by decide) (by simp), map_pow, PowerSeries.expand_X, ← pow_mul]
    rw [map_mul, he1, he2] at h; exact h
  have hmod3 : qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 6) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 6) := by
    have h := qPochhammerInf_mod3_split (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)
    rw [show ((X : R⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring,
      show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring,
      show (X : R⟦X⟧) * (X ^ 2) ^ 2 = X ^ 5 by ring] at h
    exact h
  have hf15 : fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 6) * qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 6) *
        qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6) := by
    unfold fTheta
    rw [neg_neg, neg_neg, show (-X : R⟦X⟧) * -(X ^ 5) = X ^ 6 by ring]
  rw [hmod3, hf15]
  calc qPochhammerInf (X : R⟦X⟧) (X ^ 6) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 6) * (ramanujanPsi R).expand 3 (by decide)
      = qPochhammerInf (X : R⟦X⟧) (X ^ 6) * qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 6) *
        ((ramanujanPsi R).expand 3 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6)) := by ring
    _ = _ := by rw [hpsi3]

/-- Catalog ID: LN_p013_mt6_01 -/
theorem LN_p013_mt6_01 (R : Type*) [CommRing R] : LN_p013_mt6_01_statement R := by
  unfold LN_p013_mt6_01_statement
  -- Specialize `lovejoy_1_6_master` at `s = -1`
  have hM := lovejoy_1_6_master (R := R) (-1) (by ring)
  simp only [map_neg, map_one, neg_neg, one_mul, neg_one_mul] at hM
  -- Connect LHS sum to `lovejoy_1_8`: `ψ(q) · S = ψ(q³)`
  have h18 := lovejoy_1_8 R
  have hpsi : ramanujanPsi R * qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) := by
    rw [mul_comm, ramanujanPsi_mul_qPochhammerInf R, eulerProdPow]
  have hq2_sq : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) =
      qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X :=
    (qPochhammerInf_sq_eq_mul_neg (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X).symm
  set S : R⟦X⟧ := psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1)
  have hS_prod : qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X * S =
      fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) := by
    calc qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X * S
        = (ramanujanPsi R * qPochhammerInf (X : R⟦X⟧) (X ^ 2)) * S := by rw [hpsi, hq2_sq]
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (ramanujanPsi R * S) := by ring
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (ramanujanPsi R).expand 3 (by decide) := by rw [h18]
      _ = fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) := chiNeg_mul_psi3_eq_fTheta_neg15 R
  -- Combine `hM` and `hS_prod` using Euler's odd-distinct `(X; X²)_∞ * (-X; X)_∞ = 1`
  have heod := euler_odd_distinct R
  have hneg_id : X * negSubst R (rho6 R) - (psi6 R).expand 2 (by decide) =
      X * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5)) := by
    have hcc : (qPochhammerInf (-X : R⟦X⟧) X ^ 2).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammerInf_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0)]
    apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
    calc qPochhammerInf (-X : R⟦X⟧) X ^ 2 *
          (X * negSubst R (rho6 R) - (psi6 R).expand 2 (by decide))
        = qPochhammerInf (-X : R⟦X⟧) X *
          (qPochhammerInf (-X : R⟦X⟧) X *
            (X * negSubst R (rho6 R) + -(psi6 R).expand 2 (by decide))) := by ring
      _ = qPochhammerInf (-X : R⟦X⟧) X *
          (qPochhammerInf (X : R⟦X⟧) X * X *
            psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1)) := by rw [← hM]
      _ = X * (qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X *
            psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1)) := by ring
      _ = X * fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) := by rw [hS_prod]
      _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) ^ 2 *
          (X * fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5)) := by rw [heod, one_pow, one_mul]
      _ = _ := by ring
  -- Apply `negSubst R` (`X ↦ -X`) to `hneg_id`!
  have happly := congrArg (negSubst R) hneg_id
  have hexp2_neg : negSubst R ((psi6 R).expand 2 (by decide)) = (psi6 R).expand 2 (by decide) := by
    ext d
    by_cases h2 : 2 ∣ d
    · obtain ⟨k, rfl⟩ := h2
      rw [coeff_negSubst, PowerSeries.coeff_expand_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, mul_zero]
  have hchi_neg : negSubst R (qPochhammerInf (X : R⟦X⟧) (X ^ 2)) = ramanujanChi R := by
    rw [negSubst_qPochhammerInf, negSubst_X, map_pow, negSubst_X,
      show (-X : R⟦X⟧) ^ 2 = X ^ 2 by ring, ramanujanChi]
  have hf_neg : negSubst R (fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5)) = fTheta (X : R⟦X⟧) (X ^ 5) := by
    unfold fTheta
    rw [map_mul, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf, negSubst_qPochhammerInf]
    simp only [map_neg, map_mul, map_pow, negSubst_X, neg_neg]
    have he5 : (-X : R⟦X⟧) ^ 5 = -(X ^ 5) := by ring
    rw [he5, neg_neg]
  simp only [map_sub, map_mul, map_pow, negSubst_X, negSubst_negSubst, hexp2_neg, hchi_neg, hf_neg] at happly
  linear_combination -happly

/-- Exact relation `X · λ₆(X) = X · ρ₆(-X) + ψ₆(X²)` (from `lovejoy_1_6_master` at `s = 1`). -/
theorem X_mul_lambda6_eq (R : Type*) [CommRing R] :
    X * lambda6 R = X * negSubst R (rho6 R) + (psi6 R).expand 2 (by decide) := by
  have hM := lovejoy_1_6_master (R := R) 1 (by ring)
  simp only [map_one, one_mul, neg_one_mul] at hM
  have hlam : lambda6 R = psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) := by
    unfold lambda6
    refine psSum_congr fun n ↦ ?_
    rw [show (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ n = (-X) ^ n by rw [← mul_pow, neg_one_mul]]
  rw [← hlam, mul_assoc] at hM
  have hcc : (qPochhammerInf (X : R⟦X⟧) X).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X
  exact (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel hM

/-- Catalog ID: LN_p013_mt6_04 -/
theorem LN_p013_mt6_04 (R : Type*) [CommRing R] : LN_p013_mt6_04_statement R := by
  unfold LN_p013_mt6_04_statement
  have h01 := LN_p013_mt6_01 R
  unfold LN_p013_mt6_01_statement at h01
  have hlam := congrArg (negSubst R) (X_mul_lambda6_eq R)
  have hexp2_neg : negSubst R ((psi6 R).expand 2 (by decide)) = (psi6 R).expand 2 (by decide) := by
    ext d
    by_cases h2 : 2 ∣ d
    · obtain ⟨k, rfl⟩ := h2
      rw [coeff_negSubst, PowerSeries.coeff_expand_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, mul_zero]
  simp only [map_mul, map_add, negSubst_X, negSubst_negSubst, hexp2_neg] at hlam
  linear_combination h01 - hlam

end LovejoyOdd

end LostNotebook.MockTheta.SixthOrder
