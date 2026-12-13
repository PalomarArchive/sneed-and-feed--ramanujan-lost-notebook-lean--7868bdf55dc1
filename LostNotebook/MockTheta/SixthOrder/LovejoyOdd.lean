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

private lemma two_mul_choose2 (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  cases m with
  | zero => rfl
  | succ k => rw [Nat.add_sub_cancel, mul_comm (k + 1) k]; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

private lemma mul_invOfUnit_eq_of_cross {a b c d : R⟦X⟧}
    (hb : b.constantCoeff = 1) (hd : d.constantCoeff = 1) (h : a * d = c * b) :
    a * PowerSeries.invOfUnit b 1 = c * PowerSeries.invOfUnit d 1 := by
  apply (isUnit_of_constantCoeff_eq_one (by simp [hb, hd] : (b * d).constantCoeff = 1)).mul_right_cancel
  linear_combination h + (a * d) * invOfUnit_mul_of_eq_one hb - (c * b) * invOfUnit_mul_of_eq_one hd

private lemma negSubst_expand_two (f : R⟦X⟧) :
    negSubst R (f.expand 2 (by decide)) = f.expand 2 (by decide) := by
  ext d
  by_cases h2 : 2 ∣ d
  · obtain ⟨k, rfl⟩ := h2
    rw [coeff_negSubst, PowerSeries.coeff_expand_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, mul_zero]

private lemma coeff_X_pow_mul_eq_zero {a : R⟦X⟧} {k d : ℕ} (hd : d < k) :
    ((X : R⟦X⟧) ^ k * a).coeff d = 0 := by
  rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd

lemma qPochhammer_even_odd_split (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer a q (2 * n) = qPochhammer a (q ^ 2) n * qPochhammer (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, qPochhammer_succ, qPochhammer_succ, ih,
      qPochhammer_succ, qPochhammer_succ, ← pow_mul, show a * q ^ (2 * n + 1) = a * q * q ^ (2 * n) by rw [pow_succ]; ring]
    ring

lemma qPochhammerInf_even_odd_split {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q = qPochhammerInf a (q ^ 2) * qPochhammerInf (a * q) (q ^ 2) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  ext d
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := 2 * (d + 1)) (by omega), qPochhammer_even_odd_split]
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
    (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))

lemma qPochhammer_mod3_split (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer a q (3 * n) =
      qPochhammer a (q ^ 3) n * qPochhammer (a * q) (q ^ 3) n * qPochhammer (a * q ^ 2) (q ^ 3) n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, qPochhammer_succ, qPochhammer_succ,
      qPochhammer_succ, ih, qPochhammer_succ, qPochhammer_succ, qPochhammer_succ, ← pow_mul,
      show a * q ^ (3 * n + 1) = a * q * q ^ (3 * n) by rw [pow_succ]; ring,
      show a * q ^ (3 * n + 1 + 1) = a * q ^ 2 * q ^ (3 * n) by rw [pow_succ, pow_succ]; ring]
    ring

lemma qPochhammerInf_mod3_split {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q =
      qPochhammerInf a (q ^ 3) * qPochhammerInf (a * q) (q ^ 3) * qPochhammerInf (a * q ^ 2) (q ^ 3) := by
  have hq3 : (q ^ 3).constantCoeff = 0 := by simp [hq]
  ext d
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := 3 * (d + 1)) (by omega), qPochhammer_mod3_split]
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
    rw [qPochhammerHom_succ, ih, zero_sub, pow_succ, Nat.add_sub_cancel,
      show (m + 1) * m / 2 = m * (m - 1) / 2 + m by
        have e1 := two_mul_choose2 m; have e2 := two_mul_choose2 (m + 1)
        cases m with | zero => simp | succ k => rw [Nat.add_sub_cancel] at e1 e2 ⊢; nlinarith,
      pow_add]
    ring

lemma qPochhammerHom_zero_right (b q : R⟦X⟧) (m : ℕ) :
    qPochhammerHom b (0 : R⟦X⟧) q m = b ^ m := by
  induction m with
  | zero => simp [qPochhammerHom]
  | succ m ih => rw [qPochhammerHom_succ, ih, zero_mul, sub_zero, pow_succ]

lemma qPochhammerHom_mul_factor (t a q : R⟦X⟧) (n : ℕ) :
    qPochhammerHom t (t * a) q n = t ^ n * qPochhammer a q n := by
  induction n with
  | zero => simp [qPochhammerHom, qPochhammer]
  | succ n ih => rw [qPochhammerHom_succ, qPochhammer_succ, ih, pow_succ]; ring

lemma euler_odd_distinct (R : Type*) [CommRing R] :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X = 1 := by
  have h1 := (qPochhammerInf_sq_eq_mul_neg (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X).symm
  have h2 := qPochhammerInf_even_odd_split (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X
  rw [show (X : R⟦X⟧) * X = X ^ 2 by ring] at h2
  apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0))).mul_left_cancel
  linear_combination qPochhammerInf (-X : R⟦X⟧) X * h2.symm - h1

private lemma lovejoy_1_6_even_part (R : Type*) [CommRing R] :
    qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) *
        psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * negSubst R (rho6 R) := by
  have hnegX_sq : (-X : R⟦X⟧) ^ 2 = X ^ 2 := by ring
  have hA3 := andrews_heine_A3_hom (b := (0 : R⟦X⟧)) (c := (X : R⟦X⟧)) (q := (-X : R⟦X⟧))
    (t := (X : R⟦X⟧) ^ 2) (u := -(X : R⟦X⟧) ^ 3)
    (by simp) PowerSeries.constantCoeff_X (by simp) (by simp) (by simp)
  rw [hnegX_sq, qPochhammerInf_zero_left, one_mul] at hA3
  have hL_pref : qPochhammerInf (X : R⟦X⟧) (-X) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) =
      qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) := by
    have h1 := qPochhammerInf_even_odd_split (a := (X : R⟦X⟧)) (q := (-X : R⟦X⟧)) (by simp)
    have h2 := qPochhammerInf_even_odd_split (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧)) PowerSeries.constantCoeff_X
    rw [hnegX_sq, show (X : R⟦X⟧) * (-X) = -(X ^ 2) by ring] at h1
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
    have hhom := qPochhammerHom_mul_factor ((X : R⟦X⟧) ^ 2) (-X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) k
    rw [show (X : R⟦X⟧) ^ 2 * (-X) = -(X ^ 3) by ring, ← pow_mul] at hhom
    have hden : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k * qPochhammer (X : R⟦X⟧) (-X) (2 * k) =
        qPochhammer (X : R⟦X⟧) X (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k := by
      rw [qPochhammer_even_odd_split (X : R⟦X⟧) (-X) k, hnegX_sq, show (X : R⟦X⟧) * (-X) = -(X ^ 2) by ring,
        qPochhammer_even_odd_split (X : R⟦X⟧) X k, show (X : R⟦X⟧) * X = X ^ 2 by ring]; ring
    rw [hhom, qPochhammer_zero_left, mul_one, hden]
  have hR_shift : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
      (1 + X) * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2) := by
    have h := qPochhammerInf_shift (a := (-X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)
    rw [show (1 : R⟦X⟧) - (-X) = 1 + X by ring, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring] at h; exact h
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
      ext d; rw [coeff_negSubst, coeff_psSum, coeff_psSum, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (coeff_negSubst R _ d).symm
    rw [hneg_ps, ← psSum_mul_left _ (fun n d hd ↦ by
      rw [coeff_negSubst, mul_assoc, coeff_X_pow_mul_eq_zero (by have := two_mul_triNat n; nlinarith), mul_zero])]
    refine psSum_congr fun m ↦ ?_
    have hp1 : negSubst R (qPochhammer (-X : R⟦X⟧) X m) = qPochhammer (X : R⟦X⟧) (-X) m := by
      simp [qPochhammer, map_prod, negSubst_X, sub_eq_add_neg]
    have hp2 : negSubst R (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) =
        qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1) := by
      simp [qPochhammer, map_prod, negSubst_X, hnegX_sq]
    have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X _
    have hcc2 : (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) _
    have hinv_neg : negSubst R (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1) =
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1)) 1 :=
      (isUnit_of_constantCoeff_eq_one hcc2).mul_left_cancel <| by
        rw [← hp2, ← map_mul, mul_invOfUnit_of_eq_one hcc, map_one, hp2, mul_invOfUnit_of_eq_one hcc2]
    rw [qPochhammerHom_zero_left, map_mul, map_mul, map_pow, negSubst_X, hp1, hinv_neg, ← mul_assoc (1 + X)]
    refine mul_invOfUnit_eq_of_cross
      (by simp [constantCoeff_qPochhammer_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp : (-(X : R⟦X⟧) ^ 3).constantCoeff = 0)]) hcc2 ?_
    have hpoch_shift : qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1) =
        (1 + X) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) m := by
      rw [qPochhammer_succ', show (1 : R⟦X⟧) - (-X) = 1 + X by ring, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring]
    have hsq_m := (qPochhammer_sq_eq_mul_neg (a := (X : R⟦X⟧)) (q := (-X : R⟦X⟧)) m).symm
    rw [hnegX_sq] at hsq_m
    have htri_eq : m + m * (m - 1) / 2 = triNat m := by
      have e1 := two_mul_choose2 m; have e2 := two_mul_triNat m
      cases m with | zero => simp [triNat] | succ k => rw [Nat.add_sub_cancel] at e1 ⊢; nlinarith
    rw [hpoch_shift, hsq_m, ← htri_eq, pow_add]; ring
  rw [hL_pref, hL_sum, hR_sum, ← mul_assoc, mul_comm (qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2)), ← hR_shift] at hA3
  exact hA3

private lemma lovejoy_1_6_odd_part (R : Type*) [CommRing R] :
    qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2) *
        (X ^ 2 * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (2 * k + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1)) =
      qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) * (psi6 R).expand 2 (by decide) := by
  have hq2_sq : ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 := by ring
  have hA3 := andrews_heine_A3_hom (b := (X : R⟦X⟧) ^ 2) (c := -(X : R⟦X⟧) ^ 4)
    (q := (X : R⟦X⟧) ^ 2) (t := (0 : R⟦X⟧)) (u := (X : R⟦X⟧) ^ 6)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  rw [hq2_sq, qPochhammerInf_zero_left, mul_one] at hA3
  have hshift_m2 : qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) =
      (1 + X ^ 2) * qPochhammerInf (-(X : R⟦X⟧) ^ 4) (X ^ 2) := by
    have h := qPochhammerInf_shift (a := -(X : R⟦X⟧) ^ 2) (q := (X : R⟦X⟧) ^ 2) (by simp)
    rw [show (1 : R⟦X⟧) - -(X ^ 2) = 1 + X ^ 2 by ring, show (-(X : R⟦X⟧) ^ 2) * X ^ 2 = -(X ^ 4) by ring] at h; exact h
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
      have hterm : ∀ n, ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1).expand 2 (by decide) =
          (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (2 * ((n + 1) * (n + 1))) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
            PowerSeries.invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)) 1 := fun n ↦ by
        have hcc : (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp) _
        have hcc2 : (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp) _
        have hpe : (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)).expand 2 (by decide) =
            qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1) := by
          simp [qPochhammer, map_prod, PowerSeries.expand_X]
        have hexp_inv : (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1).expand 2 (by decide) =
            PowerSeries.invOfUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1)) 1 :=
          (isUnit_of_constantCoeff_eq_one hcc2).mul_left_cancel <| by
            rw [← hpe, ← map_mul, mul_invOfUnit_of_eq_one hcc, map_one, hpe, mul_invOfUnit_of_eq_one hcc2]
        rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X, ← pow_mul, hexp_inv]
        congr 2
        simp only [qPochhammer, map_prod, map_sub, map_one, map_mul, map_pow, PowerSeries.expand_X, ← pow_mul]
        exact Finset.prod_congr rfl fun k _ ↦ by rw [show 2 * (2 * k) = 4 * k by ring]
      ext d
      by_cases h2 : 2 ∣ d
      · obtain ⟨k, rfl⟩ := h2
        rw [PowerSeries.coeff_expand_mul, coeff_psSum, coeff_psSum, map_sum, map_sum]; symm
        refine (Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ 2 * k + 1)) fun n _ hnot ↦ ?_).symm.trans
          (Finset.sum_congr rfl fun n _ ↦ by rw [← hterm n, PowerSeries.coeff_expand_mul])
        rw [Finset.mem_range, not_lt] at hnot
        rw [← hterm n, PowerSeries.coeff_expand_mul, mul_comm ((-1 : R⟦X⟧) ^ n), mul_assoc, mul_assoc]
        exact coeff_X_pow_mul_eq_zero (by nlinarith)
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, coeff_psSum, map_sum]; symm
        exact Finset.sum_eq_zero fun n _ ↦ by rw [← hterm n, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2]
    rw [hshift_m2, hpsi_exp, mul_left_comm ((X : R⟦X⟧) ^ 2), mul_assoc (1 + (X : R⟦X⟧) ^ 2),
      mul_left_comm (1 + (X : R⟦X⟧) ^ 2)]
    congr 1
    rw [← psSum_mul_left _ (fun n d hd ↦ by
        rw [qPochhammerHom_zero_left, mul_assoc, mul_assoc]
        rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt (by simp) hd),
      ← psSum_mul_left _ (fun n d hd ↦ by
        rw [mul_comm ((-1 : R⟦X⟧) ^ n), mul_assoc, mul_assoc]
        exact coeff_X_pow_mul_eq_zero (by nlinarith))]
    refine psSum_congr fun n ↦ ?_
    rw [qPochhammerHom_zero_left, ← mul_assoc ((X : R⟦X⟧) ^ 2), ← mul_assoc ((X : R⟦X⟧) ^ 2),
      ← mul_assoc (1 + (X : R⟦X⟧) ^ 2), ← mul_assoc (1 + (X : R⟦X⟧) ^ 2), ← mul_assoc (1 + (X : R⟦X⟧) ^ 2)]
    refine mul_invOfUnit_eq_of_cross
      (by simp [constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp : (-(X : R⟦X⟧) ^ 4).constantCoeff = 0)])
      (constantCoeff_qPochhammer_eq_one (by simp) _) ?_
    have hpoch_num := qPochhammer_even_odd_split ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) n
    rw [hq2_sq, show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by ring] at hpoch_num
    have hpoch_m2 : qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n + 1) =
        (1 + X ^ 2) * qPochhammer (-(X : R⟦X⟧) ^ 4) (X ^ 2) (2 * n) := by
      rw [qPochhammer_succ', show (1 : R⟦X⟧) - -(X ^ 2) = 1 + X ^ 2 by ring,
        show (-(X : R⟦X⟧) ^ 2) * X ^ 2 = -(X ^ 4) by ring]
    have hexp : 2 + 6 * n + 4 * (n * (n - 1) / 2) = 2 * ((n + 1) * (n + 1)) := by
      have e1 := two_mul_choose2 n
      cases n with | zero => simp | succ k => rw [Nat.add_sub_cancel] at e1 ⊢; nlinarith
    rw [hpoch_num, hpoch_m2, show (-(X : R⟦X⟧) ^ 6) ^ n = (-1 : R⟦X⟧) ^ n * X ^ (6 * n) by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul], ← pow_mul, ← hexp, pow_add, pow_add]
    ring
  have hR_pref : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
      (1 - X) = qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2) := by
    apply (isUnit_of_constantCoeff_eq_one (by simp : (1 + (X : R⟦X⟧)).constantCoeff = 1)).mul_right_cancel
    have hshift24 : (1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
      have h := (qPochhammerInf_shift (a := (X : R⟦X⟧) ^ 2) (q := (X : R⟦X⟧) ^ 4) (by simp)).symm
      rw [show (X : R⟦X⟧) ^ 2 * X ^ 4 = X ^ 6 by ring] at h; exact h
    have hsq24 := (qPochhammerInf_sq_eq_mul_neg (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)).symm
    rw [hq2_sq] at hsq24
    have hshift_m1 : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
        (1 + X) * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 2) := by
      have h := qPochhammerInf_shift (a := (-X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)
      rw [show (1 : R⟦X⟧) - (-X) = 1 + X by ring, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring] at h; exact h
    have heul := qPochhammerInf_even_odd_split (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X
    rw [show (X : R⟦X⟧) * X = X ^ 2 by ring] at heul
    rw [heul]; linear_combination qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * (hshift24.trans hsq24) +
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf (X : R⟦X⟧) (X ^ 2) * hshift_m1
  have hR_sum : psSum (fun m ↦ qPochhammerHom ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 4) (X ^ 2) m *
        qPochhammer (0 : R⟦X⟧) (X ^ 4) m *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) m) 1) =
      (1 - X) * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
        PowerSeries.invOfUnit
          (qPochhammer (X : R⟦X⟧) X (2 * k + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1) := by
    rw [← psSum_mul_left _ (fun n d hd ↦ by rw [mul_assoc]; exact coeff_X_pow_mul_eq_zero (by omega))]
    refine psSum_congr fun k ↦ ?_
    have hhom := qPochhammerHom_mul_factor ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) k
    rw [show (X : R⟦X⟧) ^ 2 * (-(X ^ 2)) = -(X ^ 4) by ring, ← pow_mul] at hhom
    rw [qPochhammer_zero_left, mul_one, hhom, ← mul_assoc (1 - X), ← mul_assoc (1 - X)]
    refine mul_invOfUnit_eq_of_cross
      (by simp [constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 6).constantCoeff = 0)])
      (by simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X,
        constantCoeff_qPochhammer_eq_one (by simp : (-(X : R⟦X⟧) ^ 3).constantCoeff = 0)]) ?_
    have hodd : qPochhammer (X : R⟦X⟧) X (2 * k + 1) = (1 - X) * qPochhammer ((X : R⟦X⟧) ^ 2) X (2 * k) := by
      rw [qPochhammer_succ', show (X : R⟦X⟧) * X = X ^ 2 by ring]
    have hsp := qPochhammer_even_odd_split ((X : R⟦X⟧) ^ 2) (X : R⟦X⟧) k
    rw [show (X : R⟦X⟧) ^ 2 * X = X ^ 3 by ring] at hsp
    have hsq3 := qPochhammer_sq_eq_mul_neg (a := (X : R⟦X⟧) ^ 3) (q := (X : R⟦X⟧) ^ 2) k
    rw [show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring, hq2_sq] at hsq3
    rw [hodd, hsp, ← hsq3]; ring
  have hA3' := congrArg (fun f ↦ (X : R⟦X⟧) ^ 2 * f) hA3
  rw [hL_eq, hR_sum] at hA3'
  set S := psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k + 1) * qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1)
  linear_combination -hA3' + (X ^ 2 * S) * hR_pref.symm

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
    show (-X : R⟦X⟧) * X = -(X ^ 2) by ring, show (-(X : R⟦X⟧) ^ 2) * X = -(X ^ 3) by ring] at hA1
  have hL_sum : psSum (fun n ↦ qPochhammerHom (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 2) (X ^ 2) n *
        qPochhammer (PowerSeries.C s * X) X n *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n *
          qPochhammer (0 : R⟦X⟧) X n) 1) =
      psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * X) X n) 1) := by
    refine psSum_congr fun n ↦ ?_
    have hhom := qPochhammerHom_mul_factor (-X : R⟦X⟧) (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) n
    rw [show (-X : R⟦X⟧) * X = -(X ^ 2) by ring] at hhom
    rw [qPochhammer_zero_left, mul_one, hhom]
    refine mul_invOfUnit_eq_of_cross (constantCoeff_qPochhammer_eq_one (by simp) _)
      (constantCoeff_qPochhammer_eq_one (by simp) _) ?_
    have hsq_s := (qPochhammer_sq_eq_mul_neg (a := PowerSeries.C s * (X : R⟦X⟧)) (q := (X : R⟦X⟧)) n).symm
    rw [show (PowerSeries.C s * (X : R⟦X⟧)) ^ 2 = PowerSeries.C s ^ 2 * X ^ 2 by ring,
      hs2, one_mul, show -(PowerSeries.C s * (X : R⟦X⟧)) = -PowerSeries.C s * X by ring] at hsq_s
    rw [hsq_s]; ring
  have hEv_sum : psSum (fun k ↦ qPochhammerHom (PowerSeries.C s * X) (0 : R⟦X⟧) X (2 * k) *
        qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k) *
          qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k) *
          qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) :=
    psSum_congr fun k ↦ by rw [qPochhammerHom_zero_right, mul_pow, pow_mul, hs2, one_pow, one_mul]
  have hOd_sum : psSum (fun k ↦ qPochhammerHom (PowerSeries.C s * X) (0 : R⟦X⟧) X (2 * k + 1) *
        qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k + 1) *
          qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1) =
      PowerSeries.C s * X * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) *
        qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k + 1) *
          qPochhammer (-(X : R⟦X⟧) ^ 3) (X ^ 2) k) 1) := by
    rw [← psSum_mul_left _ (fun n d hd ↦ by rw [mul_assoc]; exact coeff_X_pow_mul_eq_zero (by omega))]
    exact psSum_congr fun k ↦ by
      rw [qPochhammerHom_zero_right, pow_succ, mul_pow, pow_mul, hs2, one_pow, one_mul]; ring
  rw [hL_sum, hEv_sum, hOd_sum] at hA1
  have hcc_neg : (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammerInf_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0),
      constantCoeff_qPochhammerInf_eq_one (by simp : (-(X : R⟦X⟧) ^ 2).constantCoeff = 0)]
  apply (isUnit_of_constantCoeff_eq_one hcc_neg).mul_left_cancel
  linear_combination qPochhammerInf (X : R⟦X⟧) X * X * hA1 +
    qPochhammerInf (PowerSeries.C s * X) X * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) * X * lovejoy_1_6_even_part R +
    qPochhammerInf (PowerSeries.C s * X) X * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * PowerSeries.C s * lovejoy_1_6_odd_part R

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
    rw [map_mul, expand_qPochhammerInf' 3 (by decide) (by simp),
      expand_qPochhammerInf' 3 (by decide) (by simp)] at h
    simpa [map_pow, PowerSeries.expand_X, ← pow_mul] using h
  have hmod3 := qPochhammerInf_mod3_split (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)
  rw [show ((X : R⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring, show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring,
    show (X : R⟦X⟧) * (X ^ 2) ^ 2 = X ^ 5 by ring] at hmod3
  unfold fTheta
  rw [neg_neg, neg_neg, show (-X : R⟦X⟧) * -(X ^ 5) = X ^ 6 by ring, hmod3, ← hpsi3]; ring

/-- Catalog ID: LN_p013_mt6_01 -/
theorem LN_p013_mt6_01 (R : Type*) [CommRing R] : LN_p013_mt6_01_statement R := by
  unfold LN_p013_mt6_01_statement
  have hM := lovejoy_1_6_master (R := R) (-1) (by ring)
  simp only [map_neg, map_one, neg_neg, one_mul, neg_one_mul] at hM
  have hpsi : ramanujanPsi R * qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) := by
    rw [mul_comm, ramanujanPsi_mul_qPochhammerInf R, eulerProdPow]
  have hq2_sq := (qPochhammerInf_sq_eq_mul_neg (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X).symm
  have hS_prod : qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X *
      psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1) =
      fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) := by
    rw [← hq2_sq, ← hpsi, mul_comm (ramanujanPsi R), mul_assoc, lovejoy_1_8 R, chiNeg_mul_psi3_eq_fTheta_neg15 R]
  have hneg_id : X * negSubst R (rho6 R) - (psi6 R).expand 2 (by decide) =
      X * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5)) := by
    apply (isUnit_of_constantCoeff_eq_one (by
      simp [constantCoeff_qPochhammerInf_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0)] :
      (qPochhammerInf (-X : R⟦X⟧) X ^ 2).constantCoeff = 1)).mul_left_cancel
    have heod2 : (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) ^ 2 = 1 := by
      rw [euler_odd_distinct R, one_pow]
    linear_combination -qPochhammerInf (-X : R⟦X⟧) X * hM + X * hS_prod -
      X * fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5) * heod2
  have happly := congrArg (negSubst R) hneg_id
  have hchi_neg : negSubst R (qPochhammerInf (X : R⟦X⟧) (X ^ 2)) = ramanujanChi R := by
    rw [negSubst_qPochhammerInf, negSubst_X, map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 2 = X ^ 2 by ring, ramanujanChi]
  have hf_neg : negSubst R (fTheta (-X : R⟦X⟧) (-(X : R⟦X⟧) ^ 5)) = fTheta (X : R⟦X⟧) (X ^ 5) := by
    unfold fTheta
    rw [map_mul, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf, negSubst_qPochhammerInf]
    simp only [map_neg, map_mul, map_pow, negSubst_X, neg_neg, show (-X : R⟦X⟧) ^ 5 = -(X ^ 5) by ring]
  simp only [map_sub, map_mul, map_pow, negSubst_X, negSubst_negSubst, negSubst_expand_two, hchi_neg, hf_neg] at happly
  linear_combination -happly

/-- Exact relation `X · λ₆(X) = X · ρ₆(-X) + ψ₆(X²)` (from `lovejoy_1_6_master` at `s = 1`). -/
theorem X_mul_lambda6_eq (R : Type*) [CommRing R] :
    X * lambda6 R = X * negSubst R (rho6 R) + (psi6 R).expand 2 (by decide) := by
  have hM := lovejoy_1_6_master (R := R) 1 (by ring)
  simp only [map_one, one_mul, neg_one_mul] at hM
  have hlam : lambda6 R = psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) :=
    psSum_congr fun n ↦ by rw [show (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ n = (-X) ^ n by rw [← mul_pow, neg_one_mul]]
  rw [← hlam, mul_assoc] at hM
  exact (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X)).mul_left_cancel hM

/-- Catalog ID: LN_p013_mt6_04 -/
theorem LN_p013_mt6_04 (R : Type*) [CommRing R] : LN_p013_mt6_04_statement R := by
  unfold LN_p013_mt6_04_statement
  have h01 := LN_p013_mt6_01 R; unfold LN_p013_mt6_01_statement at h01
  have hlam := congrArg (negSubst R) (X_mul_lambda6_eq R)
  simp only [map_mul, map_add, negSubst_X, negSubst_negSubst, negSubst_expand_two] at hlam
  linear_combination h01 - hlam

end LovejoyOdd

end LostNotebook.MockTheta.SixthOrder
