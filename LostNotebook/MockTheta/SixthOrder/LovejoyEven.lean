/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra
public import LostNotebook.MockTheta.SixthOrder.HeineHom
public import LostNotebook.MockTheta.SixthOrder.LovejoyBailey
public import LostNotebook.MockTheta.SixthOrder.LovejoyOdd
public import LostNotebook.MockTheta.SixthOrder.KroneckerPoly

/-!
# Sixth-Order Relations `LN_p013_mt6_02` and `LN_p013_mt6_03` via Lovejoy (2009), Eq. (1.5)

Proves the general two-parameter identity (for `q, T` with zero constant term and `s² = 1`):
`(q; q)_∞ · S₁₅(s; T, q) = (s q; q)_∞ · (φ₆(T; q²) - s (1 + T) σ₆(T; -q))`,
transfers it to `(Polynomial ℤ)⟦X⟧` via `kroneckerHom`, and evaluates at `T = 1` via
`PowerSeries.map (Polynomial.evalRingHom 1)`.
Specializing to `s = -1` (combined with `lovejoy_1_7`) yields **`LN_p013_mt6_02`**, and
specializing to `s = 1` yields `twoMu6(q) = φ₆(q²) - 2 σ₆(-q)`, which together with
`LN_p013_mt6_02` yields **`LN_p013_mt6_03`**.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

/-! ### Section 1: General Two-Parameter Lovejoy (1.5) Identity -/

section Lovejoy15General

variable {R : Type*} [CommRing R]

private lemma lovejoy_1_5_even_part {q T : R⟦X⟧}
    (hq : q.constantCoeff = 0) :
    qPochhammerInf (-(T * q ^ 2)) (q ^ 2) *
        psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (2 * (n * n)) * qPochhammer (q ^ 2) (q ^ 4) n *
          PowerSeries.invOfUnit (qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) 1) =
      qPochhammerInf q q * qPochhammerInf (-q) (q ^ 2) *
        psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-T) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hTq2 : (-(T * q ^ 2)).constantCoeff = 0 := by simp [hq]
  have hA3 := andrews_heine_A3_hom (b := q ^ 2) (c := -(T * q ^ 2)) (q := q ^ 2)
    (t := (0 : R⟦X⟧)) (u := q ^ 2) hq2 hTq2 hq2 (by simp) hq2
  have hq2_sq : (q ^ 2) ^ 2 = q ^ 4 := by ring
  rw [hq2_sq, qPochhammerInf_zero_left, mul_one] at hA3
  have hL : psSum (fun n ↦ qPochhammerHom (0 : R⟦X⟧) (q ^ 2) (q ^ 4) n * qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 4) (q ^ 4) n * qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) 1) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (2 * (n * n)) * qPochhammer (q ^ 2) (q ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) 1) := by
    refine psSum_congr fun n ↦ ?_
    rw [qPochhammerHom_zero_left]
    have hpoch : qPochhammer (q ^ 2) (q ^ 2) (2 * n) =
        qPochhammer (q ^ 2) (q ^ 4) n * qPochhammer (q ^ 4) (q ^ 4) n := by
      have h := qPochhammer_even_odd_split (q ^ 2) (q ^ 2) n
      rw [hq2_sq, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at h; exact h
    have hexp : 2 * n + 4 * (n * (n - 1) / 2) = 2 * (n * n) := by
      have h1 : 2 ∣ n * (n - 1) := by
        cases n with
        | zero => simp
        | succ k => rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
      have e1 := Nat.mul_div_cancel' h1
      cases n with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel] at e1 ⊢; nlinarith
    have hcc1 : (qPochhammer (q ^ 4) (q ^ 4) n * qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (q ^ 4).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one hTq2]
    have hcc2 : (qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hTq2 _
    apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
    have hneg : (-(q ^ 2)) ^ n = (-1 : R⟦X⟧) ^ n * q ^ (2 * n) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    calc (-(q ^ 2)) ^ n * (q ^ 4) ^ (n * (n - 1) / 2) * qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 4) (q ^ 4) n * qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) 1 *
          (qPochhammer (q ^ 4) (q ^ 4) n * qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n))
        = (-1 : R⟦X⟧) ^ n * (q ^ (2 * n) * q ^ (4 * (n * (n - 1) / 2))) *
          (qPochhammer (q ^ 2) (q ^ 4) n * qPochhammer (q ^ 4) (q ^ 4) n) := by
          rw [mul_assoc, invOfUnit_mul_of_eq_one hcc1, mul_one, hneg, ← pow_mul, hpoch]; ring
      _ = (-1 : R⟦X⟧) ^ n * q ^ (2 * (n * n)) * qPochhammer (q ^ 2) (q ^ 4) n *
          (PowerSeries.invOfUnit (qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) 1 *
            qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) *
          qPochhammer (q ^ 4) (q ^ 4) n := by
          rw [← pow_add, hexp, invOfUnit_mul_of_eq_one hcc2, mul_one]; ring
      _ = _ := by ring
  have hR_pref : qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 4) =
      qPochhammerInf q q * qPochhammerInf (-q) (q ^ 2) := by
    have h1 := (qPochhammerInf_sq_eq_mul_neg (a := q) hq2).symm
    rw [hq2_sq] at h1
    have h2 := qPochhammerInf_even_odd_split (a := q) hq
    rw [show q * q = q ^ 2 by ring] at h2
    rw [h1, h2]; ring
  have hR_sum : psSum (fun m ↦ qPochhammerHom (q ^ 2) (-(T * q ^ 2)) (q ^ 2) m * qPochhammer (0 : R⟦X⟧) (q ^ 4) m *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 4) m) 1) =
      psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-T) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k) 1) := by
    refine psSum_congr fun k ↦ ?_
    rw [qPochhammer_zero_left, mul_one]
    have hhom : qPochhammerHom (q ^ 2) (-(T * q ^ 2)) (q ^ 2) k =
        q ^ (2 * k) * qPochhammer (-T) (q ^ 2) k := by
      have h := qPochhammerHom_mul_factor (q ^ 2) (-T) (q ^ 2) k
      rw [show q ^ 2 * (-T) = -(T * q ^ 2) by ring, ← pow_mul] at h; exact h
    have hden : qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 4) k =
        qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k := by
      have h1 := (qPochhammer_sq_eq_mul_neg (a := q) (q := q ^ 2) k).symm
      rw [hq2_sq] at h1
      have h2 := qPochhammer_even_odd_split q q k
      rw [show q * q = q ^ 2 by ring] at h2
      rw [h1, h2]; ring
    rw [hhom, hden]
  rw [hL, hR_pref, hR_sum] at hA3
  exact hA3

private lemma lovejoy_1_5_odd_part {q T : R⟦X⟧}
    (hq : q.constantCoeff = 0) :
    qPochhammerInf q q * qPochhammerInf (-(q ^ 2)) (q ^ 2) *
        (q * psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1)) =
      -(qPochhammerInf (-(T * q)) (q ^ 2) *
        psSum (fun m ↦ (-q) ^ ((m + 1) * (m + 2) / 2) * qPochhammer q (-q) m *
          PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1)) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hTq3 : (-(T * q ^ 3)).constantCoeff = 0 := by simp [hq]
  have hnegq_sq : (-q) ^ 2 = q ^ 2 := by ring
  have hA3 := andrews_heine_A3_hom (b := (0 : R⟦X⟧)) (c := -(q ^ 2)) (q := -q)
    (t := q ^ 2) (u := -(T * q ^ 3)) (by simp) (by simp [hq]) (by simp [hq]) hq2 hTq3
  rw [hnegq_sq, qPochhammerInf_zero_left, one_mul] at hA3
  have hA3' := congrArg (fun f ↦ q * f) hA3
  have hL_pref : qPochhammerInf (-(q ^ 2)) (-q) * qPochhammerInf (q ^ 2) (q ^ 2) * (1 - q) =
      qPochhammerInf q q * qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
    have h1 := qPochhammerInf_even_odd_split (a := -(q ^ 2)) (q := -q) (by simp [hq])
    rw [hnegq_sq, show -(q ^ 2) * (-q) = q ^ 3 by ring] at h1
    have hshift : (1 - q) * qPochhammerInf (q ^ 3) (q ^ 2) = qPochhammerInf q (q ^ 2) := by
      have h := (qPochhammerInf_shift (a := q) hq2).symm
      rw [show q * q ^ 2 = q ^ 3 by ring] at h; exact h
    have h2 := qPochhammerInf_even_odd_split (a := q) hq
    rw [show q * q = q ^ 2 by ring] at h2
    calc qPochhammerInf (-(q ^ 2)) (-q) * qPochhammerInf (q ^ 2) (q ^ 2) * (1 - q)
        = ((1 - q) * qPochhammerInf (q ^ 3) (q ^ 2)) * qPochhammerInf (q ^ 2) (q ^ 2) *
          qPochhammerInf (-(q ^ 2)) (q ^ 2) := by rw [h1]; ring
      _ = _ := by rw [hshift, h2]
  have hL_sum : psSum (fun n ↦ qPochhammerHom (q ^ 2) (-(T * q ^ 3)) (q ^ 2) n *
        qPochhammer (0 : R⟦X⟧) (-q) (2 * n) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-(q ^ 2)) (-q) (2 * n)) 1) =
      (1 - q) * psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1) := by
    have hord : ∀ n d, d < n →
        (q ^ (2 * n) * qPochhammer (-(T * q)) (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) n) 1).coeff d = 0 := by
      intro n d hd
      rw [show q ^ (2 * n) * qPochhammer (-(T * q)) (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) n) 1 =
          (qPochhammer (-(T * q)) (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer q q (2 * n + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) n) 1) *
            q ^ (2 * n) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
    rw [← psSum_mul_left _ hord]
    refine psSum_congr fun k ↦ ?_
    rw [qPochhammer_zero_left, mul_one]
    have hhom : qPochhammerHom (q ^ 2) (-(T * q ^ 3)) (q ^ 2) k =
        q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k := by
      have h := qPochhammerHom_mul_factor (q ^ 2) (-(T * q)) (q ^ 2) k
      rw [show q ^ 2 * (-(T * q)) = -(T * q ^ 3) by ring, ← pow_mul] at h; exact h
    have hden : qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k =
        (1 - q) * (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-(q ^ 2)) (-q) (2 * k)) := by
      have hodd : qPochhammer q q (2 * k + 1) = (1 - q) * qPochhammer (q ^ 2) q (2 * k) := by
        rw [qPochhammer_succ', show q * q = q ^ 2 by ring]
      have h1 := qPochhammer_even_odd_split (q ^ 2) q k
      rw [show q ^ 2 * q = q ^ 3 by ring] at h1
      have h2 := qPochhammer_even_odd_split (-(q ^ 2)) (-q) k
      rw [hnegq_sq, show -(q ^ 2) * (-q) = q ^ 3 by ring] at h2
      rw [hodd, h1, h2]; ring
    have hcc1 : (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-(q ^ 2)) (-q) (2 * k)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq2,
        constantCoeff_qPochhammer_eq_one (by simp [hq] : (-(q ^ 2)).constantCoeff = 0)]
    have hcc2 : (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq,
        constantCoeff_qPochhammer_eq_one (by simp [hq] : (-(q ^ 2)).constantCoeff = 0)]
    apply (isUnit_of_constantCoeff_eq_one hcc2).mul_right_cancel
    rw [hhom]
    calc q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-(q ^ 2)) (-q) (2 * k)) 1 *
          (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k)
        = (1 - q) * (q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k) *
          (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-(q ^ 2)) (-q) (2 * k)) 1 *
            (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-(q ^ 2)) (-q) (2 * k))) := by rw [hden]; ring
      _ = (1 - q) * (q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
          (PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1 *
            (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k))) := by
          rw [invOfUnit_mul_of_eq_one hcc1, invOfUnit_mul_of_eq_one hcc2]; ring
      _ = _ := by ring
  have hshift_Tq : qPochhammerInf (-(T * q)) (q ^ 2) =
      (1 + T * q) * qPochhammerInf (-(T * q ^ 3)) (q ^ 2) := by
    have h := qPochhammerInf_shift (a := -(T * q)) hq2
    rw [show (1 : R⟦X⟧) - -(T * q) = 1 + T * q by ring,
      show -(T * q) * q ^ 2 = -(T * q ^ 3) by ring] at h; exact h
  have hR_sum : q * psSum (fun m ↦ qPochhammerHom (0 : R⟦X⟧) (-(q ^ 2)) (-q) m *
        qPochhammer (q ^ 2) (q ^ 2) m *
        PowerSeries.invOfUnit (qPochhammer (-q) (-q) m * qPochhammer (-(T * q ^ 3)) (q ^ 2) m) 1) =
      -((1 + T * q) * psSum (fun m ↦ (-q) ^ ((m + 1) * (m + 2) / 2) * qPochhammer q (-q) m *
        PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1)) := by
    have hord1 : ∀ m d, d < m →
        (qPochhammerHom (0 : R⟦X⟧) (-(q ^ 2)) (-q) m * qPochhammer (q ^ 2) (q ^ 2) m *
          PowerSeries.invOfUnit (qPochhammer (-q) (-q) m * qPochhammer (-(T * q ^ 3)) (q ^ 2) m) 1).coeff d = 0 := by
      intro m d hd
      rw [qPochhammerHom_zero_left, neg_neg,
        show (q ^ 2) ^ m * (-q) ^ (m * (m - 1) / 2) * qPochhammer (q ^ 2) (q ^ 2) m *
            PowerSeries.invOfUnit (qPochhammer (-q) (-q) m * qPochhammer (-(T * q ^ 3)) (q ^ 2) m) 1 =
          ((-q) ^ (m * (m - 1) / 2) * qPochhammer (q ^ 2) (q ^ 2) m *
            PowerSeries.invOfUnit (qPochhammer (-q) (-q) m * qPochhammer (-(T * q ^ 3)) (q ^ 2) m) 1) *
            (q ^ 2) ^ m by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq2 hd
    have hord2 : ∀ m d, d < m →
        ((-q) ^ ((m + 1) * (m + 2) / 2) * qPochhammer q (-q) m *
          PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1).coeff d = 0 := by
      intro m d hd
      have htri : m < (m + 1) * (m + 2) / 2 := by
        have h2 : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
        have e := Nat.mul_div_cancel' h2; nlinarith
      rw [show (-q) ^ ((m + 1) * (m + 2) / 2) * qPochhammer q (-q) m *
            PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1 =
          (qPochhammer q (-q) m *
            PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1) *
            (-q) ^ ((m + 1) * (m + 2) / 2) by ring]
      exact coeff_mul_pow_eq_zero_of_lt (by simp [hq]) (by omega)
    rw [← psSum_mul_left _ hord1, ← neg_mul (1 + T * q), ← psSum_mul_left _ hord2]
    refine psSum_congr fun m ↦ ?_
    rw [qPochhammerHom_zero_left, neg_neg]
    have hpoch_shift : qPochhammer (-(T * q)) (q ^ 2) (m + 1) =
        (1 + T * q) * qPochhammer (-(T * q ^ 3)) (q ^ 2) m := by
      rw [qPochhammer_succ', show (1 : R⟦X⟧) - -(T * q) = 1 + T * q by ring,
        show -(T * q) * q ^ 2 = -(T * q ^ 3) by ring]
    have hsq : qPochhammer (q ^ 2) (q ^ 2) m = qPochhammer q (-q) m * qPochhammer (-q) (-q) m := by
      have h := (qPochhammer_sq_eq_mul_neg (a := q) (q := -q) m).symm
      rw [hnegq_sq] at h; exact h
    have hexp : 2 * m + 1 + m * (m - 1) / 2 = (m + 1) * (m + 2) / 2 := by
      have h1 : 2 ∣ m * (m - 1) := by
        cases m with
        | zero => simp
        | succ k => rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
      have h2 : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
      have e1 := Nat.mul_div_cancel' h1
      have e2 := Nat.mul_div_cancel' h2
      cases m with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel] at e1 ⊢; nlinarith
    have hpow : -q * (q ^ 2) ^ m * (-q) ^ (m * (m - 1) / 2) = (-q) ^ ((m + 1) * (m + 2) / 2) := by
      rw [← hnegq_sq, ← pow_mul, ← pow_succ', ← pow_add, hexp]
    have hcc1 : (qPochhammer (-q) (-q) m * qPochhammer (-(T * q ^ 3)) (q ^ 2) m).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (-q).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one hTq3]
    have hcc2 : (qPochhammer (-(T * q)) (q ^ 2) (m + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp [hq]) _
    have hcc_den : (qPochhammer (-q) (-q) m * qPochhammer (-(T * q)) (q ^ 2) (m + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (-q).constantCoeff = 0), hcc2]
    apply (isUnit_of_constantCoeff_eq_one hcc_den).mul_right_cancel
    calc q * ((q ^ 2) ^ m * (-q) ^ (m * (m - 1) / 2) * qPochhammer (q ^ 2) (q ^ 2) m *
          PowerSeries.invOfUnit (qPochhammer (-q) (-q) m * qPochhammer (-(T * q ^ 3)) (q ^ 2) m) 1) *
          (qPochhammer (-q) (-q) m * qPochhammer (-(T * q)) (q ^ 2) (m + 1))
        = -(1 + T * q) * (-q * (q ^ 2) ^ m * (-q) ^ (m * (m - 1) / 2)) * qPochhammer (q ^ 2) (q ^ 2) m *
          (PowerSeries.invOfUnit (qPochhammer (-q) (-q) m * qPochhammer (-(T * q ^ 3)) (q ^ 2) m) 1 *
            (qPochhammer (-q) (-q) m * qPochhammer (-(T * q ^ 3)) (q ^ 2) m)) := by
          rw [hpoch_shift]; ring
      _ = -(1 + T * q) * ((-q) ^ ((m + 1) * (m + 2) / 2) * qPochhammer q (-q) m *
          (PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1 *
            qPochhammer (-(T * q)) (q ^ 2) (m + 1))) *
          qPochhammer (-q) (-q) m := by
          rw [invOfUnit_mul_of_eq_one hcc1, invOfUnit_mul_of_eq_one hcc2, mul_one, mul_one, hpow, hsq]; ring
      _ = _ := by ring
  rw [hL_sum] at hA3'
  calc qPochhammerInf q q * qPochhammerInf (-(q ^ 2)) (q ^ 2) *
        (q * psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1))
      = q * (qPochhammerInf (-(q ^ 2)) (-q) * qPochhammerInf (q ^ 2) (q ^ 2) *
        ((1 - q) * psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1))) := by
        rw [← hL_pref]; ring
    _ = qPochhammerInf (-(T * q ^ 3)) (q ^ 2) *
        (q * psSum (fun m ↦ qPochhammerHom (0 : R⟦X⟧) (-(q ^ 2)) (-q) m *
          qPochhammer (q ^ 2) (q ^ 2) m *
          PowerSeries.invOfUnit (qPochhammer (-q) (-q) m * qPochhammer (-(T * q ^ 3)) (q ^ 2) m) 1)) := by
        rw [hA3']; ring
    _ = _ := by rw [hR_sum, hshift_Tq]; ring

/-- **General Two-Parameter Lovejoy (1.5) Identity** (for any `q, T` with zero constant term
and `s ∈ R` with `s² = 1`). -/
private theorem lovejoy_1_5_general {q T : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hT : T.constantCoeff = 0)
    (s : R) (hs : s ^ 2 = 1) :
    qPochhammerInf q q *
        (1 + psSum fun n ↦ qPochhammerHom (-T) (-q) (q ^ 2) n *
          (PowerSeries.C s * T * q ^ (n + 1) + q ^ (2 * n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q (n + 1)) 1) =
      qPochhammerInf (PowerSeries.C s * q) q *
        (psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (2 * (n * n)) * qPochhammer (q ^ 2) (q ^ 4) n *
            PowerSeries.invOfUnit (qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) 1) -
          PowerSeries.C s * (1 + T) *
            psSum (fun m ↦ (-q) ^ ((m + 1) * (m + 2) / 2) * qPochhammer q (-q) m *
              PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1)) := by
  have hs2 : PowerSeries.C s ^ 2 = (1 : R⟦X⟧) := by rw [← map_pow, hs, map_one]
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hA1 := andrews_heine_A1_hom (b := PowerSeries.C s * q) (c := (0 : R⟦X⟧))
    (q := q) (t := -T) (u := -q) (by simp [hq]) (by simp) hq (by simp [hT]) (by simp [hq])
  rw [qPochhammerInf_zero_left, one_mul,
    show (-T) * q = -(T * q) by ring, show (-q) * q = -(q ^ 2) by ring] at hA1
  let a : ℕ → R⟦X⟧ := fun n ↦ qPochhammerHom (-T) (-q) (q ^ 2) n *
    PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q n) 1
  have hord_a : ∀ n d, d < n → (a n).coeff d = 0 := by
    intro n d hd
    dsimp only [a]; rw [mul_comm]
    refine coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ ?_
    exact constantCoeff_qPochhammerHom_pow (t := -T) (u := -q) (q := q ^ 2)
      (by simp [hT]) (by simp [hq]) n j (by omega)
  have hL_sum : psSum (fun n ↦ qPochhammerHom (-T) (-q) (q ^ 2) n * qPochhammer (PowerSeries.C s * q) q n *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (0 : R⟦X⟧) q n) 1) =
      psSum a := by
    refine psSum_congr fun n ↦ ?_
    rw [qPochhammer_zero_left, mul_one]; dsimp only [a]
    have hsq_s : qPochhammer (q ^ 2) (q ^ 2) n =
        qPochhammer (PowerSeries.C s * q) q n * qPochhammer (-PowerSeries.C s * q) q n := by
      have h := (qPochhammer_sq_eq_mul_neg (a := PowerSeries.C s * q) (q := q) n).symm
      rw [show (PowerSeries.C s * q) ^ 2 = PowerSeries.C s ^ 2 * q ^ 2 by ring, hs2, one_mul,
        show -(PowerSeries.C s * q) = -PowerSeries.C s * q by ring] at h; exact h
    have hcc1 : (qPochhammer (q ^ 2) (q ^ 2) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hq2 _
    have hcc2 : (qPochhammer (-PowerSeries.C s * q) q n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp [hq]) _
    apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
    calc qPochhammerHom (-T) (-q) (q ^ 2) n * qPochhammer (PowerSeries.C s * q) q n *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 * qPochhammer (q ^ 2) (q ^ 2) n
        = qPochhammerHom (-T) (-q) (q ^ 2) n * qPochhammer (PowerSeries.C s * q) q n := by
          rw [mul_assoc, invOfUnit_mul_of_eq_one hcc1, mul_one]
      _ = qPochhammerHom (-T) (-q) (q ^ 2) n *
          (PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q n) 1 *
            qPochhammer (-PowerSeries.C s * q) q n) * qPochhammer (PowerSeries.C s * q) q n := by
          rw [invOfUnit_mul_of_eq_one hcc2, mul_one]
      _ = _ := by rw [hsq_s]; ring
  have htele : (1 + T) * psSum a =
      1 + psSum (fun n ↦ qPochhammerHom (-T) (-q) (q ^ 2) n *
        (PowerSeries.C s * T * q ^ (n + 1) + q ^ (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q (n + 1)) 1) := by
    have ha0 : a 0 = 1 := by simp [a, qPochhammerHom, qPochhammer, invOfUnit_one_eq_one]
    have hstep : ∀ n, T * a n + a (n + 1) =
        qPochhammerHom (-T) (-q) (q ^ 2) n *
          (PowerSeries.C s * T * q ^ (n + 1) + q ^ (2 * n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q (n + 1)) 1 := by
      intro n
      dsimp only [a]
      have hcc1 : (qPochhammer (-PowerSeries.C s * q) q (n + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp [hq]) _
      have hcc0 : (qPochhammer (-PowerSeries.C s * q) q n).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp [hq]) _
      apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
      have hp1 : qPochhammer (-PowerSeries.C s * q) q (n + 1) =
          qPochhammer (-PowerSeries.C s * q) q n * (1 + PowerSeries.C s * q ^ (n + 1)) := by
        rw [qPochhammer_succ, show -PowerSeries.C s * q * q ^ n = -(PowerSeries.C s * q ^ (n + 1)) by
          rw [pow_succ']; ring, sub_neg_eq_add]
      have hh1 : qPochhammerHom (-T) (-q) (q ^ 2) (n + 1) =
          qPochhammerHom (-T) (-q) (q ^ 2) n * (-T + q ^ (2 * n + 1)) := by
        rw [qPochhammerHom_succ, ← pow_mul, show (-q) * q ^ (2 * n) = -(q ^ (2 * n + 1)) by
          rw [pow_succ]; ring, sub_neg_eq_add]
      have hL1 : T * (qPochhammerHom (-T) (-q) (q ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q n) 1) *
            qPochhammer (-PowerSeries.C s * q) q (n + 1) =
          T * qPochhammerHom (-T) (-q) (q ^ 2) n * (1 + PowerSeries.C s * q ^ (n + 1)) := by
        rw [hp1]
        calc T * (qPochhammerHom (-T) (-q) (q ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q n) 1) *
            (qPochhammer (-PowerSeries.C s * q) q n * (1 + PowerSeries.C s * q ^ (n + 1)))
            = T * qPochhammerHom (-T) (-q) (q ^ 2) n *
              (PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q n) 1 *
                qPochhammer (-PowerSeries.C s * q) q n) * (1 + PowerSeries.C s * q ^ (n + 1)) := by ring
          _ = _ := by rw [invOfUnit_mul_of_eq_one hcc0, mul_one]
      have hL2 : qPochhammerHom (-T) (-q) (q ^ 2) (n + 1) *
            PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q (n + 1)) 1 *
            qPochhammer (-PowerSeries.C s * q) q (n + 1) =
          qPochhammerHom (-T) (-q) (q ^ 2) n * (-T + q ^ (2 * n + 1)) := by
        rw [mul_assoc, invOfUnit_mul_of_eq_one hcc1, mul_one, hh1]
      have hR : qPochhammerHom (-T) (-q) (q ^ 2) n *
            (PowerSeries.C s * T * q ^ (n + 1) + q ^ (2 * n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q (n + 1)) 1 *
            qPochhammer (-PowerSeries.C s * q) q (n + 1) =
          qPochhammerHom (-T) (-q) (q ^ 2) n *
            (PowerSeries.C s * T * q ^ (n + 1) + q ^ (2 * n + 1)) := by
        rw [mul_assoc, invOfUnit_mul_of_eq_one hcc1, mul_one]
      rw [add_mul, hL1, hL2, hR]; ring
    calc (1 + T) * psSum a = psSum a + T * psSum a := by ring
      _ = (a 0 + psSum fun n ↦ a (n + 1)) + psSum (fun n ↦ T * a n) := by
          rw [← psSum_mul_left _ hord_a, psSum_succ hord_a]
      _ = 1 + (psSum (fun n ↦ T * a n) + psSum (fun n ↦ a (n + 1))) := by rw [ha0]; ring
      _ = 1 + psSum (fun n ↦ T * a n + a (n + 1)) := by rw [psSum_add]
      _ = _ := by congr 1; exact psSum_congr hstep
  have hEv_sum : psSum (fun k ↦ qPochhammerHom (PowerSeries.C s * q) (0 : R⟦X⟧) q (2 * k) *
        qPochhammer (-T) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k) 1) =
      psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-T) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k) 1) := by
    refine psSum_congr fun k ↦ ?_
    rw [qPochhammerHom_zero_right, mul_pow, pow_mul, hs2, one_pow, one_mul]
  have hOd_sum : psSum (fun k ↦ qPochhammerHom (PowerSeries.C s * q) (0 : R⟦X⟧) q (2 * k + 1) *
        qPochhammer (-(T * q)) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1) =
      PowerSeries.C s * (q * psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1)) := by
    have hord : ∀ k d, d < k →
        (q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1).coeff d = 0 := by
      intro k d hd
      rw [show q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
            PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1 =
          (qPochhammer (-(T * q)) (q ^ 2) k *
            PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1) *
            q ^ (2 * k) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
    rw [← mul_assoc, ← psSum_mul_left _ hord]
    refine psSum_congr fun k ↦ ?_
    rw [qPochhammerHom_zero_right, pow_succ, mul_pow, pow_mul, hs2, one_pow, one_mul]; ring
  rw [hL_sum, hEv_sum, hOd_sum] at hA1
  have hshift_T : qPochhammerInf (-T) (q ^ 2) = (1 + T) * qPochhammerInf (-(T * q ^ 2)) (q ^ 2) := by
    have h := qPochhammerInf_shift (a := -T) hq2
    rw [show (1 : R⟦X⟧) - (-T) = 1 + T by ring, show (-T) * q ^ 2 = -(T * q ^ 2) by ring] at h
    exact h
  have hA1' := congrArg (fun f ↦ qPochhammerInf q q * f) hA1
  have hEv := lovejoy_1_5_even_part (T := T) hq
  have hOd := lovejoy_1_5_odd_part (T := T) hq
  have hcc_cancel : (qPochhammerInf (-(T * q)) (q ^ 2) * qPochhammerInf (-(T * q ^ 2)) (q ^ 2)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammerInf_eq_one (by simp [hq] : (-(T * q)).constantCoeff = 0),
      constantCoeff_qPochhammerInf_eq_one (by simp [hq] : (-(T * q ^ 2)).constantCoeff = 0)]
  apply (isUnit_of_constantCoeff_eq_one hcc_cancel).mul_left_cancel
  calc (qPochhammerInf (-(T * q)) (q ^ 2) * qPochhammerInf (-(T * q ^ 2)) (q ^ 2)) *
        (qPochhammerInf q q *
          (1 + psSum fun n ↦ qPochhammerHom (-T) (-q) (q ^ 2) n *
            (PowerSeries.C s * T * q ^ (n + 1) + q ^ (2 * n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q (n + 1)) 1))
      = qPochhammerInf q q * (qPochhammerInf (-T) (q ^ 2) * qPochhammerInf (-(T * q)) (q ^ 2) * psSum a) := by
        rw [← htele, hshift_T]; ring
    _ = qPochhammerInf (PowerSeries.C s * q) q * qPochhammerInf (-(T * q)) (q ^ 2) *
          (qPochhammerInf q q * qPochhammerInf (-q) (q ^ 2) *
            psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-T) (q ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k) 1)) +
        qPochhammerInf (PowerSeries.C s * q) q * qPochhammerInf (-T) (q ^ 2) * PowerSeries.C s *
          (qPochhammerInf q q * qPochhammerInf (-(q ^ 2)) (q ^ 2) *
            (q * psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1))) := by
        rw [hA1']; ring
    _ = (qPochhammerInf (-(T * q)) (q ^ 2) * qPochhammerInf (-(T * q ^ 2)) (q ^ 2)) *
          (qPochhammerInf (PowerSeries.C s * q) q *
            (psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (2 * (n * n)) * qPochhammer (q ^ 2) (q ^ 4) n *
                PowerSeries.invOfUnit (qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) 1) -
              PowerSeries.C s * (1 + T) *
                psSum (fun m ↦ (-q) ^ ((m + 1) * (m + 2) / 2) * qPochhammer q (-q) m *
                  PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1))) := by
        rw [← hEv, hOd, hshift_T]; ring

end Lovejoy15General

/-! ### Section 2: Specialization `T = 1` via Kronecker Substitution and `LN_p013_mt6_02` / `03` -/

section Lovejoy15AtOne

private lemma constantCoeff_map_eq {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f : A⟦X⟧) : (PowerSeries.map φ f).constantCoeff = φ f.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]

/-- **Master Lovejoy (1.5) Identity at `T = 1`** over any commutative ring `R` (for `s ∈ {1, -1}`):
`(X; X)_∞ · (1 + ∑_{n ≥ 0} (-1)^n (X; X²)_n (s X^{n+1} + X^{2n+1}) / (-s X; X)_{n+1})`
`= (s X; X)_∞ · (φ₆(X²) - 2 s σ₆(-X))`. -/
theorem lovejoy_1_5_at_one (R : Type*) [CommRing R] (s : ℤ) (hs : s ^ 2 = 1) :
    qPochhammerInf (X : R⟦X⟧) X *
        (1 + psSum fun n ↦ (-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
          ((s : R⟦X⟧) * X ^ (n + 1) + X ^ (2 * n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (-(s : R⟦X⟧) * X) X (n + 1)) 1) =
      qPochhammerInf ((s : R⟦X⟧) * X) X *
        ((phi6 R).expand 2 (by decide) - 2 * (s : R⟦X⟧) * negSubst R (sigma6 R)) := by
  suffices hZ : qPochhammerInf (X : ℤ⟦X⟧) X *
        (1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
          ((s : ℤ⟦X⟧) * X ^ (n + 1) + X ^ (2 * n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (-(s : ℤ⟦X⟧) * X) X (n + 1)) 1) =
      qPochhammerInf ((s : ℤ⟦X⟧) * X) X *
        ((phi6 ℤ).expand 2 (by decide) - 2 * (s : ℤ⟦X⟧) * negSubst ℤ (sigma6 ℤ)) by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hmp_qpi : ∀ (a q : ℤ⟦X⟧), q.constantCoeff = 0 →
        PowerSeries.map (Int.castRingHom R) (qPochhammerInf a q) =
          qPochhammerInf (PowerSeries.map (Int.castRingHom R) a) (PowerSeries.map (Int.castRingHom R) q) := by
      intro a q hq
      have hqR : (PowerSeries.map (Int.castRingHom R) q).constantCoeff = 0 := by
        rw [constantCoeff_map_eq, hq, map_zero]
      ext d
      rw [PowerSeries.coeff_map,
        ← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := d + 1) (Nat.lt_succ_self d),
        ← coeff_qPochhammer_eq_coeff_qPochhammerInf hqR (N := d + 1) (Nat.lt_succ_self d),
        ← PowerSeries.coeff_map]
      congr 1; simp [qPochhammer, map_prod]
    have hmp_inv : ∀ (u : ℤ⟦X⟧), u.constantCoeff = 1 →
        PowerSeries.map (Int.castRingHom R) (PowerSeries.invOfUnit u 1) =
          PowerSeries.invOfUnit (PowerSeries.map (Int.castRingHom R) u) 1 := by
      intro u hu
      have huR : (PowerSeries.map (Int.castRingHom R) u).constantCoeff = 1 := by
        rw [constantCoeff_map_eq, hu, map_one]
      apply (isUnit_of_constantCoeff_eq_one huR).mul_left_cancel
      rw [← map_mul, mul_invOfUnit_of_eq_one hu, map_one, mul_invOfUnit_of_eq_one huR]
    have hmp_ps : ∀ f : ℕ → ℤ⟦X⟧,
        PowerSeries.map (Int.castRingHom R) (psSum f) =
          psSum fun n ↦ PowerSeries.map (Int.castRingHom R) (f n) := by
      intro f; ext d; simp [PowerSeries.coeff_map, coeff_psSum, map_sum]
    have hmp_phi6 : PowerSeries.map (Int.castRingHom R) (phi6 ℤ) = phi6 R := by
      unfold phi6; rw [hmp_ps]; refine psSum_congr fun n ↦ ?_
      have hcc : (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp) _
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X,
        hmp_inv _ hcc]
      simp [qPochhammer, map_prod, PowerSeries.map_X]
    have hmp_sigma6 : PowerSeries.map (Int.castRingHom R) (negSubst ℤ (sigma6 ℤ)) =
        negSubst R (sigma6 R) := by
      have hms : PowerSeries.map (Int.castRingHom R) (sigma6 ℤ) = sigma6 R := by
        unfold sigma6; rw [hmp_ps]; refine psSum_congr fun n ↦ ?_
        have hcc : (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X _
        rw [map_mul, map_mul, map_pow, PowerSeries.map_X, hmp_inv _ hcc]
        simp [qPochhammer, map_prod, PowerSeries.map_X]
      ext d
      rw [PowerSeries.coeff_map, coeff_negSubst, coeff_negSubst, map_mul, map_pow, map_neg, map_one,
        ← PowerSeries.coeff_map, hms]
    rw [map_mul, map_mul, hmp_qpi _ _ PowerSeries.constantCoeff_X,
      hmp_qpi _ _ PowerSeries.constantCoeff_X, map_add, map_one, hmp_ps, map_sub,
      PowerSeries.map_expand, hmp_phi6, map_mul, map_mul, map_mul, map_ofNat, map_intCast,
      hmp_sigma6, PowerSeries.map_X] at hmap
    convert hmap using 2
    · refine congrArg (1 + ·) (psSum_congr fun n ↦ ?_)
      have hcc : (qPochhammer (-(s : ℤ⟦X⟧) * X) X (n + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp) _
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_add, map_mul, map_intCast,
        map_pow, map_pow, PowerSeries.map_X, hmp_inv _ hcc]
      simp [qPochhammer, map_prod, PowerSeries.map_X]
  -- Lift to `(Polynomial ℤ)⟦X⟧`
  let T : (Polynomial ℤ)⟦X⟧ := PowerSeries.C (Polynomial.X : Polynomial ℤ)
  let cs : (Polynomial ℤ)⟦X⟧ := PowerSeries.C (Polynomial.C s)
  let LHS_P : (Polynomial ℤ)⟦X⟧ :=
    qPochhammerInf (X : (Polynomial ℤ)⟦X⟧) X *
      (1 + psSum fun n ↦ qPochhammerHom (-T) (-X) (X ^ 2) n *
        (cs * T * X ^ (n + 1) + X ^ (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1)
  let RHS_P : (Polynomial ℤ)⟦X⟧ :=
    qPochhammerInf (cs * X) X *
      (psSum (fun n ↦ (-1 : (Polynomial ℤ)⟦X⟧) ^ n * X ^ (2 * (n * n)) *
          qPochhammer (X ^ 2) (X ^ 4) n *
          PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1) -
        cs * (1 + T) *
          psSum (fun m ↦ (-X) ^ ((m + 1) * (m + 2) / 2) * qPochhammer X (-X) m *
            PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1))
  have hB_X : DegBound 0 (X : (Polynomial ℤ)⟦X⟧) := degBound_X 0
  have hB_X2 : DegBound 0 ((X : (Polynomial ℤ)⟦X⟧) ^ 2) := degBound_pow_zero hB_X 2
  have hB_X4 : DegBound 0 ((X : (Polynomial ℤ)⟦X⟧) ^ 4) := degBound_pow_zero hB_X 4
  have hB_cs : DegBound 0 cs := degBound_C_poly (by simp)
  have hB_T : DegBound 1 T := degBound_C_poly (by simp)
  have hB_TX : DegBound 0 (T * X) := by
    refine degBound_shift_mul hB_T (fun m hm ↦ ?_) ?_
    · rw [PowerSeries.coeff_X]; split_ifs <;> simp <;> omega
    · intro m hm; have : m = 0 := by omega
      subst this; simp [PowerSeries.coeff_X]
  have hB_TX2 : DegBound 0 (T * X ^ 2) := by
    simpa [pow_two, mul_assoc] using degBound_mul hB_TX hB_X
  have hB_LHS : DegBound 1 LHS_P := by
    have h0 : DegBound 0 LHS_P := by
      dsimp only [LHS_P]
      have h1 : DegBound 0 (qPochhammerInf (X : (Polynomial ℤ)⟦X⟧) X) :=
        degBound_qPochhammerInf_zero PowerSeries.constantCoeff_X hB_X hB_X
      have h2 : DegBound 0 (1 + psSum fun n ↦ qPochhammerHom (-T) (-X) (X ^ 2) n *
          (cs * T * X ^ (n + 1) + X ^ (2 * n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1) := by
        refine degBound_add (degBound_one 0) (degBound_psSum _ fun n ↦ ?_)
        have hA : DegBound 0 (qPochhammerHom (-T) (-X) (X ^ 2) n *
            (cs * T * X ^ (n + 1) + X ^ (2 * n + 1))) := by
          have hmid : ∀ m, n ≤ m →
              ((cs * T * (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1) + X ^ (2 * n + 1)).coeff m).natDegree + n ≤ m := by
            intro m hm
            rw [map_add, show cs * T * (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1) =
              PowerSeries.C (Polynomial.C s * Polynomial.X) * X ^ (n + 1) by
              dsimp only [cs, T]; rw [← map_mul],
              PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow]
            split_ifs with h1 h2 h2
            · refine le_trans (Nat.add_le_add_right (Polynomial.natDegree_add_le _ _) n) ?_
              have hd1 : (Polynomial.C s * Polynomial.X).natDegree ≤ 1 := by
                exact le_trans Polynomial.natDegree_mul_le (by simp)
              have hd2 : (1 : Polynomial ℤ).natDegree = 0 := by simp
              omega
            · have hd1 : (Polynomial.C s * Polynomial.X).natDegree ≤ 1 := by
                exact le_trans Polynomial.natDegree_mul_le (by simp)
              simp only [add_zero]; omega
            · simp only [zero_add, Polynomial.natDegree_one]; omega
            · simp; omega
          refine degBound_shift_mul (degBound_qPochhammerHom_T_X n) hmid fun m hm ↦ ?_
          rw [map_add, show cs * T * (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1) = (cs * T) * X ^ (n + 1) by ring,
            coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega),
            PowerSeries.coeff_X_pow, ite_eq_right (by omega), add_zero]
        have hD : DegBound 0 (PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1) :=
          degBound_invOfUnit_zero (constantCoeff_qPochhammer_eq_one (by simp) _)
            (degBound_qPochhammer_zero (by simpa using degBound_mul (degBound_neg hB_cs) hB_X) hB_X _)
        simpa using degBound_mul hA hD
      simpa using degBound_mul h1 h2
    intro m; exact le_trans (h0 m) (by omega)
  have hB_RHS : DegBound 1 RHS_P := by
    dsimp only [RHS_P]
    have hpref : DegBound 0 (qPochhammerInf (cs * X) X) :=
      degBound_qPochhammerInf_zero PowerSeries.constantCoeff_X (by simpa using degBound_mul hB_cs hB_X) hB_X
    have hphi : DegBound 0 (psSum fun n ↦ (-1 : (Polynomial ℤ)⟦X⟧) ^ n * X ^ (2 * (n * n)) *
        qPochhammer (X ^ 2) (X ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1) := by
      refine degBound_psSum _ fun n ↦ ?_
      have h1 : DegBound 0 ((-1 : (Polynomial ℤ)⟦X⟧) ^ n) :=
        degBound_pow_zero (degBound_neg (degBound_one 0)) n
      have h2 := degBound_pow_zero hB_X (2 * (n * n))
      have h3 := degBound_qPochhammer_zero hB_X2 hB_X4 n
      have h4 := degBound_invOfUnit_zero (constantCoeff_qPochhammer_eq_one (by simp) _)
        (degBound_qPochhammer_zero (degBound_neg hB_TX2) hB_X2 (2 * n))
      simpa using degBound_mul (by simpa using degBound_mul (by simpa using degBound_mul h1 h2) h3) h4
    have hsig : DegBound 0 (psSum fun m ↦ (-X) ^ ((m + 1) * (m + 2) / 2) * qPochhammer X (-X) m *
        PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1) := by
      refine degBound_psSum _ fun m ↦ ?_
      have h1 := degBound_pow_zero (degBound_neg hB_X) ((m + 1) * (m + 2) / 2)
      have h2 := degBound_qPochhammer_zero hB_X (degBound_neg hB_X) m
      have h3 := degBound_invOfUnit_zero (constantCoeff_qPochhammer_eq_one (by simp) _)
        (degBound_qPochhammer_zero (degBound_neg hB_TX) hB_X2 (m + 1))
      simpa using degBound_mul (by simpa using degBound_mul h1 h2) h3
    have h1T : DegBound 1 (cs * (1 + T)) := by
      simpa using degBound_mul hB_cs (degBound_add (degBound_one 1) hB_T)
    have hsub : DegBound 1 (_ - _) :=
      degBound_sub (fun m ↦ le_trans (hphi m) (by omega)) (by simpa using degBound_mul h1T hsig)
    simpa using degBound_mul hpref hsub
  have hPoly : LHS_P = RHS_P := by
    apply PowerSeries.ext; intro d
    set M := d + 2
    have hM : 0 < M := by omega
    refine coeff_eq_of_kroneckerHom_eq (M := M) (d := d) hM
      (fun k hk ↦ lt_of_le_of_lt (hB_LHS k) (by omega))
      (fun k hk ↦ lt_of_le_of_lt (hB_RHS k) (by omega)) ?_
    have hgen := lovejoy_1_5_general (R := ℤ) (q := (X : ℤ⟦X⟧) ^ M) (T := (X : ℤ⟦X⟧))
      (by simp [show M ≠ 0 by omega]) PowerSeries.constantCoeff_X s hs
    have hK_T : kroneckerHom M hM T = (X : ℤ⟦X⟧) := kroneckerHom_C_X M hM
    have hK_cs : kroneckerHom M hM cs = PowerSeries.C s := kroneckerHom_C_C M hM s
    have hK_X : kroneckerHom M hM (X : (Polynomial ℤ)⟦X⟧) = (X : ℤ⟦X⟧) ^ M := kroneckerHom_X M hM
    have hord1 : ∀ n k, k < n → (qPochhammerHom (-T) (-X) (X ^ 2) n *
        (cs * T * X ^ (n + 1) + X ^ (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1).coeff k = 0 := by
      intro n k hk
      rw [mul_add, add_mul, map_add,
        show qPochhammerHom (-T) (-X) (X ^ 2) n * (cs * T * (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1 =
          (qPochhammerHom (-T) (-X) (X ^ 2) n * (cs * T) *
            PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1) * X ^ (n + 1) by ring,
        show qPochhammerHom (-T) (-X) (X ^ 2) n * (X : (Polynomial ℤ)⟦X⟧) ^ (2 * n + 1) *
            PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1 =
          (qPochhammerHom (-T) (-X) (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1) * X ^ (2 * n + 1) by ring,
        coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega),
        coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega), add_zero]
    have hord1k : ∀ n k, k < n → (kroneckerHom M hM (qPochhammerHom (-T) (-X) (X ^ 2) n *
        (cs * T * X ^ (n + 1) + X ^ (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1)).coeff k = 0 := by
      intro n k hk
      have hcc : (qPochhammer (-cs * X) X (n + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp) _
      simp only [map_mul, map_add, map_pow, map_neg, kroneckerHom_qPochhammerHom,
        kroneckerHom_invOfUnit M hM hcc, kroneckerHom_qPochhammer, hK_T, hK_cs, hK_X]
      rw [mul_add, add_mul, map_add,
        show qPochhammerHom (-X) (-(X ^ M)) ((X ^ M) ^ 2) n * (PowerSeries.C s * X * (X ^ M) ^ (n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * X ^ M) (X ^ M) (n + 1)) 1 =
          (qPochhammerHom (-X) (-(X ^ M)) ((X ^ M) ^ 2) n * (PowerSeries.C s * X) *
            PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * X ^ M) (X ^ M) (n + 1)) 1) *
            (X ^ M) ^ (n + 1) by ring,
        show qPochhammerHom (-X) (-(X ^ M)) ((X ^ M) ^ 2) n * (X ^ M) ^ (2 * n + 1) *
            PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * X ^ M) (X ^ M) (n + 1)) 1 =
          (qPochhammerHom (-X) (-(X ^ M)) ((X ^ M) ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * X ^ M) (X ^ M) (n + 1)) 1) *
            (X ^ M) ^ (2 * n + 1) by ring,
        coeff_mul_pow_eq_zero_of_lt (by simp [show M ≠ 0 by omega]) (by omega),
        coeff_mul_pow_eq_zero_of_lt (by simp [show M ≠ 0 by omega]) (by omega), add_zero]
    have hord2 : ∀ n k, k < n → ((-1 : (Polynomial ℤ)⟦X⟧) ^ n * X ^ (2 * (n * n)) *
        qPochhammer (X ^ 2) (X ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1).coeff k = 0 := by
      intro n k hk
      rw [show (-1 : (Polynomial ℤ)⟦X⟧) ^ n * X ^ (2 * (n * n)) * qPochhammer (X ^ 2) (X ^ 4) n *
            PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1 =
          ((-1 : (Polynomial ℤ)⟦X⟧) ^ n * qPochhammer (X ^ 2) (X ^ 4) n *
            PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1) *
            X ^ (2 * (n * n)) by ring]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
    have hord2k : ∀ n k, k < n → (kroneckerHom M hM ((-1 : (Polynomial ℤ)⟦X⟧) ^ n * X ^ (2 * (n * n)) *
        qPochhammer (X ^ 2) (X ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1)).coeff k = 0 := by
      intro n k hk
      simp only [map_mul, map_pow, hK_X]
      rw [show (kroneckerHom M hM (-1)) ^ n * ((X : ℤ⟦X⟧) ^ M) ^ (2 * (n * n)) *
            kroneckerHom M hM (qPochhammer (X ^ 2) (X ^ 4) n) *
            kroneckerHom M hM (PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1) =
          ((kroneckerHom M hM (-1)) ^ n *
            kroneckerHom M hM (qPochhammer (X ^ 2) (X ^ 4) n) *
            kroneckerHom M hM (PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1)) *
            ((X : ℤ⟦X⟧) ^ M) ^ (2 * (n * n)) by ring]
      exact coeff_mul_pow_eq_zero_of_lt (by simp [show M ≠ 0 by omega]) (by nlinarith)
    have hord3 : ∀ m k, k < m → (((-X : (Polynomial ℤ)⟦X⟧) ^ ((m + 1) * (m + 2) / 2)) *
        qPochhammer X (-X) m *
        PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1).coeff k = 0 := by
      intro m k hk
      have htri : m < (m + 1) * (m + 2) / 2 := by
        have h2 : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
        have e := Nat.mul_div_cancel' h2; nlinarith
      rw [show (-X : (Polynomial ℤ)⟦X⟧) ^ ((m + 1) * (m + 2) / 2) * qPochhammer X (-X) m *
            PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1 =
          (qPochhammer X (-X) m *
            PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1) *
            (-X) ^ ((m + 1) * (m + 2) / 2) by ring]
      exact coeff_mul_pow_eq_zero_of_lt (by simp) (by omega)
    have hord3k : ∀ m k, k < m → (kroneckerHom M hM (((-X : (Polynomial ℤ)⟦X⟧) ^ ((m + 1) * (m + 2) / 2)) *
        qPochhammer X (-X) m *
        PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1)).coeff k = 0 := by
      intro m k hk
      have htri : m < (m + 1) * (m + 2) / 2 := by
        have h2 : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
        have e := Nat.mul_div_cancel' h2; nlinarith
      simp only [map_mul, map_pow, map_neg, hK_X]
      rw [show (-(X : ℤ⟦X⟧) ^ M) ^ ((m + 1) * (m + 2) / 2) *
            kroneckerHom M hM (qPochhammer X (-X) m) *
            kroneckerHom M hM (PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1) =
          (kroneckerHom M hM (qPochhammer X (-X) m) *
            kroneckerHom M hM (PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1)) *
            (-(X ^ M)) ^ ((m + 1) * (m + 2) / 2) by ring]
      exact coeff_mul_pow_eq_zero_of_lt (by simp [show M ≠ 0 by omega]) (by omega)
    dsimp only [LHS_P, RHS_P]
    rw [map_mul, map_add, map_one, kroneckerHom_qPochhammerInf M hM PowerSeries.constantCoeff_X, hK_X,
      kroneckerHom_psSum M hM _ hord1 hord1k,
      map_mul, map_sub, map_mul, map_mul, map_add, map_one,
      kroneckerHom_qPochhammerInf M hM PowerSeries.constantCoeff_X, map_mul, hK_cs, hK_X, hK_T,
      kroneckerHom_psSum M hM _ hord2 hord2k, kroneckerHom_psSum M hM _ hord3 hord3k]
    convert hgen using 2
    · refine congrArg (1 + ·) (psSum_congr fun n ↦ ?_)
      have hcc : (qPochhammer (-cs * X) X (n + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp) _
      simp only [map_mul, map_add, map_pow, map_neg, kroneckerHom_qPochhammerHom,
        kroneckerHom_invOfUnit M hM hcc, kroneckerHom_qPochhammer, hK_T, hK_cs, hK_X]
    · congr 1
      · refine psSum_congr fun n ↦ ?_
        have hcc : (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp) _
        rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow,
          kroneckerHom_qPochhammer, map_pow, map_pow, hK_X,
          kroneckerHom_invOfUnit M hM hcc, kroneckerHom_qPochhammer,
          map_neg, map_mul, map_pow, hK_T, hK_X]
      · congr 1
        refine psSum_congr fun m ↦ ?_
        have hcc : (qPochhammer (-(T * X)) (X ^ 2) (m + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp) _
        rw [map_mul, map_mul, map_pow, map_neg, hK_X,
          kroneckerHom_qPochhammer, map_neg, hK_X,
          kroneckerHom_invOfUnit M hM hcc, kroneckerHom_qPochhammer,
          map_neg, map_mul, map_pow, hK_T, hK_X]
  -- Evaluate `hPoly : LHS_P = RHS_P` at `T = 1`!
  let ev : (Polynomial ℤ)⟦X⟧ →+* ℤ⟦X⟧ := PowerSeries.map (Polynomial.evalRingHom 1)
  have hev := congrArg ev hPoly
  have hev_T : ev T = (1 : ℤ⟦X⟧) := by
    ext d; simp [ev, T, PowerSeries.coeff_one]
  have hev_cs : ev cs = (s : ℤ⟦X⟧) := by
    have hcs_cast : cs = (s : (Polynomial ℤ)⟦X⟧) := by
      simp [cs]
    rw [hcs_cast, map_intCast]
  have hev_X : ev (X : (Polynomial ℤ)⟦X⟧) = (X : ℤ⟦X⟧) := PowerSeries.map_X _
  have hev_qpi : ∀ (a q : (Polynomial ℤ)⟦X⟧), q.constantCoeff = 0 →
      ev (qPochhammerInf a q) = qPochhammerInf (ev a) (ev q) := by
    intro a q hq
    have hq' : (ev q).constantCoeff = 0 := by rw [constantCoeff_map_eq, hq, map_zero]
    ext d
    rw [PowerSeries.coeff_map,
      ← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := d + 1) (Nat.lt_succ_self d),
      ← coeff_qPochhammer_eq_coeff_qPochhammerInf hq' (N := d + 1) (Nat.lt_succ_self d),
      ← PowerSeries.coeff_map]
    congr 1; simp [ev, qPochhammer, map_prod]
  have hev_inv : ∀ (u : (Polynomial ℤ)⟦X⟧), u.constantCoeff = 1 →
      ev (PowerSeries.invOfUnit u 1) = PowerSeries.invOfUnit (ev u) 1 := by
    intro u hu
    have hu' : (ev u).constantCoeff = 1 := by rw [constantCoeff_map_eq, hu, map_one]
    apply (isUnit_of_constantCoeff_eq_one hu').mul_left_cancel
    rw [← map_mul, mul_invOfUnit_of_eq_one hu, map_one, mul_invOfUnit_of_eq_one hu']
  have hev_ps : ∀ f : ℕ → (Polynomial ℤ)⟦X⟧, ev (psSum f) = psSum fun n ↦ ev (f n) := by
    intro f; ext d; simp [ev, PowerSeries.coeff_map, coeff_psSum, map_sum]
  have hphi6_exp2 : (phi6 ℤ).expand 2 (by decide) =
      psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (2 * (n * n)) * qPochhammer (X ^ 2) (X ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1 := by
    unfold phi6
    have hord : ∀ n d, d < n → ((-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (n * n) * qPochhammer X (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)) 1).coeff d = 0 := by
      intro n d hd
      rw [show (-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (n * n) * qPochhammer X (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)) 1 =
          ((-1 : ℤ⟦X⟧) ^ n * qPochhammer X (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)) 1) * X ^ (n * n) by ring]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
    have hterm : ∀ n, ((-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (n * n) * qPochhammer X (X ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)) 1).expand 2 (by decide) =
        (-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (2 * (n * n)) * qPochhammer (X ^ 2) (X ^ 4) n *
          PowerSeries.invOfUnit (qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1 := fun n ↦ by
      have hcc : (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp) _
      have hexp_inv : (PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)) 1).expand 2 (by decide) =
          PowerSeries.invOfUnit (qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1 := by
        have hcc2 : (qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * n)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp) _
        apply (isUnit_of_constantCoeff_eq_one hcc2).mul_left_cancel
        have hpe : (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)).expand 2 (by decide) =
            qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * n) := by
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
  have hsig6_neg : negSubst ℤ (sigma6 ℤ) =
      psSum fun m ↦ (-X : ℤ⟦X⟧) ^ ((m + 1) * (m + 2) / 2) * qPochhammer X (-X) m *
        PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (m + 1)) 1 := by
    unfold sigma6
    have hneg_ps : negSubst ℤ (psSum fun n ↦ (X : ℤ⟦X⟧) ^ triNat (n + 1) *
          qPochhammer (-X : ℤ⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (n + 1)) 1) =
        psSum fun n ↦ negSubst ℤ ((X : ℤ⟦X⟧) ^ triNat (n + 1) *
          qPochhammer (-X : ℤ⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (n + 1)) 1) := by
      ext d
      rw [coeff_negSubst, coeff_psSum, coeff_psSum, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (coeff_negSubst ℤ _ d).symm
    rw [hneg_ps]
    refine psSum_congr fun m ↦ ?_
    have hcc : (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (m + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X _
    have hp1 : negSubst ℤ (qPochhammer (-X : ℤ⟦X⟧) X m) = qPochhammer (X : ℤ⟦X⟧) (-X) m := by
      simp [qPochhammer, map_prod, negSubst_X, sub_eq_add_neg]
    have hp2 : negSubst ℤ (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (m + 1)) =
        qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (m + 1) := by
      simp [qPochhammer, map_prod, negSubst_X, show (-X : ℤ⟦X⟧) ^ 2 = X ^ 2 by ring]
    have hinv_neg : negSubst ℤ (PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (m + 1)) 1) =
        PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (m + 1)) 1 := by
      have hcc' : (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (m + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp) _
      apply (isUnit_of_constantCoeff_eq_one hcc').mul_left_cancel
      rw [← hp2, ← map_mul, mul_invOfUnit_of_eq_one hcc, map_one, hp2, mul_invOfUnit_of_eq_one hcc']
    rw [map_mul, map_mul, map_pow, negSubst_X, hp1, hinv_neg]; rfl
  dsimp only [LHS_P, RHS_P] at hev
  rw [map_mul, map_add, map_one, hev_qpi _ _ PowerSeries.constantCoeff_X, hev_X, hev_ps,
    map_mul, map_sub, map_mul, map_mul, map_add, map_one,
    hev_qpi _ _ PowerSeries.constantCoeff_X, map_mul, hev_cs, hev_X, hev_T, hev_ps, hev_ps] at hev
  rw [hphi6_exp2, hsig6_neg]
  convert hev using 2
  · refine congrArg (1 + ·) (psSum_congr fun n ↦ ?_)
    have hcc : (qPochhammer (-cs * X) X (n + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) _
    have hhom : ev (qPochhammerHom (-T) (-X) (X ^ 2) n) =
        (-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n := by
      have h1 : ev (qPochhammerHom (-T) (-X) (X ^ 2) n) =
          qPochhammerHom (-1 : ℤ⟦X⟧) (-X) (X ^ 2) n := by
        simp [ev, qPochhammerHom, map_prod, hev_T, hev_X]
      rw [h1]
      have h2 := qPochhammerHom_mul_factor (-1 : ℤ⟦X⟧) (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) n
      rw [neg_one_mul] at h2; exact h2
    rw [map_mul, map_mul, map_add, map_mul, map_mul, map_pow, map_pow, hhom, hev_cs, hev_T, hev_X,
      mul_one, hev_inv _ hcc]
    congr 1
    simp [ev, qPochhammer, map_prod, hev_cs, hev_X]
  · congr 1
    · refine psSum_congr fun n ↦ ?_
      have hcc : (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp) _
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hev_X, hev_inv _ hcc]
      congr 1
      · congr 1; simp [ev, qPochhammer, map_prod, hev_X]
      · simp [ev, qPochhammer, map_prod, hev_T, hev_X]
    · rw [show (2 : ℤ⟦X⟧) * (s : ℤ⟦X⟧) = (s : ℤ⟦X⟧) * (1 + 1) by ring]
      congr 1
      refine psSum_congr fun m ↦ ?_
      have hcc : (qPochhammer (-(T * X)) (X ^ 2) (m + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp) _
      rw [map_mul, map_mul, map_pow, map_neg, hev_X, hev_inv _ hcc]
      congr 1
      · congr 1; simp [ev, qPochhammer, map_prod, hev_X]
      · simp [ev, qPochhammer, map_prod, hev_T, hev_X]

/-- Elementary theta product identity: `(X; X²)_∞ · f(X, X²) = φ(-X³)`. -/
private lemma chiNeg_mul_fTheta12_eq_phiNeg3 (R : Type*) [CommRing R] :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * fTheta (X : R⟦X⟧) (X ^ 2) =
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
  have hphi_neg : negSubst R (ramanujanPhi R) * qPochhammerInf (-X : R⟦X⟧) X =
      qPochhammerInf (X : R⟦X⟧) X := by
    have hphi : negSubst R (ramanujanPhi R) = fTheta (-X : R⟦X⟧) (-X : R⟦X⟧) := by
      have h1 : ramanujanPhi R = fTheta (X : R⟦X⟧) (X : R⟦X⟧) := by
        rw [show fTheta (X : R⟦X⟧) (X : R⟦X⟧) = Core.BilateralTheta.fTheta X X from rfl]
        exact (Core.BilateralTheta.fTheta_X_X_eq_ramanujanPhi R).symm
      rw [h1]
      unfold fTheta
      rw [map_mul, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf]
      simp [negSubst_X]
    rw [hphi]; unfold fTheta
    have hneg_sq : (-X : R⟦X⟧) * (-X) = X ^ 2 := by ring
    rw [neg_neg, hneg_sq]
    have hsp := qPochhammerInf_even_odd_split (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X
    rw [show (X : R⟦X⟧) * X = X ^ 2 by ring] at hsp
    calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X
        = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2)) := by ring
      _ = qPochhammerInf (X : R⟦X⟧) X := by rw [euler_odd_distinct R, one_mul, ← hsp]
  have hphi3 : (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 3) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hphi_neg
    have he1 : (qPochhammerInf (-X : R⟦X⟧) X).expand 3 (by decide) =
        qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) := by
      rw [expand_qPochhammerInf' 3 (by decide) PowerSeries.constantCoeff_X, map_neg, PowerSeries.expand_X]
    have he2 : (qPochhammerInf (X : R⟦X⟧) X).expand 3 (by decide) =
        qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 3) := by
      rw [expand_qPochhammerInf' 3 (by decide) PowerSeries.constantCoeff_X, PowerSeries.expand_X]
    rw [map_mul, he1, he2] at h; exact h
  have hmod3 : qPochhammerInf (-X : R⟦X⟧) X =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 3) * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 3) *
        qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) := by
    have h := qPochhammerInf_mod3_split (a := (-X : R⟦X⟧)) PowerSeries.constantCoeff_X
    rw [show (-X : R⟦X⟧) * X = -(X ^ 2) by ring, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring] at h
    exact h
  have hcc : (qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel
  rw [hphi3]; unfold fTheta
  rw [show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring]
  calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        (qPochhammerInf (-X : R⟦X⟧) (X ^ 3) * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 3) *
          qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 3)) *
        qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3)
      = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        (qPochhammerInf (-X : R⟦X⟧) (X ^ 3) * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 3) *
          qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3))) *
        qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 3) := by ring
    _ = qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 3) := by
        rw [← hmod3, euler_odd_distinct R, one_mul]

/-- Catalog ID: LN_p013_mt6_02 -/
theorem LN_p013_mt6_02 (R : Type*) [CommRing R] : LN_p013_mt6_02_statement R := by
  unfold LN_p013_mt6_02_statement
  have hM := lovejoy_1_5_at_one R (-1) (by ring)
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg, one_mul] at hM
  have h17 := lovejoy_1_7 R
  set S : R⟦X⟧ := 1 + psSum fun n ↦ (-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
      ((X : R⟦X⟧) ^ (2 * n + 1) - X ^ (n + 1)) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1)) 1
  have hM' : qPochhammerInf (X : R⟦X⟧) X * S =
      qPochhammerInf (-X : R⟦X⟧) X * ((phi6 R).expand 2 (by decide) + 2 * negSubst R (sigma6 R)) := by
    convert hM using 2
    · dsimp only [S]; refine congrArg (1 + ·) (psSum_congr fun n ↦ by ring)
    · ring
  have hpsi_fac : ramanujanPsi R = qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X ^ 2 := by
    have hcc : (qPochhammerInf (X : R⟦X⟧) (X ^ 2)).constantCoeff = 1 :=
      constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X
    apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
    have hq2 := (qPochhammerInf_sq_eq_mul_neg (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X).symm
    calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R
        = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) := by rw [ramanujanPsi_mul_qPochhammerInf R, eulerProdPow]
      _ = qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X := hq2
      _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) *
          (qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X) := by
          rw [euler_odd_distinct R, one_mul]
      _ = _ := by ring
  have hneg_id : (phi6 R).expand 2 (by decide) + 2 * negSubst R (sigma6 R) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
    have hcc : (qPochhammerInf (-X : R⟦X⟧) X ^ 3).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammerInf_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0)]
    apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
    calc qPochhammerInf (-X : R⟦X⟧) X ^ 3 * ((phi6 R).expand 2 (by decide) + 2 * negSubst R (sigma6 R))
        = qPochhammerInf (-X : R⟦X⟧) X ^ 2 *
          (qPochhammerInf (-X : R⟦X⟧) X * ((phi6 R).expand 2 (by decide) + 2 * negSubst R (sigma6 R))) := by ring
      _ = (qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X ^ 2) * S := by rw [← hM']; ring
      _ = ramanujanPsi R * S := by rw [← hpsi_fac]
      _ = fTheta (X : R⟦X⟧) (X ^ 2) := h17
      _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) ^ 3 *
          fTheta (X : R⟦X⟧) (X ^ 2) := by rw [euler_odd_distinct R, one_pow, one_mul]
      _ = qPochhammerInf (-X : R⟦X⟧) X ^ 3 *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 *
            (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * fTheta (X : R⟦X⟧) (X ^ 2))) := by ring
      _ = _ := by rw [chiNeg_mul_fTheta12_eq_phiNeg3 R]
  have happly := congrArg (negSubst R) hneg_id
  have hexp2_neg : negSubst R ((phi6 R).expand 2 (by decide)) = (phi6 R).expand 2 (by decide) := by
    ext d
    by_cases h2 : 2 ∣ d
    · obtain ⟨k, rfl⟩ := h2
      rw [coeff_negSubst, PowerSeries.coeff_expand_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, mul_zero]
  have hchi_neg : negSubst R (qPochhammerInf (X : R⟦X⟧) (X ^ 2)) = ramanujanChi R := by
    rw [negSubst_qPochhammerInf, negSubst_X, map_pow, negSubst_X,
      show (-X : R⟦X⟧) ^ 2 = X ^ 2 by ring, ramanujanChi]
  have hphi3_neg : negSubst R ((negSubst R (ramanujanPhi R)).expand 3 (by decide)) =
      (ramanujanPhi R).expand 3 (by decide) := by
    ext d
    by_cases h3 : 3 ∣ d
    · obtain ⟨k, rfl⟩ := h3
      rw [coeff_negSubst, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, coeff_negSubst,
        ← mul_assoc, ← pow_add,
        show 3 * k + k = 2 * (2 * k) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3, mul_zero]
  simp only [map_add, map_mul, map_pow, map_ofNat, negSubst_negSubst, hexp2_neg, hchi_neg, hphi3_neg] at happly
  exact happly

/-- Exact relation `twoMu6(X) = φ₆(X²) - 2 σ₆(-X)` (from `lovejoy_1_5_at_one` at `s = 1`). -/
theorem twoMu6_eq_phi6_expand2_sub_two_sigma6_neg (R : Type*) [CommRing R] :
    twoMu6 R = (phi6 R).expand 2 (by decide) - 2 * negSubst R (sigma6 R) := by
  have hM := lovejoy_1_5_at_one R 1 (by ring)
  simp only [Int.cast_one, one_mul, neg_one_mul, mul_one] at hM
  change qPochhammerInf (X : R⟦X⟧) X * twoMu6 R = _ at hM
  have hcc : (qPochhammerInf (X : R⟦X⟧) X).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X
  exact (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel hM

/-- Catalog ID: LN_p013_mt6_03 -/
theorem LN_p013_mt6_03 (R : Type*) [CommRing R] : LN_p013_mt6_03_statement R := by
  unfold LN_p013_mt6_03_statement
  have h02 := LN_p013_mt6_02 R
  unfold LN_p013_mt6_02_statement at h02
  have hmu := congrArg (negSubst R) (twoMu6_eq_phi6_expand2_sub_two_sigma6_neg R)
  have hexp2_neg : negSubst R ((phi6 R).expand 2 (by decide)) = (phi6 R).expand 2 (by decide) := by
    ext d
    by_cases h2 : 2 ∣ d
    · obtain ⟨k, rfl⟩ := h2
      rw [coeff_negSubst, PowerSeries.coeff_expand_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, mul_zero]
  simp only [map_sub, map_mul, map_ofNat, negSubst_negSubst, hexp2_neg] at hmu
  linear_combination h02 - hmu

end Lovejoy15AtOne

end LostNotebook.MockTheta.SixthOrder
