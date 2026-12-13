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

private lemma two_mul_choose2' (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  cases m with
  | zero => rfl
  | succ k => rw [Nat.add_sub_cancel, mul_comm (k + 1) k]; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

private lemma mul_invOfUnit_eq_of_cross' {a b c d : R⟦X⟧}
    (hb : b.constantCoeff = 1) (hd : d.constantCoeff = 1) (h : a * d = c * b) :
    a * PowerSeries.invOfUnit b 1 = c * PowerSeries.invOfUnit d 1 := by
  apply (isUnit_of_constantCoeff_eq_one (by simp [hb, hd] : (b * d).constantCoeff = 1)).mul_right_cancel
  linear_combination h + (a * d) * invOfUnit_mul_of_eq_one hb - (c * b) * invOfUnit_mul_of_eq_one hd

private lemma coeff_pow_mul_eq_zero' {a b : R⟦X⟧} (ha : a.constantCoeff = 0) {k d : ℕ} (hd : d < k) :
    (a ^ k * b).coeff d = 0 := by
  rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt ha hd

private lemma lovejoy_1_5_even_part {q T : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf (-(T * q ^ 2)) (q ^ 2) *
        psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (2 * (n * n)) * qPochhammer (q ^ 2) (q ^ 4) n *
          PowerSeries.invOfUnit (qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) 1) =
      qPochhammerInf q q * qPochhammerInf (-q) (q ^ 2) *
        psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-T) (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hTq2 : (-(T * q ^ 2)).constantCoeff = 0 := by simp [hq]
  have hq2_sq : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have hA3 := andrews_heine_A3_hom (b := q ^ 2) (c := -(T * q ^ 2)) (q := q ^ 2)
    (t := (0 : R⟦X⟧)) (u := q ^ 2) hq2 hTq2 hq2 (by simp) hq2
  rw [hq2_sq, qPochhammerInf_zero_left, mul_one] at hA3
  have hL : psSum (fun n ↦ qPochhammerHom (0 : R⟦X⟧) (q ^ 2) (q ^ 4) n * qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 4) (q ^ 4) n * qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) 1) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (2 * (n * n)) * qPochhammer (q ^ 2) (q ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer (-(T * q ^ 2)) (q ^ 2) (2 * n)) 1) := by
    refine psSum_congr fun n ↦ ?_
    rw [qPochhammerHom_zero_left]
    refine mul_invOfUnit_eq_of_cross'
      (by simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (q ^ 4).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one hTq2]) (constantCoeff_qPochhammer_eq_one hTq2 _) ?_
    have hpoch := qPochhammer_even_odd_split (q ^ 2) (q ^ 2) n
    rw [hq2_sq, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at hpoch
    have hexp : 2 * n + 4 * (n * (n - 1) / 2) = 2 * (n * n) := by
      have e1 := two_mul_choose2' n
      cases n with | zero => simp | succ k => rw [Nat.add_sub_cancel] at e1 ⊢; nlinarith
    rw [hpoch, show (-(q ^ 2)) ^ n = (-1 : R⟦X⟧) ^ n * q ^ (2 * n) by rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul],
      ← pow_mul, ← hexp, pow_add]; ring
  have hR_pref : qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 4) =
      qPochhammerInf q q * qPochhammerInf (-q) (q ^ 2) := by
    have h1 := (qPochhammerInf_sq_eq_mul_neg (a := q) hq2).symm; rw [hq2_sq] at h1
    have h2 := qPochhammerInf_even_odd_split (a := q) hq; rw [show q * q = q ^ 2 by ring] at h2
    rw [h1, h2]; ring
  have hR_sum : psSum (fun m ↦ qPochhammerHom (q ^ 2) (-(T * q ^ 2)) (q ^ 2) m * qPochhammer (0 : R⟦X⟧) (q ^ 4) m *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 4) m) 1) =
      psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-T) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k) 1) := by
    refine psSum_congr fun k ↦ ?_
    have hhom := qPochhammerHom_mul_factor (q ^ 2) (-T) (q ^ 2) k
    rw [show q ^ 2 * (-T) = -(T * q ^ 2) by ring, ← pow_mul] at hhom
    have h1 := (qPochhammer_sq_eq_mul_neg (a := q) (q := q ^ 2) k).symm; rw [hq2_sq] at h1
    have h2 := qPochhammer_even_odd_split q q k; rw [show q * q = q ^ 2 by ring] at h2
    rw [qPochhammer_zero_left, mul_one, hhom, show qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 4) k =
      qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k by rw [h1, h2]; ring]
  rw [hL, hR_pref, hR_sum] at hA3; exact hA3

private lemma lovejoy_1_5_odd_part {q T : R⟦X⟧} (hq : q.constantCoeff = 0) :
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
  have hL_pref : qPochhammerInf (-(q ^ 2)) (-q) * qPochhammerInf (q ^ 2) (q ^ 2) * (1 - q) =
      qPochhammerInf q q * qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
    have h1 := qPochhammerInf_even_odd_split (a := -(q ^ 2)) (q := -q) (by simp [hq])
    rw [hnegq_sq, show -(q ^ 2) * (-q) = q ^ 3 by ring] at h1
    have hshift := (qPochhammerInf_shift (a := q) hq2).symm; rw [show q * q ^ 2 = q ^ 3 by ring] at hshift
    have h2 := qPochhammerInf_even_odd_split (a := q) hq; rw [show q * q = q ^ 2 by ring] at h2
    rw [h1, h2]; linear_combination qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2) * hshift
  have hL_sum : psSum (fun n ↦ qPochhammerHom (q ^ 2) (-(T * q ^ 3)) (q ^ 2) n *
        qPochhammer (0 : R⟦X⟧) (-q) (2 * n) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-(q ^ 2)) (-q) (2 * n)) 1) =
      (1 - q) * psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1) := by
    rw [← psSum_mul_left _ (fun n d hd ↦ by rw [mul_assoc]; exact coeff_pow_mul_eq_zero' hq (by omega))]
    refine psSum_congr fun k ↦ ?_
    have hhom := qPochhammerHom_mul_factor (q ^ 2) (-(T * q)) (q ^ 2) k
    rw [show q ^ 2 * (-(T * q)) = -(T * q ^ 3) by ring, ← pow_mul] at hhom
    rw [qPochhammer_zero_left, mul_one, hhom, ← mul_assoc (1 - q), ← mul_assoc (1 - q)]
    refine mul_invOfUnit_eq_of_cross'
      (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one (by simp [hq] : (-(q ^ 2)).constantCoeff = 0)])
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one (by simp [hq] : (-(q ^ 2)).constantCoeff = 0)]) ?_
    have hodd : qPochhammer q q (2 * k + 1) = (1 - q) * qPochhammer (q ^ 2) q (2 * k) := by
      rw [qPochhammer_succ', show q * q = q ^ 2 by ring]
    have h1 := qPochhammer_even_odd_split (q ^ 2) q k; rw [show q ^ 2 * q = q ^ 3 by ring] at h1
    have h2 := qPochhammer_even_odd_split (-(q ^ 2)) (-q) k; rw [hnegq_sq, show -(q ^ 2) * (-q) = q ^ 3 by ring] at h2
    rw [hodd, h1, h2]; ring
  have hshift_Tq : qPochhammerInf (-(T * q)) (q ^ 2) = (1 + T * q) * qPochhammerInf (-(T * q ^ 3)) (q ^ 2) := by
    have h := qPochhammerInf_shift (a := -(T * q)) hq2
    rw [show (1 : R⟦X⟧) - -(T * q) = 1 + T * q by ring, show -(T * q) * q ^ 2 = -(T * q ^ 3) by ring] at h; exact h
  have hR_sum : q * psSum (fun m ↦ qPochhammerHom (0 : R⟦X⟧) (-(q ^ 2)) (-q) m *
        qPochhammer (q ^ 2) (q ^ 2) m *
        PowerSeries.invOfUnit (qPochhammer (-q) (-q) m * qPochhammer (-(T * q ^ 3)) (q ^ 2) m) 1) =
      -((1 + T * q) * psSum (fun m ↦ (-q) ^ ((m + 1) * (m + 2) / 2) * qPochhammer q (-q) m *
        PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1)) := by
    rw [← psSum_mul_left _ (fun m d hd ↦ by
        rw [qPochhammerHom_zero_left, neg_neg, mul_assoc, mul_assoc]; exact coeff_pow_mul_eq_zero' hq2 hd),
      ← neg_mul (1 + T * q), ← psSum_mul_left _ (fun m d hd ↦ by
        have e := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
        rw [show m + 1 + 1 = m + 2 by omega] at e
        rw [mul_assoc]; exact coeff_pow_mul_eq_zero' (by simp [hq]) (by nlinarith))]
    refine psSum_congr fun m ↦ ?_
    rw [qPochhammerHom_zero_left, neg_neg, ← mul_assoc q, ← mul_assoc q, ← mul_assoc q,
      ← mul_assoc (-(1 + T * q)), ← mul_assoc (-(1 + T * q))]
    refine mul_invOfUnit_eq_of_cross'
      (by simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (-q).constantCoeff = 0), constantCoeff_qPochhammer_eq_one hTq3])
      (constantCoeff_qPochhammer_eq_one (by simp [hq]) _) ?_
    have hpoch_shift : qPochhammer (-(T * q)) (q ^ 2) (m + 1) = (1 + T * q) * qPochhammer (-(T * q ^ 3)) (q ^ 2) m := by
      rw [qPochhammer_succ', show (1 : R⟦X⟧) - -(T * q) = 1 + T * q by ring, show -(T * q) * q ^ 2 = -(T * q ^ 3) by ring]
    have hsq := (qPochhammer_sq_eq_mul_neg (a := q) (q := -q) m).symm; rw [hnegq_sq] at hsq
    have hexp : 2 * m + 1 + m * (m - 1) / 2 = (m + 1) * (m + 2) / 2 := by
      have e1 := two_mul_choose2' m
      have e2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
      rw [show m + 1 + 1 = m + 2 by omega] at e2
      cases m with | zero => simp | succ k => rw [Nat.add_sub_cancel] at e1 ⊢; nlinarith
    have hpow : -q * (q ^ 2) ^ m * (-q) ^ (m * (m - 1) / 2) = (-q) ^ ((m + 1) * (m + 2) / 2) := by
      rw [← hnegq_sq, ← pow_mul, ← pow_succ', ← pow_add, hexp]
    rw [hpoch_shift, hsq, ← hpow]; ring
  rw [hL_sum] at hA3
  set S₁ := psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
    PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1)
  set S₂ := psSum (fun m ↦ (-q) ^ ((m + 1) * (m + 2) / 2) * qPochhammer q (-q) m *
    PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1)
  linear_combination (q * S₁) * hL_pref.symm + q * hA3 + qPochhammerInf (-(T * q ^ 3)) (q ^ 2) * hR_sum + S₂ * hshift_Tq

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
  have hord_a : ∀ n d, d < n → (a n).coeff d = 0 := fun n d hd ↦ by
    dsimp only [a]; rw [mul_comm]
    exact coeff_mul_eq_zero_of_right_forall_le fun j hj ↦
      constantCoeff_qPochhammerHom_pow (by simp [hT]) (by simp [hq]) n j (by omega)
  have hL_sum : psSum (fun n ↦ qPochhammerHom (-T) (-q) (q ^ 2) n * qPochhammer (PowerSeries.C s * q) q n *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (0 : R⟦X⟧) q n) 1) = psSum a := by
    refine psSum_congr fun n ↦ ?_
    rw [qPochhammer_zero_left, mul_one]; dsimp only [a]
    refine mul_invOfUnit_eq_of_cross' (constantCoeff_qPochhammer_eq_one hq2 _)
      (constantCoeff_qPochhammer_eq_one (by simp [hq]) _) ?_
    have hsq_s := (qPochhammer_sq_eq_mul_neg (a := PowerSeries.C s * q) (q := q) n).symm
    rw [show (PowerSeries.C s * q) ^ 2 = PowerSeries.C s ^ 2 * q ^ 2 by ring, hs2, one_mul,
      show -(PowerSeries.C s * q) = -PowerSeries.C s * q by ring] at hsq_s
    rw [hsq_s]; ring
  have htele : (1 + T) * psSum a =
      1 + psSum (fun n ↦ qPochhammerHom (-T) (-q) (q ^ 2) n *
        (PowerSeries.C s * T * q ^ (n + 1) + q ^ (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q (n + 1)) 1) := by
    have ha0 : a 0 = 1 := by simp [a, qPochhammerHom, qPochhammer, invOfUnit_one_eq_one]
    have hstep : ∀ n, T * a n + a (n + 1) =
        qPochhammerHom (-T) (-q) (q ^ 2) n * (PowerSeries.C s * T * q ^ (n + 1) + q ^ (2 * n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (-PowerSeries.C s * q) q (n + 1)) 1 := fun n ↦ by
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
      have hc0 := invOfUnit_mul_of_eq_one hcc0
      have hc1 := invOfUnit_mul_of_eq_one hcc1
      rw [add_mul, mul_assoc (qPochhammerHom (-T) (-q) (q ^ 2) (n + 1)), hc1, mul_one,
        mul_assoc (qPochhammerHom (-T) (-q) (q ^ 2) n * _), hc1, mul_one, hp1, hh1]
      linear_combination (T * qPochhammerHom (-T) (-q) (q ^ 2) n * (1 + PowerSeries.C s * q ^ (n + 1))) * hc0
    rw [show (1 + T) * psSum a = psSum a + T * psSum a by ring,
      ← psSum_mul_left _ hord_a, psSum_succ hord_a, ha0, add_assoc, add_comm (psSum fun n ↦ a (n + 1)),
      ← psSum_add]; exact congrArg (1 + ·) (psSum_congr hstep)
  have hEv_sum : psSum (fun k ↦ qPochhammerHom (PowerSeries.C s * q) (0 : R⟦X⟧) q (2 * k) *
        qPochhammer (-T) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k) 1) =
      psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-T) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k) * qPochhammer (-q) (q ^ 2) k) 1) :=
    psSum_congr fun k ↦ by rw [qPochhammerHom_zero_right, mul_pow, pow_mul, hs2, one_pow, one_mul]
  have hOd_sum : psSum (fun k ↦ qPochhammerHom (PowerSeries.C s * q) (0 : R⟦X⟧) q (2 * k + 1) *
        qPochhammer (-(T * q)) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1) =
      PowerSeries.C s * (q * psSum (fun k ↦ q ^ (2 * k) * qPochhammer (-(T * q)) (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer q q (2 * k + 1) * qPochhammer (-(q ^ 2)) (q ^ 2) k) 1)) := by
    rw [← mul_assoc, ← psSum_mul_left _ (fun k d hd ↦ by rw [mul_assoc]; exact coeff_pow_mul_eq_zero' hq (by omega))]
    exact psSum_congr fun k ↦ by rw [qPochhammerHom_zero_right, pow_succ, mul_pow, pow_mul, hs2, one_pow, one_mul]; ring
  rw [hL_sum, hEv_sum, hOd_sum] at hA1
  have hshift_T : qPochhammerInf (-T) (q ^ 2) = (1 + T) * qPochhammerInf (-(T * q ^ 2)) (q ^ 2) := by
    have h := qPochhammerInf_shift (a := -T) hq2
    rw [show (1 : R⟦X⟧) - (-T) = 1 + T by ring, show (-T) * q ^ 2 = -(T * q ^ 2) by ring] at h; exact h
  have hcc_cancel : (qPochhammerInf (-(T * q)) (q ^ 2) * qPochhammerInf (-(T * q ^ 2)) (q ^ 2)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammerInf_eq_one (by simp [hq] : (-(T * q)).constantCoeff = 0),
      constantCoeff_qPochhammerInf_eq_one (by simp [hq] : (-(T * q ^ 2)).constantCoeff = 0)]
  apply (isUnit_of_constantCoeff_eq_one hcc_cancel).mul_left_cancel
  have hEv := lovejoy_1_5_even_part (T := T) hq
  have hOd := lovejoy_1_5_odd_part (T := T) hq
  linear_combination qPochhammerInf q q * hA1 -
    qPochhammerInf q q * qPochhammerInf (-(T * q)) (q ^ 2) * qPochhammerInf (-(T * q ^ 2)) (q ^ 2) * htele -
    qPochhammerInf q q * qPochhammerInf (-(T * q)) (q ^ 2) * psSum a * hshift_T -
    qPochhammerInf (PowerSeries.C s * q) q * qPochhammerInf (-(T * q)) (q ^ 2) * hEv +
    qPochhammerInf (PowerSeries.C s * q) q * qPochhammerInf (-T) (q ^ 2) * PowerSeries.C s * hOd -
    qPochhammerInf (PowerSeries.C s * q) q * PowerSeries.C s * qPochhammerInf (-(T * q)) (q ^ 2) *
      psSum (fun m ↦ (-q) ^ ((m + 1) * (m + 2) / 2) * qPochhammer q (-q) m *
        PowerSeries.invOfUnit (qPochhammer (-(T * q)) (q ^ 2) (m + 1)) 1) * hshift_T

end Lovejoy15General

/-! ### Section 2: Specialization `T = 1` via Kronecker Substitution and `LN_p013_mt6_02` / `03` -/

section Lovejoy15AtOne

private lemma constantCoeff_map_eq {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f : A⟦X⟧) : (PowerSeries.map φ f).constantCoeff = φ f.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]

private lemma map_qPochhammerInf_eq {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {a q : A⟦X⟧} (hq : q.constantCoeff = 0) :
    PowerSeries.map φ (qPochhammerInf a q) = qPochhammerInf (PowerSeries.map φ a) (PowerSeries.map φ q) := by
  have hqB : (PowerSeries.map φ q).constantCoeff = 0 := by rw [constantCoeff_map_eq, hq, map_zero]
  ext d
  rw [PowerSeries.coeff_map, ← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := d + 1) (Nat.lt_succ_self d),
    ← coeff_qPochhammer_eq_coeff_qPochhammerInf hqB (N := d + 1) (Nat.lt_succ_self d), ← PowerSeries.coeff_map]
  congr 1; simp [qPochhammer, map_prod]

private lemma map_invOfUnit_eq {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {u : A⟦X⟧} (hu : u.constantCoeff = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit u 1) = PowerSeries.invOfUnit (PowerSeries.map φ u) 1 := by
  have huB : (PowerSeries.map φ u).constantCoeff = 1 := by rw [constantCoeff_map_eq, hu, map_one]
  exact (isUnit_of_constantCoeff_eq_one huB).mul_left_cancel <| by
    rw [← map_mul, mul_invOfUnit_of_eq_one hu, map_one, mul_invOfUnit_of_eq_one huB]

private lemma map_psSum_eq {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f : ℕ → A⟦X⟧) :
    PowerSeries.map φ (psSum f) = psSum fun n ↦ PowerSeries.map φ (f n) := by
  ext d; simp [PowerSeries.coeff_map, coeff_psSum, map_sum]

private lemma kroneckerHom_ord_of_ord (M : ℕ) (hM : 0 < M) {f : ℕ → (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n k, k < n → (f n).coeff k = 0) :
    ∀ n k, k < n → (kroneckerHom M hM (f n)).coeff k = 0 := fun n k hk ↦ by
  rw [kroneckerHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lt : j < n := by
    have : j ≤ k / M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have := Nat.div_le_self k M; omega
  rw [hf n j hj_lt, Polynomial.coeff_zero]

private lemma negSubst_expand_two' {R : Type*} [CommRing R] (f : R⟦X⟧) :
    negSubst R (f.expand 2 (by decide)) = f.expand 2 (by decide) := by
  ext d
  by_cases h2 : 2 ∣ d
  · obtain ⟨k, rfl⟩ := h2
    rw [coeff_negSubst, PowerSeries.coeff_expand_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, mul_zero]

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
    let φ := Int.castRingHom R
    have hmap := congrArg (PowerSeries.map φ) hZ
    have hmp_phi6 : PowerSeries.map φ (phi6 ℤ) = phi6 R := by
      unfold phi6; rw [map_psSum_eq]; refine psSum_congr fun n ↦ ?_
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X,
        map_invOfUnit_eq φ (constantCoeff_qPochhammer_eq_one (by simp) _)]
      simp [qPochhammer, map_prod, PowerSeries.map_X]
    have hmp_sigma6 : PowerSeries.map φ (negSubst ℤ (sigma6 ℤ)) = negSubst R (sigma6 R) := by
      have hms : PowerSeries.map φ (sigma6 ℤ) = sigma6 R := by
        unfold sigma6; rw [map_psSum_eq]; refine psSum_congr fun n ↦ ?_
        rw [map_mul, map_mul, map_pow, PowerSeries.map_X,
          map_invOfUnit_eq φ (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X _)]
        simp [qPochhammer, map_prod, PowerSeries.map_X]
      ext d; rw [PowerSeries.coeff_map, coeff_negSubst, coeff_negSubst, map_mul, map_pow, map_neg, map_one,
        ← PowerSeries.coeff_map, hms]
    rw [map_mul, map_mul, map_qPochhammerInf_eq φ PowerSeries.constantCoeff_X,
      map_qPochhammerInf_eq φ PowerSeries.constantCoeff_X, map_add, map_one, map_psSum_eq, map_sub,
      PowerSeries.map_expand, hmp_phi6, map_mul, map_mul, map_mul, map_ofNat, map_intCast,
      hmp_sigma6, PowerSeries.map_X] at hmap
    convert hmap using 2
    refine congrArg (1 + ·) (psSum_congr fun n ↦ ?_)
    rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_add, map_mul, map_intCast,
      map_pow, map_pow, PowerSeries.map_X, map_invOfUnit_eq φ (constantCoeff_qPochhammer_eq_one (by simp) _)]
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
  have hB_TX : DegBound 0 (T * X) := degBound_shift_mul hB_T
    (fun m hm ↦ by rw [PowerSeries.coeff_X]; split_ifs <;> simp <;> omega)
    (fun m hm ↦ by have hm0 : m = 0 := by omega
                   subst hm0; simp [PowerSeries.coeff_X])
  have hB_TX2 : DegBound 0 (T * X ^ 2) := by simpa [pow_two, mul_assoc] using degBound_mul hB_TX hB_X
  have hB_LHS : DegBound 1 LHS_P := by
    have h0 : DegBound 0 LHS_P := by
      dsimp only [LHS_P]
      have h1 := degBound_qPochhammerInf_zero PowerSeries.constantCoeff_X hB_X hB_X
      have h2 : DegBound 0 (1 + psSum fun n ↦ qPochhammerHom (-T) (-X) (X ^ 2) n *
          (cs * T * X ^ (n + 1) + X ^ (2 * n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1) := by
        refine degBound_add (degBound_one 0) (degBound_psSum _ fun n ↦ ?_)
        have hA : DegBound 0 (qPochhammerHom (-T) (-X) (X ^ 2) n * (cs * T * X ^ (n + 1) + X ^ (2 * n + 1))) := by
          refine degBound_shift_mul (degBound_qPochhammerHom_T_X n) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
          · rw [map_add, show cs * T * (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1) =
                PowerSeries.C (Polynomial.C s * Polynomial.X) * X ^ (n + 1) by dsimp only [cs, T]; rw [← map_mul],
              PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow]
            have hd1 : (Polynomial.C s * Polynomial.X).natDegree ≤ 1 := le_trans Polynomial.natDegree_mul_le (by simp)
            split_ifs
            · refine le_trans (Nat.add_le_add_right (Polynomial.natDegree_add_le _ _) n) ?_
              simp only [Polynomial.natDegree_one]; omega
            · simp only [add_zero]; omega
            · simp only [zero_add, Polynomial.natDegree_one]; omega
            · simp; omega
          · rw [map_add, show cs * T * (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1) = (cs * T) * X ^ (n + 1) by ring,
              coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega),
              PowerSeries.coeff_X_pow, ite_eq_right (by omega), add_zero]
        have hD : DegBound 0 (PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1) :=
          degBound_invOfUnit_zero (constantCoeff_qPochhammer_eq_one (by simp) _)
            (degBound_qPochhammer_zero (by simpa using degBound_mul (degBound_neg hB_cs) hB_X) hB_X (n + 1))
        simpa using degBound_mul hA hD
      simpa using degBound_mul h1 h2
    exact fun m ↦ le_trans (h0 m) (by omega)
  have hB_RHS : DegBound 1 RHS_P := by
    dsimp only [RHS_P]
    have hpref := degBound_qPochhammerInf_zero PowerSeries.constantCoeff_X (by simpa using degBound_mul hB_cs hB_X) hB_X
    have hphi : DegBound 0 (psSum fun n ↦ (-1 : (Polynomial ℤ)⟦X⟧) ^ n * X ^ (2 * (n * n)) *
        qPochhammer (X ^ 2) (X ^ 4) n * PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1) :=
      degBound_psSum _ fun n ↦ by
        have h1 : DegBound 0 ((-1 : (Polynomial ℤ)⟦X⟧) ^ n * X ^ (2 * (n * n))) := by
          simpa using degBound_mul (degBound_pow_zero (degBound_neg (degBound_one 0)) n) (degBound_pow_zero hB_X (2 * (n * n)))
        have h2 : DegBound 0 ((-1 : (Polynomial ℤ)⟦X⟧) ^ n * X ^ (2 * (n * n)) * qPochhammer (X ^ 2) (X ^ 4) n) := by
          simpa using degBound_mul h1 (degBound_qPochhammer_zero hB_X2 hB_X4 n)
        have h3 : DegBound 0 (PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1) :=
          degBound_invOfUnit_zero (constantCoeff_qPochhammer_eq_one (by simp) _)
            (degBound_qPochhammer_zero (degBound_neg hB_TX2) hB_X2 (2 * n))
        simpa using degBound_mul h2 h3
    have hsig : DegBound 0 (psSum fun m ↦ (-X) ^ ((m + 1) * (m + 2) / 2) * qPochhammer X (-X) m *
        PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1) :=
      degBound_psSum _ fun m ↦ by
        have h1 : DegBound 0 ((-X : (Polynomial ℤ)⟦X⟧) ^ ((m + 1) * (m + 2) / 2) * qPochhammer X (-X) m) := by
          simpa using degBound_mul (degBound_pow_zero (degBound_neg hB_X) ((m + 1) * (m + 2) / 2))
            (degBound_qPochhammer_zero hB_X (degBound_neg hB_X) m)
        have h2 : DegBound 0 (PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1) :=
          degBound_invOfUnit_zero (constantCoeff_qPochhammer_eq_one (by simp) _)
            (degBound_qPochhammer_zero (degBound_neg hB_TX) hB_X2 (m + 1))
        simpa using degBound_mul h1 h2
    have h1T : DegBound 1 (cs * (1 + T)) := by simpa using degBound_mul hB_cs (degBound_add (degBound_one 1) hB_T)
    have hsub : DegBound 1 ((psSum fun n ↦ (-1 : (Polynomial ℤ)⟦X⟧) ^ n * X ^ (2 * (n * n)) *
        qPochhammer (X ^ 2) (X ^ 4) n * PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1) -
      cs * (1 + T) * psSum fun m ↦ (-X) ^ ((m + 1) * (m + 2) / 2) * qPochhammer X (-X) m *
        PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1) :=
      degBound_sub (fun m ↦ le_trans (hphi m) (by omega)) (by simpa using degBound_mul h1T hsig)
    simpa using degBound_mul hpref hsub
  have hPoly : LHS_P = RHS_P := by
    apply PowerSeries.ext; intro d; set M := d + 2; have hM : 0 < M := by omega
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
        PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1).coeff k = 0 := fun n k hk ↦ by
      set inv := PowerSeries.invOfUnit (qPochhammer (-cs * X) X (n + 1)) 1
      rw [mul_add, add_mul, map_add,
        show qPochhammerHom (-T) (-X) (X ^ 2) n * (cs * T * (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1)) * inv =
          (X : (Polynomial ℤ)⟦X⟧) ^ (n + 1) * (qPochhammerHom (-T) (-X) (X ^ 2) n * (cs * T) * inv) by ring,
        show qPochhammerHom (-T) (-X) (X ^ 2) n * (X : (Polynomial ℤ)⟦X⟧) ^ (2 * n + 1) * inv =
          (X : (Polynomial ℤ)⟦X⟧) ^ (2 * n + 1) * (qPochhammerHom (-T) (-X) (X ^ 2) n * inv) by ring,
        coeff_pow_mul_eq_zero' PowerSeries.constantCoeff_X (by omega),
        coeff_pow_mul_eq_zero' PowerSeries.constantCoeff_X (by omega), add_zero]
    have hord2 : ∀ n k, k < n → ((-1 : (Polynomial ℤ)⟦X⟧) ^ n * X ^ (2 * (n * n)) *
        qPochhammer (X ^ 2) (X ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer (-(T * X ^ 2)) (X ^ 2) (2 * n)) 1).coeff k = 0 := fun n k hk ↦ by
      rw [mul_comm ((-1 : (Polynomial ℤ)⟦X⟧) ^ n), mul_assoc, mul_assoc]
      exact coeff_pow_mul_eq_zero' PowerSeries.constantCoeff_X (by nlinarith)
    have hord3 : ∀ m k, k < m → (((-X : (Polynomial ℤ)⟦X⟧) ^ ((m + 1) * (m + 2) / 2)) *
        qPochhammer X (-X) m *
        PowerSeries.invOfUnit (qPochhammer (-(T * X)) (X ^ 2) (m + 1)) 1).coeff k = 0 := fun m k hk ↦ by
      have e := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
      rw [show m + 1 + 1 = m + 2 by omega] at e
      rw [mul_assoc]; exact coeff_pow_mul_eq_zero' (by simp) (by nlinarith)
    dsimp only [LHS_P, RHS_P]
    rw [map_mul, map_add, map_one, kroneckerHom_qPochhammerInf M hM PowerSeries.constantCoeff_X, hK_X,
      kroneckerHom_psSum M hM _ hord1 (kroneckerHom_ord_of_ord M hM hord1),
      map_mul, map_sub, map_mul, map_mul, map_add, map_one,
      kroneckerHom_qPochhammerInf M hM PowerSeries.constantCoeff_X, map_mul, hK_cs, hK_X, hK_T,
      kroneckerHom_psSum M hM _ hord2 (kroneckerHom_ord_of_ord M hM hord2),
      kroneckerHom_psSum M hM _ hord3 (kroneckerHom_ord_of_ord M hM hord3)]
    convert hgen using 2
    · refine congrArg (1 + ·) (psSum_congr fun n ↦ ?_)
      rw [map_mul, map_mul, map_add, map_mul, map_mul, map_pow, map_pow, kroneckerHom_qPochhammerHom,
        kroneckerHom_invOfUnit M hM (constantCoeff_qPochhammer_eq_one (by simp) _),
        kroneckerHom_qPochhammer, map_neg, map_neg, map_mul, map_neg, map_pow, hK_T, hK_cs, hK_X]
    · congr 1
      · refine psSum_congr fun n ↦ ?_
        rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, kroneckerHom_qPochhammer,
          map_pow, map_pow, hK_X, kroneckerHom_invOfUnit M hM (constantCoeff_qPochhammer_eq_one (by simp) _),
          kroneckerHom_qPochhammer, map_neg, map_mul, map_pow, hK_T, hK_X]
      · congr 1; refine psSum_congr fun m ↦ ?_
        rw [map_mul, map_mul, map_pow, map_neg, hK_X, kroneckerHom_qPochhammer, map_neg, hK_X,
          kroneckerHom_invOfUnit M hM (constantCoeff_qPochhammer_eq_one (by simp) _),
          kroneckerHom_qPochhammer, map_neg, map_mul, map_pow, hK_T, hK_X]
  -- Evaluate `hPoly : LHS_P = RHS_P` at `T = 1`!
  let ev : (Polynomial ℤ)⟦X⟧ →+* ℤ⟦X⟧ := PowerSeries.map (Polynomial.evalRingHom 1)
  have hev := congrArg ev hPoly
  have hev_T : ev T = (1 : ℤ⟦X⟧) := by ext d; simp [ev, T, PowerSeries.coeff_one]
  have hev_cs : ev cs = (s : ℤ⟦X⟧) := by rw [show cs = (s : (Polynomial ℤ)⟦X⟧) by simp [cs], map_intCast]
  have hev_X : ev (X : (Polynomial ℤ)⟦X⟧) = (X : ℤ⟦X⟧) := PowerSeries.map_X _
  have hphi6_exp2 : (phi6 ℤ).expand 2 (by decide) =
      psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (2 * (n * n)) * qPochhammer (X ^ 2) (X ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1 := by
    unfold phi6
    have hterm : ∀ n, ((-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (n * n) * qPochhammer X (X ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)) 1).expand 2 (by decide) =
        (-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (2 * (n * n)) * qPochhammer (X ^ 2) (X ^ 4) n *
          PowerSeries.invOfUnit (qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1 := fun n ↦ by
      have hcc := constantCoeff_qPochhammer_eq_one (a := (-X : ℤ⟦X⟧)) (q := X) (by simp) (2 * n)
      have hcc2 := constantCoeff_qPochhammer_eq_one (a := -(X : ℤ⟦X⟧) ^ 2) (q := X ^ 2) (by simp) (2 * n)
      have hpe : (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)).expand 2 (by decide) = qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * n) := by
        simp [qPochhammer, map_prod, PowerSeries.expand_X]
      have hexp_inv : (PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)) 1).expand 2 (by decide) =
          PowerSeries.invOfUnit (qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1 :=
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
      rw [← hterm n, PowerSeries.coeff_expand_mul, mul_comm ((-1 : ℤ⟦X⟧) ^ n), mul_assoc, mul_assoc]
      exact coeff_pow_mul_eq_zero' PowerSeries.constantCoeff_X (by nlinarith)
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, coeff_psSum, map_sum]; symm
      exact Finset.sum_eq_zero fun n _ ↦ by rw [← hterm n, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2]
  have hsig6_neg : negSubst ℤ (sigma6 ℤ) =
      psSum fun m ↦ (-X : ℤ⟦X⟧) ^ ((m + 1) * (m + 2) / 2) * qPochhammer X (-X) m *
        PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (m + 1)) 1 := by
    unfold sigma6
    have hneg_ps : negSubst ℤ (psSum fun n ↦ (X : ℤ⟦X⟧) ^ triNat (n + 1) *
          qPochhammer (-X : ℤ⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (n + 1)) 1) =
        psSum fun n ↦ negSubst ℤ ((X : ℤ⟦X⟧) ^ triNat (n + 1) *
          qPochhammer (-X : ℤ⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (n + 1)) 1) := by
      ext d; rw [coeff_negSubst, coeff_psSum, coeff_psSum, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (coeff_negSubst ℤ _ d).symm
    rw [hneg_ps]; refine psSum_congr fun m ↦ ?_
    have hcc := constantCoeff_qPochhammer_eq_one (a := (X : ℤ⟦X⟧)) (q := X ^ 2) PowerSeries.constantCoeff_X (m + 1)
    have hcc' := constantCoeff_qPochhammer_eq_one (a := (-X : ℤ⟦X⟧)) (q := X ^ 2) (by simp) (m + 1)
    have hp1 : negSubst ℤ (qPochhammer (-X : ℤ⟦X⟧) X m) = qPochhammer (X : ℤ⟦X⟧) (-X) m := by
      simp [qPochhammer, map_prod, negSubst_X, sub_eq_add_neg]
    have hp2 : negSubst ℤ (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (m + 1)) = qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (m + 1) := by
      simp [qPochhammer, map_prod, negSubst_X, show (-X : ℤ⟦X⟧) ^ 2 = X ^ 2 by ring]
    have hinv_neg : negSubst ℤ (PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (m + 1)) 1) =
        PowerSeries.invOfUnit (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (m + 1)) 1 :=
      (isUnit_of_constantCoeff_eq_one hcc').mul_left_cancel <| by
        rw [← hp2, ← map_mul, mul_invOfUnit_of_eq_one hcc, map_one, hp2, mul_invOfUnit_of_eq_one hcc']
    rw [map_mul, map_mul, map_pow, negSubst_X, hp1, hinv_neg]; rfl
  dsimp only [LHS_P, RHS_P] at hev
  rw [map_mul, map_add, map_one, map_qPochhammerInf_eq _ PowerSeries.constantCoeff_X, hev_X, map_psSum_eq,
    map_mul, map_sub, map_mul, map_mul, map_add, map_one,
    map_qPochhammerInf_eq _ PowerSeries.constantCoeff_X, map_mul, hev_cs, hev_X, hev_T, map_psSum_eq, map_psSum_eq] at hev
  rw [hphi6_exp2, hsig6_neg]
  convert hev using 2
  · refine congrArg (1 + ·) (psSum_congr fun n ↦ ?_)
    have hhom : ev (qPochhammerHom (-T) (-X) (X ^ 2) n) = (-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n := by
      rw [show ev (qPochhammerHom (-T) (-X) (X ^ 2) n) = qPochhammerHom (-1 : ℤ⟦X⟧) (-X) (X ^ 2) n by
        simp [ev, qPochhammerHom, map_prod, hev_T, hev_X]]
      simpa [neg_one_mul] using qPochhammerHom_mul_factor (-1 : ℤ⟦X⟧) (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) n
    rw [map_mul, map_mul, map_add, map_mul, map_mul, map_pow, map_pow, hhom, hev_cs, hev_T, hev_X, mul_one,
      map_invOfUnit_eq _ (constantCoeff_qPochhammer_eq_one (by simp) _)]
    congr 1; simp [ev, qPochhammer, map_prod, hev_cs, hev_X]
  · congr 1
    · refine psSum_congr fun n ↦ ?_
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hev_X,
        map_invOfUnit_eq _ (constantCoeff_qPochhammer_eq_one (by simp) _)]
      congr 1
      · congr 1; simp [ev, qPochhammer, map_prod, hev_X]
      · simp [ev, qPochhammer, map_prod, hev_T, hev_X]
    · rw [show (2 : ℤ⟦X⟧) * (s : ℤ⟦X⟧) = (s : ℤ⟦X⟧) * (1 + 1) by ring]
      congr 1; refine psSum_congr fun m ↦ ?_
      rw [map_mul, map_mul, map_pow, map_neg, hev_X, map_invOfUnit_eq _ (constantCoeff_qPochhammer_eq_one (by simp) _)]
      congr 1
      · congr 1; simp [ev, qPochhammer, map_prod, hev_X]
      · simp [ev, qPochhammer, map_prod, hev_T, hev_X]

/-- Elementary theta product identity: `(X; X²)_∞ · f(X, X²) = φ(-X³)`. -/
private lemma chiNeg_mul_fTheta12_eq_phiNeg3 (R : Type*) [CommRing R] :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * fTheta (X : R⟦X⟧) (X ^ 2) =
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
  have hphi_neg : negSubst R (ramanujanPhi R) * qPochhammerInf (-X : R⟦X⟧) X = qPochhammerInf (X : R⟦X⟧) X := by
    have hphi : negSubst R (ramanujanPhi R) = fTheta (-X : R⟦X⟧) (-X : R⟦X⟧) := by
      rw [(Core.BilateralTheta.fTheta_X_X_eq_ramanujanPhi R).symm]
      change negSubst R (fTheta (X : R⟦X⟧) X) = _; unfold fTheta
      rw [map_mul, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf]; simp [negSubst_X]
    rw [hphi]; unfold fTheta
    have hsp := qPochhammerInf_even_odd_split (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X
    rw [show (X : R⟦X⟧) * X = X ^ 2 by ring] at hsp
    rw [neg_neg, show (-X : R⟦X⟧) * (-X) = X ^ 2 by ring, hsp]
    linear_combination qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * euler_odd_distinct R
  have hphi3 : (negSubst R (ramanujanPhi R)).expand 3 (by decide) * qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3) =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 3) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hphi_neg
    rw [map_mul, expand_qPochhammerInf' 3 (by decide) PowerSeries.constantCoeff_X,
      expand_qPochhammerInf' 3 (by decide) PowerSeries.constantCoeff_X, map_neg, PowerSeries.expand_X] at h
    exact h
  have hmod3 := qPochhammerInf_mod3_split (a := (-X : R⟦X⟧)) PowerSeries.constantCoeff_X
  rw [show (-X : R⟦X⟧) * X = -(X ^ 2) by ring, show (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) by ring] at hmod3
  apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp : (-(X : R⟦X⟧) ^ 3).constantCoeff = 0))).mul_right_cancel
  rw [hphi3]; unfold fTheta; rw [show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring]
  linear_combination qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 3) * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * hmod3.symm + euler_odd_distinct R)

/-- Catalog ID: LN_p013_mt6_02 -/
theorem LN_p013_mt6_02 (R : Type*) [CommRing R] : LN_p013_mt6_02_statement R := by
  unfold LN_p013_mt6_02_statement
  have hM := lovejoy_1_5_at_one R (-1) (by ring)
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg, one_mul] at hM
  set S : R⟦X⟧ := 1 + psSum fun n ↦ (-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
      ((X : R⟦X⟧) ^ (2 * n + 1) - X ^ (n + 1)) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1)) 1
  have hM' : qPochhammerInf (X : R⟦X⟧) X * S =
      qPochhammerInf (-X : R⟦X⟧) X * ((phi6 R).expand 2 (by decide) + 2 * negSubst R (sigma6 R)) := by
    convert hM using 2
    · exact congrArg (1 + ·) (psSum_congr fun n ↦ by ring)
    · ring
  have hpsi_fac : ramanujanPsi R = qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X ^ 2 := by
    apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X)).mul_left_cancel
    rw [ramanujanPsi_mul_qPochhammerInf R, eulerProdPow, (qPochhammerInf_sq_eq_mul_neg (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X).symm]
    linear_combination -(qPochhammerInf (X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X) * euler_odd_distinct R
  have hneg_id : (phi6 R).expand 2 (by decide) + 2 * negSubst R (sigma6 R) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
    have hcc : (qPochhammerInf (-X : R⟦X⟧) X ^ 3).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammerInf_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0)]
    apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
    have heod3 : (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) ^ 3 = 1 := by
      rw [euler_odd_distinct R, one_pow]
    linear_combination -qPochhammerInf (-X : R⟦X⟧) X ^ 2 * hM' - S * hpsi_fac + lovejoy_1_7 R -
      fTheta (X : R⟦X⟧) (X ^ 2) * heod3 +
      qPochhammerInf (-X : R⟦X⟧) X ^ 3 * qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * chiNeg_mul_fTheta12_eq_phiNeg3 R
  have happly := congrArg (negSubst R) hneg_id
  have hchi_neg : negSubst R (qPochhammerInf (X : R⟦X⟧) (X ^ 2)) = ramanujanChi R := by
    rw [negSubst_qPochhammerInf, negSubst_X, map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 2 = X ^ 2 by ring, ramanujanChi]
  have hphi3_neg : negSubst R ((negSubst R (ramanujanPhi R)).expand 3 (by decide)) =
      (ramanujanPhi R).expand 3 (by decide) := by
    ext d
    by_cases h3 : 3 ∣ d
    · obtain ⟨k, rfl⟩ := h3
      rw [coeff_negSubst, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, coeff_negSubst,
        ← mul_assoc, ← pow_add, show 3 * k + k = 2 * (2 * k) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3, mul_zero]
  simpa only [map_add, map_mul, map_pow, map_ofNat, negSubst_negSubst, negSubst_expand_two', hchi_neg, hphi3_neg] using happly

/-- Exact relation `twoMu6(X) = φ₆(X²) - 2 σ₆(-X)` (from `lovejoy_1_5_at_one` at `s = 1`). -/
theorem twoMu6_eq_phi6_expand2_sub_two_sigma6_neg (R : Type*) [CommRing R] :
    twoMu6 R = (phi6 R).expand 2 (by decide) - 2 * negSubst R (sigma6 R) := by
  have hM := lovejoy_1_5_at_one R 1 (by ring)
  simp only [Int.cast_one, one_mul, neg_one_mul, mul_one] at hM
  change qPochhammerInf (X : R⟦X⟧) X * twoMu6 R = _ at hM
  exact (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X)).mul_left_cancel hM

/-- Catalog ID: LN_p013_mt6_03 -/
theorem LN_p013_mt6_03 (R : Type*) [CommRing R] : LN_p013_mt6_03_statement R := by
  unfold LN_p013_mt6_03_statement
  have h02 := LN_p013_mt6_02 R; unfold LN_p013_mt6_02_statement at h02
  have hmu := congrArg (negSubst R) (twoMu6_eq_phi6_expand2_sub_two_sigma6_neg R)
  simp only [map_sub, map_mul, map_ofNat, negSubst_negSubst, negSubst_expand_two'] at hmu
  linear_combination h02 - hmu

end Lovejoy15AtOne

end LostNotebook.MockTheta.SixthOrder
