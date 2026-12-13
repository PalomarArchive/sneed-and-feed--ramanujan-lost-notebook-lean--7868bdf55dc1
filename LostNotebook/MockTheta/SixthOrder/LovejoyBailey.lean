/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra
public import LostNotebook.Core.BilateralTheta

/-!
# Slater Bailey Pairs and Lovejoy's Rogers–Ramanujan-Type Identities (1.7), (1.8)

Proves the two Rogers–Ramanujan-type identities required by Lovejoy (2009) for the 6th-order
mock theta relations on Lost Notebook p. 13 and Berndt–Chan's companion identity:

* `lovejoy_1_8`: `ψ(q) · ∑_{n ≥ 0} (-q)^n (q; q²)_n / (q; q)_n = ψ(q³)`.
* `lovejoy_1_7`: `ψ(q) · (1 + ∑_{n ≥ 0} (-1)^n (q; q²)_n (q^{2n+1} - q^{n+1}) / (q; q)_{n+1}) = f(q, q²)`.

Both follow directly from `bailey_lemma_weak` and `bailey_lemma_two_param_gen` without analytic
limits or Cesàro summation.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

section LovejoyBailey

variable {R : Type*} [CommRing R]

private lemma expand_invOfUnit_of_eq_one {k : ℕ} (hk : k ≠ 0) {u : R⟦X⟧}
    (hu : u.constantCoeff = 1) :
    (PowerSeries.invOfUnit u 1).expand k hk = PowerSeries.invOfUnit (u.expand k hk) 1 := by
  have hu' : (u.expand k hk).constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, hu]
  apply (isUnit_of_constantCoeff_eq_one hu').mul_left_cancel
  rw [← map_mul, mul_invOfUnit_of_eq_one hu, map_one, mul_invOfUnit_of_eq_one hu']

private lemma expand_qPochhammer' (k : ℕ) (hk : k ≠ 0) (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammer a q n).expand k hk = qPochhammer (a.expand k hk) (q.expand k hk) n := by
  simp [qPochhammer, map_prod]

/-- **2-Parameter Bailey's Lemma** without requiring `w.constantCoeff = 0` (since `ρ₁, ρ₂` already
have zero constant term, so `ρ₁ w`, `ρ₂ w`, and `w ρ₁ ρ₂` all have zero constant term). -/
private theorem bailey_lemma_two_param_gen {a ρ₁ ρ₂ w q : R⟦X⟧}
    (hρ₁ : ρ₁.constantCoeff = 0) (hρ₂ : ρ₂.constantCoeff = 0)
    (hq : q.constantCoeff = 0) (haq : a * q = ρ₁ * ρ₂ * w)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair a q α β) :
    IsBaileyPair a q
      (fun n ↦ qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * w ^ n *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 * α n)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
        ∑ k ∈ Finset.range (n + 1),
          qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
            PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * β k) := by
  intro n
  dsimp only
  have hρ₂w : (ρ₂ * w).constantCoeff = 0 := by simp [hρ₂]
  have hρ₁w : (ρ₁ * w).constantCoeff = 0 := by simp [hρ₁]
  have hsub : ∑ k ∈ Finset.range (n + 1),
      qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
        PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * β k =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if r ≤ k then
          α r * (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpair k, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      have hinv : PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
          (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])]
        congr 1; ring
      rw [← hinv]; ring
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [hsub, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfilter : ∑ k ∈ Finset.range (n + 1),
      (if r ≤ k then
        α r * (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1)
      else 0) =
      ∑ k ∈ Finset.Ico r (n + 1),
        α r * (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilter, Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
  have hprod_cc : (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)).constantCoeff = 0 := by simp [hρ₁]
  have hreindex : ∑ m ∈ Finset.range (n - r + 1),
      α r * (qPochhammer ρ₁ q (r + m) * qPochhammer ρ₂ q (r + m) * qPochhammer w q (n - (r + m)) *
        w ^ (r + m) *
        PowerSeries.invOfUnit
          (qPochhammer q q (n - (r + m)) * qPochhammer q q (r + m - r) *
            qPochhammer (a * q) q (r + m + r)) 1) =
      (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r * α r *
        PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1) *
        ∑ m ∈ Finset.range (n - r + 1),
          qPochhammer (ρ₁ * q ^ r) q m * qPochhammer (ρ₂ * q ^ r) q m *
            qPochhammer w q (n - r - m) * w ^ m *
            PowerSeries.invOfUnit
              (qPochhammer q q m * qPochhammer q q (n - r - m) *
                qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : n - (r + m) = n - r - m := by omega
    have h2 : r + m - r = m := by omega
    have h3 : r + m + r = 2 * r + m := by omega
    have hpoch_aq : qPochhammer (a * q) q (2 * r + m) =
        qPochhammer (a * q) q (2 * r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m := by
      rw [qPochhammer_add, haq]
      congr 2
      have hq2 : q ^ (2 * r) = q ^ r * q ^ r := by rw [two_mul, pow_add]
      rw [hq2]; ring
    have hinv : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
        PowerSeries.invOfUnit
          (qPochhammer q q m * qPochhammer q q (n - r - m) *
            qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m) 1 =
        PowerSeries.invOfUnit
          (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer (a * q) q (2 * r + m)) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hprod_cc])]
      congr 1; rw [hpoch_aq]; ring
    rw [h1, h2, h3, qPochhammer_add ρ₁ q r m, qPochhammer_add ρ₂ q r m, pow_add]
    calc α r * (qPochhammer ρ₁ q r * qPochhammer (ρ₁ * q ^ r) q m *
          (qPochhammer ρ₂ q r * qPochhammer (ρ₂ * q ^ r) q m) *
          qPochhammer w q (n - r - m) * (w ^ r * w ^ m) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer (a * q) q (2 * r + m)) 1)
        = (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r * α r) *
            (qPochhammer (ρ₁ * q ^ r) q m * qPochhammer (ρ₂ * q ^ r) q m *
              qPochhammer w q (n - r - m) * w ^ m) *
            (PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer q q m * qPochhammer q q (n - r - m) *
                  qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m) 1) := by
            rw [hinv]; ring
      _ = _ := by ring
  rw [hreindex, qPfaffSaalschutz (by simp [hρ₁]) (by simp [hρ₂]) hq (n - r)]
  have hpoch_1 : qPochhammer (ρ₂ * w) q n =
      qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₂ * q ^ r * w) q (n - r) := by
    have hadd : n = r + (n - r) := by omega
    conv_lhs => rw [hadd, qPochhammer_add]
    congr 2; ring
  have hpoch_2 : qPochhammer (ρ₁ * w) q n =
      qPochhammer (ρ₁ * w) q r * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r) := by
    have hadd : n = r + (n - r) := by omega
    conv_lhs => rw [hadd, qPochhammer_add]
    congr 2; ring
  have hpoch_aq : qPochhammer (a * q) q (n + r) =
      qPochhammer (a * q) q (2 * r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r) := by
    have hadd : n + r = 2 * r + (n - r) := by omega
    rw [hadd, qPochhammer_add, haq]
    congr 2
    have hq2 : q ^ (2 * r) = q ^ r * q ^ r := by rw [two_mul, pow_add]
    rw [hq2]; ring
  have hinv_aq : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
      PowerSeries.invOfUnit
        (qPochhammer q q (n - r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1 =
      PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 := by
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hprod_cc])]
    congr 1; rw [hpoch_aq]; ring
  have hinv_den : PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
      (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)) =
      PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 := by
    have hsplit : qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n =
        (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) *
        (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)) := by
      rw [hpoch_1, hpoch_2]; ring
    have hcc1 : (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hρ₂w, constantCoeff_qPochhammer_eq_one hρ₁w]
    have hcc2 : (qPochhammer (ρ₂ * q ^ r * w) q (n - r) *
        qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp [hρ₂] : (ρ₂ * q ^ r * w).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp [hρ₁] : (w * (ρ₁ * q ^ r)).constantCoeff = 0)]
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2, mul_assoc, invOfUnit_mul_of_eq_one hcc2, mul_one]
  calc PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
        (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r * α r *
          PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
          (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1))
      = qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
          (PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
            (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r))) *
          α r *
          (PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1) := by
          ring
    _ = _ := by rw [hinv_den, hinv_aq]

private lemma scaledUnitBaileyPair_qq {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair q q
      (fun r ↦ (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ (2 * r + 1)))
      (fun n ↦ if n = 0 then 1 - q else 0) := by
  have hinv := bailey_inversion_of_constantCoeff_zero hq hq (fun n ↦ if n = 0 then 1 - q else 0)
  intro n
  rw [hinv n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; dsimp only
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.add_zero, Nat.sub_zero, ite_true]
    have h1q : (1 - q).constantCoeff = 1 := by simp [hq]
    have hqq : (qPochhammer q q r).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq r
    calc (1 - q * q ^ (2 * r)) * PowerSeries.invOfUnit (1 - q) 1 *
          (qPochhammer q q r * (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q r) 1 * (1 - q))
        = (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q * q ^ (2 * r)) *
            (PowerSeries.invOfUnit (1 - q) 1 * (1 - q)) *
            (qPochhammer q q r * PowerSeries.invOfUnit (qPochhammer q q r) 1) := by ring
      _ = (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ (2 * r + 1)) := by
            rw [invOfUnit_mul_of_eq_one h1q, mul_invOfUnit_of_eq_one hqq, mul_one, mul_one,
              ← pow_succ']
  · intro j _ hj0; rw [ite_eq_right hj0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot

private lemma slaterA3_baileyPair {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair q q
      (fun r ↦ (-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r + 1) / 2) * (1 - q ^ (2 * r + 1)))
      (fun n ↦ (1 - q) * PowerSeries.invOfUnit (qPochhammer q q n) 1) := by
  have h := bailey_lemma_weak hq (scaledUnitBaileyPair_qq hq)
  refine (h.congr_alpha fun r ↦ ?_).congr_beta fun n ↦ ?_
  · have hexp : r + r * r + r * (r - 1) / 2 = r * (3 * r + 1) / 2 := by
      have h1 : 2 ∣ r * (r - 1) := by
        cases r with
        | zero => simp
        | succ k => rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
      have h2 : 2 ∣ r * (3 * r + 1) := by
        rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk]; exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · rw [hk]; exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      have hmul : 2 * (r + r * r) + r * (r - 1) = r * (3 * r + 1) := by
        cases r with
        | zero => simp
        | succ k => rw [Nat.add_sub_cancel]; ring
      omega
    calc q ^ r * q ^ (r * r) * ((-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ (2 * r + 1)))
        = (-1 : R⟦X⟧) ^ r * (q ^ r * q ^ (r * r) * q ^ (r * (r - 1) / 2)) * (1 - q ^ (2 * r + 1)) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, hexp]
  · rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro k _ hk0; rw [ite_eq_right hk0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

private lemma slaterA1_baileyPair_sq (R : Type*) [CommRing R] :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ if r = 0 then 1 else (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) := by
  have hunit2 : IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ (unitBaileyAlpha R r).expand 2 (by decide))
      (fun n ↦ if n = 0 then 1 else 0) := by
    intro n
    have h := congrArg (PowerSeries.expand 2 (by decide)) (unitBaileyPair R n)
    have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
    have hcc : ∀ r, (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (1 * X) X (n + r)).constantCoeff = 1 :=
      fun r ↦ by simp [constantCoeff_qPochhammer_eq_one hq]
    rw [map_sum] at h
    have hhb : (unitBaileyBeta R n).expand 2 (by decide) = if n = 0 then 1 else 0 := by
      cases n <;> simp [unitBaileyBeta]
    rw [hhb] at h
    dsimp only
    rw [h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, expand_invOfUnit_of_eq_one (by decide) (hcc r), map_mul,
      expand_qPochhammer', expand_qPochhammer', map_mul, map_one, PowerSeries.expand_X]
  have h := bailey_lemma_weak (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0) hunit2
  refine (h.congr_alpha fun r ↦ ?_).congr_beta fun n ↦ ?_
  · cases r with
    | zero => simp [unitBaileyAlpha]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, unitBaileyAlpha, one_pow, one_mul, map_mul, map_pow,
        map_neg, map_one, map_add, PowerSeries.expand_X]
      have hexp : 2 * ((k + 1) * (k + 1)) + 2 * ((k + 1) * k / 2) = (k + 1) * (3 * (k + 1) - 1) := by
        have hd : 2 ∣ (k + 1) * k := by rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
        have h1 : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' hd
        have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
        rw [h1, hsub]; ring
      calc ((X : R⟦X⟧) ^ 2) ^ ((k + 1) * (k + 1)) *
            ((-1 : R⟦X⟧) ^ (k + 1) * (X ^ 2) ^ ((k + 1) * k / 2) * (1 + (X ^ 2) ^ (k + 1)))
          = (-1 : R⟦X⟧) ^ (k + 1) * (X ^ (2 * ((k + 1) * (k + 1))) * X ^ (2 * ((k + 1) * k / 2))) *
              (1 + X ^ (2 * (k + 1))) := by simp only [← pow_mul]; ring
        _ = _ := by rw [← pow_add, hexp]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; rw [ite_eq_right hk0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

lemma qPochhammer_sq_eq_mul_neg {a q : R⟦X⟧} (n : ℕ) :
    qPochhammer a q n * qPochhammer (-a) q n = qPochhammer (a ^ 2) (q ^ 2) n := by
  unfold qPochhammer
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, mul_comm 2 k, pow_mul]; ring

lemma qPochhammerInf_sq_eq_mul_neg {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q * qPochhammerInf (-a) q = qPochhammerInf (a ^ 2) (q ^ 2) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  ext d
  rw [coeff_mul_eq_of_forall_coeff_eq
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega : s < d + 1)).symm)
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega : s < d + 1)).symm),
      qPochhammer_sq_eq_mul_neg (d + 1), coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (Nat.lt_succ_self d)]

/-- **Lovejoy (2009), Eq. (1.8)** over any commutative ring `R`:
`ψ(q) · ∑_{n ≥ 0} (-q)^n (q; q²)_n / (q; q)_n = ψ(q³)`. -/
theorem lovejoy_1_8 (R : Type*) [CommRing R] :
    ramanujanPsi R * psSum (fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1) =
      (ramanujanPsi R).expand 3 (by decide) := by
  suffices hexp2 : (ramanujanPsi R).expand 2 (by decide) *
      psSum (fun n ↦ (-(X : R⟦X⟧) ^ 2) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) =
      (ramanujanPsi R).expand 6 (by decide) by
    have hL : (psSum fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1).expand 2 (by decide) =
        psSum fun n ↦ (-(X : R⟦X⟧) ^ 2) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 := by
      have hord : ∀ n d, d < n → ((-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1).coeff d = 0 := by
        intro n d hd
        rw [show (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 =
            (qPochhammer (X : R⟦X⟧) (X ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1) * (-X) ^ n by ring]
        exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
      have hord2 : ∀ n d, d < n → ((-(X : R⟦X⟧) ^ 2) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1).coeff d = 0 := by
        intro n d hd
        rw [show (-(X : R⟦X⟧) ^ 2) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 =
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) * (-(X ^ 2)) ^ n by ring]
        exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
      have hterm : ∀ n, ((-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1).expand 2 (by decide) =
          (-(X : R⟦X⟧) ^ 2) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 := fun n ↦ by
        have hcc : (qPochhammer (X : R⟦X⟧) X n).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X n
        rw [map_mul, map_mul, map_pow, map_neg, PowerSeries.expand_X,
          expand_qPochhammer', expand_invOfUnit_of_eq_one (by decide) hcc, expand_qPochhammer',
          map_pow, PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring]
      ext d
      by_cases h2 : 2 ∣ d
      · obtain ⟨k, rfl⟩ := h2
        rw [PowerSeries.coeff_expand_mul, coeff_psSum_eq_sum hord (Nat.lt_succ_self k),
          coeff_psSum_eq_sum hord2 (by omega : 2 * k < 2 * k + 1), map_sum, map_sum]
        have hsub : ∑ n ∈ Finset.range (2 * k + 1),
            ((-(X : R⟦X⟧) ^ 2) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1).coeff (2 * k) =
            ∑ n ∈ Finset.range (k + 1),
              ((-(X : R⟦X⟧) ^ 2) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1).coeff (2 * k) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot ↦ ?_
          rw [Finset.mem_range, not_lt] at hnot
          rw [show (-(X : R⟦X⟧) ^ 2) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 =
              ((-1 : R⟦X⟧) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) * X ^ (2 * n) by
              rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]; ring]
          exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
        rw [hsub]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [← hterm n, PowerSeries.coeff_expand_mul]
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, coeff_psSum, map_sum]
        symm
        exact Finset.sum_eq_zero fun n _ ↦ by
          rw [← hterm n, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2]
    ext n
    have h := congrArg (PowerSeries.coeff (2 * n)) hexp2
    rw [← hL, ← map_mul, PowerSeries.coeff_expand_mul,
      show (ramanujanPsi R).expand 6 (by decide) =
          ((ramanujanPsi R).expand 3 (by decide)).expand 2 (by decide) by
        rw [expand_expand_eq],
      PowerSeries.coeff_expand_mul] at h
    exact h
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hq4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hpsi2_mul : (ramanujanPsi R).expand 2 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) =
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 4) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_qPochhammerInf R)
    rw [map_mul, eulerProdPow, expand_qPochhammerInf' 2 (by decide) hq2,
      expand_qPochhammerInf' 2 (by decide) hq2] at h
    simpa [map_pow, ← pow_mul, mul_comm] using h
  apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one hq2)).mul_left_cancel
  rw [← mul_assoc, mul_comm (qPochhammerInf _ _), hpsi2_mul]
  have hbp := bailey_lemma_two_param_gen (a := (X : R⟦X⟧) ^ 2) (ρ₁ := (X : R⟦X⟧)) (ρ₂ := (-X : R⟦X⟧))
    (w := -(X : R⟦X⟧) ^ 2) (q := (X : R⟦X⟧) ^ 2)
    PowerSeries.constantCoeff_X (by simp) hq2 (by ring) (slaterA3_baileyPair hq2)
  have hprod_poch : ∀ k : ℕ, qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) (X ^ 2) k =
      qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k := fun k ↦ by
    have h := qPochhammer_sq_eq_mul_neg (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) k
    rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h; exact h
  have hprod_den : ∀ k : ℕ, qPochhammer (-X * -(X ^ 2) : R⟦X⟧) (X ^ 2) k *
      qPochhammer (X * -(X ^ 2) : R⟦X⟧) (X ^ 2) k = qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) k := fun k ↦ by
    have h1 : (-X : R⟦X⟧) * -(X ^ 2) = X ^ 3 := by ring
    have h2 : (X : R⟦X⟧) * -(X ^ 2) = -(X ^ 3) := by ring
    rw [h1, h2]
    have h := qPochhammer_sq_eq_mul_neg (a := (X : R⟦X⟧) ^ 3) (q := (X : R⟦X⟧) ^ 2) k
    rw [show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h
    exact h
  have h1q2_shift : ∀ k : ℕ, (1 - (X : R⟦X⟧) ^ 2) * qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) k =
      qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k * (1 - (X : R⟦X⟧) ^ (4 * k + 2)) := by
    intro k
    have hl : (1 - (X : R⟦X⟧) ^ 2) * qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) k =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (k + 1) := by
      rw [qPochhammer_succ', show (X : R⟦X⟧) ^ 2 * X ^ 4 = X ^ 6 by ring]
    rw [hl, qPochhammer_succ, ← pow_mul, ← pow_add, show 2 + 4 * k = 4 * k + 2 by ring]
  have hpsi6_sum : (ramanujanPsi R).expand 6 (by decide) =
      psSum (fun r ↦ (X : R⟦X⟧) ^ (3 * r * r + 3 * r)) := by
    ext d
    by_cases h6 : 6 ∣ d
    · obtain ⟨m, rfl⟩ := h6
      rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi, coeff_psSum, map_sum]
      have htri_eq : ∀ r : ℕ, 3 * r * r + 3 * r = 6 * triNat r := fun r ↦ by
        have := two_mul_triNat r; nlinarith
      simp_rw [htri_eq, PowerSeries.coeff_X_pow]
      by_cases hex : ∃ r, triNat r = m
      · obtain ⟨r, rfl⟩ := hex
        rw [ite_eq_left ⟨r, rfl⟩, Finset.sum_eq_single r]
        · simp
        · intro k _ hne; rw [ite_eq_right]
          intro heq; have hk : triNat k = triNat r := by omega
          have h1 := two_mul_triNat k; have h2 := two_mul_triNat r
          exact hne (by nlinarith)
        · intro hnot; have h1 := two_mul_triNat r
          exact absurd (Finset.mem_range.mpr (by nlinarith)) hnot
      · rw [ite_eq_right hex]; symm
        exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right]; intro heq; exact hex ⟨k, by omega⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd 6 (by decide) _ h6, coeff_psSum, map_sum]; symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have h6r : 6 ∣ 3 * r * r + 3 * r := by have := two_mul_triNat r; exact ⟨triNat r, by nlinarith⟩
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun (heq : d = 3 * r * r + 3 * r) ↦ h6 (heq ▸ h6r))]
  have hord_k : ∀ k j, j < k →
      ((-(X : R⟦X⟧) ^ 2) ^ k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1).coeff j = 0 := by
    intro k j hj
    rw [show (-(X : R⟦X⟧) ^ 2) ^ k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
        (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) * (-(X ^ 2)) ^ k by ring]
    exact coeff_mul_pow_eq_zero_of_lt (by simp) hj
  have hord_r : ∀ r j, j < r → ((X : R⟦X⟧) ^ (3 * r * r + 3 * r)).coeff j = 0 := fun r j hj ↦ by
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith)]
  have hq4_split : qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 4) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf (-(X : R⟦X⟧) ^ 2) (X ^ 2) := by
    have h := (qPochhammerInf_sq_eq_mul_neg (a := (X : R⟦X⟧) ^ 2) hq2).symm
    rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h; exact h
  have hshift_22 : (1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) := by
    have h := (qPochhammerInf_shift (a := (X : R⟦X⟧) ^ 2) hq2).symm
    rw [show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by ring] at h; exact h
  have hshift_24 : (1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    have h := (qPochhammerInf_shift (a := (X : R⟦X⟧) ^ 2) hq4).symm
    rw [show (X : R⟦X⟧) ^ 2 * X ^ 4 = X ^ 6 by ring] at h; exact h
  have halpha_simp : ∀ r : ℕ,
      qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) r * (-(X : R⟦X⟧) ^ 2) ^ r *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r) 1 *
        ((-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (3 * r + 1) / 2) * (1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1))) =
      (1 - (X : R⟦X⟧) ^ 2) * (X : R⟦X⟧) ^ (3 * r * r + 3 * r) := by
    intro r
    have hcc6 : (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) r
    apply (isUnit_of_constantCoeff_eq_one hcc6).mul_right_cancel
    have hcan := invOfUnit_mul_of_eq_one hcc6
    have hexp : 2 * r + 2 * (r * (3 * r + 1) / 2) = 3 * r * r + 3 * r := by
      have hd : 2 ∣ r * (3 * r + 1) := by
        rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk]; exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · rw [hk]; exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      have h1 := Nat.mul_div_cancel' hd; linarith
    have hpow2 : (-(X : R⟦X⟧) ^ 2) ^ r * (-1 : R⟦X⟧) ^ r = (X : R⟦X⟧) ^ (2 * r) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      have hsq : (-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ r = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      calc (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r) * (-1 : R⟦X⟧) ^ r
          = ((-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ r) * (X : R⟦X⟧) ^ (2 * r) := by ring
        _ = (X : R⟦X⟧) ^ (2 * r) := by rw [hsq, one_mul]
    calc qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) r * (-(X : R⟦X⟧) ^ 2) ^ r *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r) 1 *
          ((-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (3 * r + 1) / 2) * (1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1))) *
          qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r
        = (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) r * (1 - (X : R⟦X⟧) ^ (4 * r + 2))) *
            (((-(X : R⟦X⟧) ^ 2) ^ r * (-1 : R⟦X⟧) ^ r) * (X : R⟦X⟧) ^ (2 * (r * (3 * r + 1) / 2))) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r) 1 *
              qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r) := by
          rw [← pow_mul, ← pow_mul, show 2 * (2 * r + 1) = 4 * r + 2 by ring]; ring
      _ = ((1 - (X : R⟦X⟧) ^ 2) * qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r) *
            (X : R⟦X⟧) ^ (3 * r * r + 3 * r) := by
          rw [← h1q2_shift r, hpow2, ← pow_add, hexp, hcan, mul_one]
      _ = _ := by ring
  rw [hpsi6_sum]
  ext d
  set N := 2 * d + 1
  have hN := congrArg (fun f ↦
    (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) * f).coeff d) (hbp N)
  dsimp only at hN
  simp_rw [hprod_poch, hprod_den, halpha_simp] at hN
  have hLHS_N : (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
      (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) N) 1 *
        ∑ k ∈ Finset.range (N + 1),
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (N - k) *
            (-(X : R⟦X⟧) ^ 2) ^ k * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)) 1 *
            ((1 - (X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1))).coeff d =
      (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 4) *
        psSum (fun k ↦ (-(X : R⟦X⟧) ^ 2) ^ k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)).coeff d := by
    rw [← mul_assoc, Finset.mul_sum, map_sum]
    have htrunc : (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 4) *
        psSum (fun k ↦ (-(X : R⟦X⟧) ^ 2) ^ k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)).coeff d =
        ∑ k ∈ Finset.range (d + 1),
          (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 4) *
            ((-(X : R⟦X⟧) ^ 2) ^ k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)).coeff d := by
      rw [← map_sum, ← Finset.mul_sum]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
        coeff_psSum_eq_sum hord_k (by omega)
    rw [htrunc]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · intro k _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      have hre : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
            qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) N) 1 *
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (N - k) *
              (-(X : R⟦X⟧) ^ 2) ^ k * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)) 1 *
              ((1 - (X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) =
          (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
            qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) N) 1 *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (N - k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)) 1 *
            ((1 - (X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) *
            (-(X ^ 2)) ^ k := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt (by simp) (by omega)
    · have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hre : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
            qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) N) 1 *
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (N - k) *
              (-(X : R⟦X⟧) ^ 2) ^ k * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)) 1 *
              ((1 - (X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) =
          ((qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)) 1) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) N) 1) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (N - k))) *
            ((-(X : R⟦X⟧) ^ 2) ^ k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by
        calc _ = (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)) 1) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) N) 1) *
            (((1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2)) *
              qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)) *
            ((-(X : R⟦X⟧) ^ 2) ^ k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
          _ = _ := by rw [hshift_22]
      rw [hre]
      refine coeff_mul_eq_of_forall_coeff_eq (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      have hA : ∀ s ≤ j, (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)) 1).coeff s =
          (1 : R⟦X⟧).coeff s := fun s hs ↦ by
        rw [coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (N := N - k) (by omega)).symm)
          (fun _ _ ↦ rfl), mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq2 _)]
      have hB : ∀ s ≤ j, (qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) N) 1).coeff s =
          (1 : R⟦X⟧).coeff s := fun s hs ↦ by
        rw [coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq4 (N := N) (by omega)).symm)
          (fun _ _ ↦ rfl), mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (by simp) _)]
      have hAB : ∀ s ≤ j, ((qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)) 1) *
          (qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) N) 1)).coeff s =
          (1 : R⟦X⟧).coeff s := fun s hs ↦ by
        simpa using coeff_mul_eq_of_forall_coeff_eq (fun t ht ↦ hA t (by omega)) (fun t ht ↦ hB t (by omega))
      have hC : ∀ s ≤ j, (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
          qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)).coeff s =
          (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 4)).coeff s := fun s hs ↦ by
        rw [hq4_split]
        exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun t ht ↦
          coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega)
      simpa using coeff_mul_eq_of_forall_coeff_eq hAB hC
  have hRHS_N : (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
      ∑ r ∈ Finset.range (N + 1),
        (1 - (X : R⟦X⟧) ^ 2) * (X : R⟦X⟧) ^ (3 * r * r + 3 * r) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
            qPochhammer ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2) (X ^ 2) (N + r)) 1).coeff d =
      (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * psSum fun r ↦ (X : R⟦X⟧) ^ (3 * r * r + 3 * r)).coeff d := by
    rw [Finset.mul_sum, map_sum]
    have htrunc : (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
        psSum fun r ↦ (X : R⟦X⟧) ^ (3 * r * r + 3 * r)).coeff d =
        ∑ r ∈ Finset.range (d + 1),
          (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (X : R⟦X⟧) ^ (3 * r * r + 3 * r)).coeff d := by
      rw [← map_sum, ← Finset.mul_sum]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
        coeff_psSum_eq_sum hord_r (by omega)
    rw [htrunc]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      have hre : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
            qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
            ((1 - (X : R⟦X⟧) ^ 2) * (X : R⟦X⟧) ^ (3 * r * r + 3 * r) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
                qPochhammer ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2) (X ^ 2) (N + r)) 1) =
          (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
            qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) * (1 - (X : R⟦X⟧) ^ 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
              qPochhammer ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2) (X ^ 2) (N + r)) 1) *
            (X : R⟦X⟧) ^ (3 * r * r + 3 * r) := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
    · have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hre : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
            qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
            ((1 - (X : R⟦X⟧) ^ 2) * (X : R⟦X⟧) ^ (3 * r * r + 3 * r) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
                qPochhammer ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2) (X ^ 2) (N + r)) 1) =
          ((qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
              qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 2) (N + r)) 1) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (X : R⟦X⟧) ^ (3 * r * r + 3 * r)) := by
        rw [show (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2 = (X : R⟦X⟧) ^ 4 by ring, ← hshift_24]; ring
      rw [hre]
      have h1_unit : ∀ j ≤ d, ((qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
          qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
            qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 2) (N + r)) 1).coeff j = (1 : R⟦X⟧).coeff j := by
        intro j hj
        have hpeq : ∀ s ≤ j, (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
            qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2)).coeff s =
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
              qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 2) (N + r)).coeff s := fun s hs ↦
          coeff_mul_eq_of_forall_coeff_eq
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega)).symm)
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega)).symm)
        rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
          mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq2,
            constantCoeff_qPochhammer_eq_one hq4])]
      simpa using coeff_mul_eq_of_forall_coeff_eq h1_unit (fun _ _ ↦ rfl)
  rw [← hLHS_N, hN, hRHS_N]

private lemma alt_partial_sum_avg {α : Type*} [CommRing α] (c : ℕ → α) (N : ℕ) :
    (∑ k ∈ Finset.range N, (-1 : α) ^ k * c k) + (∑ k ∈ Finset.range (N + 1), (-1 : α) ^ k * c k) =
      c 0 + ∑ k ∈ Finset.range N, (-1 : α) ^ k * (c k - c (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun k ↦ (-1 : α) ^ k * c k) N,
      Finset.sum_range_succ (fun k ↦ (-1 : α) ^ k * c k) (N + 1),
      Finset.sum_range_succ (fun k ↦ (-1 : α) ^ k * (c k - c (k + 1))) N, pow_succ (-1 : α) N]
    linear_combination ih

set_option maxHeartbeats 400000 in
/-- **Lovejoy (2009), Eq. (1.7)** (Cesàro-free form, over any commutative ring `R`):
`ψ(q) · (1 + ∑_{n ≥ 0} (-1)^n (q; q²)_n (q^{2n+1} - q^{n+1}) / (q; q)_{n+1}) = f(q, q²)`. -/
theorem lovejoy_1_7 (R : Type*) [CommRing R] :
    ramanujanPsi R * (1 + psSum fun n ↦ (-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
        ((X : R⟦X⟧) ^ (2 * n + 1) - X ^ (n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1)) 1) =
      fTheta (X : R⟦X⟧) (X ^ 2) := by
  suffices hZ : ramanujanPsi ℤ * (1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
        ((X : ℤ⟦X⟧) ^ (2 * n + 1) - X ^ (n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1) =
      fTheta (X : ℤ⟦X⟧) (X ^ 2) by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hcc : ∀ n, (qPochhammer (X : ℤ⟦X⟧) X (n + 1)).constantCoeff = 1 :=
      fun n ↦ constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1)
    have hf : PowerSeries.map (Int.castRingHom R) (fTheta (X : ℤ⟦X⟧) (X ^ 2)) =
        fTheta (X : R⟦X⟧) (X ^ 2) := by
      unfold fTheta; simp only [map_mul, map_neg, map_pow, PowerSeries.map_X, map_qPochhammerInf]
    rw [map_mul, map_ramanujanPsi, map_add, map_one, map_psSum, hf] at hmap
    refine Eq.trans ?_ hmap
    congr 2; refine psSum_congr fun n ↦ ?_
    simp only [map_mul, map_pow, map_neg, map_one, map_sub, PowerSeries.map_X,
      map_qPochhammer, map_invOfUnit_of_eq_one _ (hcc n)]
  suffices hexp2 : 2 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) *
      (1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
        ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1)) =
      2 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) * (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 2 (by decide)) by
    have h2 : qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) *
        (1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
          ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1) =
        qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) * (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 2 (by decide) := by
      ext d
      have hd := congrArg (PowerSeries.coeff d) hexp2
      have hc2 : ∀ f : ℤ⟦X⟧, (2 * f).coeff d = 2 * f.coeff d := fun f ↦ by
        rw [show (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) from rfl, PowerSeries.coeff_C_mul]
      rw [hc2, hc2] at hd; omega
    have hq2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
    have hpsi2_mul : (ramanujanPsi ℤ).expand 2 (by decide) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) =
        qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_qPochhammerInf ℤ)
      rw [map_mul, eulerProdPow, expand_qPochhammerInf' 2 (by decide) hq2,
        expand_qPochhammerInf' 2 (by decide) hq2] at h
      simpa [map_pow, ← pow_mul, mul_comm] using h
    have hcancel : (ramanujanPsi ℤ).expand 2 (by decide) *
        (1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
          ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1) =
        (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 2 (by decide) := by
      apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one hq2)).mul_left_cancel
      rw [← mul_assoc, mul_comm (qPochhammerInf _ _), hpsi2_mul, h2]
    have hL : (1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
          ((X : ℤ⟦X⟧) ^ (2 * n + 1) - X ^ (n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1).expand 2 (by decide) =
        1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
          ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1 := by
      rw [map_add, map_one]; congr 1
      have hord1 : ∀ n d, d < n → ((-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
            ((X : ℤ⟦X⟧) ^ (2 * n + 1) - X ^ (n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1).coeff d = 0 := by
        intro n d hd
        have hfac : (X : ℤ⟦X⟧) ^ (2 * n + 1) - X ^ (n + 1) = (X ^ n - 1) * X ^ (n + 1) := by
          rw [sub_mul, one_mul, ← pow_add]; congr 1; congr 1; ring
        rw [hfac, show (-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
              ((X ^ n - 1) * X ^ (n + 1)) *
              PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1 =
            ((-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n * (X ^ n - 1) *
              PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1) * X ^ (n + 1) by ring]
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
      have hord2 : ∀ n d, d < n → ((-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
            ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1).coeff d = 0 := by
        intro n d hd
        have hfac : (X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2) = (X ^ (2 * n) - 1) * X ^ (2 * n + 2) := by
          rw [sub_mul, one_mul, ← pow_add]; congr 1; congr 1; ring
        rw [hfac, show (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
              ((X ^ (2 * n) - 1) * X ^ (2 * n + 2)) *
              PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1 =
            ((-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n * (X ^ (2 * n) - 1) *
              PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1) * X ^ (2 * n + 2) by ring]
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
      have hterm : ∀ n, ((-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
            ((X : ℤ⟦X⟧) ^ (2 * n + 1) - X ^ (n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1).expand 2 (by decide) =
          (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
            ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1 := fun n ↦ by
        have hcc : (qPochhammer (X : ℤ⟦X⟧) X (n + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1)
        rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one,
          expand_qPochhammer', map_sub, map_pow, map_pow,
          expand_invOfUnit_of_eq_one (by decide) hcc, expand_qPochhammer',
          map_pow, PowerSeries.expand_X, show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
          ← pow_mul, ← pow_mul, show 2 * (2 * n + 1) = 4 * n + 2 by ring,
          show 2 * (n + 1) = 2 * n + 2 by ring]
      ext d
      by_cases h2d : 2 ∣ d
      · obtain ⟨k, rfl⟩ := h2d
        rw [PowerSeries.coeff_expand_mul, coeff_psSum_eq_sum hord1 (Nat.lt_succ_self k),
          coeff_psSum_eq_sum hord2 (by omega : 2 * k < 2 * k + 1), map_sum, map_sum]
        have hsub : ∑ n ∈ Finset.range (2 * k + 1),
            ((-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
              ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
              PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1).coeff (2 * k) =
            ∑ n ∈ Finset.range (k + 1),
              ((-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
                ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
                PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1).coeff (2 * k) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot ↦ ?_
          rw [Finset.mem_range, not_lt] at hnot
          have hfac : (X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2) = (X ^ (2 * n) - 1) * X ^ (2 * n + 2) := by
            rw [sub_mul, one_mul, ← pow_add]; congr 1; congr 1; ring
          rw [hfac, show (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
                ((X ^ (2 * n) - 1) * X ^ (2 * n + 2)) *
                PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1 =
              ((-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n * (X ^ (2 * n) - 1) *
                PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1) * X ^ (2 * n + 2) by ring]
          exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
        rw [hsub]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [← hterm n, PowerSeries.coeff_expand_mul]
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2d, coeff_psSum, map_sum]; symm
        exact Finset.sum_eq_zero fun n _ ↦ by
          rw [← hterm n, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2d]
    ext n
    have hn := congrArg (PowerSeries.coeff (2 * n)) hcancel
    rw [← hL, ← map_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hn
    exact hn
  have hq2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hq4 : ((X : ℤ⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hbp := bailey_lemma_two_param_gen (a := (1 : ℤ⟦X⟧)) (ρ₁ := (X : ℤ⟦X⟧)) (ρ₂ := (-X : ℤ⟦X⟧))
    (w := (-1 : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 2)
    PowerSeries.constantCoeff_X (by simp) hq2 (by ring) (slaterA1_baileyPair_sq ℤ)
  have hprod_poch : ∀ k : ℕ, qPochhammer (X : ℤ⟦X⟧) (X ^ 2) k * qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) k =
      qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k := fun k ↦ by
    have h := qPochhammer_sq_eq_mul_neg (a := (X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 2) k
    rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h; exact h
  have hprod_den : ∀ k : ℕ, qPochhammer ((-X : ℤ⟦X⟧) * -1) (X ^ 2) k *
      qPochhammer ((X : ℤ⟦X⟧) * -1) (X ^ 2) k = qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k := fun k ↦ by
    rw [mul_neg_one, neg_neg, mul_neg_one]; exact hprod_poch k
  have halpha' : ∀ r : ℕ,
      qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) r * (-1 : ℤ⟦X⟧) ^ r *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) r) 1 *
        (if r = 0 then 1 else (-1 : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))) =
      if r = 0 then 1 else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)) := by
    intro r
    have hcan := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : ℤ⟦X⟧) ^ 4) hq2 r)
    have hsq : (-1 : ℤ⟦X⟧) ^ r * (-1 : ℤ⟦X⟧) ^ r = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    cases r with
    | zero => simp [invOfUnit_one_eq_one]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      calc qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) (k + 1) * (-1 : ℤ⟦X⟧) ^ (k + 1) *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) (k + 1)) 1 *
            ((-1 : ℤ⟦X⟧) ^ (k + 1) * (X : ℤ⟦X⟧) ^ ((k + 1) * (3 * (k + 1) - 1)) * (1 + X ^ (2 * (k + 1))))
          = (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) (k + 1) *
              PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) (k + 1)) 1) *
            ((-1 : ℤ⟦X⟧) ^ (k + 1) * (-1 : ℤ⟦X⟧) ^ (k + 1)) *
            ((X : ℤ⟦X⟧) ^ ((k + 1) * (3 * (k + 1) - 1)) * (1 + X ^ (2 * (k + 1)))) := by ring
        _ = _ := by rw [hcan, hsq, one_mul, one_mul]
  have hf24_eq : (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 2 (by decide) =
      psSum fun r ↦ if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)) := by
    have hjtp := Core.BilateralTheta.jacobi_triple_product_pos_pow ℤ (k := 3) (r := 1) (by decide) (by decide)
    have hf12 : fTheta (X : ℤ⟦X⟧) (X ^ 2) = Core.BilateralTheta.fTheta (X : ℤ⟦X⟧) (X ^ 2) := rfl
    rw [show (3 - 1 : ℕ) = 2 by rfl, pow_one] at hjtp
    rw [hf12, hjtp, Core.BilateralTheta.jtpPosPowSeries, psBilateralSum]
    have h2_pent_sub : ∀ m : ℕ, 2 ∣ (m + 1) * (3 * (m + 1) - 1) := fun m ↦ by
      rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + t + 1) * (3 * t + 1), by ring⟩
      · exact ⟨(t + 1) * (6 * t + 5), by ring⟩
    have h2_pent_add : ∀ m : ℕ, 2 ∣ m * (3 * m + 1) := fun m ↦ by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (3 * (t + t) + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
    have hsplit : (psSum fun n ↦ (X : ℤ⟦X⟧) ^ jtpPowExp 3 1 (n : ℤ)) +
        (psSum fun n ↦ (X : ℤ⟦X⟧) ^ jtpPowExp 3 1 (-(n + 1 : ℤ))) =
        psSum fun r ↦ if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1) / 2) * (1 + X ^ r) := by
      have hpos : ∀ n : ℕ, jtpPowExp 3 1 (n : ℤ) = n * (3 * n + 1) / 2 := fun n ↦ by
        have hc := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (n : ℤ)
        rw [triInt_ofNat] at hc; norm_num at hc
        have ht := two_mul_triNat n
        have hd := Nat.mul_div_cancel' (h2_pent_add n)
        zify at ht hd ⊢; nlinarith
      have hneg : ∀ n : ℕ, jtpPowExp 3 1 (-(n + 1 : ℤ)) = (n + 1) * (3 * (n + 1) - 1) / 2 := fun n ↦ by
        have hc := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (-(n + 1 : ℤ))
        rw [triInt_neg_succ] at hc; norm_num at hc
        rw [show (-1 + -(n : ℤ)) = -((n : ℤ) + 1) by ring] at hc
        have ht := two_mul_triNat n
        have hsub : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        have hd := Nat.mul_div_cancel' (h2_pent_sub n)
        rw [hsub] at hd ⊢
        zify at ht hd ⊢; nlinarith
      have hord_p : ∀ (n d : ℕ), d < n → ((X : ℤ⟦X⟧) ^ jtpPowExp 3 1 (n : ℤ)).coeff d = 0 := by
        intro n d hd; rw [hpos n, PowerSeries.coeff_X_pow, ite_eq_right]
        have h2 := Nat.mul_div_cancel' (h2_pent_add n)
        have : 2 * n ≤ n * (3 * n + 1) := by nlinarith
        omega
      rw [psSum_succ hord_p, hpos 0]
      simp only [Nat.zero_mul, Nat.zero_div, pow_zero]
      rw [add_assoc, ← psSum_add]
      have hord_r : ∀ (r d : ℕ), d < r →
          (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1) / 2) * (1 + X ^ r)).coeff d = 0 := by
        intro r d hd
        cases r with
        | zero => omega
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [mul_comm]
          have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
          have hlt : d < (k + 1) * (3 * (k + 1) - 1) / 2 := by
            have h2 := Nat.mul_div_cancel' (h2_pent_sub k)
            rw [hsub] at h2 ⊢; nlinarith
          exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hlt
      rw [psSum_succ hord_r]; simp only [↓reduceIte, Nat.succ_ne_zero]
      congr 1; refine psSum_congr fun k ↦ ?_
      rw [hpos (k + 1), hneg k, mul_add _ 1, mul_one, ← pow_add, add_comm]
      congr 1
      have ha := Nat.mul_div_cancel' (h2_pent_sub k)
      have hb := Nat.mul_div_cancel' (h2_pent_add (k + 1))
      have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
      rw [hsub] at ha ⊢
      congr 1; nlinarith
    rw [hsplit]
    have hord_a : ∀ (r d : ℕ), d < r →
        (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1) / 2) * (1 + X ^ r)).coeff d = 0 := by
      intro r d hd
      cases r with
      | zero => omega
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [mul_comm]
        have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
        have hlt : d < (k + 1) * (3 * (k + 1) - 1) / 2 := by
          have h2 := Nat.mul_div_cancel' (h2_pent_sub k)
          rw [hsub] at h2 ⊢; nlinarith
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hlt
    have hord_b : ∀ (r d : ℕ), d < r →
        (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))).coeff d = 0 := by
      intro r d hd
      cases r with
      | zero => omega
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [mul_comm]
        have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
        have hlt : d < (k + 1) * (3 * (k + 1) - 1) := by rw [hsub]; nlinarith
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hlt
    have hterm_r : ∀ r, (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1) / 2) * (1 + X ^ r)).expand 2 (by decide) =
        if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)) := fun r ↦ by
      cases r with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, map_mul, map_add, map_one, map_pow,
          PowerSeries.expand_X, ← pow_mul]
        rw [Nat.mul_div_cancel' (h2_pent_sub k)]
    ext d
    by_cases h2d : 2 ∣ d
    · obtain ⟨k, rfl⟩ := h2d
      rw [PowerSeries.coeff_expand_mul, coeff_psSum_eq_sum hord_a (Nat.lt_succ_self k),
        coeff_psSum_eq_sum hord_b (by omega : 2 * k < 2 * k + 1), map_sum, map_sum]
      have hsub : ∑ r ∈ Finset.range (2 * k + 1),
          (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))).coeff (2 * k) =
          ∑ r ∈ Finset.range (k + 1),
            (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))).coeff (2 * k) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot ↦ ?_
        rw [Finset.mem_range, not_lt] at hnot
        cases r with
        | zero => omega
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          rw [mul_comm ((X : ℤ⟦X⟧) ^ _)]
          have hsub : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
          have hlt : 2 * k < (m + 1) * (3 * (m + 1) - 1) := by rw [hsub]; nlinarith
          exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hlt
      rw [hsub]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← hterm_r r, PowerSeries.coeff_expand_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2d, coeff_psSum, map_sum]; symm
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [← hterm_r r, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2d]
  have hq4_split : qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) := by
    have h := (qPochhammerInf_sq_eq_mul_neg (a := (X : ℤ⟦X⟧) ^ 2) hq2).symm
    rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h; exact h
  have hneg1_poch : ∀ m : ℕ, qPochhammer (-1 : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) (m + 1) =
      2 * qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) m := fun m ↦ by
    rw [qPochhammer_succ']
    have h1 : (1 : ℤ⟦X⟧) - -1 = 2 := by ring
    have h2 : (-1 : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ 2 = -(X : ℤ⟦X⟧) ^ 2 := by ring
    rw [h1, h2]
  set c : ℕ → ℤ⟦X⟧ := fun k ↦
    qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k) 1
  have hc_diff : ∀ k : ℕ,
      c k - c (k + 1) =
        qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * ((X : ℤ⟦X⟧) ^ (4 * k + 2) - X ^ (2 * k + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1)) 1 := by
    intro k; dsimp only [c]
    have hcc : (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hq2 (k + 1)
    apply (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel
    have hcan1 := invOfUnit_mul_of_eq_one hcc
    have hcan0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : ℤ⟦X⟧) ^ 2) hq2 k)
    have hp1 : qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1) =
        qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k * (1 - (X : ℤ⟦X⟧) ^ (2 * k + 2)) := by
      rw [qPochhammer_succ, ← pow_mul, ← pow_add, show 2 + 2 * k = 2 * k + 2 by ring]
    have hp2 : qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) (k + 1) =
        qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * (1 - (X : ℤ⟦X⟧) ^ (4 * k + 2)) := by
      rw [qPochhammer_succ, ← pow_mul, ← pow_add, show 2 + 4 * k = 4 * k + 2 by ring]
    have hL1 : qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1) =
        qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * (1 - (X : ℤ⟦X⟧) ^ (2 * k + 2)) := by
      rw [hp1]
      calc qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k *
              PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k) 1 *
              (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k * (1 - (X : ℤ⟦X⟧) ^ (2 * k + 2)))
          = qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k *
              (PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k) 1 *
                qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k) * (1 - (X : ℤ⟦X⟧) ^ (2 * k + 2)) := by ring
        _ = _ := by rw [hcan0, mul_one]
    have hL2 : qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) (k + 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1)) 1 *
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1) =
        qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * (1 - (X : ℤ⟦X⟧) ^ (4 * k + 2)) := by
      rw [mul_assoc, hcan1, mul_one, hp2]
    have hR : qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * ((X : ℤ⟦X⟧) ^ (4 * k + 2) - X ^ (2 * k + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1)) 1 *
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1) =
        qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * ((X : ℤ⟦X⟧) ^ (4 * k + 2) - X ^ (2 * k + 2)) := by
      rw [mul_assoc, hcan1, mul_one]
    rw [sub_mul, hL1, hL2, hR]; ring
  rw [hf24_eq]
  ext d
  set N := 2 * d + 2
  set P : ℤ⟦X⟧ := qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) ^ 2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4)
  set W : ℕ → ℤ⟦X⟧ := fun m ↦
    qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) ^ 2 * qPochhammer (-1 : ℤ⟦X⟧) (X ^ 2) m *
      PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) m) 1
  -- Evaluate `P * (beta'_N + beta'_{N+1})` on both sides!
  have hRHS_M : ∀ M : ℕ, 2 * d + 2 ≤ M →
      (P * ∑ r ∈ Finset.range (M + 1),
        (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - r) *
            qPochhammer (1 * (X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M + r)) 1).coeff d =
      (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
        psSum fun r ↦ if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))).coeff d := by
    intro M hM
    have hord_r : ∀ r j, j < r →
        (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))).coeff j = 0 := by
      intro r j hj
      cases r with
      | zero => omega
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [mul_comm]
        have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by rw [hsub]; nlinarith)
    rw [Finset.mul_sum, map_sum]
    have htrunc : (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
        psSum fun r ↦ if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))).coeff d =
        ∑ r ∈ Finset.range (d + 1),
          (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
            (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)))).coeff d := by
      rw [← map_sum, ← Finset.mul_sum]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
        coeff_psSum_eq_sum hord_r (by omega)
    rw [htrunc]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ M + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      cases r with
      | zero => omega
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [show P * ((X : ℤ⟦X⟧) ^ ((k + 1) * (3 * (k + 1) - 1)) * (1 + X ^ (2 * (k + 1))) *
              PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - (k + 1)) *
                qPochhammer (1 * (X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M + (k + 1))) 1) =
            (P * (1 + X ^ (2 * (k + 1))) *
              PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - (k + 1)) *
                qPochhammer (1 * (X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M + (k + 1))) 1) *
              (X : ℤ⟦X⟧) ^ ((k + 1) * (3 * (k + 1) - 1)) by ring]
        have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by rw [hsub]; nlinarith)
    · have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [one_mul]
      have hre : P * ((if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))) *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - r) *
              qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M + r)) 1) =
          (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) ^ 2 *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - r) *
              qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M + r)) 1) *
            (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
              (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)))) := by
        dsimp only [P]; ring
      rw [hre]
      have h1_unit : ∀ j ≤ d, (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) ^ 2 *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - r) *
            qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M + r)) 1).coeff j = (1 : ℤ⟦X⟧).coeff j := by
        intro j hj
        have hpeq : ∀ s ≤ j, (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) ^ 2).coeff s =
            (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - r) *
              qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M + r)).coeff s := fun s hs ↦ by
          rw [sq]
          exact coeff_mul_eq_of_forall_coeff_eq
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega)).symm)
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega)).symm)
        rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
          mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq2])]
      exact (coeff_mul_eq_of_forall_coeff_eq h1_unit (fun _ _ ↦ rfl)).trans (by rw [one_mul])
  -- Rewrite LHS at `M ≥ d + 1` as `∑_{k=0}^M (-1)^k * c k * W (M - k)` mod `X^{d+1}`!
  have hLHS_to_W : ∀ M : ℕ, d < M →
      (P * (PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) M) 1 *
        ∑ k ∈ Finset.range (M + 1),
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * qPochhammer (-1 : ℤ⟦X⟧) (X ^ 2) (M - k) *
            (-1 : ℤ⟦X⟧) ^ k * PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - k)) 1 *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k) 1)).coeff d =
      (∑ k ∈ Finset.range (M + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (M - k)).coeff d := by
    intro M hM
    have hre : P * (PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) M) 1 *
        ∑ k ∈ Finset.range (M + 1),
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * qPochhammer (-1 : ℤ⟦X⟧) (X ^ 2) (M - k) *
            (-1 : ℤ⟦X⟧) ^ k * PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - k)) 1 *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k) 1) =
        (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) M) 1) *
          ∑ k ∈ Finset.range (M + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (M - k) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [P, c, W]; ring
    rw [hre]
    have h1_unit : ∀ s ≤ d, (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) M) 1).coeff s =
        (1 : ℤ⟦X⟧).coeff s := fun s hs ↦ by
      rw [coeff_mul_eq_of_forall_coeff_eq
        (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq4 (N := M) (by omega)).symm)
        (fun _ _ ↦ rfl), mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq2 _)]
    exact (coeff_mul_eq_of_forall_coeff_eq h1_unit (fun _ _ ↦ rfl)).trans (by rw [one_mul])
  -- Key properties of `c` and `W` mod `X^{d+1}`:
  have hc_stab : ∀ k ≥ d + 1, ∀ s ≤ d, (c k).coeff s = (c (k + 1)).coeff s := by
    intro k hk s hs
    have hsub : (c k - c (k + 1)).coeff s = 0 := by
      rw [hc_diff k]
      have hfac : (X : ℤ⟦X⟧) ^ (4 * k + 2) - X ^ (2 * k + 2) = (X ^ (2 * k) - 1) * X ^ (2 * k + 2) := by
        rw [sub_mul, one_mul, ← pow_add]; congr 1; congr 1; ring
      have hre : qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k *
            (((X : ℤ⟦X⟧) ^ (2 * k) - 1) * (X : ℤ⟦X⟧) ^ (2 * k + 2)) *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1)) 1 =
          (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * ((X : ℤ⟦X⟧) ^ (2 * k) - 1) *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1)) 1) *
            (X : ℤ⟦X⟧) ^ (2 * k + 2) := by ring
      rw [hfac, hre]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
    rw [map_sub] at hsub; omega
  have hW_stab : ∀ m ≥ d + 2, ∀ s ≤ d,
      (W m).coeff s = (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4)).coeff s := by
    intro m hm s hs
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    dsimp only [W]
    rw [hneg1_poch m', show qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) ^ 2 *
        (2 * qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) m') *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (m' + 1)) 1 =
      (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (m' + 1)) 1) *
      (2 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) * qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) m')) by ring]
    have hA : ∀ j ≤ s, (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (m' + 1)) 1).coeff j =
        (1 : ℤ⟦X⟧).coeff j := fun j hj ↦ by
      rw [coeff_mul_eq_of_forall_coeff_eq
        (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (N := m' + 1) (by omega)).symm)
        (fun _ _ ↦ rfl), mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq2 _)]
    have hB : ∀ j ≤ s, (2 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
        qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) m')).coeff j =
        (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4)).coeff j := fun j hj ↦ by
      rw [hq4_split]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun t ht ↦
        coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun u hu ↦
          coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega)
    exact (coeff_mul_eq_of_forall_coeff_eq hA hB).trans (by rw [one_mul])
  -- Now add `hbp N` and `hbp (N + 1)` multiplied by `P`!
  have hN0 := congrArg (fun f ↦ (P * f).coeff d) (hbp N)
  have hN1 := congrArg (fun f ↦ (P * f).coeff d) (hbp (N + 1))
  dsimp only at hN0 hN1
  simp_rw [hprod_poch, hprod_den, halpha'] at hN0 hN1
  rw [hLHS_to_W N (by omega), hRHS_M N (by omega)] at hN0
  rw [hLHS_to_W (N + 1) (by omega), hRHS_M (N + 1) (by omega)] at hN1
  -- Split `range (N + 1)` at `d + 1` and `range (N + 2)` at `d + 2`!
  have hsplit0 : ∑ k ∈ Finset.range (N + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (N - k) =
      (∑ k ∈ Finset.range (d + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (N - k)) +
      (∑ j ∈ Finset.range (N - d), (-1 : ℤ⟦X⟧) ^ (d + 1 + j) * c (d + 1 + j) * W (N - (d + 1 + j))) := by
    rw [show N + 1 = (d + 1) + (N - d) by omega, Finset.sum_range_add]
  have hsplit1 : ∑ k ∈ Finset.range (N + 1 + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (N + 1 - k) =
      (∑ k ∈ Finset.range (d + 2), (-1 : ℤ⟦X⟧) ^ k * c k * W (N + 1 - k)) +
      (∑ j ∈ Finset.range (N - d), (-1 : ℤ⟦X⟧) ^ (d + 2 + j) * c (d + 2 + j) * W (N + 1 - (d + 2 + j))) := by
    rw [show N + 1 + 1 = (d + 2) + (N - d) by omega, Finset.sum_range_add]
  -- Tails cancel mod `X^{d+1}`!
  have htail_cancel :
      (∑ j ∈ Finset.range (N - d), (-1 : ℤ⟦X⟧) ^ (d + 1 + j) * c (d + 1 + j) * W (N - (d + 1 + j))).coeff d +
      (∑ j ∈ Finset.range (N - d), (-1 : ℤ⟦X⟧) ^ (d + 2 + j) * c (d + 2 + j) * W (N + 1 - (d + 2 + j))).coeff d = 0 := by
    rw [map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsub_eq : N + 1 - (d + 2 + j) = N - (d + 1 + j) := by omega
    have hpow_neg : (-1 : ℤ⟦X⟧) ^ (d + 2 + j) = -((-1 : ℤ⟦X⟧) ^ (d + 1 + j)) := by
      rw [show d + 2 + j = (d + 1 + j) + 1 by omega, pow_succ]; ring
    rw [hsub_eq, hpow_neg, neg_mul, neg_mul, map_neg]
    have heq_c : ((-1 : ℤ⟦X⟧) ^ (d + 1 + j) * c (d + 1 + j) * W (N - (d + 1 + j))).coeff d =
        ((-1 : ℤ⟦X⟧) ^ (d + 1 + j) * c (d + 2 + j) * W (N - (d + 1 + j))).coeff d := by
      refine coeff_mul_eq_of_forall_coeff_eq (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun t ht ↦ by
        rw [show d + 2 + j = (d + 1 + j) + 1 by omega]
        exact hc_stab (d + 1 + j) (by omega) t (by omega)
    rw [heq_c, add_neg_cancel]
  -- Heads have `W (N - k) ≡ 2 * (X^4; X^4)_∞`!
  have hhead0 : (∑ k ∈ Finset.range (d + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (N - k)).coeff d =
      (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) * ∑ k ∈ Finset.range (d + 1), (-1 : ℤ⟦X⟧) ^ k * c k).coeff d := by
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_comm (2 * qPochhammerInf _ _)]
    exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun s hs ↦ hW_stab (N - k) (by omega) s (by omega)
  have hhead1 : (∑ k ∈ Finset.range (d + 2), (-1 : ℤ⟦X⟧) ^ k * c k * W (N + 1 - k)).coeff d =
      (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) * ∑ k ∈ Finset.range (d + 2), (-1 : ℤ⟦X⟧) ^ k * c k).coeff d := by
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_comm (2 * qPochhammerInf _ _)]
    exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun s hs ↦ hW_stab (N + 1 - k) (by omega) s (by omega)
  -- Combine `hN0 + hN1`!
  have hsum_eq : (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) *
      (c 0 + ∑ k ∈ Finset.range (d + 1), (-1 : ℤ⟦X⟧) ^ k * (c k - c (k + 1)))).coeff d =
      (2 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
        psSum fun r ↦ if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)))).coeff d := by
    have hs0 := congrArg (PowerSeries.coeff d) hsplit0
    have hs1 := congrArg (PowerSeries.coeff d) hsplit1
    rw [map_add] at hs0 hs1
    rw [← alt_partial_sum_avg c (d + 1), mul_add, map_add, ← hhead0, ← hhead1, two_mul, map_add]
    linarith [hN0, hN1, hs0, hs1, htail_cancel]
  have hc0 : c 0 = 1 := by simp [c, invOfUnit_one_eq_one]
  have hord_diff : ∀ n j, j < n →
      ((-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
        ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1).coeff j = 0 := by
    intro n j hj
    have hfac : (X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2) = (X ^ (2 * n) - 1) * X ^ (2 * n + 2) := by
      rw [sub_mul, one_mul, ← pow_add]; congr 1; congr 1; ring
    rw [hfac, show (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
          ((X ^ (2 * n) - 1) * X ^ (2 * n + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1 =
        ((-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n * (X ^ (2 * n) - 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1) * X ^ (2 * n + 2) by ring]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  have htrunc_L : (2 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) *
      (1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
        ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1))).coeff d =
      (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) *
        (c 0 + ∑ k ∈ Finset.range (d + 1), (-1 : ℤ⟦X⟧) ^ k * (c k - c (k + 1)))).coeff d := by
    rw [← mul_assoc]
    refine coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ ?_
    rw [hc0, map_add, map_add, coeff_psSum_eq_sum hord_diff (by omega : j < d + 1)]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc_diff k]; ring
  rw [htrunc_L, hsum_eq]

end LovejoyBailey

end LostNotebook.MockTheta.SixthOrder
