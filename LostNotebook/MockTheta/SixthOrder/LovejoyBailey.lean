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
  exact (isUnit_of_constantCoeff_eq_one hu').mul_left_cancel <| by
    rw [← map_mul, mul_invOfUnit_of_eq_one hu, map_one, mul_invOfUnit_of_eq_one hu']

private lemma expand_qPochhammer' (k : ℕ) (hk : k ≠ 0) (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammer a q n).expand k hk = qPochhammer (a.expand k hk) (q.expand k hk) n := by
  simp [qPochhammer, map_prod]

private lemma expand_psSum_eq {f g : ℕ → R⟦X⟧} {m : ℕ} (hm : m ≠ 0)
    (hf : ∀ n d, d < n → (f n).coeff d = 0)
    (hfg : ∀ n, (f n).expand m hm = g n) :
    (psSum f).expand m hm = psSum g := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hg : ∀ n d, d < m * n → (g n).coeff d = 0 := fun n d hd ↦ by
    rw [← hfg n]
    by_cases h : m ∣ d
    · obtain ⟨k, rfl⟩ := h; rw [PowerSeries.coeff_expand_mul]; exact hf n k (by nlinarith)
    · exact PowerSeries.coeff_expand_of_not_dvd m hm _ h
  ext d; by_cases h : m ∣ d
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul, coeff_psSum_eq_sum hf (Nat.lt_succ_self k),
      coeff_psSum_eq_sum (fun n j hj ↦ hg n j (by nlinarith)) (Nat.lt_succ_self (m * k)),
      map_sum, map_sum]
    refine (Finset.sum_congr rfl fun n _ ↦ by rw [← PowerSeries.coeff_expand_mul m hm (f n) k, hfg n]).trans ?_
    refine Finset.sum_subset (Finset.range_mono (by nlinarith)) fun n _ hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn; exact hg n (m * k) (by nlinarith)
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ h, coeff_psSum, map_sum]
    exact (Finset.sum_eq_zero fun n _ ↦ by rw [← hfg n, PowerSeries.coeff_expand_of_not_dvd m hm _ h]).symm

private lemma coeff_qPochhammerInf_mul_inv {a q : R⟦X⟧} (ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0)
    {N d : ℕ} (hd : d < N) :
    ∀ s ≤ d, (qPochhammerInf a q * PowerSeries.invOfUnit (qPochhammer a q N) 1).coeff s = (1 : R⟦X⟧).coeff s :=
  fun s hs ↦ by
    rw [coeff_mul_eq_of_forall_coeff_eq
      (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := N) (by omega)).symm)
      (fun _ _ ↦ rfl), mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one ha N)]

private lemma coeff_qPochhammerInf_prod_mul_inv {a b q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) (hq : q.constantCoeff = 0)
    {M N d : ℕ} (hM : d < M) (hN : d < N) :
    ∀ s ≤ d, ((qPochhammerInf a q * qPochhammerInf b q) *
      PowerSeries.invOfUnit (qPochhammer a q M * qPochhammer b q N) 1).coeff s = (1 : R⟦X⟧).coeff s :=
  fun s hs ↦ by
    have hpeq : ∀ j ≤ s, (qPochhammerInf a q * qPochhammerInf b q).coeff j =
        (qPochhammer a q M * qPochhammer b q N).coeff j := fun j hj ↦
      coeff_mul_eq_of_forall_coeff_eq
        (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
        (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
    rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
      mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one ha, constantCoeff_qPochhammer_eq_one hb])]

private lemma coeff_mul_psSum_eq_sum {A : R⟦X⟧} {f : ℕ → R⟦X⟧}
    (hf : ∀ n j, j < n → (f n).coeff j = 0) (d : ℕ) :
    (A * psSum f).coeff d = ∑ k ∈ Finset.range (d + 1), (A * f k).coeff d := by
  rw [← map_sum, ← Finset.mul_sum]
  exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ coeff_psSum_eq_sum hf (by omega)

private lemma two_dvd_pent_add (m : ℕ) : 2 ∣ m * (3 * m + 1) := by
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (3 * (t + t) + 1), by ring⟩
  · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩

private lemma two_dvd_pent_sub (m : ℕ) : 2 ∣ (m + 1) * (3 * (m + 1) - 1) := by
  rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨(t + t + 1) * (3 * t + 1), by ring⟩
  · exact ⟨(t + 1) * (6 * t + 5), by ring⟩

private lemma psi2_mul_poch_eq (R : Type*) [CommRing R] :
    (ramanujanPsi R).expand 2 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) =
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 4) := by
  have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_qPochhammerInf R)
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [map_mul, eulerProdPow, expand_qPochhammerInf' 2 (by decide) hq2,
    expand_qPochhammerInf' 2 (by decide) hq2] at h
  simpa [map_pow, ← pow_mul, mul_comm] using h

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
  intro n; dsimp only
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
    rw [hpair k, Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      have hinv : PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
          (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq]), mul_assoc]
      rw [← hinv]; ring
    · intro r _ hnot; rw [Finset.mem_range, not_lt] at hnot; rw [ite_eq_right (by omega)]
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
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilter, Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
  have hprod_cc : (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)).constantCoeff = 0 := by simp [hρ₁]
  have hpoch_aq_gen : ∀ m : ℕ, qPochhammer (a * q) q (2 * r + m) =
      qPochhammer (a * q) q (2 * r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m := fun m ↦ by
    rw [qPochhammer_add, haq]; congr 2; rw [two_mul, pow_add]; ring
  have hreindex : ∑ m ∈ Finset.range (n - r + 1),
      α r * (qPochhammer ρ₁ q (r + m) * qPochhammer ρ₂ q (r + m) * qPochhammer w q (n - (r + m)) *
        w ^ (r + m) * PowerSeries.invOfUnit
          (qPochhammer q q (n - (r + m)) * qPochhammer q q (r + m - r) *
            qPochhammer (a * q) q (r + m + r)) 1) =
      (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r * α r *
        PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1) *
        ∑ m ∈ Finset.range (n - r + 1),
          qPochhammer (ρ₁ * q ^ r) q m * qPochhammer (ρ₂ * q ^ r) q m *
            qPochhammer w q (n - r - m) * w ^ m * PowerSeries.invOfUnit
              (qPochhammer q q m * qPochhammer q q (n - r - m) *
                qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m) 1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinv : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
        PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q q (n - r - m) *
          qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m) 1 =
        PowerSeries.invOfUnit (qPochhammer q q (n - r - m) * qPochhammer q q m *
          qPochhammer (a * q) q (2 * r + m)) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hprod_cc])]
      congr 1; rw [hpoch_aq_gen m]; ring
    rw [show n - (r + m) = n - r - m by omega, show r + m - r = m by omega,
      show r + m + r = 2 * r + m by omega, qPochhammer_add ρ₁ q r m, qPochhammer_add ρ₂ q r m,
      pow_add, ← hinv]; ring
  rw [hreindex, qPfaffSaalschutz (by simp [hρ₁]) (by simp [hρ₂]) hq (n - r)]
  have hpoch_1 : qPochhammer (ρ₂ * w) q n =
      qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₂ * q ^ r * w) q (n - r) := by
    conv_lhs => rw [show n = r + (n - r) by omega, qPochhammer_add]
    congr 2; ring
  have hpoch_2 : qPochhammer (ρ₁ * w) q n =
      qPochhammer (ρ₁ * w) q r * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r) := by
    conv_lhs => rw [show n = r + (n - r) by omega, qPochhammer_add]
    congr 2; ring
  have hinv_aq : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
      PowerSeries.invOfUnit (qPochhammer q q (n - r) *
        qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1 =
      PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 := by
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hprod_cc])]
    congr 1; rw [show n + r = 2 * r + (n - r) by omega, hpoch_aq_gen (n - r)]; ring
  have hinv_den : PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
      (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)) =
      PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 := by
    have hcc1 : (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hρ₂w, constantCoeff_qPochhammer_eq_one hρ₁w]
    have hcc2 : (qPochhammer (ρ₂ * q ^ r * w) q (n - r) *
        qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp [hρ₂] : (ρ₂ * q ^ r * w).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp [hρ₁] : (w * (ρ₁ * q ^ r)).constantCoeff = 0)]
    rw [show qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n =
        (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) *
        (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)) by
        rw [hpoch_1, hpoch_2]; ring,
      ← invOfUnit_mul_invOfUnit hcc1 hcc2, mul_assoc, invOfUnit_mul_of_eq_one hcc2, mul_one]
  rw [show PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
        (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r * α r *
          PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
          (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r) *
            PowerSeries.invOfUnit (qPochhammer q q (n - r) *
              qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1)) =
      qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
        (PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
          (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r))) *
        α r *
        (PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) *
            qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1) by ring,
    hinv_den, hinv_aq]

private lemma scaledUnitBaileyPair_qq {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair q q
      (fun r ↦ (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ (2 * r + 1)))
      (fun n ↦ if n = 0 then 1 - q else 0) := by
  have hinv := bailey_inversion_of_constantCoeff_zero hq hq (fun n ↦ if n = 0 then 1 - q else 0)
  intro n; rw [hinv n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; dsimp only
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.add_zero, Nat.sub_zero, ite_true]
    have h1 := invOfUnit_mul_of_eq_one (by simp [hq] : (1 - q).constantCoeff = 1)
    have h2 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq r)
    rw [← pow_succ']; linear_combination
      ((-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q * q ^ (2 * r))) *
        (PowerSeries.invOfUnit (1 - q) 1 * (1 - q) * h2 + h1)
  · intro j _ hj0; rw [ite_eq_right hj0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot

private lemma slaterA3_baileyPair {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair q q
      (fun r ↦ (-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r + 1) / 2) * (1 - q ^ (2 * r + 1)))
      (fun n ↦ (1 - q) * PowerSeries.invOfUnit (qPochhammer q q n) 1) := by
  refine ((bailey_lemma_weak hq (scaledUnitBaileyPair_qq hq)).congr_alpha fun r ↦ ?_).congr_beta fun n ↦ ?_
  · have hexp : r + r * r + r * (r - 1) / 2 = r * (3 * r + 1) / 2 := by
      have h1 : 2 ∣ r * (r - 1) := by
        cases r with | zero => simp | succ k => rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
      have h2 := two_dvd_pent_add r
      have hmul : 2 * (r + r * r) + r * (r - 1) = r * (3 * r + 1) := by
        cases r with | zero => simp | succ k => rw [Nat.add_sub_cancel]; ring
      omega
    rw [show q ^ r * q ^ (r * r) * ((-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ (2 * r + 1))) =
        (-1 : R⟦X⟧) ^ r * (q ^ r * q ^ (r * r) * q ^ (r * (r - 1) / 2)) * (1 - q ^ (2 * r + 1)) by ring,
      ← pow_add, ← pow_add, hexp]
  · rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro k _ hk0; rw [ite_eq_right hk0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

private lemma slaterA1_baileyPair_sq (R : Type*) [CommRing R] :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ if r = 0 then 1 else (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) := by
  have hunit2 : IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ (unitBaileyAlpha R r).expand 2 (by decide)) (fun n ↦ if n = 0 then 1 else 0) := by
    intro n
    have h := congrArg (PowerSeries.expand 2 (by decide)) (unitBaileyPair R n)
    have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
    rw [map_sum, show (unitBaileyBeta R n).expand 2 (by decide) = if n = 0 then 1 else 0 by
      cases n <;> simp [unitBaileyBeta]] at h
    dsimp only; rw [h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, expand_invOfUnit_of_eq_one (by decide) (by simp [constantCoeff_qPochhammer_eq_one hq]),
      map_mul, expand_qPochhammer', expand_qPochhammer', map_mul, map_one, PowerSeries.expand_X]
  refine ((bailey_lemma_weak (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0) hunit2).congr_alpha fun r ↦ ?_).congr_beta fun n ↦ ?_
  · cases r with
    | zero => simp [unitBaileyAlpha]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, unitBaileyAlpha, one_pow, one_mul, map_mul, map_pow,
        map_neg, map_one, map_add, PowerSeries.expand_X]
      have hexp : 2 * ((k + 1) * (k + 1)) + 2 * ((k + 1) * k / 2) = (k + 1) * (3 * (k + 1) - 1) := by
        have h1 : 2 * ((k + 1) * k / 2) = (k + 1) * k :=
          Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd)
        have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
        rw [h1, hsub]; ring
      rw [show ((X : R⟦X⟧) ^ 2) ^ ((k + 1) * (k + 1)) *
            ((-1 : R⟦X⟧) ^ (k + 1) * (X ^ 2) ^ ((k + 1) * k / 2) * (1 + (X ^ 2) ^ (k + 1))) =
          (-1 : R⟦X⟧) ^ (k + 1) * (X ^ (2 * ((k + 1) * (k + 1))) * X ^ (2 * ((k + 1) * k / 2))) *
            (1 + X ^ (2 * (k + 1))) by simp only [← pow_mul]; ring,
        ← pow_add, hexp]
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
  ext d
  rw [coeff_mul_eq_of_forall_coeff_eq
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega : s < d + 1)).symm)
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega : s < d + 1)).symm),
      qPochhammer_sq_eq_mul_neg (d + 1),
      coeff_qPochhammer_eq_coeff_qPochhammerInf (by simp [hq]) (Nat.lt_succ_self d)]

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
    have hL := expand_psSum_eq (m := 2) (by decide)
      (f := fun n ↦ (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1)
      (g := fun n ↦ (-(X : R⟦X⟧) ^ 2) ^ n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1)
      (fun n d hd ↦ by
        rw [show (-X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 =
          (qPochhammer (X : R⟦X⟧) (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1) * (-X) ^ n by ring]
        exact coeff_mul_pow_eq_zero_of_lt (by simp) hd)
      (fun n ↦ by
        rw [map_mul, map_mul, map_pow, map_neg, PowerSeries.expand_X, expand_qPochhammer',
          expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X n),
          expand_qPochhammer', map_pow, PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring])
    ext n
    have h := congrArg (PowerSeries.coeff (2 * n)) hexp2
    rw [← hL, ← map_mul, PowerSeries.coeff_expand_mul,
      show (ramanujanPsi R).expand 6 (by decide) =
        ((ramanujanPsi R).expand 3 (by decide)).expand 2 (by decide) by rw [expand_expand_eq],
      PowerSeries.coeff_expand_mul] at h
    exact h
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hq4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one hq2)).mul_left_cancel
  rw [← mul_assoc, mul_comm (qPochhammerInf _ _), psi2_mul_poch_eq R]
  have hbp := bailey_lemma_two_param_gen (a := (X : R⟦X⟧) ^ 2) (ρ₁ := (X : R⟦X⟧)) (ρ₂ := (-X : R⟦X⟧))
    (w := -(X : R⟦X⟧) ^ 2) (q := (X : R⟦X⟧) ^ 2)
    PowerSeries.constantCoeff_X (by simp) hq2 (by ring) (slaterA3_baileyPair hq2)
  have hprod_poch : ∀ k : ℕ, qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) (X ^ 2) k =
      qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k := fun k ↦ by
    have h := qPochhammer_sq_eq_mul_neg (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) k
    rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h; exact h
  have hprod_den : ∀ k : ℕ, qPochhammer (-X * -(X ^ 2) : R⟦X⟧) (X ^ 2) k *
      qPochhammer (X * -(X ^ 2) : R⟦X⟧) (X ^ 2) k = qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) k := fun k ↦ by
    rw [show (-X : R⟦X⟧) * -(X ^ 2) = X ^ 3 by ring, show (X : R⟦X⟧) * -(X ^ 2) = -(X ^ 3) by ring]
    have h := qPochhammer_sq_eq_mul_neg (a := (X : R⟦X⟧) ^ 3) (q := (X : R⟦X⟧) ^ 2) k
    rw [show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h; exact h
  have hpsi6_sum : (ramanujanPsi R).expand 6 (by decide) = psSum (fun r ↦ (X : R⟦X⟧) ^ (3 * r * r + 3 * r)) := by
    ext d; by_cases h6 : 6 ∣ d
    · obtain ⟨m, rfl⟩ := h6
      rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi, coeff_psSum, map_sum]
      have htri : ∀ r : ℕ, 3 * r * r + 3 * r = 6 * triNat r := fun r ↦ by have := two_mul_triNat r; nlinarith
      simp_rw [htri, PowerSeries.coeff_X_pow]
      by_cases hex : ∃ r, triNat r = m
      · obtain ⟨r, rfl⟩ := hex
        rw [ite_eq_left ⟨r, rfl⟩, Finset.sum_eq_single r]
        · simp
        · intro k _ hne; rw [ite_eq_right]; intro heq
          have := two_mul_triNat k; have := two_mul_triNat r; exact hne (by nlinarith)
        · intro hnot; have := two_mul_triNat r; exact absurd (Finset.mem_range.mpr (by nlinarith)) hnot
      · rw [ite_eq_right hex]; exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun heq ↦ hex ⟨k, by omega⟩).symm
    · rw [PowerSeries.coeff_expand_of_not_dvd 6 (by decide) _ h6, coeff_psSum, map_sum]
      refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
      have h6r : 6 ∣ 3 * r * r + 3 * r := ⟨triNat r, by have := two_mul_triNat r; nlinarith⟩
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun (heq : d = 3 * r * r + 3 * r) ↦ h6 (heq ▸ h6r))]
  have hord_k : ∀ k j, j < k → ((-(X : R⟦X⟧) ^ 2) ^ k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1).coeff j = 0 := fun k j hj ↦ by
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
      (1 - (X : R⟦X⟧) ^ 2) * (X : R⟦X⟧) ^ (3 * r * r + 3 * r) := fun r ↦ by
    have hcc6 : (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) r
    apply (isUnit_of_constantCoeff_eq_one hcc6).mul_right_cancel
    have h1q2 : (1 - (X : R⟦X⟧) ^ 2) * qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) r * (1 - (X : R⟦X⟧) ^ (4 * r + 2)) := by
      have hl : (1 - (X : R⟦X⟧) ^ 2) * qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r =
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (r + 1) := by
        rw [qPochhammer_succ', show (X : R⟦X⟧) ^ 2 * X ^ 4 = X ^ 6 by ring]
      rw [hl, qPochhammer_succ, ← pow_mul, ← pow_add, show 2 + 4 * r = 4 * r + 2 by ring]
    have hexp : 2 * r + 2 * (r * (3 * r + 1) / 2) = 3 * r * r + 3 * r := by
      have := Nat.mul_div_cancel' (two_dvd_pent_add r); linarith
    have hpow2 : (-(X : R⟦X⟧) ^ 2) ^ r * (-1 : R⟦X⟧) ^ r = (X : R⟦X⟧) ^ (2 * r) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_right_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
    rw [show qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) r * (-(X : R⟦X⟧) ^ 2) ^ r *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r) 1 *
          ((-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (3 * r + 1) / 2) * (1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1))) *
          qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r =
        (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) r * (1 - (X : R⟦X⟧) ^ (4 * r + 2))) *
          (((-(X : R⟦X⟧) ^ 2) ^ r * (-1 : R⟦X⟧) ^ r) * (X : R⟦X⟧) ^ (2 * (r * (3 * r + 1) / 2))) *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r) 1 *
            qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) r) by
        rw [← pow_mul, ← pow_mul, show 2 * (2 * r + 1) = 4 * r + 2 by ring]; ring,
      ← h1q2, hpow2, ← pow_add, hexp, invOfUnit_mul_of_eq_one hcc6, mul_one]; ring
  rw [hpsi6_sum]; ext d
  set N := 2 * d + 1
  have hN := congrArg (fun f ↦
    (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) * f).coeff d) (hbp N)
  dsimp only at hN; simp_rw [hprod_poch, hprod_den, halpha_simp] at hN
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
    rw [← mul_assoc, Finset.mul_sum, map_sum, coeff_mul_psSum_eq_sum hord_k]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · intro k _ hnot; rw [Finset.mem_range, not_lt] at hnot
      rw [show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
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
            (-(X ^ 2)) ^ k by ring]
      exact coeff_mul_pow_eq_zero_of_lt (by simp) (by omega)
    · have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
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
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by
          rw [← hshift_22]; ring]
      refine coeff_mul_eq_of_forall_coeff_eq (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      have hAB : ∀ s ≤ j, ((qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - k)) 1) *
          (qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 6) (X ^ 4) N) 1)).coeff s = (1 : R⟦X⟧).coeff s := fun s hs ↦ by
        simpa using coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ coeff_qPochhammerInf_mul_inv (d := j) hq2 hq2 (by omega) t (by omega))
          (fun t ht ↦ coeff_qPochhammerInf_mul_inv (d := j) (by simp) hq4 (by omega) t (by omega))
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
    rw [Finset.mul_sum, map_sum, coeff_mul_psSum_eq_sum hord_r]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · intro r _ hnot; rw [Finset.mem_range, not_lt] at hnot
      rw [show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
            qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
            ((1 - (X : R⟦X⟧) ^ 2) * (X : R⟦X⟧) ^ (3 * r * r + 3 * r) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
                qPochhammer ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2) (X ^ 2) (N + r)) 1) =
          (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
            qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) * (1 - (X : R⟦X⟧) ^ 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
              qPochhammer ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2) (X ^ 2) (N + r)) 1) *
            (X : R⟦X⟧) ^ (3 * r * r + 3 * r) by ring]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
    · have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2) *
            qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 4) *
            ((1 - (X : R⟦X⟧) ^ 2) * (X : R⟦X⟧) ^ (3 * r * r + 3 * r) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
                qPochhammer ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2) (X ^ 2) (N + r)) 1) =
          ((qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 2)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (N - r) *
              qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 2) (N + r)) 1) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (X : R⟦X⟧) ^ (3 * r * r + 3 * r)) by
          rw [show (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 2 = (X : R⟦X⟧) ^ 4 by ring, ← hshift_24]; ring]
      simpa using coeff_mul_eq_of_forall_coeff_eq
        (coeff_qPochhammerInf_prod_mul_inv hq2 hq4 hq2 (by omega) (by omega)) (fun _ _ ↦ rfl)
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
    have hf : PowerSeries.map (Int.castRingHom R) (fTheta (X : ℤ⟦X⟧) (X ^ 2)) = fTheta (X : R⟦X⟧) (X ^ 2) := by
      unfold fTheta; simp only [map_mul, map_neg, map_pow, PowerSeries.map_X, map_qPochhammerInf]
    rw [map_mul, map_ramanujanPsi, map_add, map_one, map_psSum, hf] at hmap
    refine Eq.trans ?_ hmap; congr 2; refine psSum_congr fun n ↦ ?_
    simp only [map_mul, map_pow, map_neg, map_one, map_sub, PowerSeries.map_X,
      map_qPochhammer, map_invOfUnit_of_eq_one _ (hcc n)]
  have hord_diff : ∀ n j, j < n → ((-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
      ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
      PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1).coeff j = 0 := fun n j hj ↦ by
    have hfac : (X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2) = (X ^ (2 * n) - 1) * X ^ (2 * n + 2) := by
      rw [sub_mul, one_mul, ← pow_add]; congr 1; congr 1; ring
    rw [hfac, show (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
        ((X ^ (2 * n) - 1) * X ^ (2 * n + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1 =
      ((-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n * (X ^ (2 * n) - 1) *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1) * X ^ (2 * n + 2) by ring]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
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
    have hcancel : (ramanujanPsi ℤ).expand 2 (by decide) *
        (1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
          ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1) =
        (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 2 (by decide) := by
      apply (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0))).mul_left_cancel
      rw [← mul_assoc, mul_comm (qPochhammerInf _ _), psi2_mul_poch_eq ℤ, h2]
    have hL : (1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
          ((X : ℤ⟦X⟧) ^ (2 * n + 1) - X ^ (n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1).expand 2 (by decide) =
        1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
          ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1 := by
      rw [map_add, map_one]; congr 1
      refine expand_psSum_eq (by decide) (fun n d hd ↦ ?_) (fun n ↦ ?_)
      · have hfac : (X : ℤ⟦X⟧) ^ (2 * n + 1) - X ^ (n + 1) = (X ^ n - 1) * X ^ (n + 1) := by
          rw [sub_mul, one_mul, ← pow_add]; congr 1; congr 1; ring
        rw [hfac, show (-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n *
            ((X ^ n - 1) * X ^ (n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1 =
          ((-1 : ℤ⟦X⟧) ^ n * qPochhammer (X : ℤ⟦X⟧) (X ^ 2) n * (X ^ n - 1) *
            PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1) * X ^ (n + 1) by ring]
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
      · rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, expand_qPochhammer', map_sub,
          map_pow, map_pow, expand_invOfUnit_of_eq_one (by decide)
            (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1)),
          expand_qPochhammer', map_pow, PowerSeries.expand_X, show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
          ← pow_mul, ← pow_mul, show 2 * (2 * n + 1) = 4 * n + 2 by ring,
          show 2 * (n + 1) = 2 * n + 2 by ring]
    ext n
    have hn := congrArg (PowerSeries.coeff (2 * n)) hcancel
    rw [← hL, ← map_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hn; exact hn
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
      if r = 0 then 1 else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)) := fun r ↦ by
    have hcan := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : ℤ⟦X⟧) ^ 4) hq2 r)
    have hsq : (-1 : ℤ⟦X⟧) ^ r * (-1 : ℤ⟦X⟧) ^ r = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    cases r with
    | zero => simp [invOfUnit_one_eq_one]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      linear_combination ((X : ℤ⟦X⟧) ^ ((k + 1) * (3 * (k + 1) - 1)) * (1 + X ^ (2 * (k + 1)))) *
        (((-1 : ℤ⟦X⟧) ^ (k + 1) * (-1 : ℤ⟦X⟧) ^ (k + 1)) * hcan + hsq)
  have hord_pent : ∀ (r d : ℕ), d < r →
      (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1) / 2) * (1 + X ^ r)).coeff d = 0 := fun r d hd ↦ by
    cases r with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [mul_comm]
      have h2 := Nat.mul_div_cancel' (two_dvd_pent_sub k)
      have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
      rw [hsub] at h2 ⊢; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hf24_eq : (fTheta (X : ℤ⟦X⟧) (X ^ 2)).expand 2 (by decide) =
      psSum fun r ↦ if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)) := by
    have hjtp := Core.BilateralTheta.jacobi_triple_product_pos_pow ℤ (k := 3) (r := 1) (by decide) (by decide)
    rw [show (3 - 1 : ℕ) = 2 by rfl, pow_one] at hjtp
    rw [show fTheta (X : ℤ⟦X⟧) (X ^ 2) = Core.BilateralTheta.fTheta (X : ℤ⟦X⟧) (X ^ 2) from rfl,
      hjtp, Core.BilateralTheta.jtpPosPowSeries, psBilateralSum]
    have hsplit : (psSum fun n ↦ (X : ℤ⟦X⟧) ^ jtpPowExp 3 1 (n : ℤ)) +
        (psSum fun n ↦ (X : ℤ⟦X⟧) ^ jtpPowExp 3 1 (-(n + 1 : ℤ))) =
        psSum fun r ↦ if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1) / 2) * (1 + X ^ r) := by
      have hpos : ∀ n : ℕ, jtpPowExp 3 1 (n : ℤ) = n * (3 * n + 1) / 2 := fun n ↦ by
        have hc := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (n : ℤ)
        rw [triInt_ofNat] at hc; norm_num at hc
        have ht := two_mul_triNat n; have hd := Nat.mul_div_cancel' (two_dvd_pent_add n)
        zify at ht hd ⊢; nlinarith
      have hneg : ∀ n : ℕ, jtpPowExp 3 1 (-(n + 1 : ℤ)) = (n + 1) * (3 * (n + 1) - 1) / 2 := fun n ↦ by
        have hc := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (-(n + 1 : ℤ))
        rw [triInt_neg_succ] at hc; norm_num at hc
        rw [show (-1 + -(n : ℤ)) = -((n : ℤ) + 1) by ring] at hc
        have ht := two_mul_triNat n; have hd := Nat.mul_div_cancel' (two_dvd_pent_sub n)
        have hsub : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        rw [hsub] at hd ⊢; zify at ht hd ⊢; nlinarith
      have hord_p : ∀ (n d : ℕ), d < n → ((X : ℤ⟦X⟧) ^ jtpPowExp 3 1 (n : ℤ)).coeff d = 0 := fun n d hd ↦ by
        rw [hpos n, PowerSeries.coeff_X_pow, ite_eq_right]
        have := Nat.mul_div_cancel' (two_dvd_pent_add n); nlinarith
      rw [psSum_succ hord_p, hpos 0, Nat.zero_mul, Nat.zero_div, pow_zero, add_assoc, ← psSum_add,
        psSum_succ hord_pent]
      simp only [↓reduceIte, Nat.succ_ne_zero]; congr 1
      refine psSum_congr fun k ↦ ?_
      rw [hpos (k + 1), hneg k, mul_add _ 1, mul_one, ← pow_add, add_comm]
      have ha := Nat.mul_div_cancel' (two_dvd_pent_sub k)
      have hb := Nat.mul_div_cancel' (two_dvd_pent_add (k + 1))
      have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
      rw [hsub] at ha ⊢; congr 2; nlinarith
    rw [hsplit]
    exact expand_psSum_eq (by decide) hord_pent fun r ↦ by
      cases r with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, map_mul, map_add, map_one, map_pow,
          PowerSeries.expand_X, ← pow_mul, Nat.mul_div_cancel' (two_dvd_pent_sub k)]
  have hq4_split : qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) =
      qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) := by
    have h := (qPochhammerInf_sq_eq_mul_neg (a := (X : ℤ⟦X⟧) ^ 2) hq2).symm
    rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h; exact h
  set c : ℕ → ℤ⟦X⟧ := fun k ↦
    qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k) 1
  have hc_diff : ∀ k : ℕ, c k - c (k + 1) =
      qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * ((X : ℤ⟦X⟧) ^ (4 * k + 2) - X ^ (2 * k + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1)) 1 := fun k ↦ by
    dsimp only [c]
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
    rw [sub_mul, mul_assoc (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) (k + 1)), hcan1, mul_one,
      mul_assoc (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * _), hcan1, mul_one, hp1, hp2]
    linear_combination (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * (1 - (X : ℤ⟦X⟧) ^ (2 * k + 2))) * hcan0
  rw [hf24_eq]; ext d
  set N := 2 * d + 2
  set P : ℤ⟦X⟧ := qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) ^ 2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4)
  set W : ℕ → ℤ⟦X⟧ := fun m ↦
    qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) ^ 2 * qPochhammer (-1 : ℤ⟦X⟧) (X ^ 2) m *
      PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) m) 1
  have hRHS_M : ∀ M : ℕ, 2 * d + 2 ≤ M →
      (P * ∑ r ∈ Finset.range (M + 1),
        (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - r) *
            qPochhammer (1 * (X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M + r)) 1).coeff d =
      (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
        psSum fun r ↦ if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))).coeff d := fun M hM ↦ by
    have hord_r : ∀ r j, j < r →
        (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))).coeff j = 0 := fun r j hj ↦ by
      cases r with
      | zero => omega
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [mul_comm]
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; nlinarith)
    rw [Finset.mul_sum, map_sum, coeff_mul_psSum_eq_sum hord_r]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ M + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · intro r _ hnot; rw [Finset.mem_range, not_lt] at hnot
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
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; nlinarith)
    · have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [one_mul, show P * ((if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r))) *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - r) *
              qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M + r)) 1) =
          ((qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2)) *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - r) *
              qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M + r)) 1) *
            (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
              (if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)))) by
          dsimp only [P]; ring]
      exact (coeff_mul_eq_of_forall_coeff_eq
        (coeff_qPochhammerInf_prod_mul_inv hq2 hq2 hq2 (by omega) (by omega)) (fun _ _ ↦ rfl)).trans (by rw [one_mul])
  have hLHS_to_W : ∀ M : ℕ, d < M →
      (P * (PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) M) 1 *
        ∑ k ∈ Finset.range (M + 1),
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * qPochhammer (-1 : ℤ⟦X⟧) (X ^ 2) (M - k) *
            (-1 : ℤ⟦X⟧) ^ k * PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - k)) 1 *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k) 1)).coeff d =
      (∑ k ∈ Finset.range (M + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (M - k)).coeff d := fun M hM ↦ by
    rw [show P * (PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) M) 1 *
        ∑ k ∈ Finset.range (M + 1),
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * qPochhammer (-1 : ℤ⟦X⟧) (X ^ 2) (M - k) *
            (-1 : ℤ⟦X⟧) ^ k * PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (M - k)) 1 *
            PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k) 1) =
        (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) M) 1) *
          ∑ k ∈ Finset.range (M + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (M - k) by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [P, c, W]; ring]
    exact (coeff_mul_eq_of_forall_coeff_eq
      (coeff_qPochhammerInf_mul_inv hq2 hq4 hM) (fun _ _ ↦ rfl)).trans (by rw [one_mul])
  have hc_stab : ∀ k ≥ d + 1, ∀ s ≤ d, (c k).coeff s = (c (k + 1)).coeff s := fun k hk s hs ↦ by
    have hsub : (c k - c (k + 1)).coeff s = 0 := by
      rw [hc_diff k]
      have hfac : (X : ℤ⟦X⟧) ^ (4 * k + 2) - X ^ (2 * k + 2) = (X ^ (2 * k) - 1) * X ^ (2 * k + 2) := by
        rw [sub_mul, one_mul, ← pow_add]; congr 1; congr 1; ring
      rw [hfac, show qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * ((X ^ (2 * k) - 1) * X ^ (2 * k + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1)) 1 =
        (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) k * (X ^ (2 * k) - 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (k + 1)) 1) * X ^ (2 * k + 2) by ring]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
    rw [map_sub] at hsub; omega
  have hW_stab : ∀ m ≥ d + 2, ∀ s ≤ d,
      (W m).coeff s = (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4)).coeff s := fun m hm s hs ↦ by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    dsimp only [W]
    rw [qPochhammer_succ', show (1 : ℤ⟦X⟧) - -1 = 2 by ring, show (-1 : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ 2 = -(X ^ 2) by ring,
      show qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) ^ 2 * (2 * qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) m') *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (m' + 1)) 1 =
        (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (m' + 1)) 1) *
        (2 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) * qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) m')) by ring]
    have hB : ∀ j ≤ s, (2 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) *
        qPochhammer (-(X : ℤ⟦X⟧) ^ 2) (X ^ 2) m')).coeff j =
        (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4)).coeff j := fun j hj ↦ by
      rw [hq4_split]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun t ht ↦
        coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun u hu ↦
          coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega)
    exact (coeff_mul_eq_of_forall_coeff_eq (coeff_qPochhammerInf_mul_inv hq2 hq2 (by omega)) hB).trans (by rw [one_mul])
  have hN0 := congrArg (fun f ↦ (P * f).coeff d) (hbp N)
  have hN1 := congrArg (fun f ↦ (P * f).coeff d) (hbp (N + 1))
  dsimp only at hN0 hN1; simp_rw [hprod_poch, hprod_den, halpha'] at hN0 hN1
  rw [hLHS_to_W N (by omega), hRHS_M N (by omega)] at hN0
  rw [hLHS_to_W (N + 1) (by omega), hRHS_M (N + 1) (by omega)] at hN1
  have hsplit0 : ∑ k ∈ Finset.range (N + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (N - k) =
      (∑ k ∈ Finset.range (d + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (N - k)) +
      (∑ j ∈ Finset.range (N - d), (-1 : ℤ⟦X⟧) ^ (d + 1 + j) * c (d + 1 + j) * W (N - (d + 1 + j))) := by
    rw [show N + 1 = (d + 1) + (N - d) by omega, Finset.sum_range_add]
  have hsplit1 : ∑ k ∈ Finset.range (N + 1 + 1), (-1 : ℤ⟦X⟧) ^ k * c k * W (N + 1 - k) =
      (∑ k ∈ Finset.range (d + 2), (-1 : ℤ⟦X⟧) ^ k * c k * W (N + 1 - k)) +
      (∑ j ∈ Finset.range (N - d), (-1 : ℤ⟦X⟧) ^ (d + 2 + j) * c (d + 2 + j) * W (N + 1 - (d + 2 + j))) := by
    rw [show N + 1 + 1 = (d + 2) + (N - d) by omega, Finset.sum_range_add]
  have htail_cancel :
      (∑ j ∈ Finset.range (N - d), (-1 : ℤ⟦X⟧) ^ (d + 1 + j) * c (d + 1 + j) * W (N - (d + 1 + j))).coeff d +
      (∑ j ∈ Finset.range (N - d), (-1 : ℤ⟦X⟧) ^ (d + 2 + j) * c (d + 2 + j) * W (N + 1 - (d + 2 + j))).coeff d = 0 := by
    rw [map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show N + 1 - (d + 2 + j) = N - (d + 1 + j) by omega,
      show (-1 : ℤ⟦X⟧) ^ (d + 2 + j) = -((-1 : ℤ⟦X⟧) ^ (d + 1 + j)) by
        rw [show d + 2 + j = (d + 1 + j) + 1 by omega, pow_succ]; ring,
      neg_mul, neg_mul, map_neg]
    have heq_c : ((-1 : ℤ⟦X⟧) ^ (d + 1 + j) * c (d + 1 + j) * W (N - (d + 1 + j))).coeff d =
        ((-1 : ℤ⟦X⟧) ^ (d + 1 + j) * c (d + 2 + j) * W (N - (d + 1 + j))).coeff d :=
      coeff_mul_eq_of_forall_coeff_eq (fun s hs ↦
        coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun t ht ↦ by
          rw [show d + 2 + j = (d + 1 + j) + 1 by omega]; exact hc_stab (d + 1 + j) (by omega) t (by omega))
        (fun _ _ ↦ rfl)
    rw [heq_c, add_neg_cancel]
  have hhead : ∀ M K : ℕ, d + 2 ≤ M - K + 1 →
      (∑ k ∈ Finset.range K, (-1 : ℤ⟦X⟧) ^ k * c k * W (M - k)).coeff d =
      (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) * ∑ k ∈ Finset.range K, (-1 : ℤ⟦X⟧) ^ k * c k).coeff d := fun M K hMK ↦ by
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < K := Finset.mem_range.mp hk
    rw [mul_comm (2 * qPochhammerInf _ _)]
    exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun s hs ↦ hW_stab (M - k) (by omega) s (by omega)
  have hsum_eq : (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) *
      (c 0 + ∑ k ∈ Finset.range (d + 1), (-1 : ℤ⟦X⟧) ^ k * (c k - c (k + 1)))).coeff d =
      (2 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) *
        psSum fun r ↦ if r = 0 then (1 : ℤ⟦X⟧) else (X : ℤ⟦X⟧) ^ (r * (3 * r - 1)) * (1 + X ^ (2 * r)))).coeff d := by
    have hs0 := congrArg (PowerSeries.coeff d) hsplit0
    have hs1 := congrArg (PowerSeries.coeff d) hsplit1
    rw [map_add] at hs0 hs1
    rw [← alt_partial_sum_avg c (d + 1), mul_add, map_add, ← hhead N (d + 1) (by omega),
      ← hhead (N + 1) (d + 2) (by omega), two_mul, map_add]
    linarith [hN0, hN1, hs0, hs1, htail_cancel]
  have htrunc_L : (2 * (qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) *
      (1 + psSum fun n ↦ (-1 : ℤ⟦X⟧) ^ n * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 4) n *
        ((X : ℤ⟦X⟧) ^ (4 * n + 2) - X ^ (2 * n + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (n + 1)) 1))).coeff d =
      (2 * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 4) *
        (c 0 + ∑ k ∈ Finset.range (d + 1), (-1 : ℤ⟦X⟧) ^ k * (c k - c (k + 1)))).coeff d := by
    rw [← mul_assoc]
    refine coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ ?_
    rw [show c 0 = 1 by simp [c, invOfUnit_one_eq_one], map_add, map_add,
      coeff_psSum_eq_sum hord_diff (by omega : j < d + 1)]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [hc_diff k]; ring
  rw [htrunc_L, hsum_eq]

end LovejoyBailey

end LostNotebook.MockTheta.SixthOrder
