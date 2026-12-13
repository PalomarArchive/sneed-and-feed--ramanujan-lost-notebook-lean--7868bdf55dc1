/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.FifthOrderConjectures.HickersonProofEvalB

/-!
# Hickerson's Formal Laurent-Coefficient Engine (Part 2: `pTerm`, `pSum`, 5-Dissection, `master_eval_eq`)

Continues `HickersonProofEvalB`:
1. Pole-cancellation sequence `pTerm a k` (`a ∈ {2, 4}`) with exact 5-step recurrence
   `pTerm a (k + 5) + q^{6k} pTerm a k = -q^{(6 - a) k}`.
2. Direct bilateral Lambert sum `pSum a s hs = ∑_k pTerm a k (s q)^k` and its 5-dissection
   `pSum_dissect5` into five level-30 `appellM` sums via `invOneSub_dissect_n (n := 5)`.
3. Holomorphic combination `J1h k = J1b k + 2 q³ J₁ (pTerm 2 k + pTerm 4 k)` with pure
   quasi-periodicity `J1h (k + 5) = -q^{6k} J1h k` and `master_eval_eq` at `z = s q` (`s² = 1`).
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG
  LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof

/-! ### Section 4: Pole-Cancellation Sequence `pTerm`, `pSum`, and 5-Dissection -/

/-- Formal `[z^k]` coefficient of `P_a(q, z) = ∑_n (-1)^n q^{15 n(n-1)} z^{5n} / (1 - z q^{6n - a})`. -/
noncomputable def pTerm (a k : ℤ) : LSQ :=
  if 5 ≤ k then
    ∑ n ∈ Finset.Icc 1 (k / 5), zSignPow (-1) n * qPow (15 * n * (n - 1) + (6 * n - a) * (k - 5 * n))
  else if k ≤ -1 then
    -(∑ n ∈ Finset.Icc 0 ((-k - 1) / 5),
      zSignPow (-1) n * qPow (15 * n * (n + 1) + (a + 6 * n) * (-k - 5 * n)))
  else 0

lemma pTerm_zero_of_between {a k : ℤ} (h0 : 0 ≤ k) (h4 : k ≤ 4) : pTerm a k = 0 := by
  unfold pTerm
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- 5-step recurrence `pTerm a (k + 5) + q^{6k} pTerm a k = -q^{(6 - a) k}` for ALL `k : ℤ`. -/
lemma pTerm_step5 (a k : ℤ) :
    pTerm a (k + 5) + qPow (6 * k) * pTerm a k = -qPow ((6 - a) * k) := by
  have h1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  rcases le_or_gt 5 k with hk5 | hk_lt5
  · unfold pTerm
    rw [ite_eq_left (by omega : 5 ≤ k + 5), ite_eq_left hk5, Finset.mul_sum]
    have hdiv : (k + 5) / 5 = k / 5 + 1 := by omega
    rw [hdiv]
    have hpeel : Finset.Icc (1 : ℤ) (k / 5 + 1) =
        insert 1 (Finset.Icc (2 : ℤ) (k / 5 + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hpeel, Finset.sum_insert (by simp)]
    have hn1 : zSignPow (-1) 1 * qPow (15 * 1 * (1 - 1) + (6 * 1 - a) * (k + 5 - 5 * 1)) =
        -qPow ((6 - a) * k) := by
      rw [zSignPow_one, zC_neg, zC_one,
        show 15 * 1 * (1 - 1) + (6 * 1 - a) * (k + 5 - 5 * 1) = (6 - a) * k by ring]
      ring
    have hrest : ∑ n ∈ Finset.Icc (2 : ℤ) (k / 5 + 1),
          zSignPow (-1) n * qPow (15 * n * (n - 1) + (6 * n - a) * (k + 5 - 5 * n)) =
        -(∑ n ∈ Finset.Icc (1 : ℤ) (k / 5),
          qPow (6 * k) * (zSignPow (-1) n * qPow (15 * n * (n - 1) + (6 * n - a) * (k - 5 * n)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro x _ y _ h; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr (by omega), by ring⟩
      · intro n _
        have hsgn : zSignPow (-1 : ℤ) n = -zSignPow (-1 : ℤ) (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by ring]
          rw [zSignPow_add h1, zSignPow_one, zC_neg, zC_one]; ring
        have hexp : 15 * n * (n - 1) + (6 * n - a) * (k + 5 - 5 * n) =
            6 * k + (15 * (n - 1) * (n - 1 - 1) + (6 * (n - 1) - a) * (k - 5 * (n - 1))) := by ring
        rw [hsgn, hexp, ← qPow_mul_qPow (6 * k)]; ring
    rw [hn1, hrest]; ring
  · rcases le_or_gt 0 k with hk0 | hk_neg
    · unfold pTerm
      rw [ite_eq_left (by omega : 5 ≤ k + 5), ite_eq_right (by omega : ¬ 5 ≤ k),
        ite_eq_right (by omega : ¬ k ≤ -1), mul_zero, add_zero]
      have hdiv : (k + 5) / 5 = 1 := by omega
      rw [hdiv, Finset.Icc_self, Finset.sum_singleton, zSignPow_one, zC_neg, zC_one,
        show 15 * 1 * (1 - 1) + (6 * 1 - a) * (k + 5 - 5 * 1) = (6 - a) * k by ring]
      ring
    · rcases le_or_gt (-5) k with hk_m5 | hk_lt_m5
      · unfold pTerm
        rw [ite_eq_right (by omega : ¬ 5 ≤ k + 5), ite_eq_right (by omega : ¬ k + 5 ≤ -1),
          ite_eq_right (by omega : ¬ 5 ≤ k), ite_eq_left (by omega : k ≤ -1), zero_add]
        have hdiv : (-k - 1) / 5 = 0 := by omega
        rw [hdiv, Finset.Icc_self, Finset.sum_singleton, zSignPow_zero, one_mul, mul_neg,
          qPow_mul_qPow]
        congr 2; ring
      · unfold pTerm
        rw [ite_eq_right (by omega : ¬ 5 ≤ k + 5), ite_eq_left (by omega : k + 5 ≤ -1),
          ite_eq_right (by omega : ¬ 5 ≤ k), ite_eq_left (by omega : k ≤ -1)]
        have hdiv : (-k - 1) / 5 = (-(k + 5) - 1) / 5 + 1 := by omega
        rw [hdiv]
        have hpeel : Finset.Icc (0 : ℤ) ((-(k + 5) - 1) / 5 + 1) =
            insert 0 (Finset.Icc (1 : ℤ) ((-(k + 5) - 1) / 5 + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hpeel, Finset.sum_insert (by simp), zSignPow_zero, one_mul]
        have hrest : ∑ n ∈ Finset.Icc (1 : ℤ) ((-(k + 5) - 1) / 5 + 1),
              zSignPow (-1) n * qPow (15 * n * (n + 1) + (a + 6 * n) * (-k - 5 * n)) =
            -(qPow (-6 * k) * ∑ m ∈ Finset.Icc (0 : ℤ) ((-(k + 5) - 1) / 5),
              zSignPow (-1) m *
                qPow (15 * m * (m + 1) + (a + 6 * m) * (-(k + 5) - 5 * m))) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro x _ y _ h; omega
          · intro m hm; simp only [Finset.mem_Icc] at hm
            exact ⟨m + 1, Finset.mem_Icc.mpr (by omega), by ring⟩
          · intro n _
            have hsgn : zSignPow (-1 : ℤ) n = -zSignPow (-1 : ℤ) (n - 1) := by
              conv_lhs => rw [show n = (n - 1) + 1 by ring]
              rw [zSignPow_add h1, zSignPow_one, zC_neg, zC_one]; ring
            have hexp : 15 * n * (n + 1) + (a + 6 * n) * (-k - 5 * n) =
                -6 * k + (15 * (n - 1) * (n - 1 + 1) + (a + 6 * (n - 1)) * (-(k + 5) - 5 * (n - 1))) := by ring
            rw [hsgn, hexp, ← qPow_mul_qPow (-6 * k)]; ring
        have hq0 : qPow (6 * k) * qPow (15 * 0 * (0 + 1) + (a + 6 * 0) * (-k - 5 * 0)) =
            qPow ((6 - a) * k) := by
          rw [qPow_mul_qPow]; congr 1; ring
        have hq_inv : qPow (6 * k) * qPow (-6 * k) = 1 := by
          rw [qPow_mul_qPow, show 6 * k + -6 * k = 0 by ring, qPow_zero]
        rw [hrest]
        set S := ∑ m ∈ Finset.Icc (0 : ℤ) ((-(k + 5) - 1) / 5),
          zSignPow (-1) m * qPow (15 * m * (m + 1) + (a + 6 * m) * (-(k + 5) - 5 * m))
        calc -S + qPow (6 * k) * -(qPow (15 * 0 * (0 + 1) + (a + 6 * 0) * (-k - 5 * 0)) +
                -(qPow (-6 * k) * S))
            = -S - (qPow (6 * k) * qPow (15 * 0 * (0 + 1) + (a + 6 * 0) * (-k - 5 * 0))) +
                (qPow (6 * k) * qPow (-6 * k)) * S := by ring
          _ = -qPow ((6 - a) * k) := by rw [hq0, hq_inv, one_mul]; ring

lemma pTerm_coeff_bound_pos {a k : ℤ} (_ha1 : 2 ≤ a) (ha2 : a ≤ 4) (hk : 5 ≤ k)
    {d : ℤ} (hd : d < 2 * k - 10) : (pTerm a k).coeff d = 0 := by
  unfold pTerm
  rw [ite_eq_left hk, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  simp only [Finset.mem_Icc] at hn
  rw [coeff_zSignPow_mul, coeff_qPow]
  have h5n : 5 * n ≤ k := by omega
  have hge : 2 * k - 10 ≤ 15 * n * (n - 1) + (6 * n - a) * (k - 5 * n) := by
    have h1 : 2 * (k - 5 * n) ≤ (6 * n - a) * (k - 5 * n) := by nlinarith
    have h2 : 0 ≤ 15 * n * (n - 1) - 10 * (n - 1) := by nlinarith
    linarith
  have hne : 15 * n * (n - 1) + (6 * n - a) * (k - 5 * n) ≠ d := by omega
  rw [ite_eq_right hne, mul_zero]

lemma pTerm_coeff_bound_neg {a k : ℤ} (ha1 : 2 ≤ a) (_ha2 : a ≤ 4) (hk : k ≤ -1)
    {d : ℤ} (hd : d < -2 * k) : (pTerm a k).coeff d = 0 := by
  unfold pTerm
  rw [ite_eq_right (by omega), ite_eq_left hk, HahnSeries.coeff_neg, HahnSeries.coeff_sum]
  rw [Finset.sum_eq_zero fun n hn ↦ ?_, neg_zero]
  simp only [Finset.mem_Icc] at hn
  rw [coeff_zSignPow_mul, coeff_qPow]
  have h5n : 5 * n ≤ -k - 1 := by omega
  have hge : -2 * k ≤ 15 * n * (n + 1) + (a + 6 * n) * (-k - 5 * n) := by
    have h1 : 2 * (-k - 5 * n) ≤ (a + 6 * n) * (-k - 5 * n) := by nlinarith
    have h2 : 0 ≤ 15 * n * (n + 1) - 10 * n := by nlinarith
    linarith
  have hne : 15 * n * (n + 1) + (a + 6 * n) * (-k - 5 * n) ≠ d := by omega
  rw [ite_eq_right hne, mul_zero]

lemma isSummableLS_pTerm_eval {a : ℤ} (ha1 : 2 ≤ a) (ha2 : a ≤ 4) (s : ℤ) :
    IsSummableLS (fun k : ℤ ↦ pTerm a k * zSignPow s k * qPow k) where
  bddBelow := ⟨0, fun k d hd ↦ by
    rw [show pTerm a k * zSignPow s k * qPow k = zSignPow s k * (qPow k * pTerm a k) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    rcases le_or_gt 5 k with hk5 | hklt
    · rw [pTerm_coeff_bound_pos ha1 ha2 hk5 (by omega), mul_zero]
    · rcases le_or_gt k (-1) with hkm | hk0
      · rw [pTerm_coeff_bound_neg ha1 ha2 hkm (by omega), mul_zero]
      · rw [pTerm_zero_of_between (by omega) (by omega), HahnSeries.coeff_zero, mul_zero]⟩
  finCutoff d := ⟨d.natAbs + 12, fun k hk ↦ by
    rw [show pTerm a k * zSignPow s k * qPow k = zSignPow s k * (qPow k * pTerm a k) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    rcases le_or_gt 5 k with hk5 | hklt
    · have : (d.natAbs : ℤ) + 13 ≤ k := by omega
      rw [pTerm_coeff_bound_pos ha1 ha2 hk5 (by omega), mul_zero]
    · have : k ≤ -((d.natAbs : ℤ) + 13) := by omega
      rw [pTerm_coeff_bound_neg ha1 ha2 (by omega) (by omega), mul_zero]⟩

lemma isSummableLS_pSum {a s : ℤ} (hs : s ^ 2 = 1) :
    IsSummableLS (fun n : ℤ ↦
      zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
        invOneSub s (6 * n - a + 1)) where
  bddBelow := ⟨0, fun n d hd ↦ by
    rw [show zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
        invOneSub s (6 * n - a + 1) =
      zSignPow (-1) n * (zSignPow s (5 * n) *
        (qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1))) by ring,
      coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
    have hnn : 0 ≤ 15 * n * (n - 1) + 5 * n := by
      rcases le_or_gt 0 n with h | h
      · rcases eq_or_lt_of_le h with rfl | hpos
        · norm_num
        · nlinarith
      · have : n ≤ -1 := by omega
        nlinarith
    rw [coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by omega), mul_zero, mul_zero]⟩
  finCutoff d := ⟨d.natAbs + 3, fun n hn ↦ by
    rw [show zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
        invOneSub s (6 * n - a + 1) =
      zSignPow (-1) n * (zSignPow s (5 * n) *
        (qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1))) by ring,
      coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    have hge : d < 15 * n * (n - 1) + 5 * n := by
      rcases le_or_gt 0 n with h | h
      · have : (d.natAbs : ℤ) + 4 ≤ n := by omega
        nlinarith
      · have : n ≤ -((d.natAbs : ℤ) + 4) := by omega
        nlinarith
    rw [coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by omega), mul_zero, mul_zero]⟩

/-- Direct bilateral Lambert sum `P_a(q, s q)` in `LSQ`. -/
noncomputable def pSum (a s : ℤ) (hs : s ^ 2 = 1) : LSQ :=
  lsSum (fun n : ℤ ↦
      zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
        invOneSub s (6 * n - a + 1))
    (isSummableLS_pSum hs)

private lemma lsSum_pTerm_eq_pSum_pos {a s d : ℤ} (ha1 : 2 ≤ a) (ha2 : a ≤ 4) (hs : s ^ 2 = 1)
    {M : ℕ} (hM : d.natAbs + 15 ≤ M) :
    ∑ k ∈ Finset.Icc (5 : ℤ) (M : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d =
    ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
      (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
        invOneSub s (6 * n - a + 1)).coeff d := by
  have hL_pos : ∑ k ∈ Finset.Icc (5 : ℤ) (M : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d =
      ∑ k ∈ Finset.Icc (5 : ℤ) (M : ℤ), ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
        if 5 * n ≤ k then
          (zSignPow (-1) n * zSignPow s k *
            qPow (15 * n * (n - 1) + (6 * n - a) * (k - 5 * n) + k)).coeff d
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    unfold pTerm
    rw [ite_eq_left hk.1, Finset.sum_mul, Finset.sum_mul, HahnSeries.coeff_sum]
    rw [← Finset.sum_filter]
    have hfil : (Finset.Icc (1 : ℤ) (M : ℤ)).filter (fun n : ℤ ↦ 5 * n ≤ k) =
        Finset.Icc (1 : ℤ) (k / 5) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfil]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    rw [← qPow_mul_qPow (15 * n * (n - 1) + (6 * n - a) * (k - 5 * n)) k]; ring
  rw [hL_pos, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [Finset.mem_Icc] at hn
  rw [show zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
      invOneSub s (6 * n - a + 1) =
    zSignPow (-1) n * (zSignPow s (5 * n) *
      (qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1))) by ring,
    coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
  set e := d - (15 * n * (n - 1) + 5 * n)
  have hstep_pos : 0 < 6 * n - a + 1 := by omega
  rw [coeff_invOneSub_pos hs hstep_pos e]
  by_cases hcond : 0 ≤ e ∧ (6 * n - a + 1) ∣ e
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨he_nn, ⟨m, hm⟩⟩
    have hm_nn : 0 ≤ m := by nlinarith
    have hdiv_eq : e / (6 * n - a + 1) = m := by
      rw [hm, Int.mul_ediv_cancel_left m (by omega)]
    rw [hdiv_eq]
    have hk_le : 5 * n + m ≤ (M : ℤ) := by
      have hMz : (d.natAbs : ℤ) + 15 ≤ (M : ℤ) := by omega
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      have h1 : 3 * m ≤ (6 * n - a + 1) * m := by nlinarith
      have h2 : 0 ≤ 15 * n * (n - 1) := by nlinarith
      nlinarith
    rw [Finset.sum_eq_single (5 * n + m)]
    · rw [ite_eq_left (by omega : 5 * n ≤ 5 * n + m)]
      have hexp : 15 * n * (n - 1) + (6 * n - a) * (5 * n + m - 5 * n) + (5 * n + m) = d := by
        linarith
      rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow, ite_eq_left hexp, mul_one]
      have hsgn_eq : (if (5 * n + m) % 2 = 0 then (1 : ℚ) else (s : ℚ)) =
          (if (5 * n) % 2 = 0 then (1 : ℚ) else (s : ℚ)) *
          (if m % 2 = 0 then (1 : ℚ) else (s : ℚ)) := by
        have hs2q : (s : ℚ) * (s : ℚ) = 1 := by exact_mod_cast (by rw [← sq]; exact hs : s * s = 1)
        by_cases h1 : (5 * n) % 2 = 0 <;> by_cases h2 : m % 2 = 0
        · have h3 : (5 * n + m) % 2 = 0 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ (5 * n + m) % 2 = 0 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ (5 * n + m) % 2 = 0 := by omega
          simp [h1, h2, h3]
        · have h3 : (5 * n + m) % 2 = 0 := by omega
          simp [h1, h2, h3, hs2q]
      rw [hsgn_eq]
    · intro k _ hne
      split_ifs with hle
      · have hne_exp : 15 * n * (n - 1) + (6 * n - a) * (k - 5 * n) + k ≠ d := by
          intro heq
          apply hne
          have : (6 * n - a + 1) * (k - 5 * n) = (6 * n - a + 1) * m := by linarith
          have : k - 5 * n = m := mul_left_cancel₀ (by omega) this
          omega
        rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow,
          ite_eq_right hne_exp, mul_zero, mul_zero]
      · rfl
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hk_le⟩) hnot
  · rw [ite_eq_right hcond, mul_zero, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hle
    · have hne_exp : 15 * n * (n - 1) + (6 * n - a) * (k - 5 * n) + k ≠ d := by
        intro heq
        apply hcond
        exact ⟨by nlinarith, ⟨k - 5 * n, by linarith⟩⟩
      rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow,
        ite_eq_right hne_exp, mul_zero, mul_zero]
    · rfl

private lemma lsSum_pTerm_eq_pSum_neg {a s d : ℤ} (ha1 : 2 ≤ a) (ha2 : a ≤ 4) (hs : s ^ 2 = 1)
    {M : ℕ} (hM : d.natAbs + 15 ≤ M) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (-1 : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d =
    ∑ n ∈ Finset.Icc (-(M : ℤ)) (0 : ℤ),
      (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
        invOneSub s (6 * n - a + 1)).coeff d := by
  have hL_neg : ∑ k ∈ Finset.Icc (-(M : ℤ)) (-1 : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (-1 : ℤ), ∑ u ∈ Finset.Icc (0 : ℤ) (M : ℤ),
        if 5 * u ≤ -k - 1 then
          -(zSignPow (-1) u * zSignPow s k *
            qPow (15 * u * (u + 1) + (a + 6 * u) * (-k - 5 * u) + k)).coeff d
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    unfold pTerm
    rw [ite_eq_right (by omega), ite_eq_left hk.2, neg_mul, neg_mul, HahnSeries.coeff_neg,
      Finset.sum_mul, Finset.sum_mul, HahnSeries.coeff_sum, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_filter]
    have hfil : (Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun u : ℤ ↦ 5 * u ≤ -k - 1) =
        Finset.Icc (0 : ℤ) ((-k - 1) / 5) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfil]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 2
    rw [← qPow_mul_qPow (15 * u * (u + 1) + (a + 6 * u) * (-k - 5 * u)) k]; ring
  rw [hL_neg, Finset.sum_comm]
  have hR_neg : ∑ n ∈ Finset.Icc (-(M : ℤ)) (0 : ℤ),
        (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
          invOneSub s (6 * n - a + 1)).coeff d =
      ∑ u ∈ Finset.Icc (0 : ℤ) (M : ℤ),
        (zSignPow (-1) (-u) * zSignPow s (5 * (-u)) * qPow (15 * (-u) * (-u - 1) + 5 * (-u)) *
          invOneSub s (6 * (-u) - a + 1)).coeff d := by
    symm
    refine Finset.sum_bij (fun u _ ↦ -u) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
    · intro x _ y _ h; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn
      exact ⟨-n, Finset.mem_Icc.mpr (by omega), by ring⟩
    · intro u _; rfl
  rw [hR_neg]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  simp only [Finset.mem_Icc] at hu
  have hv_pos : 0 < 6 * u + a - 1 := by omega
  have hinv_rew : invOneSub s (6 * (-u) - a + 1) =
      -zC s * qPow (6 * u + a - 1) * invOneSub s (6 * u + a - 1) := by
    have h := invOneSub_neg_arg hs (6 * u + a - 1)
    rw [show -(6 * u + a - 1) = 6 * (-u) - a + 1 by ring] at h
    exact h
  rw [hinv_rew, zSignPow_neg, show 5 * (-u) = -(5 * u) by ring, zSignPow_neg]
  have hre : zSignPow (-1) u * zSignPow s (5 * u) * qPow (15 * (-u) * (-u - 1) + -(5 * u)) *
        (-zC s * qPow (6 * u + a - 1) * invOneSub s (6 * u + a - 1)) =
      -(zSignPow (-1) u * (zSignPow s (5 * u + 1) *
        (qPow (15 * u * (u + 1) + u + a - 1) * invOneSub s (6 * u + a - 1)))) := by
    have hs1 : zSignPow s (5 * u) * zC s = zSignPow s (5 * u + 1) := by
      rw [zSignPow_add hs, zSignPow_one]
    have hq : qPow (15 * (-u) * (-u - 1) + -(5 * u)) * qPow (6 * u + a - 1) =
        qPow (15 * u * (u + 1) + u + a - 1) := by
      rw [qPow_mul_qPow]; congr 1; ring
    calc _ = -(zSignPow (-1) u * (zSignPow s (5 * u) * zC s) *
            (qPow (15 * (-u) * (-u - 1) + -(5 * u)) * qPow (6 * u + a - 1)) *
            invOneSub s (6 * u + a - 1)) := by ring
      _ = _ := by rw [hs1, hq]; ring
  rw [hre, HahnSeries.coeff_neg, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
  set e := d - (15 * u * (u + 1) + u + a - 1)
  rw [coeff_invOneSub_pos hs hv_pos e]
  by_cases hcond : 0 ≤ e ∧ (6 * u + a - 1) ∣ e
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨he_nn, ⟨t, ht⟩⟩
    have ht_nn : 0 ≤ t := by nlinarith
    have hdiv_eq : e / (6 * u + a - 1) = t := by
      rw [ht, Int.mul_ediv_cancel_left t (by omega)]
    rw [hdiv_eq]
    set k0 : ℤ := -5 * u - (t + 1)
    have hk0_ge : -(M : ℤ) ≤ k0 := by
      have hMz : (d.natAbs : ℤ) + 15 ≤ (M : ℤ) := by omega
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      have h1 : 1 * t ≤ (6 * u + a - 1) * t := by nlinarith
      have h2 : 5 * u ≤ 15 * u * (u + 1) + u := by nlinarith
      dsimp only [k0]; linarith
    rw [Finset.sum_eq_single k0]
    · rw [ite_eq_left (by omega : 5 * u ≤ -k0 - 1)]
      have hexp : 15 * u * (u + 1) + (a + 6 * u) * (-k0 - 5 * u) + k0 = d := by
        dsimp only [k0]; linarith
      rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow, ite_eq_left hexp, mul_one]
      have hsgn_eq : (if k0 % 2 = 0 then (1 : ℚ) else (s : ℚ)) =
          (if (5 * u + 1) % 2 = 0 then (1 : ℚ) else (s : ℚ)) *
          (if t % 2 = 0 then (1 : ℚ) else (s : ℚ)) := by
        have hs2q : (s : ℚ) * (s : ℚ) = 1 := by exact_mod_cast (by rw [← sq]; exact hs : s * s = 1)
        have hk0_def : k0 = -(5 * u + 1 + t) := by dsimp [k0]; ring
        by_cases h1 : (5 * u + 1) % 2 = 0 <;> by_cases h2 : t % 2 = 0
        · have h3 : k0 % 2 = 0 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ k0 % 2 = 0 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ k0 % 2 = 0 := by omega
          simp [h1, h2, h3]
        · have h3 : k0 % 2 = 0 := by omega
          simp [h1, h2, h3, hs2q]
      rw [hsgn_eq]
    · intro k _ hne
      split_ifs with hle
      · have hne_exp : 15 * u * (u + 1) + (a + 6 * u) * (-k - 5 * u) + k ≠ d := by
          intro heq
          apply hne
          have : (6 * u + a - 1) * (-k - 5 * u - 1) = (6 * u + a - 1) * t := by linarith
          have : -k - 5 * u - 1 = t := mul_left_cancel₀ (by omega) this
          dsimp only [k0]; omega
        rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow,
          ite_eq_right hne_exp, mul_zero, mul_zero, neg_zero]
      · rfl
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hk0_ge, by omega⟩) hnot
  · rw [ite_eq_right hcond, mul_zero, mul_zero, neg_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hle
    · have hne_exp : 15 * u * (u + 1) + (a + 6 * u) * (-k - 5 * u) + k ≠ d := by
        intro heq
        apply hcond
        exact ⟨by nlinarith, ⟨-k - 5 * u - 1, by linarith⟩⟩
      rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow,
        ite_eq_right hne_exp, mul_zero, mul_zero, neg_zero]
    · rfl

/-- Evaluation of `∑_k pTerm a k (s q)^k = pSum a s hs` for `2 ≤ a ≤ 4`, `s² = 1`. -/
lemma lsSum_pTerm_eq_pSum {a s : ℤ} (ha1 : 2 ≤ a) (ha2 : a ≤ 4) (hs : s ^ 2 = 1) :
    lsSum (fun k : ℤ ↦ pTerm a k * zSignPow s k * qPow k) (isSummableLS_pTerm_eval ha1 ha2 s) =
      pSum a s hs := by
  ext d
  set M : ℕ := d.natAbs + 15 with hM_eq
  have hMz : (M : ℤ) = (d.natAbs : ℤ) + 15 := by omega
  have hLHS : (lsSum (fun k : ℤ ↦ pTerm a k * zSignPow s k * qPow k)
      (isSummableLS_pTerm_eval ha1 ha2 s)).coeff d =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d := by
    refine coeff_lsSum_eq_Icc _ (M := M) fun k hk ↦ ?_
    rw [show pTerm a k * zSignPow s k * qPow k = zSignPow s k * (qPow k * pTerm a k) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    rcases le_or_gt 5 k with hk5 | hklt
    · rw [pTerm_coeff_bound_pos ha1 ha2 hk5 (by omega), mul_zero]
    · rw [pTerm_coeff_bound_neg ha1 ha2 (by omega) (by omega), mul_zero]
  have hRHS : (pSum a s hs).coeff d =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
          invOneSub s (6 * n - a + 1)).coeff d := by
    unfold pSum
    refine coeff_lsSum_eq_Icc _ (M := M) fun n hn ↦ ?_
    rw [show zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
        invOneSub s (6 * n - a + 1) =
      zSignPow (-1) n * (zSignPow s (5 * n) *
        (qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1))) by ring,
      coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    have hge : d < 15 * n * (n - 1) + 5 * n := by
      rcases le_or_gt 0 n with h | h
      · have : (d.natAbs : ℤ) + 16 ≤ n := by omega
        nlinarith
      · have : n ≤ -((d.natAbs : ℤ) + 16) := by omega
        nlinarith
    rw [coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by omega), mul_zero, mul_zero]
  rw [hLHS, hRHS]
  have hL_split : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d =
      (∑ k ∈ Finset.Icc (5 : ℤ) (M : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d) +
      (∑ k ∈ Finset.Icc (-(M : ℤ)) (-1 : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun k : ℤ ↦ 5 ≤ k)]
    congr 1
    · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · rw [← Finset.sum_filter_add_sum_filter_not _ (fun k : ℤ ↦ k ≤ -1)]
      have hmid : ∑ k ∈ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun k : ℤ ↦ ¬ 5 ≤ k)).filter
          (fun k : ℤ ↦ ¬ k ≤ -1), (pTerm a k * zSignPow s k * qPow k).coeff d = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp only [Finset.mem_filter] at hk
          rw [pTerm_zero_of_between (by omega) (by omega), zero_mul, zero_mul, HahnSeries.coeff_zero]
      rw [hmid, add_zero]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hR_split : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
          invOneSub s (6 * n - a + 1)).coeff d =
      (∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
        (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
          invOneSub s (6 * n - a + 1)).coeff d) +
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (0 : ℤ),
        (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
          invOneSub s (6 * n - a + 1)).coeff d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun n : ℤ ↦ 1 ≤ n)]
    congr 1 <;> (congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
  rw [hL_split, hR_split,
    lsSum_pTerm_eq_pSum_pos ha1 ha2 hs (le_refl _),
    lsSum_pTerm_eq_pSum_neg ha1 ha2 hs (le_refl _)]

/-- **5-Dissection of `pSum a s`** into five level-30 `appellM` sums via `invOneSub_dissect_n (n := 5)`. -/
theorem pSum_dissect5 {a s : ℤ} (hs : s ^ 2 = 1) :
    pSum a s hs =
      ∑ j ∈ Finset.range 5,
        zSignPow s (j : ℤ) * qPow ((1 - a) * (j : ℤ)) *
          appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (30 - 5 * a - 6 * (j : ℤ)) 30 hs
            (6 * (j : ℤ) + 5) (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h30 : (0 : ℤ) < 30 := by omega
  have hs5 : s ^ 5 = s := by
    calc s ^ 5 = (s ^ 2) ^ 2 * s := by ring
      _ = s := by rw [hs]; ring
  unfold pSum appellM
  simp_rw [← lsSum_mul_left]
  have hall : ∀ j ∈ Finset.range 5,
      IsSummableLS (fun r : ℤ ↦ zSignPow s (j : ℤ) * qPow ((1 - a) * (j : ℤ)) *
        (zSignPow (-s) r * qPow (jExp 30 (6 * (j : ℤ) + 5) r) *
          invOneSub (1 * s) (30 - 5 * a - 6 * (j : ℤ) + (6 * (j : ℤ) + 5) + 30 * (r - 1)))) :=
    fun j _ ↦ isSummableLS_mul_left _ (isSummableLS_appellM h1 _ hs _ h30)
  have hsum_summ : IsSummableLS (fun r : ℤ ↦ ∑ j ∈ Finset.range 5,
      zSignPow s (j : ℤ) * qPow ((1 - a) * (j : ℤ)) *
        (zSignPow (-s) r * qPow (jExp 30 (6 * (j : ℤ) + 5) r) *
          invOneSub (1 * s) (30 - 5 * a - 6 * (j : ℤ) + (6 * (j : ℤ) + 5) + 30 * (r - 1)))) := by
    refine { bddBelow := ?_, finCutoff := ?_ }
    · choose B hB using fun j : Fin 5 ↦ (hall j.1 (Finset.mem_range.mpr j.2)).bddBelow
      refine ⟨Finset.univ.inf' Finset.univ_nonempty B, fun r d hd ↦ ?_⟩
      rw [HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hle : Finset.univ.inf' Finset.univ_nonempty B ≤ B ⟨j, Finset.mem_range.mp hj⟩ :=
        Finset.inf'_le B (Finset.mem_univ _)
      exact hB ⟨j, Finset.mem_range.mp hj⟩ r d (lt_of_lt_of_le hd hle)
    · intro d
      choose L hL using fun j : Fin 5 ↦ (hall j.1 (Finset.mem_range.mpr j.2)).finCutoff d
      refine ⟨Finset.univ.sup' Finset.univ_nonempty L, fun r hr ↦ ?_⟩
      rw [HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hle : L ⟨j, Finset.mem_range.mp hj⟩ ≤ Finset.univ.sup' Finset.univ_nonempty L :=
        Finset.le_sup' L (Finset.mem_univ _)
      exact hL ⟨j, Finset.mem_range.mp hj⟩ r (lt_of_le_of_lt hle hr)
  have hsum_ls : ∑ j ∈ Finset.range 5,
        lsSum (fun r : ℤ ↦ zSignPow s (j : ℤ) * qPow ((1 - a) * (j : ℤ)) *
          (zSignPow (-s) r * qPow (jExp 30 (6 * (j : ℤ) + 5) r) *
            invOneSub (1 * s) (30 - 5 * a - 6 * (j : ℤ) + (6 * (j : ℤ) + 5) + 30 * (r - 1))))
          (isSummableLS_mul_left _ (isSummableLS_appellM h1 _ hs _ h30)) =
      lsSum (fun r : ℤ ↦ ∑ j ∈ Finset.range 5,
        zSignPow s (j : ℤ) * qPow ((1 - a) * (j : ℤ)) *
          (zSignPow (-s) r * qPow (jExp 30 (6 * (j : ℤ) + 5) r) *
            invOneSub (1 * s) (30 - 5 * a - 6 * (j : ℤ) + (6 * (j : ℤ) + 5) + 30 * (r - 1))))
        hsum_summ := by
    ext d
    rw [HahnSeries.coeff_sum]
    set M_list : Fin 5 → ℕ := fun j ↦
      Classical.choose ((hall j.1 (Finset.mem_range.mpr j.2)).finCutoff d)
    set M := Finset.univ.sup' Finset.univ_nonempty M_list
    have hbound : ∀ j : Fin 5, ∀ r : ℤ, M < r.natAbs →
        (zSignPow s (j.1 : ℤ) * qPow ((1 - a) * (j.1 : ℤ)) *
          (zSignPow (-s) r * qPow (jExp 30 (6 * (j.1 : ℤ) + 5) r) *
            invOneSub (1 * s) (30 - 5 * a - 6 * (j.1 : ℤ) + (6 * (j.1 : ℤ) + 5) + 30 * (r - 1)))).coeff d = 0 := by
      intro j r hr
      have hle : M_list j ≤ M := Finset.le_sup' M_list (Finset.mem_univ j)
      exact Classical.choose_spec ((hall j.1 (Finset.mem_range.mpr j.2)).finCutoff d) r
        (lt_of_le_of_lt hle hr)
    rw [coeff_lsSum_eq_Icc hsum_summ (M := M) fun r hr ↦ by
      rw [HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun j hj ↦ hbound ⟨j, Finset.mem_range.mp hj⟩ r hr]
    simp_rw [HahnSeries.coeff_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact coeff_lsSum_eq_Icc _ (M := M) (hbound ⟨j, Finset.mem_range.mp hj⟩)
  rw [hsum_ls]
  refine lsSum_congr _ _ fun r ↦ ?_
  rw [invOneSub_dissect_n (n := 5) (by decide) hs (6 * r - a + 1) (fun hev ↦ by norm_num at hev),
    hs5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : 30 - 5 * a - 6 * (j : ℤ) + (6 * (j : ℤ) + 5) + 30 * (r - 1) =
      (5 : ℤ) * (6 * r - a + 1) := by ring
  have hexp : (15 * r * (r - 1) + 5 * r) + (6 * r - a + 1) * (j : ℤ) =
      (1 - a) * (j : ℤ) + jExp 30 (6 * (j : ℤ) + 5) r := by
    unfold jExp; nlinarith [two_mul_div_two_mul_pred r]
  rw [harg, one_mul, zSignPow_neg_one_mul_five]
  calc zSignPow (-s) r * qPow (15 * r * (r - 1) + 5 * r) *
        (zSignPow s (j : ℤ) * qPow ((6 * r - a + 1) * (j : ℤ)) * invOneSub s (5 * (6 * r - a + 1)))
      = zSignPow s (j : ℤ) * zSignPow (-s) r *
          (qPow (15 * r * (r - 1) + 5 * r) * qPow ((6 * r - a + 1) * (j : ℤ))) *
          invOneSub s (5 * (6 * r - a + 1)) := by ring
    _ = zSignPow s (j : ℤ) * zSignPow (-s) r *
          (qPow ((1 - a) * (j : ℤ)) * qPow (jExp 30 (6 * (j : ℤ) + 5) r)) *
          invOneSub s (5 * (6 * r - a + 1)) := by
          rw [qPow_mul_qPow, hexp, ← qPow_mul_qPow]
    _ = _ := by ring

/-! ### Section 5: Holomorphic Combination `J1h` and `master_eval_eq` -/

/-- Holomorphic degree-5 theta coefficient sequence `J1h k = J1b k + 2 q³ J₁ (pTerm 2 k + pTerm 4 k)`. -/
noncomputable def J1h (k : ℤ) : LSQ :=
  J1b k + 2 * qPow 3 * toLSQ (eulerProd ℤ) * (pTerm 2 k + pTerm 4 k)

lemma J1h_step5 (k : ℤ) : J1h (k + 5) = -qPow (6 * k) * J1h k := by
  unfold J1h
  have hb := J1b_step5 k
  have hp2 := pTerm_step5 2 k
  have hp4 := pTerm_step5 4 k
  have hq1 : qPow 3 * qPow ((6 - 2) * k) = qPow (4 * k + 3) := by
    rw [qPow_mul_qPow]; congr 1; ring
  have hq2 : qPow 3 * qPow ((6 - 4) * k) = qPow (2 * k + 3) := by
    rw [qPow_mul_qPow]; congr 1; ring
  have hcomb : (J1b (k + 5) + 2 * qPow 3 * toLSQ (eulerProd ℤ) * (pTerm 2 (k + 5) + pTerm 4 (k + 5))) +
      qPow (6 * k) * (J1b k + 2 * qPow 3 * toLSQ (eulerProd ℤ) * (pTerm 2 k + pTerm 4 k)) = 0 := by
    calc _ = (J1b (k + 5) + qPow (6 * k) * J1b k) +
              2 * qPow 3 * toLSQ (eulerProd ℤ) *
                ((pTerm 2 (k + 5) + qPow (6 * k) * pTerm 2 k) +
                 (pTerm 4 (k + 5) + qPow (6 * k) * pTerm 4 k)) := by ring
      _ = toLSQ (eulerProd ℤ) * (2 * qPow (2 * k + 3) + 2 * qPow (4 * k + 3)) -
          2 * toLSQ (eulerProd ℤ) * (qPow 3 * qPow ((6 - 2) * k)) -
          2 * toLSQ (eulerProd ℤ) * (qPow 3 * qPow ((6 - 4) * k)) := by rw [hb, hp2, hp4]; ring
      _ = 0 := by rw [hq1, hq2]; ring
  linear_combination hcomb

lemma J1h_mod5 (m r : ℤ) :
    J1h (5 * m + r) = zSignPow (-1) m * qPow (30 * (m * (m - 1) / 2) + 6 * r * m) * J1h r := by
  have h1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hstep_pos : ∀ (r0 : ℤ) (k : ℕ),
      J1h (5 * (k : ℤ) + r0) =
        zSignPow (-1) (k : ℤ) * qPow (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * r0 * (k : ℤ)) * J1h r0 := by
    intro r0 k
    induction k with
    | zero => simp [zSignPow_zero, qPow_zero]
    | succ k ih =>
      rw [Nat.cast_succ, show 5 * ((k : ℤ) + 1) + r0 = (5 * (k : ℤ) + r0) + 5 by ring,
        J1h_step5, ih]
      have hsgn : zSignPow (-1 : ℤ) ((k : ℤ) + 1) = -zSignPow (-1 : ℤ) (k : ℤ) := by
        rw [zSignPow_add h1, zSignPow_one, zC_neg, zC_one]; ring
      have hexp : 6 * (5 * (k : ℤ) + r0) + (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * r0 * (k : ℤ)) =
          30 * (((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2) + 6 * r0 * ((k : ℤ) + 1) := by
        nlinarith [two_mul_div_two_mul_pred (k : ℤ), two_mul_div_two_mul_pred ((k : ℤ) + 1)]
      rw [hsgn]
      calc -qPow (6 * (5 * (k : ℤ) + r0)) *
            (zSignPow (-1) (k : ℤ) * qPow (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * r0 * (k : ℤ)) * J1h r0)
          = -zSignPow (-1) (k : ℤ) *
            (qPow (6 * (5 * (k : ℤ) + r0)) * qPow (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * r0 * (k : ℤ))) *
            J1h r0 := by ring
        _ = _ := by rw [qPow_mul_qPow, hexp]
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact hstep_pos r k
  · set k : ℕ := (-m).toNat
    have hm_eq : m = -(k : ℤ) := by
      have hk : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega); omega
    rw [hm_eq]
    have hback := hstep_pos (5 * -(k : ℤ) + r) k
    rw [show 5 * (k : ℤ) + (5 * -(k : ℤ) + r) = r by ring] at hback
    have hsgn2 : zSignPow (-1 : ℤ) (k : ℤ) * zSignPow (-1 : ℤ) (-(k : ℤ)) = 1 := by
      rw [← zSignPow_add h1, add_neg_cancel, zSignPow_zero]
    have hexp : (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * (5 * -(k : ℤ) + r) * (k : ℤ)) +
        (30 * ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2) + 6 * r * -(k : ℤ)) = 0 := by
      nlinarith [two_mul_div_two_mul_pred (k : ℤ), two_mul_div_two_mul_pred (-(k : ℤ))]
    have hq : qPow (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * (5 * -(k : ℤ) + r) * (k : ℤ)) *
        qPow (30 * ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2) + 6 * r * -(k : ℤ)) = 1 := by
      rw [qPow_mul_qPow, hexp, qPow_zero]
    calc J1h (5 * -(k : ℤ) + r)
        = (zSignPow (-1) (-(k : ℤ)) * zSignPow (-1) (k : ℤ)) *
          (qPow (30 * ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2) + 6 * r * -(k : ℤ)) *
            qPow (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * (5 * -(k : ℤ) + r) * (k : ℤ))) *
          J1h (5 * -(k : ℤ) + r) := by
            rw [mul_comm (zSignPow (-1) (-(k : ℤ))), hsgn2, mul_comm (qPow _), hq, one_mul, one_mul]
      _ = zSignPow (-1) (-(k : ℤ)) * qPow (30 * ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2) + 6 * r * -(k : ℤ)) *
          (zSignPow (-1) (k : ℤ) * qPow (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * (5 * -(k : ℤ) + r) * (k : ℤ)) *
            J1h (5 * -(k : ℤ) + r)) := by ring
      _ = _ := by rw [← hback]

lemma isSummableLS_J1h_eval (s : ℤ) :
    IsSummableLS (fun k : ℤ ↦ J1h k * zSignPow s k * qPow k) := by
  have h1 := isSummableLS_J1b_eval s
  have h2 := isSummableLS_mul_left (2 * qPow 3 * toLSQ (eulerProd ℤ))
    (isSummableLS_add (isSummableLS_pTerm_eval (a := 2) (by omega) (by omega) s)
      (isSummableLS_pTerm_eval (a := 4) (by omega) (by omega) s))
  have h := isSummableLS_add h1 h2
  have heq : (fun k : ℤ ↦ J1h k * zSignPow s k * qPow k) =
      (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k +
        2 * qPow 3 * toLSQ (eulerProd ℤ) *
          (pTerm 2 k * zSignPow s k * qPow k + pTerm 4 k * zSignPow s k * qPow k)) := by
    funext k; unfold J1h; ring
  rw [heq]; exact h

/-- **Master Evaluation Identity** at `z = s q` (`s² = 1`):
connects `∑_k J1b k (s q)^k + 2 q³ J₁ (P₂(q, s q) + P₄(q, s q))` directly to
`2 q³ J₁ j(s q⁵; q³⁰) + q J₁ f₀ (s q j(s q¹¹; q³⁰) + q⁴ j(s q²⁹; q³⁰))
  + J₁ f₁ (q² j(s q¹⁷; q³⁰) + s q³ j(s q²³; q³⁰))`. -/
theorem master_eval_eq {s : ℤ} (hs : s ^ 2 = 1) :
    lsSum (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) (isSummableLS_J1b_eval s) +
      2 * qPow 3 * toLSQ (eulerProd ℤ) * (pSum 2 s hs + pSum 4 s hs) =
    2 * qPow 3 * toLSQ (eulerProd ℤ) * jTheta s 5 30 (by omega) +
    qPow 1 * toLSQ (eulerProd ℤ * f0_5 ℤ) *
      (zC s * qPow 1 * jTheta s 11 30 (by omega) + qPow 4 * jTheta s 29 30 (by omega)) +
    toLSQ (eulerProd ℤ * f1_5 ℤ) *
      (qPow 2 * jTheta s 17 30 (by omega) + zC s * qPow 3 * jTheta s 23 30 (by omega)) := by
  have hL : lsSum (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) (isSummableLS_J1b_eval s) +
        2 * qPow 3 * toLSQ (eulerProd ℤ) * (pSum 2 s hs + pSum 4 s hs) =
      lsSum (fun k : ℤ ↦ J1h k * zSignPow s k * qPow k) (isSummableLS_J1h_eval s) := by
    rw [← lsSum_pTerm_eq_pSum (by omega) (by omega) hs,
      ← lsSum_pTerm_eq_pSum (by omega) (by omega) hs, ← lsSum_add, ← lsSum_mul_left, ← lsSum_add]
    refine lsSum_congr _ _ fun k ↦ by unfold J1h; ring
  rw [hL]
  have h5_dissect : lsSum (fun k : ℤ ↦ J1h k * zSignPow s k * qPow k) (isSummableLS_J1h_eval s) =
      ∑ r ∈ Finset.range 5,
        J1h (r : ℤ) * zSignPow s (r : ℤ) * qPow (r : ℤ) *
          jTheta s (6 * (r : ℤ) + 5) 30 (by omega) := by
    ext d
    obtain ⟨M0, hM0⟩ := (isSummableLS_J1h_eval s).finCutoff d
    set L : ℕ := M0 + d.natAbs + 5
    have hL_cut : (lsSum (fun k : ℤ ↦ J1h k * zSignPow s k * qPow k) (isSummableLS_J1h_eval s)).coeff d =
        ∑ k ∈ Finset.Icc (-(5 * (L : ℤ))) (5 * (L : ℤ) + 4),
          (J1h k * zSignPow s k * qPow k).coeff d := by
      have hbig := coeff_lsSum_eq_Icc (isSummableLS_J1h_eval s) (M := 5 * L + 5) fun k hk ↦
        hM0 k (by omega)
      rw [hbig]
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by push_cast; omega) (by push_cast; omega))
        fun k _ hnot ↦ ?_
      simp only [Finset.mem_Icc] at hnot
      exact hM0 k (by omega)
    rw [hL_cut, HahnSeries.coeff_sum]
    have hpart : ∑ k ∈ Finset.Icc (-(5 * (L : ℤ))) (5 * (L : ℤ) + 4),
          (J1h k * zSignPow s k * qPow k).coeff d =
        ∑ r ∈ Finset.range 5, ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (J1h (5 * m + (r : ℤ)) * zSignPow s (5 * m + (r : ℤ)) * qPow (5 * m + (r : ℤ))).coeff d := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun (p : ℕ × ℤ) _ ↦ 5 * p.2 + (p.1 : ℤ)) ?_ ?_ ?_ ?_
      · intro ⟨r, m⟩ hp
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
      · intro ⟨r1, m1⟩ h1 ⟨r2, m2⟩ h2 heq
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h1 h2
        ext <;> dsimp <;> omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨(k % 5).toNat, k / 5⟩, ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
          have hmod0 : 0 ≤ k % 5 := Int.emod_nonneg k (by omega)
          have hmod5 : k % 5 < 5 := Int.emod_lt_of_pos k (by omega)
          exact ⟨by omega, by omega, by omega⟩
        · have hmod0 : 0 ≤ k % 5 := Int.emod_nonneg k (by omega)
          have hcast : ((k % 5).toNat : ℤ) = k % 5 := Int.toNat_of_nonneg hmod0
          rw [hcast]
          exact Int.mul_ediv_add_emod k 5
      · intro ⟨r, m⟩ _; rfl
    rw [hpart]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr5 : r < 5 := Finset.mem_range.mp hr
    unfold jTheta
    rw [← lsSum_mul_left]
    have hterm_rew : ∀ m : ℤ,
        J1h (5 * m + (r : ℤ)) * zSignPow s (5 * m + (r : ℤ)) * qPow (5 * m + (r : ℤ)) =
        J1h (r : ℤ) * zSignPow s (r : ℤ) * qPow (r : ℤ) *
          (zSignPow (-s) m * qPow (jExp 30 (6 * (r : ℤ) + 5) m)) := by
      intro m
      rw [J1h_mod5 m (r : ℤ), zSignPow_add hs]
      have hexp : (30 * (m * (m - 1) / 2) + 6 * (r : ℤ) * m) + (5 * m + (r : ℤ)) =
          (r : ℤ) + jExp 30 (6 * (r : ℤ) + 5) m := by
        unfold jExp; ring
      calc zSignPow (-1) m * qPow (30 * (m * (m - 1) / 2) + 6 * (r : ℤ) * m) * J1h (r : ℤ) *
            (zSignPow s (5 * m) * zSignPow s (r : ℤ)) * qPow (5 * m + (r : ℤ))
          = J1h (r : ℤ) * zSignPow s (r : ℤ) * (zSignPow (-1) m * zSignPow s (5 * m)) *
              (qPow (30 * (m * (m - 1) / 2) + 6 * (r : ℤ) * m) * qPow (5 * m + (r : ℤ))) := by ring
        _ = J1h (r : ℤ) * zSignPow s (r : ℤ) * zSignPow (-s) m *
              (qPow (r : ℤ) * qPow (jExp 30 (6 * (r : ℤ) + 5) m)) := by
              rw [zSignPow_neg_one_mul_five, qPow_mul_qPow, hexp, ← qPow_mul_qPow]
        _ = _ := by ring
    simp_rw [hterm_rew]
    symm
    refine coeff_lsSum_eq_Icc _ (M := L) fun m hm ↦ ?_
    rw [← hterm_rew m]
    exact hM0 (5 * m + (r : ℤ)) (by omega)
  rw [h5_dissect]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hJ1h_eq : ∀ k : ℤ, 0 ≤ k → k ≤ 4 → J1h k = J1b k := fun k h0 h4 ↦ by
    unfold J1h
    rw [pTerm_zero_of_between h0 h4, pTerm_zero_of_between h0 h4, add_zero, mul_zero, add_zero]
  have h0 : J1h 0 = 2 * qPow 3 * toLSQ (eulerProd ℤ) := by rw [hJ1h_eq 0 (by omega) (by omega), J1b_zero]
  have h1' : J1h 1 = qPow 1 * toLSQ (eulerProd ℤ * f0_5 ℤ) := by rw [hJ1h_eq 1 (by omega) (by omega), J1b_one]
  have h2' : J1h 2 = toLSQ (eulerProd ℤ * f1_5 ℤ) := by rw [hJ1h_eq 2 (by omega) (by omega), J1b_two]
  have h3' : J1h 3 = toLSQ (eulerProd ℤ * f1_5 ℤ) := by
    rw [hJ1h_eq 3 (by omega) (by omega), show (3 : ℤ) = 5 - 2 by norm_num, J1b_symm, J1b_two]
  have h4' : J1h 4 = qPow 1 * toLSQ (eulerProd ℤ * f0_5 ℤ) := by
    rw [hJ1h_eq 4 (by omega) (by omega), show (4 : ℤ) = 5 - 1 by norm_num, J1b_symm, J1b_one]
  have hs2 : zSignPow s 2 = 1 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, zSignPow_add hs, zSignPow_one, ← zC_mul, ← sq, hs, zC_one]
  have hs3 : zSignPow s 3 = zC s := by
    rw [show (3 : ℤ) = 2 + 1 by norm_num, zSignPow_add hs, hs2, zSignPow_one, one_mul]
  have hs4 : zSignPow s 4 = 1 := by
    rw [show (4 : ℤ) = 2 + 2 by norm_num, zSignPow_add hs, hs2, mul_one]
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [h0, h1', h2', h3', h4', zSignPow_zero, zSignPow_one, hs2, hs3, hs4, qPow_zero]
  ring

end LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof
