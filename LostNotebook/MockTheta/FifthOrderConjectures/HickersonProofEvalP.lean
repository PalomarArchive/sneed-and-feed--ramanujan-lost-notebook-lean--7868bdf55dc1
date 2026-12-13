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
  unfold pTerm; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma zSignPow_neg_one_pred (n : ℤ) :
    zSignPow (-1 : ℤ) n = -zSignPow (-1 : ℤ) (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by ring]
  rw [zSignPow_add (by norm_num), zSignPow_one, zC_neg, zC_one]; ring

/-- 5-step recurrence `pTerm a (k + 5) + q^{6k} pTerm a k = -q^{(6 - a) k}` for ALL `k : ℤ`. -/
lemma pTerm_step5 (a k : ℤ) :
    pTerm a (k + 5) + qPow (6 * k) * pTerm a k = -qPow ((6 - a) * k) := by
  rcases le_or_gt 5 k with hk5 | hk_lt5
  · unfold pTerm
    rw [ite_eq_left (by omega : 5 ≤ k + 5), ite_eq_left hk5, Finset.mul_sum,
      show (k + 5) / 5 = k / 5 + 1 by omega,
      show Finset.Icc (1 : ℤ) (k / 5 + 1) = insert 1 (Finset.Icc (2 : ℤ) (k / 5 + 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), zSignPow_one, zC_neg, zC_one,
      show 15 * 1 * (1 - 1) + (6 * 1 - a) * (k + 5 - 5 * 1) = (6 - a) * k by ring]
    have hrest : ∑ n ∈ Finset.Icc (2 : ℤ) (k / 5 + 1),
          zSignPow (-1) n * qPow (15 * n * (n - 1) + (6 * n - a) * (k + 5 - 5 * n)) =
        -(∑ n ∈ Finset.Icc (1 : ℤ) (k / 5),
          qPow (6 * k) * (zSignPow (-1) n * qPow (15 * n * (n - 1) + (6 * n - a) * (k - 5 * n)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun n _ ↦ n - 1)
        (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hm; omega), by ring⟩) fun n _ ↦ ?_
      rw [zSignPow_neg_one_pred n, show 15 * n * (n - 1) + (6 * n - a) * (k + 5 - 5 * n) =
        6 * k + (15 * (n - 1) * (n - 1 - 1) + (6 * (n - 1) - a) * (k - 5 * (n - 1))) by ring,
        ← qPow_mul_qPow (6 * k)]; ring
    rw [hrest]; ring
  · rcases le_or_gt 0 k with hk0 | hk_neg
    · unfold pTerm
      rw [ite_eq_left (by omega : 5 ≤ k + 5), ite_eq_right (by omega : ¬ 5 ≤ k),
        ite_eq_right (by omega : ¬ k ≤ -1), mul_zero, add_zero, show (k + 5) / 5 = 1 by omega,
        Finset.Icc_self, Finset.sum_singleton, zSignPow_one, zC_neg, zC_one,
        show 15 * 1 * (1 - 1) + (6 * 1 - a) * (k + 5 - 5 * 1) = (6 - a) * k by ring]; ring
    · rcases le_or_gt (-5) k with hk_m5 | hk_lt_m5
      · unfold pTerm
        rw [ite_eq_right (by omega : ¬ 5 ≤ k + 5), ite_eq_right (by omega : ¬ k + 5 ≤ -1),
          ite_eq_right (by omega : ¬ 5 ≤ k), ite_eq_left (by omega : k ≤ -1), zero_add,
          show (-k - 1) / 5 = 0 by omega, Finset.Icc_self, Finset.sum_singleton, zSignPow_zero,
          one_mul, mul_neg, qPow_mul_qPow]; congr 2; ring
      · unfold pTerm
        rw [ite_eq_right (by omega : ¬ 5 ≤ k + 5), ite_eq_left (by omega : k + 5 ≤ -1),
          ite_eq_right (by omega : ¬ 5 ≤ k), ite_eq_left (by omega : k ≤ -1),
          show (-k - 1) / 5 = (-(k + 5) - 1) / 5 + 1 by omega,
          show Finset.Icc (0 : ℤ) ((-(k + 5) - 1) / 5 + 1) =
            insert 0 (Finset.Icc (1 : ℤ) ((-(k + 5) - 1) / 5 + 1)) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), zSignPow_zero, one_mul]
        set S := ∑ m ∈ Finset.Icc (0 : ℤ) ((-(k + 5) - 1) / 5),
          zSignPow (-1) m * qPow (15 * m * (m + 1) + (a + 6 * m) * (-(k + 5) - 5 * m))
        have hrest : ∑ n ∈ Finset.Icc (1 : ℤ) ((-(k + 5) - 1) / 5 + 1),
              zSignPow (-1) n * qPow (15 * n * (n + 1) + (a + 6 * n) * (-k - 5 * n)) = -(qPow (-6 * k) * S) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun n _ ↦ n - 1)
            (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega) (fun _ _ _ _ h ↦ by omega)
            (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hm; omega), by ring⟩) fun n _ ↦ ?_
          rw [zSignPow_neg_one_pred n, show 15 * n * (n + 1) + (a + 6 * n) * (-k - 5 * n) =
            -6 * k + (15 * (n - 1) * (n - 1 + 1) + (a + 6 * (n - 1)) * (-(k + 5) - 5 * (n - 1))) by ring,
            ← qPow_mul_qPow (-6 * k)]; ring
        rw [hrest]
        linear_combination -(by rw [qPow_mul_qPow]; congr 1; ring :
            qPow (6 * k) * qPow (15 * 0 * (0 + 1) + (a + 6 * 0) * (-k - 5 * 0)) = qPow ((6 - a) * k)) +
          S * (by rw [qPow_mul_qPow, show 6 * k + -6 * k = 0 by ring, qPow_zero] : qPow (6 * k) * qPow (-6 * k) = 1)

lemma pTerm_coeff_bound_pos {a k : ℤ} (_ha1 : 2 ≤ a) (ha2 : a ≤ 4) (hk : 5 ≤ k)
    {d : ℤ} (hd : d < 2 * k - 10) : (pTerm a k).coeff d = 0 := by
  unfold pTerm; rw [ite_eq_left hk, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  simp only [Finset.mem_Icc] at hn
  rw [coeff_zSignPow_mul, coeff_qPow]
  exact mul_eq_zero_of_right _ (ite_eq_right (ne_of_gt (by
    have : 5 * n ≤ k := by omega
    have : 2 * (k - 5 * n) ≤ (6 * n - a) * (k - 5 * n) := by nlinarith
    nlinarith)))

lemma pTerm_coeff_bound_neg {a k : ℤ} (ha1 : 2 ≤ a) (_ha2 : a ≤ 4) (hk : k ≤ -1)
    {d : ℤ} (hd : d < -2 * k) : (pTerm a k).coeff d = 0 := by
  unfold pTerm; rw [ite_eq_right (by omega), ite_eq_left hk, HahnSeries.coeff_neg, HahnSeries.coeff_sum]
  rw [Finset.sum_eq_zero fun n hn ↦ ?_, neg_zero]
  simp only [Finset.mem_Icc] at hn
  rw [coeff_zSignPow_mul, coeff_qPow]
  exact mul_eq_zero_of_right _ (ite_eq_right (ne_of_gt (by
    have : 5 * n ≤ -k - 1 := by omega
    have : 2 * (-k - 5 * n) ≤ (a + 6 * n) * (-k - 5 * n) := by nlinarith
    nlinarith)))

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
    · rw [pTerm_coeff_bound_pos ha1 ha2 hk5 (by omega), mul_zero]
    · rw [pTerm_coeff_bound_neg ha1 ha2 (by omega) (by omega), mul_zero]⟩

lemma isSummableLS_pSum {a s : ℤ} (hs : s ^ 2 = 1) :
    IsSummableLS (fun n : ℤ ↦
      zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
        invOneSub s (6 * n - a + 1)) where
  bddBelow := ⟨0, fun n d hd ↦ by
    rw [show zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1) =
      zSignPow (-1) n * (zSignPow s (5 * n) * (qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1))) by ring,
      coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
    have hnn : 0 ≤ 15 * n * (n - 1) + 5 * n := by
      rcases le_or_gt 0 n with h | h <;> [rcases eq_or_lt_of_le h with rfl | _ <;> nlinarith; nlinarith]
    rw [coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by omega), mul_zero, mul_zero]⟩
  finCutoff d := ⟨d.natAbs + 3, fun n hn ↦ by
    rw [show zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1) =
      zSignPow (-1) n * (zSignPow s (5 * n) * (qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1))) by ring,
      coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    have hn' : (d.natAbs : ℤ) + 3 < (n.natAbs : ℤ) := by omega
    have hge : d < 15 * n * (n - 1) + 5 * n := by
      rcases le_or_gt 0 n with h | h
      · have : (n.natAbs : ℤ) = n := by omega
        nlinarith
      · have : (n.natAbs : ℤ) = -n := by omega
        nlinarith
    rw [coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by omega), mul_zero, mul_zero]⟩

/-- Direct bilateral Lambert sum `P_a(q, s q)` in `LSQ`. -/
noncomputable def pSum (a s : ℤ) (hs : s ^ 2 = 1) : LSQ :=
  lsSum (fun n : ℤ ↦
      zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
        invOneSub s (6 * n - a + 1))
    (isSummableLS_pSum hs)

private lemma sign_ite_add {s : ℤ} (hs : s ^ 2 = 1) (x y : ℤ) :
    (if (x + y) % 2 = 0 then (1 : ℚ) else (s : ℚ)) =
      (if x % 2 = 0 then (1 : ℚ) else (s : ℚ)) * (if y % 2 = 0 then (1 : ℚ) else (s : ℚ)) := by
  have hs2q : (s : ℚ) * (s : ℚ) = 1 := by exact_mod_cast (by rw [← sq]; exact hs : s * s = 1)
  by_cases h1 : x % 2 = 0 <;> by_cases h2 : y % 2 = 0 <;>
    simp [h1, h2, show (x + y) % 2 = 0 ↔ (x % 2 = 0 ↔ y % 2 = 0) by omega, hs2q]

private lemma lsSum_pTerm_eq_pSum_pos {a s d : ℤ} (ha1 : 2 ≤ a) (ha2 : a ≤ 4) (hs : s ^ 2 = 1)
    {M : ℕ} (hM : d.natAbs + 15 ≤ M) :
    ∑ k ∈ Finset.Icc (5 : ℤ) (M : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d =
    ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
      (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) *
        invOneSub s (6 * n - a + 1)).coeff d := by
  have hL_pos : ∑ k ∈ Finset.Icc (5 : ℤ) (M : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d =
      ∑ k ∈ Finset.Icc (5 : ℤ) (M : ℤ), ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
        if 5 * n ≤ k then
          (zSignPow (-1) n * zSignPow s k * qPow (15 * n * (n - 1) + (6 * n - a) * (k - 5 * n) + k)).coeff d
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk; unfold pTerm
    rw [ite_eq_left hk.1, Finset.sum_mul, Finset.sum_mul, HahnSeries.coeff_sum, ← Finset.sum_filter,
      show (Finset.Icc (1 : ℤ) (M : ℤ)).filter (fun n : ℤ ↦ 5 * n ≤ k) = Finset.Icc (1 : ℤ) (k / 5) by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
    exact Finset.sum_congr rfl fun n _ ↦ congrArg (fun x : LSQ ↦ x.coeff d) (by
      rw [← qPow_mul_qPow (15 * n * (n - 1) + (6 * n - a) * (k - 5 * n)) k]; ring)
  rw [hL_pos, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [Finset.mem_Icc] at hn
  rw [show zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1) =
      zSignPow (-1) n * (zSignPow s (5 * n) * (qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1))) by ring,
    coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
  set e := d - (15 * n * (n - 1) + 5 * n)
  rw [coeff_invOneSub_pos hs (by omega : 0 < 6 * n - a + 1) e]
  by_cases hcond : 0 ≤ e ∧ (6 * n - a + 1) ∣ e
  · rcases hcond with ⟨he_nn, ⟨m, hm⟩⟩
    rw [show (if 0 ≤ e ∧ (6 * n - a + 1) ∣ e then (if (e / (6 * n - a + 1)) % 2 = 0 then (1 : ℚ) else (s : ℚ)) else 0) =
        if m % 2 = 0 then (1 : ℚ) else (s : ℚ) by
      rw [ite_eq_left ⟨he_nn, ⟨m, hm⟩⟩, hm, Int.mul_ediv_cancel_left m (by omega)]]
    have hm_nn : 0 ≤ m := by nlinarith
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    have hM' : (d.natAbs : ℤ) + 15 ≤ (M : ℤ) := by omega
    have hk_le : 5 * n + m ≤ (M : ℤ) := by
      have : 3 * m ≤ (6 * n - a + 1) * m := by nlinarith
      have : 0 ≤ 15 * n * (n - 1) := by nlinarith
      nlinarith
    rw [Finset.sum_eq_single (5 * n + m)]
    · rw [ite_eq_left (by omega), mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow,
        show (if 15 * n * (n - 1) + (6 * n - a) * (5 * n + m - 5 * n) + (5 * n + m) = d then (1 : ℚ) else 0) = 1 from
          ite_eq_left (by linarith), mul_one, sign_ite_add hs]
    · intro k _ hne; split_ifs with hle
      · rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow]
        refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (ite_eq_right fun heq ↦ hne ?_))
        have := mul_left_cancel₀ (by omega : 6 * n - a + 1 ≠ 0) (by linarith : (6 * n - a + 1) * (k - 5 * n) = (6 * n - a + 1) * m)
        omega
      · rfl
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hk_le⟩) hnot
  · rw [show (if 0 ≤ e ∧ (6 * n - a + 1) ∣ e then (if (e / (6 * n - a + 1)) % 2 = 0 then (1 : ℚ) else (s : ℚ)) else 0) = 0 from
      ite_eq_right hcond, mul_zero, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hle
    · rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow]
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (ite_eq_right fun heq ↦ hcond ⟨by nlinarith, ⟨k - 5 * n, by linarith⟩⟩))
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
          -(zSignPow (-1) u * zSignPow s k * qPow (15 * u * (u + 1) + (a + 6 * u) * (-k - 5 * u) + k)).coeff d
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk; unfold pTerm
    rw [ite_eq_right (by omega), ite_eq_left hk.2, neg_mul, neg_mul, HahnSeries.coeff_neg,
      Finset.sum_mul, Finset.sum_mul, HahnSeries.coeff_sum, ← Finset.sum_neg_distrib, ← Finset.sum_filter,
      show (Finset.Icc (0 : ℤ) (M : ℤ)).filter (fun u : ℤ ↦ 5 * u ≤ -k - 1) = Finset.Icc (0 : ℤ) ((-k - 1) / 5) by
        ext u; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
    exact Finset.sum_congr rfl fun u _ ↦ congrArg (fun x : LSQ ↦ -(x.coeff d)) (by
      rw [← qPow_mul_qPow (15 * u * (u + 1) + (a + 6 * u) * (-k - 5 * u)) k]; ring)
  rw [hL_neg, Finset.sum_comm, show ∑ n ∈ Finset.Icc (-(M : ℤ)) (0 : ℤ),
      (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1)).coeff d =
    ∑ u ∈ Finset.Icc (0 : ℤ) (M : ℤ),
      (zSignPow (-1) (-u) * zSignPow s (5 * (-u)) * qPow (15 * (-u) * (-u - 1) + 5 * (-u)) *
        invOneSub s (6 * (-u) - a + 1)).coeff d from
    (Finset.sum_bij (fun u _ ↦ -u) (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨-n, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hn; omega), by ring⟩)
      (fun _ _ ↦ rfl)).symm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  simp only [Finset.mem_Icc] at hu
  have hinv_rew : invOneSub s (6 * (-u) - a + 1) = -zC s * qPow (6 * u + a - 1) * invOneSub s (6 * u + a - 1) := by
    simpa [show -(6 * u + a - 1) = 6 * (-u) - a + 1 by ring] using invOneSub_neg_arg hs (6 * u + a - 1)
  rw [hinv_rew, zSignPow_neg, show 5 * (-u) = -(5 * u) by ring, zSignPow_neg,
    show zSignPow (-1) u * zSignPow s (5 * u) * qPow (15 * (-u) * (-u - 1) + -(5 * u)) *
        (-zC s * qPow (6 * u + a - 1) * invOneSub s (6 * u + a - 1)) =
      -(zSignPow (-1) u * (zSignPow s (5 * u + 1) *
        (qPow (15 * u * (u + 1) + u + a - 1) * invOneSub s (6 * u + a - 1)))) by
      have hs1 : zSignPow s (5 * u) * zC s = zSignPow s (5 * u + 1) := by rw [zSignPow_add hs, zSignPow_one]
      have hq : qPow (15 * (-u) * (-u - 1) + -(5 * u)) * qPow (6 * u + a - 1) = qPow (15 * u * (u + 1) + u + a - 1) := by
        rw [qPow_mul_qPow]; congr 1; ring
      linear_combination -zSignPow (-1) u * qPow (15 * (-u) * (-u - 1) + -(5 * u)) * qPow (6 * u + a - 1) *
        invOneSub s (6 * u + a - 1) * hs1 - zSignPow (-1) u * zSignPow s (5 * u + 1) * invOneSub s (6 * u + a - 1) * hq,
    HahnSeries.coeff_neg, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
  set e := d - (15 * u * (u + 1) + u + a - 1)
  rw [coeff_invOneSub_pos hs (by omega : 0 < 6 * u + a - 1) e]
  by_cases hcond : 0 ≤ e ∧ (6 * u + a - 1) ∣ e
  · rcases hcond with ⟨he_nn, ⟨t, ht⟩⟩
    rw [show (if 0 ≤ e ∧ (6 * u + a - 1) ∣ e then (if (e / (6 * u + a - 1)) % 2 = 0 then (1 : ℚ) else (s : ℚ)) else 0) =
        if t % 2 = 0 then (1 : ℚ) else (s : ℚ) by
      rw [ite_eq_left ⟨he_nn, ⟨t, ht⟩⟩, ht, Int.mul_ediv_cancel_left t (by omega)]]
    have ht_nn : 0 ≤ t := by nlinarith
    set k0 : ℤ := -5 * u - (t + 1)
    have hk0_ge : -(M : ℤ) ≤ k0 := by
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      have hM' : (d.natAbs : ℤ) + 15 ≤ (M : ℤ) := by omega
      have : t ≤ (6 * u + a - 1) * t := by nlinarith
      have : 5 * u ≤ 15 * u * (u + 1) + u := by nlinarith
      dsimp only [k0]; linarith
    rw [Finset.sum_eq_single k0]
    · rw [ite_eq_left (by omega), mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow,
        show (if 15 * u * (u + 1) + (a + 6 * u) * (-k0 - 5 * u) + k0 = d then (1 : ℚ) else 0) = 1 from
          ite_eq_left (by dsimp only [k0]; linarith), mul_one,
        show (if k0 % 2 = 0 then (1 : ℚ) else (s : ℚ)) = if (5 * u + 1 + t) % 2 = 0 then 1 else (s : ℚ) from
          if_congr (by dsimp [k0]; omega) rfl rfl, sign_ite_add hs]
    · intro k _ hne; split_ifs with hle
      · rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow]
        refine neg_eq_zero.mpr (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (ite_eq_right fun heq ↦ hne ?_)))
        have := mul_left_cancel₀ (by omega : 6 * u + a - 1 ≠ 0)
          (by linarith : (6 * u + a - 1) * (-k - 5 * u - 1) = (6 * u + a - 1) * t)
        dsimp only [k0]; omega
      · rfl
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hk0_ge, by omega⟩) hnot
  · rw [show (if 0 ≤ e ∧ (6 * u + a - 1) ∣ e then (if (e / (6 * u + a - 1)) % 2 = 0 then (1 : ℚ) else (s : ℚ)) else 0) = 0 from
      ite_eq_right hcond, mul_zero, mul_zero, neg_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hle
    · rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow]
      exact neg_eq_zero.mpr (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
        (ite_eq_right fun heq ↦ hcond ⟨by nlinarith, ⟨-k - 5 * u - 1, by linarith⟩⟩)))
    · rfl

/-- Evaluation of `∑_k pTerm a k (s q)^k = pSum a s hs` for `2 ≤ a ≤ 4`, `s² = 1`. -/
lemma lsSum_pTerm_eq_pSum {a s : ℤ} (ha1 : 2 ≤ a) (ha2 : a ≤ 4) (hs : s ^ 2 = 1) :
    lsSum (fun k : ℤ ↦ pTerm a k * zSignPow s k * qPow k) (isSummableLS_pTerm_eval ha1 ha2 s) =
      pSum a s hs := by
  ext d; set M : ℕ := d.natAbs + 15
  have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
  rw [coeff_lsSum_eq_Icc _ (M := M) fun k hk ↦ by
      rw [show pTerm a k * zSignPow s k * qPow k = zSignPow s k * (qPow k * pTerm a k) by ring,
        coeff_zSignPow_mul, coeff_qPow_mul]
      rcases le_or_gt 5 k with hk5 | hklt
      · rw [pTerm_coeff_bound_pos ha1 ha2 hk5 (by omega), mul_zero]
      · rw [pTerm_coeff_bound_neg ha1 ha2 (by omega) (by omega), mul_zero],
    pSum, coeff_lsSum_eq_Icc _ (M := M) fun n hn ↦ by
      rw [show zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1) =
        zSignPow (-1) n * (zSignPow s (5 * n) * (qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1))) by ring,
        coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
      have hn' : (d.natAbs : ℤ) + 15 < (n.natAbs : ℤ) := by omega
      have hge : d < 15 * n * (n - 1) + 5 * n := by
        rcases le_or_gt 0 n with h | h
        · have : (n.natAbs : ℤ) = n := by omega
          nlinarith
        · have : (n.natAbs : ℤ) = -n := by omega
          nlinarith
      rw [coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by omega), mul_zero, mul_zero]]
  have hL_split : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d =
      (∑ k ∈ Finset.Icc (5 : ℤ) (M : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d) +
      (∑ k ∈ Finset.Icc (-(M : ℤ)) (-1 : ℤ), (pTerm a k * zSignPow s k * qPow k).coeff d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun k : ℤ ↦ 5 ≤ k)]
    congr 1
    · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · rw [← Finset.sum_filter_add_sum_filter_not _ (fun k : ℤ ↦ 0 ≤ k),
        Finset.sum_eq_zero fun k hk ↦ by
          simp only [Finset.mem_filter] at hk
          rw [pTerm_zero_of_between hk.2 (by omega), zero_mul, zero_mul, HahnSeries.coeff_zero], zero_add]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hR_split : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1)).coeff d =
      (∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
        (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1)).coeff d) +
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (0 : ℤ),
        (zSignPow (-1) n * zSignPow s (5 * n) * qPow (15 * n * (n - 1) + 5 * n) * invOneSub s (6 * n - a + 1)).coeff d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun n : ℤ ↦ 1 ≤ n)]
    congr 1 <;> (congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
  rw [hL_split, hR_split, lsSum_pTerm_eq_pSum_pos ha1 ha2 hs le_rfl, lsSum_pTerm_eq_pSum_neg ha1 ha2 hs le_rfl]

private lemma isSummableLS_finset_sum_range {n : ℕ} {f : ℕ → ℤ → LSQ}
    (hf : ∀ j < n, IsSummableLS (f j)) : IsSummableLS (fun r ↦ ∑ j ∈ Finset.range n, f j r) := by
  induction n with
  | zero => exact ⟨⟨0, fun _ _ _ ↦ by simp⟩, fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩
  | succ n ih =>
    have h := isSummableLS_add (ih fun j hj ↦ hf j (by omega)) (hf n (by omega))
    simpa only [Finset.sum_range_succ] using h

private lemma sum_range_lsSum {n : ℕ} {f : ℕ → ℤ → LSQ} (hf : ∀ j, IsSummableLS (f j)) :
    ∑ j ∈ Finset.range n, lsSum (f j) (hf j) =
      lsSum (fun r ↦ ∑ j ∈ Finset.range n, f j r) (isSummableLS_finset_sum_range fun j _ ↦ hf j) := by
  induction n with
  | zero =>
    ext d; simp only [Finset.range_zero, Finset.sum_empty, HahnSeries.coeff_zero]
    rw [coeff_lsSum_eq_Icc _ (M := 0) fun _ _ ↦ by simp]; simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← lsSum_add]
    exact lsSum_congr _ _ fun r ↦ (Finset.sum_range_succ (f · r) n).symm

/-- **5-Dissection of `pSum a s`** into five level-30 `appellM` sums via `invOneSub_dissect_n (n := 5)`. -/
theorem pSum_dissect5 {a s : ℤ} (hs : s ^ 2 = 1) :
    pSum a s hs =
      ∑ j ∈ Finset.range 5,
        zSignPow s (j : ℤ) * qPow ((1 - a) * (j : ℤ)) *
          appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (30 - 5 * a - 6 * (j : ℤ)) 30 hs
            (6 * (j : ℤ) + 5) (by omega) := by
  have hs5 : s ^ 5 = s := by calc s ^ 5 = (s ^ 2) ^ 2 * s := by ring
    _ = s := by rw [hs]; ring
  unfold pSum appellM
  simp_rw [← lsSum_mul_left]
  rw [sum_range_lsSum]
  refine lsSum_congr _ _ fun r ↦ ?_
  rw [invOneSub_dissect_n (n := 5) (by decide) hs (6 * r - a + 1) (fun hev ↦ by norm_num at hev),
    hs5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 30 - 5 * a - 6 * (j : ℤ) + (6 * (j : ℤ) + 5) + 30 * (r - 1) = (5 : ℤ) * (6 * r - a + 1) by ring,
    one_mul, zSignPow_neg_one_mul_five]
  have hq : qPow (15 * r * (r - 1) + 5 * r) * qPow ((6 * r - a + 1) * (j : ℤ)) =
      qPow ((1 - a) * (j : ℤ)) * qPow (jExp 30 (6 * (j : ℤ) + 5) r) := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; unfold jExp; congr 1; nlinarith [two_mul_div_two_mul_pred r]
  linear_combination zSignPow s (j : ℤ) * zSignPow (-s) r * invOneSub s (5 * (6 * r - a + 1)) * hq

/-! ### Section 5: Holomorphic Combination `J1h` and `master_eval_eq` -/

/-- Holomorphic degree-5 theta coefficient sequence `J1h k = J1b k + 2 q³ J₁ (pTerm 2 k + pTerm 4 k)`. -/
noncomputable def J1h (k : ℤ) : LSQ :=
  J1b k + 2 * qPow 3 * toLSQ (eulerProd ℤ) * (pTerm 2 k + pTerm 4 k)

lemma J1h_step5 (k : ℤ) : J1h (k + 5) = -qPow (6 * k) * J1h k := by
  unfold J1h
  have hq1 : qPow 3 * qPow ((6 - 2) * k) = qPow (4 * k + 3) := by rw [qPow_mul_qPow]; congr 1; ring
  have hq2 : qPow 3 * qPow ((6 - 4) * k) = qPow (2 * k + 3) := by rw [qPow_mul_qPow]; congr 1; ring
  linear_combination J1b_step5 k + 2 * qPow 3 * toLSQ (eulerProd ℤ) * (pTerm_step5 2 k + pTerm_step5 4 k) -
    2 * toLSQ (eulerProd ℤ) * (hq1 + hq2)

lemma J1h_mod5 (m r : ℤ) :
    J1h (5 * m + r) = zSignPow (-1) m * qPow (30 * (m * (m - 1) / 2) + 6 * r * m) * J1h r := by
  have h1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hstep_pos : ∀ (r0 : ℤ) (k : ℕ),
      J1h (5 * (k : ℤ) + r0) =
        zSignPow (-1) (k : ℤ) * qPow (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * r0 * (k : ℤ)) * J1h r0 := fun r0 k ↦ by
    induction k with
    | zero => simp [zSignPow_zero, qPow_zero]
    | succ k ih =>
      rw [Nat.cast_succ, show 5 * ((k : ℤ) + 1) + r0 = (5 * (k : ℤ) + r0) + 5 by ring, J1h_step5, ih,
        show zSignPow (-1 : ℤ) ((k : ℤ) + 1) = -zSignPow (-1 : ℤ) (k : ℤ) by
          rw [zSignPow_add h1, zSignPow_one, zC_neg, zC_one]; ring]
      have hq : qPow (6 * (5 * (k : ℤ) + r0)) * qPow (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * r0 * (k : ℤ)) =
          qPow (30 * (((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2) + 6 * r0 * ((k : ℤ) + 1)) := by
        rw [qPow_mul_qPow]; congr 1
        nlinarith [two_mul_div_two_mul_pred (k : ℤ), two_mul_div_two_mul_pred ((k : ℤ) + 1)]
      linear_combination -zSignPow (-1) (k : ℤ) * J1h r0 * hq
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm; exact hstep_pos r k
  · set k : ℕ := (-m).toNat
    have hm_eq : m = -(k : ℤ) := by have : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega); omega
    rw [hm_eq]
    have hback := hstep_pos (5 * -(k : ℤ) + r) k
    rw [show 5 * (k : ℤ) + (5 * -(k : ℤ) + r) = r by ring] at hback
    have hsgn2 : zSignPow (-1 : ℤ) (k : ℤ) * zSignPow (-1 : ℤ) (-(k : ℤ)) = 1 := by
      rw [← zSignPow_add h1, add_neg_cancel, zSignPow_zero]
    have hq : qPow (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * (5 * -(k : ℤ) + r) * (k : ℤ)) *
        qPow (30 * ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2) + 6 * r * -(k : ℤ)) = 1 := by
      rw [qPow_mul_qPow, show (30 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 6 * (5 * -(k : ℤ) + r) * (k : ℤ)) +
        (30 * ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2) + 6 * r * -(k : ℤ)) = 0 by
          nlinarith [two_mul_div_two_mul_pred (k : ℤ), two_mul_div_two_mul_pred (-(k : ℤ))], qPow_zero]
    rw [hback]
    linear_combination -J1h (5 * -(k : ℤ) + r) * (hsgn2 + zSignPow (-1) (k : ℤ) * zSignPow (-1) (-(k : ℤ)) * hq)

lemma isSummableLS_J1h_eval (s : ℤ) :
    IsSummableLS (fun k : ℤ ↦ J1h k * zSignPow s k * qPow k) := by
  have h := isSummableLS_add (isSummableLS_J1b_eval s)
    (isSummableLS_mul_left (2 * qPow 3 * toLSQ (eulerProd ℤ))
      (isSummableLS_add (isSummableLS_pTerm_eval (a := 2) (by omega) (by omega) s)
        (isSummableLS_pTerm_eval (a := 4) (by omega) (by omega) s)))
  convert h using 1; funext k; unfold J1h; ring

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
    rw [← lsSum_pTerm_eq_pSum (by omega) (by omega) hs, ← lsSum_pTerm_eq_pSum (by omega) (by omega) hs,
      ← lsSum_add, ← lsSum_mul_left, ← lsSum_add]
    exact lsSum_congr _ _ fun k ↦ by unfold J1h; ring
  have h5_dissect : lsSum (fun k : ℤ ↦ J1h k * zSignPow s k * qPow k) (isSummableLS_J1h_eval s) =
      ∑ r ∈ Finset.range 5, J1h (r : ℤ) * zSignPow s (r : ℤ) * qPow (r : ℤ) * jTheta s (6 * (r : ℤ) + 5) 30 (by omega) := by
    ext d
    obtain ⟨M0, hM0⟩ := (isSummableLS_J1h_eval s).finCutoff d
    set L : ℕ := M0 + d.natAbs + 5
    have hL_cut : (lsSum (fun k : ℤ ↦ J1h k * zSignPow s k * qPow k) (isSummableLS_J1h_eval s)).coeff d =
        ∑ k ∈ Finset.Icc (-(5 * (L : ℤ))) (5 * (L : ℤ) + 4), (J1h k * zSignPow s k * qPow k).coeff d := by
      rw [coeff_lsSum_eq_Icc (isSummableLS_J1h_eval s) (M := 5 * L + 5) fun k hk ↦ hM0 k (by omega)]
      exact (Finset.sum_subset (Finset.Icc_subset_Icc (by push_cast; omega) (by push_cast; omega))
        fun k _ hnot ↦ by simp only [Finset.mem_Icc] at hnot; exact hM0 k (by omega)).symm
    rw [hL_cut, HahnSeries.coeff_sum, show ∑ k ∈ Finset.Icc (-(5 * (L : ℤ))) (5 * (L : ℤ) + 4),
        (J1h k * zSignPow s k * qPow k).coeff d =
      ∑ r ∈ Finset.range 5, ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (J1h (5 * m + (r : ℤ)) * zSignPow s (5 * m + (r : ℤ)) * qPow (5 * m + (r : ℤ))).coeff d by
      rw [← Finset.sum_product']
      refine (Finset.sum_bij (fun (p : ℕ × ℤ) _ ↦ 5 * p.2 + (p.1 : ℤ))
        (fun ⟨r, m⟩ hp ↦ by simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega)
        (fun ⟨r1, m1⟩ h1 ⟨r2, m2⟩ h2 heq ↦ by
          simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h1 h2; ext <;> dsimp <;> omega)
        (fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          have hmod0 : 0 ≤ k % 5 := Int.emod_nonneg k (by omega)
          have hmod5 : k % 5 < 5 := Int.emod_lt_of_pos k (by omega)
          exact ⟨⟨(k % 5).toNat, k / 5⟩, by simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]; omega,
            by rw [Int.toNat_of_nonneg hmod0]; exact Int.mul_ediv_add_emod k 5⟩)
        (fun _ _ ↦ rfl)).symm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr5 : r < 5 := Finset.mem_range.mp hr
    unfold jTheta; rw [← lsSum_mul_left]
    have hterm_rew : ∀ m : ℤ, J1h (5 * m + (r : ℤ)) * zSignPow s (5 * m + (r : ℤ)) * qPow (5 * m + (r : ℤ)) =
        J1h (r : ℤ) * zSignPow s (r : ℤ) * qPow (r : ℤ) * (zSignPow (-s) m * qPow (jExp 30 (6 * (r : ℤ) + 5) m)) := fun m ↦ by
      rw [J1h_mod5 m (r : ℤ), zSignPow_add hs]
      have hq : qPow (30 * (m * (m - 1) / 2) + 6 * (r : ℤ) * m) * qPow (5 * m + (r : ℤ)) =
          qPow (r : ℤ) * qPow (jExp 30 (6 * (r : ℤ) + 5) m) := by
        rw [qPow_mul_qPow, qPow_mul_qPow]; unfold jExp; congr 1; ring
      linear_combination J1h (r : ℤ) * zSignPow s (r : ℤ) * qPow (30 * (m * (m - 1) / 2) + 6 * (r : ℤ) * m) *
        qPow (5 * m + (r : ℤ)) * zSignPow_neg_one_mul_five s m +
        J1h (r : ℤ) * zSignPow s (r : ℤ) * zSignPow (-s) m * hq
    simp_rw [hterm_rew]
    exact (coeff_lsSum_eq_Icc _ (M := L) fun m hm ↦ by rw [← hterm_rew m]; exact hM0 (5 * m + (r : ℤ)) (by omega)).symm
  rw [hL, h5_dissect, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hJ1h_eq : ∀ k : ℤ, 0 ≤ k → k ≤ 4 → J1h k = J1b k := fun k h0 h4 ↦ by
    unfold J1h; rw [pTerm_zero_of_between h0 h4, pTerm_zero_of_between h0 h4, add_zero, mul_zero, add_zero]
  have hs2 : zSignPow s 2 = 1 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, zSignPow_add hs, zSignPow_one, ← zC_mul, ← sq, hs, zC_one]
  have hs3 : zSignPow s 3 = zC s := by rw [show (3 : ℤ) = 2 + 1 by norm_num, zSignPow_add hs, hs2, zSignPow_one, one_mul]
  have hs4 : zSignPow s 4 = 1 := by rw [show (4 : ℤ) = 2 + 2 by norm_num, zSignPow_add hs, hs2, mul_one]
  have hJ3 : J1b 3 = J1b 2 := by simpa using J1b_symm 2
  have hJ4 : J1b 4 = J1b 1 := by simpa using J1b_symm 1
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [hJ1h_eq 0 (by omega) (by omega), hJ1h_eq 1 (by omega) (by omega), hJ1h_eq 2 (by omega) (by omega),
    hJ1h_eq 3 (by omega) (by omega), hJ1h_eq 4 (by omega) (by omega),
    hJ3, hJ4, J1b_zero, J1b_one, J1b_two, zSignPow_zero, zSignPow_one, hs2, hs3, hs4, qPow_zero]
  ring

end LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof
