/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG
public import LostNotebook.MockTheta.FifthOrderConjectures.HickersonProofBailey

/-!
# Hickerson's Formal Laurent-Coefficient Engine (Part 1: `cInt`, `J1b`, and `z = ±q` Evaluations)

Builds the purely algebraic formal `LSQ` machinery connecting Andrews's Hecke-type expansions of
`f₀(q)` and `f₁(q)` to the bilateral sequence `J1b k = [z^k] ((q;q)_∞ B(q, z))`:
1. Bilateral sequence `cInt : ℤ → LSQ` with `cInt (m + 1) + q^{2m+1} cInt m = 2`,
   `cInt (-m - 1) = q^{2m+1} cInt m`, and `cInt (-m) = 2 - cInt m`.
2. Bilateral sequence `J1b : ℤ → LSQ` with `J1b (5 - k) = J1b k`,
   `J1b (k + 5) + q^{6k} J1b k = J₁ (2 q^{2k+3} + 2 q^{4k+3})`,
   `J1b 0 = 2 q³ J₁`, `J1b 1 = q J₁ f₀(q)`, and `J1b 2 = J₁ f₁(q)`.
3. Exact evaluations `∑_k J1b k (-q)^k = 0` and `∑_k J1b k q^k = 2 q² J₁ K(q, q²)`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG
  LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof

/-! ### Shared `zSignPow` / `LSQ` Micro-Helpers -/

lemma zSignPow_neg_one_mul_self (s n : ℤ) :
    zSignPow (-1) n * zSignPow s n = zSignPow (-s) n := by
  unfold zSignPow; split_ifs <;> simp

lemma zSignPow_five_mul (s n : ℤ) : zSignPow s (5 * n) = zSignPow s n := by
  unfold zSignPow; exact if_congr (by omega) rfl rfl

lemma zSignPow_neg_one_mul_five (s n : ℤ) :
    zSignPow (-1) n * zSignPow s (5 * n) = zSignPow (-s) n := by
  rw [zSignPow_five_mul, zSignPow_neg_one_mul_self]

lemma zSignPow_neg_one_two : zSignPow (-1) 2 = 1 := by simp [zSignPow]

lemma toLSQ_neg_one_pow (m : ℕ) : toLSQ ((-1 : ℤ⟦X⟧) ^ m) = zSignPow (-1 : ℤ) (m : ℤ) := by
  induction m with
  | zero => simp [zSignPow_zero]
  | succ t ih =>
    rw [pow_succ, map_mul, ih, Nat.cast_succ, zSignPow_add (by norm_num), zSignPow_one]
    simp [zC_neg, zC_one]

lemma two_lsq_ne_zero : (2 : LSQ) ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : LSQ ↦ x.coeff 0) h
  rw [show (2 : LSQ) = 1 + 1 by norm_num, HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_zero] at h1
  norm_num at h1

lemma zC_two_eq : zC 2 = (2 : LSQ) := by
  ext d; unfold zC
  rw [show (2 : LSQ) = 1 + 1 by norm_num, HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_single]
  by_cases hd : d = 0 <;> simp [hd]; norm_num

private lemma le_natAbs_int (d : ℤ) : d ≤ (d.natAbs : ℤ) :=
  le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])

private lemma zSignPow_neg_one_neg_succ (m : ℤ) :
    zSignPow (-1 : ℤ) (-m - 1) = -zSignPow (-1 : ℤ) m := by
  rw [show -m - 1 = -m + (-1) by ring, zSignPow_add (by norm_num), zSignPow_neg, zSignPow_neg,
    zSignPow_one, zC_neg, zC_one]; ring

private lemma sum_Icc_neg_pos {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℤ → α) :
    ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f n =
      (∑ m ∈ Finset.range (M + 1), f (m : ℤ)) + ∑ m ∈ Finset.range M, f (-(m : ℤ) - 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun n : ℤ ↦ 0 ≤ n)]
  congr 1 <;> symm
  · refine Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ))
      (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun n hn ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hn
                     exact ⟨n.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hn.2⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.sum_bij (fun (m : ℕ) _ ↦ -(m : ℤ) - 1)
      (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hn
                     exact ⟨(-n - 1).toNat, Finset.mem_range.mpr (by omega), by
                       have := Int.toNat_of_nonneg (show 0 ≤ -n - 1 by omega); omega⟩)
      (fun _ _ ↦ rfl)

private lemma sum_Icc_nonpos_pos {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℤ → α) :
    ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f n =
      (∑ m ∈ Finset.range (M + 1), f (-(m : ℤ))) + ∑ m ∈ Finset.range M, f ((m : ℤ) + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun n : ℤ ↦ n ≤ 0)]
  congr 1 <;> symm
  · refine Finset.sum_bij (fun (m : ℕ) _ ↦ -(m : ℤ))
      (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hn
                     exact ⟨(-n).toNat, Finset.mem_range.mpr (by omega), by
                       have := Int.toNat_of_nonneg (show 0 ≤ -n by omega); omega⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ) + 1)
      (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hn
                     exact ⟨(n - 1).toNat, Finset.mem_range.mpr (by omega), by
                       have := Int.toNat_of_nonneg (show 0 ≤ n - 1 by omega); omega⟩)
      (fun _ _ ↦ rfl)

/-! ### Section 1: Bilateral Partial-Theta Sequence `cInt` -/

/-- Bilateral extension of `cNat` to `ℤ` in `LSQ`:
`cInt m = cNat m` for `m ≥ 0`, and `cInt m = q^{-2m - 1} cNat (-m - 1)` for `m < 0`. -/
noncomputable def cInt (m : ℤ) : LSQ :=
  if 0 ≤ m then toLSQ (cNat m.toNat)
  else qPow (-2 * m - 1) * toLSQ (cNat (-m - 1).toNat)

lemma cInt_ofNat (m : ℕ) : cInt (m : ℤ) = toLSQ (cNat m) := by
  unfold cInt; rw [ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast]

lemma cInt_neg_succ (m : ℕ) : cInt (-(m : ℤ) - 1) = qPow (2 * (m : ℤ) + 1) * toLSQ (cNat m) := by
  unfold cInt
  rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -(m : ℤ) - 1),
    show -2 * (-(m : ℤ) - 1) - 1 = 2 * (m : ℤ) + 1 by ring,
    show (-(-(m : ℤ) - 1) - 1).toNat = m by rw [show -(-(m : ℤ) - 1) - 1 = (m : ℤ) by ring, Int.toNat_natCast]]

lemma cInt_coeff_neg (m : ℤ) {d : ℤ} (hd : d < 0) : (cInt m).coeff d = 0 := by
  unfold cInt; split_ifs
  · exact coeff_toLSQ_neg _ hd
  · rw [coeff_qPow_mul]; exact coeff_toLSQ_neg _ (by omega)

lemma cInt_coeff_neg_bound (m : ℤ) {d : ℤ} (hd : d < -2 * m - 1) : (cInt m).coeff d = 0 := by
  unfold cInt; split_ifs
  · exact coeff_toLSQ_neg _ (by omega)
  · rw [coeff_qPow_mul]; exact coeff_toLSQ_neg _ (by omega)

lemma cInt_rec (m : ℤ) : cInt (m + 1) + qPow (2 * m + 1) * cInt m = 2 := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, cInt_ofNat, cInt_ofNat,
      cNat_succ, map_sub, map_mul, map_ofNat, toLSQ_X_pow]; push_cast; ring
  · rcases eq_or_lt_of_le (show m ≤ -1 by omega) with rfl | hlt
    · have h0 : cInt 0 = 1 := by simpa [cNat_zero] using cInt_ofNat 0
      have hm1 : cInt (-1) = qPow 1 := by simpa [cNat_zero] using cInt_neg_succ 0
      rw [show (-1 : ℤ) + 1 = 0 by norm_num, h0, hm1,
        show 2 * (-1 : ℤ) + 1 = -1 by norm_num, qPow_mul_qPow, neg_add_cancel, qPow_zero]; norm_num
    · set k : ℕ := (-m - 2).toNat
      have hm_eq : m = -((k + 1 : ℕ) : ℤ) - 1 := by
        have hk : (k : ℤ) = -m - 2 := Int.toNat_of_nonneg (by omega); push_cast; linarith
      rw [show m + 1 = -(k : ℤ) - 1 by rw [hm_eq]; push_cast; ring, hm_eq, cInt_neg_succ k,
        cInt_neg_succ (k + 1), cNat_succ, map_sub, map_mul, map_ofNat, toLSQ_X_pow]
      have hq : qPow (2 * (-((k + 1 : ℕ) : ℤ) - 1) + 1) * qPow (2 * ((k + 1 : ℕ) : ℤ) + 1) = 1 := by
        rw [qPow_mul_qPow, show 2 * (-((k + 1 : ℕ) : ℤ) - 1) + 1 + (2 * ((k + 1 : ℕ) : ℤ) + 1) = 0 by ring, qPow_zero]
      push_cast at hq ⊢; linear_combination (2 - qPow (2 * (k : ℤ) + 1) * toLSQ (cNat k)) * hq

lemma cInt_symm (m : ℤ) : cInt (-m - 1) = qPow (2 * m + 1) * cInt m := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm; rw [cInt_ofNat, cInt_neg_succ]
  · set k : ℕ := (-m - 1).toNat
    have hm_eq : m = -(k : ℤ) - 1 := by have : (k : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega); linarith
    rw [show -m - 1 = (k : ℤ) by omega, hm_eq, cInt_ofNat, cInt_neg_succ]
    have hq : qPow (2 * (-(k : ℤ) - 1) + 1) * qPow (2 * (k : ℤ) + 1) = 1 := by
      rw [qPow_mul_qPow, show 2 * (-(k : ℤ) - 1) + 1 + (2 * (k : ℤ) + 1) = 0 by ring, qPow_zero]
    linear_combination -toLSQ (cNat k) * hq

lemma cInt_neg (m : ℤ) : cInt (-m) = 2 - cInt m := by
  have h1 := cInt_symm (m - 1); have h2 := cInt_rec (m - 1)
  rw [show -(m - 1) - 1 = -m by ring, show 2 * (m - 1) + 1 = 2 * m - 1 by ring] at h1
  rw [show m - 1 + 1 = m by ring, show 2 * (m - 1) + 1 = 2 * m - 1 by ring] at h2
  linear_combination h1 + h2

/-! ### Section 2: Bilateral Coefficient Sequence `J1b` of `(q; q)_∞ B(q, z)` -/

private lemma coeff_J1b_term_zero_of_gt {k d n : ℤ} (hn : (d.natAbs : ℤ) + 4 ≤ (n.natAbs : ℤ)) :
    (zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n)).coeff d = 0 := by
  rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
  have h2 := two_mul_div_two_mul_pred n
  have hge : 2 * ((d.natAbs : ℤ) + 1) < n * (n - 1) := by
    rcases le_or_gt 0 n with h | h
    · have : (n.natAbs : ℤ) = n := by omega
      nlinarith
    · have : (n.natAbs : ℤ) = -n := by omega
      nlinarith
  have := le_natAbs_int d
  rw [cInt_coeff_neg _ (by omega), mul_zero]

lemma isSummableLS_J1b (k : ℤ) :
    IsSummableLS (fun n : ℤ ↦ zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n)) where
  bddBelow := ⟨0, fun n d hd ↦ by
    rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
    have h2 := two_mul_div_two_mul_pred n
    have : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
    rw [cInt_coeff_neg _ (by omega), mul_zero]⟩
  finCutoff d := ⟨d.natAbs + 3, fun n hn ↦ coeff_J1b_term_zero_of_gt (by omega)⟩

/-- Formal `[z^k]` coefficient of `(q; q)_∞ B(q, z)` in `LSQ`. -/
noncomputable def J1b (k : ℤ) : LSQ :=
  lsSum (fun n : ℤ ↦ zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n))
    (isSummableLS_J1b k)

/-- Symmetry `J1b (5 - k) = J1b k` via `n ↦ 1 - n` and `cInt (-m) = 2 - cInt m`. -/
lemma J1b_symm (k : ℤ) : J1b (5 - k) = J1b k := by
  unfold J1b
  have hj0_s : IsSummableLS (fun n : ℤ ↦ zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2))) := by
    simpa [jExp] using isSummableLS_jTheta 1 0 (by omega : (0 : ℤ) < 3)
  have hneg_s := isSummableLS_neg (isSummableLS_mul_left 2 hj0_s)
  rw [← lsSum_neg_idx (isSummableLS_J1b (5 - k)), ← lsSum_shift _ (-1),
    lsSum_congr _ (isSummableLS_add hneg_s (isSummableLS_J1b k)) fun n ↦ ?_]
  · rw [lsSum_add hneg_s (isSummableLS_J1b k), lsSum_neg (isSummableLS_mul_left 2 hj0_s), lsSum_mul_left 2 hj0_s]
    have hj0 : lsSum (fun n : ℤ ↦ zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2))) hj0_s = 0 := by
      simpa [jTheta, jExp] using jTheta_zero_one (Q := 3) (by omega)
    rw [hj0, mul_zero, neg_zero, zero_add]
  · rw [show -(n + -1) = 1 - n by ring, show (1 - n) * ((1 - n) - 1) / 2 = n * (n - 1) / 2 by congr 1; ring,
      show zSignPow (-1 : ℤ) (1 - n) = -zSignPow (-1 : ℤ) n by
        rw [show (1 - n : ℤ) = -n + 1 by ring, zSignPow_add (by norm_num), zSignPow_neg, zSignPow_one, zC_neg, zC_one]; ring,
      show 5 - k - 2 - (1 - n) = -(k - 2 - n) by ring, cInt_neg]; ring

/-- 5-step recurrence `J1b (k + 5) + q^{6k} J1b k = (q; q)_∞ (2 q^{2k+3} + 2 q^{4k+3})`. -/
lemma J1b_step5 (k : ℤ) :
    J1b (k + 5) + qPow (6 * k) * J1b k =
      toLSQ (eulerProd ℤ) * (2 * qPow (2 * k + 3) + 2 * qPow (4 * k + 3)) := by
  have h3 : (0 : ℤ) < 3 := by omega
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hc3 : ∀ m : ℤ, cInt (m + 3) =
      2 - 2 * qPow (2 * m + 5) + 2 * qPow (4 * m + 8) - qPow (6 * m + 9) * cInt m := fun m ↦ by
    have r1 := cInt_rec (m + 2); have r2 := cInt_rec (m + 1); have r3 := cInt_rec m
    rw [show m + 2 + 1 = m + 3 by ring, show 2 * (m + 2) + 1 = 2 * m + 5 by ring] at r1
    rw [show m + 1 + 1 = m + 2 by ring, show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at r2
    have hq1 : qPow (2 * m + 5) * qPow (2 * m + 3) = qPow (4 * m + 8) := by rw [qPow_mul_qPow]; congr 1; ring
    have hq2 : qPow (4 * m + 8) * qPow (2 * m + 1) = qPow (6 * m + 9) := by rw [qPow_mul_qPow]; congr 1; ring
    linear_combination r1 - qPow (2 * m + 5) * r2 + qPow (4 * m + 8) * r3 +
      cInt (m + 1) * hq1 - cInt m * hq2
  have hLHS : J1b (k + 5) + qPow (6 * k) * J1b k =
      2 * qPow 3 * jTheta 1 6 3 h3 - 2 * qPow (2 * k + 4) * jTheta 1 4 3 h3 +
      2 * qPow (4 * k + 3) * jTheta 1 2 3 h3 := by
    unfold J1b jTheta
    rw [← lsSum_shift (isSummableLS_J1b (k + 5)) 2, ← lsSum_mul_left, ← lsSum_add,
      ← lsSum_mul_left, ← lsSum_mul_left, ← lsSum_mul_left, ← lsSum_sub, ← lsSum_add]
    refine lsSum_congr _ _ fun n ↦ ?_
    have htri : 3 * ((n + 2) * (n + 2 - 1) / 2) = 3 * (n * (n - 1) / 2) + 6 * n + 3 := by
      nlinarith [two_mul_div_two_mul_pred (n + 2), two_mul_div_two_mul_pred n]
    rw [zSignPow_add (by norm_num), zSignPow_neg_one_two, mul_one, htri,
      show k + 5 - 2 - (n + 2) = (k - 2 - n) + 3 by ring, hc3 (k - 2 - n)]
    have hq0 : qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) = qPow 3 * qPow (jExp 3 6 n) := by
      unfold jExp; rw [qPow_mul_qPow]; congr 1; ring
    have hq1 : qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) * qPow (2 * (k - 2 - n) + 5) =
        qPow (2 * k + 4) * qPow (jExp 3 4 n) := by unfold jExp; rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    have hq2 : qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) * qPow (4 * (k - 2 - n) + 8) =
        qPow (4 * k + 3) * qPow (jExp 3 2 n) := by unfold jExp; rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    have hq3 : qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) * qPow (6 * (k - 2 - n) + 9) =
        qPow (6 * k) * qPow (3 * (n * (n - 1) / 2)) := by rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    linear_combination 2 * zSignPow (-1) n * hq0 - 2 * zSignPow (-1) n * hq1 +
      2 * zSignPow (-1) n * hq2 - zSignPow (-1) n * cInt (k - 2 - n) * hq3
  rw [hLHS]
  have hj1 : jTheta 1 1 3 h3 = toLSQ (eulerProd ℤ) := by simpa [eulerProdPow_one] using jTheta_euler (k := 1) (by decide)
  have hj6 : jTheta 1 6 3 h3 = 0 := by
    have hs := jTheta_shift h1 3 h3; have hs0 := jTheta_shift h1 0 h3
    norm_num only [jTheta_zero_one h3, mul_zero] at hs hs0; rw [hs, hs0, mul_zero]
  have hj4 : jTheta 1 4 3 h3 = -qPow (-1) * toLSQ (eulerProd ℤ) := by
    simpa [zC_one, hj1] using jTheta_shift h1 1 h3
  have hj2 : jTheta 1 2 3 h3 = toLSQ (eulerProd ℤ) := by
    have hs := jTheta_shift h1 (-1) h3
    rw [show (-1 : ℤ) + 3 = 2 by norm_num, jTheta_neg h1 1 h3, zC_one, hj1] at hs
    rw [hs, neg_neg]
    linear_combination toLSQ (eulerProd ℤ) * (by rw [qPow_mul_qPow, add_neg_cancel, qPow_zero] : qPow 1 * qPow (-1) = 1)
  rw [hj6, hj4, hj2, mul_zero, zero_sub]
  linear_combination 2 * toLSQ (eulerProd ℤ) * (by rw [qPow_mul_qPow]; congr 1; ring : qPow (2 * k + 4) * qPow (-1) = qPow (2 * k + 3))

lemma J1b_zero : J1b 0 = 2 * qPow 3 * toLSQ (eulerProd ℤ) := by
  have h := J1b_step5 0; have hs := J1b_symm 0
  norm_num only [qPow_zero, one_mul] at h hs; rw [hs] at h
  exact mul_left_cancel₀ two_lsq_ne_zero (by linear_combination h)

/-- Bridge `J1b 1 = q * (q; q)_∞ f₀(q)`. -/
lemma J1b_one : J1b 1 = qPow 1 * toLSQ (eulerProd ℤ * f0_5 ℤ) := by
  rw [eulerProd_mul_f0_5]
  have hord : ∀ n d : ℕ, d < n →
      ((1 - (X : ℤ⟦X⟧) ^ (4 * n + 2)) * (X : ℤ⟦X⟧) ^ (n * n) * P_poly n).coeff d = 0 := fun n d hd ↦ by
    rw [show (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2)) * (X : ℤ⟦X⟧) ^ (n * n) * P_poly n =
      (X : ℤ⟦X⟧) ^ (n * n) * ((1 - (X : ℤ⟦X⟧) ^ (4 * n + 2)) * P_poly n) by ring]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  ext d; unfold J1b; set M : ℕ := d.natAbs + 3
  rw [coeff_lsSum_eq_Icc (isSummableLS_J1b 1) (M := M) fun n hn ↦ coeff_J1b_term_zero_of_gt (by omega),
    coeff_qPow_mul, sum_Icc_neg_pos M]
  have hpad : (zSignPow (-1) (-(M : ℤ) - 1) * qPow (3 * ((-(M : ℤ) - 1) * (-(M : ℤ) - 1 - 1) / 2)) *
      cInt (1 - 2 - (-(M : ℤ) - 1))).coeff d = 0 :=
    coeff_J1b_term_zero_of_gt (by omega)
  rw [show ∑ m ∈ Finset.range M, (zSignPow (-1) (-(m : ℤ) - 1) *
        qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) * cInt (1 - 2 - (-(m : ℤ) - 1))).coeff d =
      ∑ m ∈ Finset.range (M + 1), (zSignPow (-1) (-(m : ℤ) - 1) *
        qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) * cInt (1 - 2 - (-(m : ℤ) - 1))).coeff d by
    symm; rw [Finset.sum_range_succ, hpad, add_zero], ← Finset.sum_add_distrib]
  have hsum_eq : ∑ m ∈ Finset.range (M + 1),
      ((zSignPow (-1) (m : ℤ) * qPow (3 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) * cInt (1 - 2 - (m : ℤ))).coeff d +
       (zSignPow (-1) (-(m : ℤ) - 1) * qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) *
         cInt (1 - 2 - (-(m : ℤ) - 1))).coeff d) =
      ∑ m ∈ Finset.range (M + 1),
        (toLSQ ((1 - (X : ℤ⟦X⟧) ^ (4 * m + 2)) * (X : ℤ⟦X⟧) ^ (m * m) * P_poly m)).coeff (d - 1) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← HahnSeries.coeff_add, ← coeff_qPow_mul 1]; congr 1
    rw [show 1 - 2 - (m : ℤ) = -(m : ℤ) - 1 by ring, show 1 - 2 - (-(m : ℤ) - 1) = (m : ℤ) by ring,
      cInt_neg_succ m, cInt_ofNat m, zSignPow_neg_one_neg_succ]
    have htz : (2 : ℤ) * (triNat m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast two_mul_triNat m
    have hq1 : qPow (3 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) * qPow (2 * (m : ℤ) + 1) =
        qPow 1 * qPow ((m * m : ℕ) : ℤ) * qPow (triNat m : ℤ) := by
      rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; congr 1
      have := two_mul_div_two_mul_pred (m : ℤ); push_cast; nlinarith
    have hq2 : qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) =
        qPow 1 * qPow ((4 * m + 2 : ℕ) : ℤ) * qPow ((m * m : ℕ) : ℤ) * qPow (triNat m : ℤ) := by
      rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; congr 1
      have := two_mul_div_two_mul_pred (-(m : ℤ) - 1); push_cast; nlinarith
    unfold P_poly; simp only [map_sub, map_mul, map_one, toLSQ_X_pow, toLSQ_neg_one_pow]
    linear_combination zSignPow (-1) (m : ℤ) * toLSQ (cNat m) * (hq1 - hq2)
  rw [hsum_eq]
  cases hd1 : d - 1 with
  | negSucc k =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)]
    exact Finset.sum_eq_zero fun m _ ↦ coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast] at hd1 ⊢
    have hk_lt : k < M + 1 := by have := le_natAbs_int d; omega
    rw [coeff_toLSQ_ofNat, coeff_psSum_eq_sum hord (N := M + 1) hk_lt, map_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ coeff_toLSQ_ofNat _ k

/-- Bridge `J1b 2 = (q; q)_∞ f₁(q)`. -/
lemma J1b_two : J1b 2 = toLSQ (eulerProd ℤ * f1_5 ℤ) := by
  rw [eulerProd_mul_f1_5]
  have hord : ∀ n d : ℕ, d < n →
      ((1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) * (X : ℤ⟦X⟧) ^ (n * (n + 1)) * P_poly n).coeff d = 0 := fun n d hd ↦ by
    rw [show (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) * (X : ℤ⟦X⟧) ^ (n * (n + 1)) * P_poly n =
      (X : ℤ⟦X⟧) ^ (n * (n + 1)) * ((1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) * P_poly n) by ring]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  ext d; unfold J1b; set M : ℕ := d.natAbs + 3
  rw [coeff_lsSum_eq_Icc (isSummableLS_J1b 2) (M := M) fun n hn ↦ coeff_J1b_term_zero_of_gt (by omega),
    sum_Icc_nonpos_pos M]
  have hpad : (zSignPow (-1) ((M : ℤ) + 1) * qPow (3 * (((M : ℤ) + 1) * ((M : ℤ) + 1 - 1) / 2)) *
      cInt (2 - 2 - ((M : ℤ) + 1))).coeff d = 0 :=
    coeff_J1b_term_zero_of_gt (by omega)
  rw [show ∑ m ∈ Finset.range M, (zSignPow (-1) ((m : ℤ) + 1) *
        qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) * cInt (2 - 2 - ((m : ℤ) + 1))).coeff d =
      ∑ m ∈ Finset.range (M + 1), (zSignPow (-1) ((m : ℤ) + 1) *
        qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) * cInt (2 - 2 - ((m : ℤ) + 1))).coeff d by
    symm; rw [Finset.sum_range_succ, hpad, add_zero], ← Finset.sum_add_distrib]
  have hsum_eq : ∑ m ∈ Finset.range (M + 1),
      ((zSignPow (-1) (-(m : ℤ)) * qPow (3 * ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) * cInt (2 - 2 - -(m : ℤ))).coeff d +
       (zSignPow (-1) ((m : ℤ) + 1) * qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) *
         cInt (2 - 2 - ((m : ℤ) + 1))).coeff d) =
      ∑ m ∈ Finset.range (M + 1),
        (toLSQ ((1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) * (X : ℤ⟦X⟧) ^ (m * (m + 1)) * P_poly m)).coeff d := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← HahnSeries.coeff_add]; congr 1
    rw [show 2 - 2 - -(m : ℤ) = (m : ℤ) by ring, show 2 - 2 - ((m : ℤ) + 1) = -(m : ℤ) - 1 by ring,
      cInt_neg_succ m, cInt_ofNat m, zSignPow_neg,
      show zSignPow (-1 : ℤ) ((m : ℤ) + 1) = -zSignPow (-1 : ℤ) (m : ℤ) by
        rw [zSignPow_add (by norm_num), zSignPow_one, zC_neg, zC_one]; ring]
    have htz : (2 : ℤ) * (triNat m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast two_mul_triNat m
    have hq1 : qPow (3 * ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) =
        qPow ((m * (m + 1) : ℕ) : ℤ) * qPow (triNat m : ℤ) := by
      rw [qPow_mul_qPow]; congr 1; have := two_mul_div_two_mul_pred (-(m : ℤ)); push_cast; nlinarith
    have hq2 : qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) * qPow (2 * (m : ℤ) + 1) =
        qPow ((2 * m + 1 : ℕ) : ℤ) * qPow ((m * (m + 1) : ℕ) : ℤ) * qPow (triNat m : ℤ) := by
      rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; congr 1
      have := two_mul_div_two_mul_pred ((m : ℤ) + 1); push_cast; nlinarith
    unfold P_poly; simp only [map_sub, map_mul, map_one, toLSQ_X_pow, toLSQ_neg_one_pow]
    linear_combination zSignPow (-1) (m : ℤ) * toLSQ (cNat m) * (hq1 - hq2)
  rw [hsum_eq]
  cases hd0 : d with
  | negSucc k =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)]
    exact Finset.sum_eq_zero fun m _ ↦ coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast] at hd0 ⊢
    have hk_lt : k < M + 1 := by have := le_natAbs_int d; omega
    rw [coeff_toLSQ_ofNat, coeff_psSum_eq_sum hord (N := M + 1) hk_lt, map_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ coeff_toLSQ_ofNat _ k

lemma J1b_coeff_bound_neg {k : ℤ} (_hk : k ≤ 0) {d : ℤ} (hd : d < -2 * k + 3) :
    (J1b k).coeff d = 0 := by
  unfold J1b; obtain ⟨M, hM⟩ := (isSummableLS_J1b k).finCutoff d
  rw [coeff_lsSum_eq_Icc (isSummableLS_J1b k) hM]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
  have h2 := two_mul_div_two_mul_pred n
  have hquad : 0 ≤ 3 * (n * (n - 1) / 2) + 2 * n := by rcases le_or_gt 0 n with h | h <;> nlinarith
  rw [cInt_coeff_neg_bound (k - 2 - n) (by omega), mul_zero]

lemma J1b_coeff_bound_pos {k : ℤ} (hk : 5 ≤ k) {d : ℤ} (hd : d < 2 * k - 7) :
    (J1b k).coeff d = 0 := by
  rw [← J1b_symm k]; exact J1b_coeff_bound_neg (by omega) (by omega)

lemma J1b_coeff_neg (k : ℤ) {d : ℤ} (hd : d < 0) : (J1b k).coeff d = 0 := by
  unfold J1b; obtain ⟨M, hM⟩ := (isSummableLS_J1b k).finCutoff d
  rw [coeff_lsSum_eq_Icc (isSummableLS_J1b k) hM]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
  have h2 := two_mul_div_two_mul_pred n
  have : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
  rw [cInt_coeff_neg _ (by omega), mul_zero]

/-! ### Section 3: Evaluation of `∑_k J1b k (s q)^k` at `s = -1` and `s = 1` -/

lemma isSummableLS_cInt_eval (s : ℤ) :
    IsSummableLS (fun m : ℤ ↦ cInt m * zSignPow s m * qPow m) where
  bddBelow := ⟨0, fun m d hd ↦ by
    rw [show cInt m * zSignPow s m * qPow m = zSignPow s m * (qPow m * cInt m) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    rcases le_or_gt 0 m with hm | hm
    · rw [cInt_coeff_neg m (by omega), mul_zero]
    · rw [cInt_coeff_neg_bound m (by omega), mul_zero]⟩
  finCutoff d := ⟨d.natAbs + 1, fun m hm ↦ by
    rw [show cInt m * zSignPow s m * qPow m = zSignPow s m * (qPow m * cInt m) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    have := le_natAbs_int d
    rcases le_or_gt 0 m with hm0 | hm0
    · rw [cInt_coeff_neg m (by omega), mul_zero]
    · rw [cInt_coeff_neg_bound m (by omega), mul_zero]⟩

lemma isSummableLS_J1b_eval (s : ℤ) :
    IsSummableLS (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) where
  bddBelow := ⟨0, fun k d hd ↦ by
    rw [show J1b k * zSignPow s k * qPow k = zSignPow s k * (qPow k * J1b k) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    rcases le_or_gt k 0 with hk | hk
    · rw [J1b_coeff_bound_neg hk (by omega), mul_zero]
    · rw [J1b_coeff_neg k (by omega), mul_zero]⟩
  finCutoff d := ⟨d.natAbs + 10, fun k hk ↦ by
    rw [show J1b k * zSignPow s k * qPow k = zSignPow s k * (qPow k * J1b k) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    have := le_natAbs_int d
    rcases le_or_gt k 0 with hk0 | hk0
    · rw [J1b_coeff_bound_neg hk0 (by omega), mul_zero]
    · rw [J1b_coeff_bound_pos (by omega) (by omega), mul_zero]⟩

/-- Double-sum factorization:
`∑_k J1b k (s q)^k = q² * j(s q; q³) * ∑_m cInt m (s q)^m`. -/
lemma lsSum_J1b_eval_eq_prod {s : ℤ} (hs : s ^ 2 = 1) :
    lsSum (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) (isSummableLS_J1b_eval s) =
      qPow 2 * jTheta s 1 3 (by omega) *
        lsSum (fun m : ℤ ↦ cInt m * zSignPow s m * qPow m) (isSummableLS_cInt_eval s) := by
  have h3 : (0 : ℤ) < 3 := by omega
  ext d; set M : ℕ := d.natAbs + 12; set N : ℕ := 3 * M + 5
  have hM : (M : ℤ) = (d.natAbs : ℤ) + 12 := by omega
  have hd_le := le_natAbs_int d
  have hL : (lsSum (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) (isSummableLS_J1b_eval s)).coeff d =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (J1b k * zSignPow s k * qPow k).coeff d := by
    refine coeff_lsSum_eq_Icc (isSummableLS_J1b_eval s) fun k hk ↦ ?_
    rw [show J1b k * zSignPow s k * qPow k = zSignPow s k * (qPow k * J1b k) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    rcases le_or_gt k 0 with hk0 | hk0
    · rw [J1b_coeff_bound_neg hk0 (by omega), mul_zero]
    · rw [J1b_coeff_bound_pos (by omega) (by omega), mul_zero]
  have hterm_re : ∀ n m : ℤ,
      zSignPow (-s) n * qPow (jExp 3 1 n + 2) * (cInt m * zSignPow s m * qPow m) =
      zSignPow (-s) n * (zSignPow s m * (qPow (jExp 3 1 n + 2 + m) * cInt m)) := fun n m ↦ by
    rw [← qPow_mul_qPow (jExp 3 1 n + 2) m]; ring
  have hR_sum : (qPow 2 * jTheta s 1 3 h3 *
        lsSum (fun m : ℤ ↦ cInt m * zSignPow s m * qPow m) (isSummableLS_cInt_eval s)).coeff d =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (zSignPow (-s) n * qPow (jExp 3 1 n + 2) * (cInt m * zSignPow s m * qPow m)).coeff d := by
    have hmul : qPow 2 * jTheta s 1 3 h3 *
          lsSum (fun m : ℤ ↦ cInt m * zSignPow s m * qPow m) (isSummableLS_cInt_eval s) =
        lsSum (fun n : ℤ ↦ (qPow 2 * (zSignPow (-s) n * qPow (jExp 3 1 n))) *
          lsSum (fun m : ℤ ↦ cInt m * zSignPow s m * qPow m) (isSummableLS_cInt_eval s))
          (isSummableLS_mul_right (isSummableLS_mul_left (qPow 2) (isSummableLS_jTheta s 1 h3)) _) := by
      unfold jTheta; rw [← lsSum_mul_left (qPow 2), ← lsSum_mul_right]
    have hq2_eq : ∀ n : ℤ, qPow 2 * (zSignPow (-s) n * qPow (jExp 3 1 n)) =
        zSignPow (-s) n * qPow (jExp 3 1 n + 2) := fun n ↦ by
      rw [← qPow_mul_qPow (jExp 3 1 n) 2]; ring
    rw [hmul, coeff_lsSum_eq_Icc _ (M := M) fun n hn ↦ ?_]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hq2_eq n, ← lsSum_mul_left]
      refine coeff_lsSum_eq_Icc _ (M := N) fun m hm ↦ ?_
      rw [hterm_re n m, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
      have h2 := two_mul_div_two_mul_pred n
      have hjn : 0 ≤ jExp 3 1 n + 2 := by
        unfold jExp; rcases le_or_gt 1 n with h | h <;> [nlinarith; rcases le_or_gt n 0 with h0 | h0 <;> nlinarith]
      rcases le_or_gt 0 m with hm0 | hm0
      · rw [cInt_coeff_neg m (by omega), mul_zero, mul_zero]
      · rw [cInt_coeff_neg_bound m (by omega), mul_zero, mul_zero]
    · rw [hq2_eq n, ← lsSum_mul_left]
      have h2 := two_mul_div_two_mul_pred n
      have hjn : d < jExp 3 1 n + 2 := by
        unfold jExp; have hn' : (M : ℤ) < (n.natAbs : ℤ) := by omega
        rcases le_or_gt 0 n with h | h
        · have : (n.natAbs : ℤ) = n := by omega
          nlinarith
        · have : (n.natAbs : ℤ) = -n := by omega
          nlinarith
      obtain ⟨L, hL'⟩ := (isSummableLS_mul_left _ (isSummableLS_cInt_eval s)).finCutoff d
      rw [coeff_lsSum_eq_Icc _ hL']
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hterm_re n m, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
      rcases le_or_gt 0 m with hm0 | hm0
      · rw [cInt_coeff_neg m (by omega), mul_zero, mul_zero]
      · rw [cInt_coeff_neg_bound m (by omega), mul_zero, mul_zero]
  rw [hL, hR_sum]
  have hL_double : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (J1b k * zSignPow s k * qPow k).coeff d =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n) * zSignPow s k * qPow k).coeff d := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    unfold J1b; rw [mul_assoc (lsSum _ _), ← lsSum_mul_right, coeff_lsSum_eq_Icc _ (M := M) fun n hn ↦ ?_]
    · exact Finset.sum_congr rfl fun n _ ↦ by congr 1; ring
    · rw [show zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n) * (zSignPow s k * qPow k) =
          zSignPow (-1) n * (zSignPow s k * (qPow (3 * (n * (n - 1) / 2) + k) * cInt (k - 2 - n))) by
            rw [← qPow_mul_qPow (3 * (n * (n - 1) / 2)) k]; ring,
        coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
      have h2 := two_mul_div_two_mul_pred n; simp only [Finset.mem_Icc] at hk
      have hn' : (M : ℤ) < (n.natAbs : ℤ) := by omega
      rcases le_or_gt 0 (k - 2 - n) with hpos | hneg
      · have : 2 * ((d.natAbs : ℤ) + 1) + 2 * (M : ℤ) < 3 * (n * (n - 1)) := by
          rcases le_or_gt 0 n with h | h
          · have : (n.natAbs : ℤ) = n := by omega
            nlinarith
          · have : (n.natAbs : ℤ) = -n := by omega
            nlinarith
        rw [cInt_coeff_neg _ (by omega), mul_zero, mul_zero]
      · have : 2 * ((d.natAbs : ℤ) + 2) + 2 * (M : ℤ) < 3 * (n * (n - 1)) + 4 * n := by
          rcases le_or_gt 0 n with h | h
          · have : (n.natAbs : ℤ) = n := by omega
            nlinarith
          · have : (n.natAbs : ℤ) = -n := by omega
            nlinarith
        rw [cInt_coeff_neg_bound _ (by omega), mul_zero, mul_zero]
  rw [hL_double, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [Finset.mem_Icc] at hn
  have hterm_eq : ∀ k : ℤ,
      zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n) * zSignPow s k * qPow k =
      zSignPow (-s) n * qPow (jExp 3 1 n + 2) * (cInt (k - 2 - n) * zSignPow s (k - 2 - n) * qPow (k - 2 - n)) := fun k ↦ by
    have hsgn : zSignPow (-1 : ℤ) n * zSignPow s k = zSignPow (-s) n * zSignPow s (k - 2 - n) := by
      have hs2 : zSignPow s 2 = 1 := by
        rw [show (2 : ℤ) = 1 + 1 by norm_num, zSignPow_add hs, zSignPow_one, ← zC_mul, ← sq, hs, zC_one]
      conv_lhs => rw [show k = (k - 2 - n) + n + 2 by ring, zSignPow_add hs, zSignPow_add hs, hs2, mul_one]
      rw [mul_left_comm, zSignPow_neg_one_mul_self, mul_comm]
    have hq : qPow (3 * (n * (n - 1) / 2)) * qPow k = qPow (jExp 3 1 n + 2) * qPow (k - 2 - n) := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; unfold jExp; congr 1; ring
    linear_combination qPow (3 * (n * (n - 1) / 2)) * qPow k * cInt (k - 2 - n) * hsgn +
      zSignPow (-s) n * zSignPow s (k - 2 - n) * cInt (k - 2 - n) * hq
  rw [show ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) *
        cInt (k - 2 - n) * zSignPow s k * qPow k).coeff d =
      ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun k : ℤ ↦ k - 2 - n),
        (zSignPow (-s) n * qPow (jExp 3 1 n + 2) * (cInt m * zSignPow s m * qPow m)).coeff d by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hterm_eq k]]
  refine Finset.sum_subset (fun m hm ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm; simp only [Finset.mem_Icc] at hk ⊢; omega) fun m _ hnot ↦ ?_
  have hk_out : ¬ (-(M : ℤ) ≤ m + 2 + n ∧ m + 2 + n ≤ (M : ℤ)) := fun h ↦
    hnot (Finset.mem_image.mpr ⟨m + 2 + n, Finset.mem_Icc.mpr h, by ring⟩)
  rw [hterm_re n m, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
  have h2 := two_mul_div_two_mul_pred n
  have hpos_j : 0 ≤ 3 * (n * (n - 1) / 2) := by
    have : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
    omega
  unfold jExp
  rcases lt_or_ge (m + 2 + n) (-(M : ℤ)) with hk_lt | hk_ge
  · have hquad : 0 ≤ 3 * (n * (n - 1) / 2) + 2 * n := by rcases le_or_gt 0 n with h | h <;> nlinarith
    rw [cInt_coeff_neg_bound m (by omega), mul_zero, mul_zero]
  · rw [cInt_coeff_neg m (by omega), mul_zero, mul_zero]

/-- At `z = -q`, `∑_k J1b k (-q)^k = 0` (by 1-line pairing `m ↔ -m - 1`). -/
theorem lsSum_J1b_eval_neg :
    lsSum (fun k : ℤ ↦ J1b k * zSignPow (-1) k * qPow k) (isSummableLS_J1b_eval (-1)) = 0 := by
  rw [lsSum_J1b_eval_eq_prod (by norm_num : (-1 : ℤ) ^ 2 = 1)]
  set S := lsSum (fun m : ℤ ↦ cInt m * zSignPow (-1) m * qPow m) (isSummableLS_cInt_eval (-1))
  have hneg : S = -S := by
    dsimp only [S]
    conv_lhs => rw [← lsSum_neg_idx (isSummableLS_cInt_eval (-1)), ← lsSum_shift _ 1]
    conv_rhs => rw [← lsSum_neg]
    refine lsSum_congr _ _ fun m ↦ ?_
    rw [show -(m + 1) = -m - 1 by ring, cInt_symm m, zSignPow_neg_one_neg_succ]
    linear_combination -cInt m * zSignPow (-1) m *
      (by rw [qPow_mul_qPow]; congr 1; ring : qPow (2 * m + 1) * qPow (-m - 1) = qPow m)
  rw [(mul_eq_zero.mp (by linear_combination hneg : (2 : LSQ) * S = 0)).resolve_left two_lsq_ne_zero, mul_zero]

private lemma coeff_invOneSub_eq_sum_Icc {step e : ℤ} {M : ℕ} (hstep : 0 < step)
    (he_le : e ≤ (M : ℤ)) :
    (invOneSub 1 step).coeff e =
      (if e = 0 then (1 : ℚ) else 0) + ∑ t ∈ Finset.Icc 1 M, (qPow (step * (t : ℤ))).coeff e := by
  rw [coeff_invOneSub_pos (by norm_num : (1 : ℤ) ^ 2 = 1) hstep e]
  simp only [coeff_qPow, Int.cast_one, ite_self]
  by_cases he0 : e = 0
  · subst he0
    rw [ite_eq_left ⟨le_rfl, dvd_zero _⟩, ite_eq_left rfl, Finset.sum_eq_zero fun t ht ↦ by
      simp only [Finset.mem_Icc] at ht; exact ite_eq_right (by nlinarith), add_zero]
  · rw [ite_eq_right he0, zero_add]
    by_cases hcond : 0 ≤ e ∧ step ∣ e
    · rcases hcond with ⟨he_nn, ⟨q, hq⟩⟩
      rw [ite_eq_left ⟨he_nn, ⟨q, hq⟩⟩]
      have he_pos : 0 < e := lt_of_le_of_ne he_nn (Ne.symm he0)
      have hq_pos : 1 ≤ q := by nlinarith
      have hq_le : q ≤ (M : ℤ) := by nlinarith
      have hqt : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
      rw [Finset.sum_eq_single q.toNat]
      · rw [hqt, ite_eq_left (by linarith)]
      · intro t _ hne; exact ite_eq_right fun heq ↦ hne (by have : (t : ℤ) = q := by { nlinarith }; omega)
      · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
    · rw [ite_eq_right hcond]
      exact (Finset.sum_eq_zero fun t ht ↦ ite_eq_right fun heq ↦ hcond <| by
        simp only [Finset.mem_Icc] at ht; exact ⟨by nlinarith, ⟨(t : ℤ), by linarith⟩⟩).symm

/-- At `z = q`, `∑_m cInt m q^m = 2 * kroneckerSum 1 1 2`. -/
lemma lsSum_cInt_eval_pos :
    lsSum (fun m : ℤ ↦ cInt m * zSignPow 1 m * qPow m) (isSummableLS_cInt_eval 1) =
      2 * kroneckerSum (by norm_num : (1 : ℤ) ^ 2 = 1) 1 2 (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h2pos : (0 : ℤ) < 2 := by omega
  ext d; set M : ℕ := d.natAbs + 4
  have hM : (M : ℤ) = (d.natAbs : ℤ) + 4 := by omega
  have hd_le := le_natAbs_int d
  have hLHS : (lsSum (fun m : ℤ ↦ cInt m * zSignPow 1 m * qPow m) (isSummableLS_cInt_eval 1)).coeff d =
      2 * ∑ m ∈ Finset.range (M + 1), (toLSQ (cNat m) * qPow (m : ℤ)).coeff d := by
    rw [coeff_lsSum_eq_Icc (isSummableLS_cInt_eval 1) (M := M) fun m hm ↦ by
      rw [zSignPow_one_base, mul_one, mul_comm, coeff_qPow_mul]
      rcases le_or_gt 0 m with hm0 | hm0
      · exact cInt_coeff_neg m (by omega)
      · exact cInt_coeff_neg_bound m (by omega), sum_Icc_neg_pos M]
    have hpos : ∑ m ∈ Finset.range (M + 1), (cInt (m : ℤ) * zSignPow 1 (m : ℤ) * qPow (m : ℤ)).coeff d =
        ∑ m ∈ Finset.range (M + 1), (toLSQ (cNat m) * qPow (m : ℤ)).coeff d :=
      Finset.sum_congr rfl fun m _ ↦ by rw [cInt_ofNat, zSignPow_one_base, mul_one]
    have hneg : ∑ m ∈ Finset.range M, (cInt (-(m : ℤ) - 1) * zSignPow 1 (-(m : ℤ) - 1) * qPow (-(m : ℤ) - 1)).coeff d =
        ∑ m ∈ Finset.range (M + 1), (toLSQ (cNat m) * qPow (m : ℤ)).coeff d := by
      have htop : (toLSQ (cNat M) * qPow (M : ℤ)).coeff d = 0 := by
        rw [mul_comm, coeff_qPow_mul]; exact coeff_toLSQ_neg _ (by omega)
      conv_rhs => rw [Finset.sum_range_succ, htop, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [cInt_neg_succ m, zSignPow_one_base, mul_one, mul_right_comm, qPow_mul_qPow,
        show 2 * (m : ℤ) + 1 + (-(m : ℤ) - 1) = (m : ℤ) by ring, mul_comm]
    rw [hpos, hneg, two_mul]
  have hRHS : (2 * kroneckerSum h1 1 2 h2pos).coeff d =
      2 * ∑ r ∈ Finset.range (M + 1),
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
          (1 + 2 * ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ)))).coeff d := by
    conv_lhs => rw [← zC_two_eq]
    rw [coeff_zC_mul, Int.cast_ofNat]; congr 1
    unfold kroneckerSum
    rw [coeff_lsSum_eq_Icc _ (M := M) fun r hr ↦ by
      rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
      have h2 := two_mul_div_two_mul_pred r
      have hje : d < jExp 2 2 r := by
        unfold jExp; have hr' : (M : ℤ) < (r.natAbs : ℤ) := by omega
        rcases le_or_gt 0 r with h | h
        · have : (r.natAbs : ℤ) = r := by omega
          nlinarith
        · have : (r.natAbs : ℤ) = -r := by omega
          nlinarith
      rw [coeff_invOneSub_eq_zero_of_lt_zero h1 (1 + 2 * r) _ (by omega), mul_zero], sum_Icc_neg_pos M]
    have hpos_r : ∑ r ∈ Finset.range (M + 1),
          (zSignPow (-1) (r : ℤ) * qPow (jExp 2 2 (r : ℤ)) * invOneSub 1 (1 + 2 * (r : ℤ))).coeff d =
        ∑ r ∈ Finset.range (M + 1),
          (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
            (1 + ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ)))).coeff d := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show jExp 2 2 (r : ℤ) = (r : ℤ) * ((r : ℤ) + 1) by unfold jExp; nlinarith [two_mul_div_two_mul_pred (r : ℤ)],
        mul_assoc, mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul, coeff_qPow_mul]
      congr 1
      rw [HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_sum,
        show 1 + 2 * (r : ℤ) = 2 * (r : ℤ) + 1 by ring]
      convert coeff_invOneSub_eq_sum_Icc (step := 2 * (r : ℤ) + 1) (e := d - (r : ℤ) * ((r : ℤ) + 1)) (M := M)
        (by omega) (by nlinarith) using 2
      split_ifs <;> rfl
    have hneg_r : ∑ r ∈ Finset.range M,
          (zSignPow (-1) (-(r : ℤ) - 1) * qPow (jExp 2 2 (-(r : ℤ) - 1)) * invOneSub 1 (1 + 2 * (-(r : ℤ) - 1))).coeff d =
        ∑ r ∈ Finset.range (M + 1),
          (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
            (∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ)))).coeff d := by
      have htop : (zSignPow (-1) (M : ℤ) * qPow ((M : ℤ) * ((M : ℤ) + 1)) *
          ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (M : ℤ) + 1) * (t : ℤ))).coeff d = 0 := by
        rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul, HahnSeries.coeff_sum]
        exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht; rw [coeff_qPow, ite_eq_right (by nlinarith)])
      conv_rhs => rw [Finset.sum_range_succ, htop, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hinv : invOneSub 1 (1 + 2 * (-(r : ℤ) - 1)) =
          -qPow (2 * (r : ℤ) + 1) * invOneSub 1 (2 * (r : ℤ) + 1) := by
        simpa [show -(2 * (r : ℤ) + 1) = 1 + 2 * (-(r : ℤ) - 1) by ring, zC_one] using
          invOneSub_neg_arg h1 (2 * (r : ℤ) + 1)
      rw [show jExp 2 2 (-(r : ℤ) - 1) = (r : ℤ) * ((r : ℤ) + 1) by
          unfold jExp; nlinarith [two_mul_div_two_mul_pred (-(r : ℤ) - 1)],
        zSignPow_neg_one_neg_succ, hinv,
        show -zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
            (-qPow (2 * (r : ℤ) + 1) * invOneSub 1 (2 * (r : ℤ) + 1)) =
          zSignPow (-1) (r : ℤ) * (qPow ((r : ℤ) * ((r : ℤ) + 1)) *
            (qPow (2 * (r : ℤ) + 1) * invOneSub 1 (2 * (r : ℤ) + 1))) by ring,
        mul_assoc (zSignPow (-1) (r : ℤ)), coeff_zSignPow_mul, coeff_zSignPow_mul,
        coeff_qPow_mul, coeff_qPow_mul]
      congr 1
      rw [coeff_qPow_mul, coeff_invOneSub_eq_sum_Icc (M := M) (by omega) (by nlinarith), HahnSeries.coeff_sum]
      have hpeel : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_rhs => rw [hpeel, Finset.sum_insert (by simp)]
      have h1_eq : (if d - (r : ℤ) * ((r : ℤ) + 1) - (2 * (r : ℤ) + 1) = 0 then (1 : ℚ) else 0) =
          (qPow ((2 * (r : ℤ) + 1) * (1 : ℕ))).coeff (d - (r : ℤ) * ((r : ℤ) + 1)) := by
        rw [coeff_qPow]; exact if_congr (by push_cast; omega) rfl rfl
      rw [h1_eq]; congr 1
      have htop2 : (qPow ((2 * (r : ℤ) + 1) * (M : ℤ))).coeff (d - (r : ℤ) * ((r : ℤ) + 1) - (2 * (r : ℤ) + 1)) = 0 := by
        rw [coeff_qPow, ite_eq_right (by nlinarith)]
      rw [show Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) by ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega), htop2, zero_add]
      refine Finset.sum_bij (fun t _ ↦ t + 1)
        (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun t ht ↦ by simp only [Finset.mem_Icc] at ht; exact ⟨t - 1, Finset.mem_Icc.mpr (by omega), by omega⟩)
        (fun t _ ↦ by rw [coeff_qPow, coeff_qPow]; exact if_congr (by push_cast; constructor <;> intro h <;> linarith) rfl rfl)
    rw [hpos_r, hneg_r, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← HahnSeries.coeff_add]; congr 1; ring
  rw [hLHS, hRHS]; congr 1
  have hL_exp : ∑ m ∈ Finset.range (M + 1), (toLSQ (cNat m) * qPow (m : ℤ)).coeff d =
      (∑ m ∈ Finset.range (M + 1), (zSignPow (-1) (m : ℤ) * qPow ((m : ℤ) * ((m : ℤ) + 1))).coeff d) +
      2 * ∑ m ∈ Finset.range (M + 1), ∑ r ∈ Finset.range m,
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * ((m - r : ℕ) : ℤ))).coeff d := by
    have hstep : ∀ m : ℕ, (toLSQ (cNat m) * qPow (m : ℤ)).coeff d =
        (zSignPow (-1) (m : ℤ) * qPow ((m : ℤ) * ((m : ℤ) + 1))).coeff d +
        2 * ∑ r ∈ Finset.range m,
          (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * ((m - r : ℕ) : ℤ))).coeff d := fun m ↦ by
      rw [show toLSQ (cNat m) * qPow (m : ℤ) =
          zSignPow (-1) (m : ℤ) * qPow ((m : ℤ) * ((m : ℤ) + 1)) +
          2 * ∑ r ∈ Finset.range m, zSignPow (-1) (r : ℤ) *
            qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * ((m - r : ℕ) : ℤ)) by
        rw [cNat_eq_sum m, map_add, map_mul, map_mul, map_ofNat, map_sum, add_mul, toLSQ_neg_one_pow,
          toLSQ_X_pow, mul_assoc (zSignPow (-1) (m : ℤ)), qPow_mul_qPow,
          show ((m * m : ℕ) : ℤ) + (m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) by push_cast; ring,
          mul_assoc (2 : LSQ), Finset.sum_mul]
        congr 2; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [map_mul, toLSQ_neg_one_pow, toLSQ_X_pow, mul_assoc, qPow_mul_qPow]
        congr 2; zify [le_of_lt (Finset.mem_range.mp hr)]; ring,
        HahnSeries.coeff_add, ← zC_two_eq, coeff_zC_mul, Int.cast_ofNat, HahnSeries.coeff_sum]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hR_exp : ∑ r ∈ Finset.range (M + 1),
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
          (1 + 2 * ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ)))).coeff d =
      (∑ r ∈ Finset.range (M + 1), (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1))).coeff d) +
      2 * ∑ r ∈ Finset.range (M + 1), ∑ t ∈ Finset.Icc 1 M,
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * (t : ℤ))).coeff d := by
    have hstep : ∀ r : ℕ,
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
          (1 + 2 * ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ)))).coeff d =
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1))).coeff d +
        2 * ∑ t ∈ Finset.Icc 1 M,
          (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * (t : ℤ))).coeff d := fun r ↦ by
      rw [show zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
            (1 + 2 * ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ))) =
          zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) +
          2 * ∑ t ∈ Finset.Icc 1 M, zSignPow (-1) (r : ℤ) *
            qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * (t : ℤ)) by
        rw [mul_add, mul_one, mul_left_comm _ (2 : LSQ), Finset.mul_sum]
        congr 2; exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_assoc, qPow_mul_qPow],
        HahnSeries.coeff_add, ← zC_two_eq, coeff_zC_mul, Int.cast_ofNat, HahnSeries.coeff_sum]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hL_exp, hR_exp]; congr 2
  rw [← Finset.sum_sigma (Finset.range (M + 1)) (fun m ↦ Finset.range m)
      (fun x ↦ (zSignPow (-1) (x.2 : ℤ) *
        qPow ((x.2 : ℤ) * ((x.2 : ℤ) + 1) + (2 * (x.2 : ℤ) + 1) * ((x.1 - x.2 : ℕ) : ℤ))).coeff d),
    ← Finset.sum_sigma (Finset.range (M + 1)) (fun _ ↦ Finset.Icc 1 M)
      (fun y ↦ (zSignPow (-1) (y.1 : ℤ) *
        qPow ((y.1 : ℤ) * ((y.1 : ℤ) + 1) + (2 * (y.1 : ℤ) + 1) * (y.2 : ℤ))).coeff d),
    show ∑ x ∈ (Finset.range (M + 1)).sigma (fun m ↦ Finset.range m),
        (zSignPow (-1) (x.2 : ℤ) *
          qPow ((x.2 : ℤ) * ((x.2 : ℤ) + 1) + (2 * (x.2 : ℤ) + 1) * ((x.1 - x.2 : ℕ) : ℤ))).coeff d =
      ∑ y ∈ ((Finset.range (M + 1)).sigma (fun _ ↦ Finset.Icc 1 M)).filter (fun y ↦ y.1 + y.2 ≤ M),
        (zSignPow (-1) (y.1 : ℤ) *
          qPow ((y.1 : ℤ) * ((y.1 : ℤ) + 1) + (2 * (y.1 : ℤ) + 1) * (y.2 : ℤ))).coeff d from
    Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 - x.2⟩)
      (fun ⟨m, r⟩ hx ↦ by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega)
      (fun ⟨m1, r1⟩ h1' ⟨m2, r2⟩ h2' heq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at h1' h2'
        have hr : r1 = r2 := by simpa using congrArg Sigma.fst heq
        have hd' : m1 - r1 = m2 - r2 := by simpa using congrArg Sigma.snd heq
        have hm : m1 = m2 := by omega
        subst hr; subst hm; rfl)
      (fun ⟨r, t⟩ hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy
        exact ⟨⟨r + t, r⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp⟩)
      (fun _ _ ↦ rfl)]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨r, t⟩ hy hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy hnot
  have hgt : M < r + t := by omega
  rw [coeff_zSignPow_mul, coeff_qPow]
  exact mul_eq_zero_of_right _ (ite_eq_right (ne_of_gt (by dsimp only; nlinarith)))

/-- At `z = q`, `∑_k J1b k q^k = 2 q² (q; q)_∞ K(q, q²)`. -/
theorem lsSum_J1b_eval_pos :
    lsSum (fun k : ℤ ↦ J1b k * zSignPow 1 k * qPow k) (isSummableLS_J1b_eval 1) =
      2 * qPow 2 * toLSQ (eulerProd ℤ) *
        kroneckerSum (by norm_num : (1 : ℤ) ^ 2 = 1) 1 2 (by omega) := by
  rw [lsSum_J1b_eval_eq_prod (by norm_num : (1 : ℤ) ^ 2 = 1), lsSum_cInt_eval_pos,
    show jTheta 1 1 3 (by omega) = toLSQ (eulerProd ℤ) by simpa [eulerProdPow_one] using jTheta_euler (k := 1) (by decide)]
  ring

end LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof
