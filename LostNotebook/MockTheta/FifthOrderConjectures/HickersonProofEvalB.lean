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
  unfold zSignPow
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte, mul_one]
  · simp only [h, ↓reduceIte, ← zC_mul, neg_one_mul]

lemma zSignPow_five_mul (s n : ℤ) : zSignPow s (5 * n) = zSignPow s n := by
  unfold zSignPow
  have hiff : (5 * n) % 2 = 0 ↔ n % 2 = 0 := by omega
  by_cases h : n % 2 = 0
  · simp only [h, hiff.mpr h, ↓reduceIte]
  · simp only [h, (mt hiff.mp) h, ↓reduceIte]

lemma zSignPow_neg_one_mul_five (s n : ℤ) :
    zSignPow (-1) n * zSignPow s (5 * n) = zSignPow (-s) n := by
  rw [zSignPow_five_mul, zSignPow_neg_one_mul_self]

lemma zSignPow_neg_one_two : zSignPow (-1) 2 = 1 := by
  simp [zSignPow]

lemma toLSQ_neg_one_pow (m : ℕ) : toLSQ ((-1 : ℤ⟦X⟧) ^ m) = zSignPow (-1 : ℤ) (m : ℤ) := by
  induction m with
  | zero => simp [zSignPow_zero]
  | succ t ih =>
    rw [pow_succ, map_mul, ih, Nat.cast_succ, zSignPow_add (by norm_num), zSignPow_one]
    simp [zC_neg, zC_one]

lemma two_lsq_ne_zero : (2 : LSQ) ≠ 0 := by
  intro h
  have h0 : ((2 : LSQ)).coeff 0 = (2 : ℚ) := by
    rw [show (2 : LSQ) = 1 + 1 by norm_num, HahnSeries.coeff_add, HahnSeries.coeff_one]
    norm_num
  have h1 := congrArg (fun x : LSQ ↦ x.coeff 0) h
  rw [h0, HahnSeries.coeff_zero] at h1
  norm_num at h1

lemma zC_two_eq : zC 2 = (2 : LSQ) := by
  ext d
  unfold zC
  rw [show (2 : LSQ) = 1 + 1 by norm_num, HahnSeries.coeff_add, HahnSeries.coeff_one,
    HahnSeries.coeff_single]
  by_cases hd : d = 0 <;> simp [hd]
  norm_num

/-! ### Section 1: Bilateral Partial-Theta Sequence `cInt` -/

/-- Bilateral extension of `cNat` to `ℤ` in `LSQ`:
`cInt m = cNat m` for `m ≥ 0`, and `cInt m = q^{-2m - 1} cNat (-m - 1)` for `m < 0`. -/
noncomputable def cInt (m : ℤ) : LSQ :=
  if 0 ≤ m then toLSQ (cNat m.toNat)
  else qPow (-2 * m - 1) * toLSQ (cNat (-m - 1).toNat)

lemma cInt_ofNat (m : ℕ) : cInt (m : ℤ) = toLSQ (cNat m) := by
  unfold cInt
  rw [ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast]

lemma cInt_neg_succ (m : ℕ) : cInt (-(m : ℤ) - 1) = qPow (2 * (m : ℤ) + 1) * toLSQ (cNat m) := by
  unfold cInt
  rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -(m : ℤ) - 1)]
  have h1 : -2 * (-(m : ℤ) - 1) - 1 = 2 * (m : ℤ) + 1 := by ring
  have h2 : (-(-(m : ℤ) - 1) - 1).toNat = m := by
    rw [show -(-(m : ℤ) - 1) - 1 = (m : ℤ) by ring, Int.toNat_natCast]
  rw [h1, h2]

lemma cInt_coeff_neg (m : ℤ) {d : ℤ} (hd : d < 0) : (cInt m).coeff d = 0 := by
  unfold cInt
  split_ifs with hm
  · exact coeff_toLSQ_neg _ hd
  · rw [coeff_qPow_mul]
    exact coeff_toLSQ_neg _ (by omega)

lemma cInt_coeff_neg_bound (m : ℤ) {d : ℤ} (hd : d < -2 * m - 1) : (cInt m).coeff d = 0 := by
  unfold cInt
  split_ifs with hm
  · exact coeff_toLSQ_neg _ (by omega)
  · rw [coeff_qPow_mul]
    exact coeff_toLSQ_neg _ (by omega)

lemma cInt_rec (m : ℤ) : cInt (m + 1) + qPow (2 * m + 1) * cInt m = 2 := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, cInt_ofNat, cInt_ofNat,
      cNat_succ, map_sub, map_mul, map_ofNat, toLSQ_X_pow]
    push_cast; ring
  · rcases eq_or_lt_of_le (show m ≤ -1 by omega) with rfl | hlt
    · have h0 : cInt 0 = 1 := by simpa [cNat_zero] using cInt_ofNat 0
      have hm1 : cInt (-1) = qPow 1 := by simpa [cNat_zero] using cInt_neg_succ 0
      rw [show (-1 : ℤ) + 1 = 0 by norm_num, h0, hm1,
        show 2 * (-1 : ℤ) + 1 = -1 by norm_num, qPow_mul_qPow, neg_add_cancel, qPow_zero]
      norm_num
    · set k : ℕ := (-m - 2).toNat
      have hm_eq : m = -((k + 1 : ℕ) : ℤ) - 1 := by
        have hk : (k : ℤ) = -m - 2 := Int.toNat_of_nonneg (by omega)
        push_cast; linarith
      have hm1_eq : m + 1 = -(k : ℤ) - 1 := by rw [hm_eq]; push_cast; ring
      rw [hm1_eq, hm_eq, cInt_neg_succ k, cInt_neg_succ (k + 1), cNat_succ, map_sub, map_mul,
        map_ofNat, toLSQ_X_pow]
      have hq : qPow (2 * (-((k + 1 : ℕ) : ℤ) - 1) + 1) * qPow (2 * ((k + 1 : ℕ) : ℤ) + 1) = 1 := by
        rw [qPow_mul_qPow, show 2 * (-((k + 1 : ℕ) : ℤ) - 1) + 1 + (2 * ((k + 1 : ℕ) : ℤ) + 1) = 0 by ring,
          qPow_zero]
      calc qPow (2 * (k : ℤ) + 1) * toLSQ (cNat k) +
            qPow (2 * (-((k + 1 : ℕ) : ℤ) - 1) + 1) *
              (qPow (2 * ((k + 1 : ℕ) : ℤ) + 1) * (2 - qPow ((2 * k + 1 : ℕ) : ℤ) * toLSQ (cNat k)))
          = qPow (2 * (k : ℤ) + 1) * toLSQ (cNat k) +
            (qPow (2 * (-((k + 1 : ℕ) : ℤ) - 1) + 1) * qPow (2 * ((k + 1 : ℕ) : ℤ) + 1)) *
              (2 - qPow ((2 * k + 1 : ℕ) : ℤ) * toLSQ (cNat k)) := by ring
        _ = 2 := by rw [hq, one_mul]; push_cast; ring

lemma cInt_symm (m : ℤ) : cInt (-m - 1) = qPow (2 * m + 1) * cInt m := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [cInt_ofNat, cInt_neg_succ]
  · set k : ℕ := (-m - 1).toNat
    have hm_eq : m = -(k : ℤ) - 1 := by
      have hk : (k : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
      linarith
    have hneg : -m - 1 = (k : ℤ) := by linarith
    rw [hneg, hm_eq, cInt_ofNat, cInt_neg_succ]
    have hq : qPow (2 * (-(k : ℤ) - 1) + 1) * qPow (2 * (k : ℤ) + 1) = 1 := by
      rw [qPow_mul_qPow, show 2 * (-(k : ℤ) - 1) + 1 + (2 * (k : ℤ) + 1) = 0 by ring, qPow_zero]
    calc toLSQ (cNat k)
        = (qPow (2 * (-(k : ℤ) - 1) + 1) * qPow (2 * (k : ℤ) + 1)) * toLSQ (cNat k) := by
            rw [hq, one_mul]
      _ = _ := by ring

lemma cInt_neg (m : ℤ) : cInt (-m) = 2 - cInt m := by
  have h1 := cInt_symm (m - 1)
  have h2 := cInt_rec (m - 1)
  rw [show -(m - 1) - 1 = -m by ring, show 2 * (m - 1) + 1 = 2 * m - 1 by ring] at h1
  rw [show m - 1 + 1 = m by ring, show 2 * (m - 1) + 1 = 2 * m - 1 by ring] at h2
  linear_combination h1 + h2

/-! ### Section 2: Bilateral Coefficient Sequence `J1b` of `(q; q)_∞ B(q, z)` -/

lemma isSummableLS_J1b (k : ℤ) :
    IsSummableLS (fun n : ℤ ↦ zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n)) where
  bddBelow := ⟨0, fun n d hd ↦ by
    rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
    have h2 := two_mul_div_two_mul_pred n
    have hnn : 0 ≤ 3 * (n * (n - 1) / 2) := by
      have : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
      omega
    rw [cInt_coeff_neg _ (by omega), mul_zero]⟩
  finCutoff d := ⟨d.natAbs + 3, fun n hn ↦ by
    rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
    have h2 := two_mul_div_two_mul_pred n
    have h1 : (d.natAbs : ℤ) + 4 ≤ (n.natAbs : ℤ) := by omega
    have hge : 2 * ((d.natAbs : ℤ) + 1) < n * (n - 1) := by
      rcases le_or_gt 0 n with h | h
      · have : (n.natAbs : ℤ) = n := by omega
        nlinarith
      · have : (n.natAbs : ℤ) = -n := by omega
        nlinarith
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    rw [cInt_coeff_neg _ (by omega), mul_zero]⟩

/-- Formal `[z^k]` coefficient of `(q; q)_∞ B(q, z)` in `LSQ`. -/
noncomputable def J1b (k : ℤ) : LSQ :=
  lsSum (fun n : ℤ ↦ zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n))
    (isSummableLS_J1b k)

/-- Symmetry `J1b (5 - k) = J1b k` via `n ↦ 1 - n` and `cInt (-m) = 2 - cInt m`. -/
lemma J1b_symm (k : ℤ) : J1b (5 - k) = J1b k := by
  unfold J1b
  have h1 := isSummableLS_J1b (5 - k)
  have hj0_s : IsSummableLS (fun n : ℤ ↦ zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2))) := by
    simpa [jExp] using isSummableLS_jTheta 1 0 (by omega : (0 : ℤ) < 3)
  have h2j0_s := isSummableLS_mul_left 2 hj0_s
  have hneg_s := isSummableLS_neg h2j0_s
  have hsub := isSummableLS_add hneg_s (isSummableLS_J1b k)
  rw [← lsSum_neg_idx h1, ← lsSum_shift (isSummableLS_neg_idx h1) (-1)]
  rw [lsSum_congr _ hsub fun n ↦ ?_]
  · rw [lsSum_add hneg_s (isSummableLS_J1b k), lsSum_neg h2j0_s, lsSum_mul_left 2 hj0_s]
    have hj0 : lsSum (fun n : ℤ ↦ zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2))) hj0_s = 0 := by
      have h := jTheta_zero_one (Q := 3) (by omega)
      unfold jTheta at h
      simpa [jExp] using h
    rw [hj0, mul_zero, neg_zero, zero_add]
  · have hidx : -(n + -1) = 1 - n := by ring
    have hexp : (1 - n) * ((1 - n) - 1) / 2 = n * (n - 1) / 2 := by congr 1; ring
    have hsgn : zSignPow (-1 : ℤ) (1 - n) = -zSignPow (-1 : ℤ) n := by
      rw [show (1 - n : ℤ) = 1 + -n by ring, zSignPow_add (by norm_num), zSignPow_one,
        zSignPow_neg, zC_neg, zC_one]; ring
    have hc : cInt (5 - k - 2 - (1 - n)) = 2 - cInt (k - 2 - n) := by
      rw [show 5 - k - 2 - (1 - n) = -(k - 2 - n) by ring, cInt_neg]
    rw [hidx, hexp, hsgn, hc]; ring

/-- 5-step recurrence `J1b (k + 5) + q^{6k} J1b k = (q; q)_∞ (2 q^{2k+3} + 2 q^{4k+3})`. -/
lemma J1b_step5 (k : ℤ) :
    J1b (k + 5) + qPow (6 * k) * J1b k =
      toLSQ (eulerProd ℤ) * (2 * qPow (2 * k + 3) + 2 * qPow (4 * k + 3)) := by
  have h3 : (0 : ℤ) < 3 := by omega
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have htri_shift : ∀ n : ℤ, 3 * ((n + 2) * (n + 2 - 1) / 2) = 3 * (n * (n - 1) / 2) + 6 * n + 3 :=
    fun n ↦ by nlinarith [two_mul_div_two_mul_pred (n + 2), two_mul_div_two_mul_pred n]
  have hc3 : ∀ m : ℤ,
      cInt (m + 3) = 2 - 2 * qPow (2 * m + 5) + 2 * qPow (4 * m + 8) -
        qPow (6 * m + 9) * cInt m := by
    intro m
    have r1 := cInt_rec (m + 2)
    have r2 := cInt_rec (m + 1)
    have r3 := cInt_rec m
    rw [show m + 2 + 1 = m + 3 by ring, show 2 * (m + 2) + 1 = 2 * m + 5 by ring] at r1
    rw [show m + 1 + 1 = m + 2 by ring, show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at r2
    have hq1 : qPow (2 * m + 5) * qPow (2 * m + 3) = qPow (4 * m + 8) := by
      rw [qPow_mul_qPow]; congr 1; ring
    have hq2 : qPow (4 * m + 8) * qPow (2 * m + 1) = qPow (6 * m + 9) := by
      rw [qPow_mul_qPow]; congr 1; ring
    have hstep1 : cInt (m + 3) = 2 - qPow (2 * m + 5) * cInt (m + 2) := by linear_combination r1
    have hstep2 : cInt (m + 2) = 2 - qPow (2 * m + 3) * cInt (m + 1) := by linear_combination r2
    have hstep3 : cInt (m + 1) = 2 - qPow (2 * m + 1) * cInt m := by linear_combination r3
    rw [hstep1, hstep2, hstep3]
    calc 2 - qPow (2 * m + 5) * (2 - qPow (2 * m + 3) * (2 - qPow (2 * m + 1) * cInt m))
        = 2 - 2 * qPow (2 * m + 5) +
          2 * (qPow (2 * m + 5) * qPow (2 * m + 3)) -
          (qPow (2 * m + 5) * qPow (2 * m + 3)) * qPow (2 * m + 1) * cInt m := by ring
      _ = 2 - 2 * qPow (2 * m + 5) + 2 * qPow (4 * m + 8) - qPow (6 * m + 9) * cInt m := by
          rw [hq1, hq2]
  have hLHS : J1b (k + 5) + qPow (6 * k) * J1b k =
      2 * qPow 3 * jTheta 1 6 3 h3 -
      2 * qPow (2 * k + 4) * jTheta 1 4 3 h3 +
      2 * qPow (4 * k + 3) * jTheta 1 2 3 h3 := by
    unfold J1b jTheta
    rw [← lsSum_shift (isSummableLS_J1b (k + 5)) 2, ← lsSum_mul_left, ← lsSum_add]
    rw [← lsSum_mul_left, ← lsSum_mul_left, ← lsSum_mul_left, ← lsSum_sub, ← lsSum_add]
    refine lsSum_congr _ _ fun n ↦ ?_
    have hsgn : zSignPow (-1 : ℤ) (n + 2) = zSignPow (-1 : ℤ) n := by
      rw [zSignPow_add (by norm_num), zSignPow_neg_one_two, mul_one]
    have harg : k + 5 - 2 - (n + 2) = (k - 2 - n) + 3 := by ring
    rw [hsgn, htri_shift n, harg, hc3 (k - 2 - n)]
    have hq0 : qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) = qPow 3 * qPow (jExp 3 6 n) := by
      unfold jExp; rw [qPow_mul_qPow]; congr 1; ring
    have hq1 : qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) * qPow (2 * (k - 2 - n) + 5) =
        qPow (2 * k + 4) * qPow (jExp 3 4 n) := by
      unfold jExp; rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    have hq2 : qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) * qPow (4 * (k - 2 - n) + 8) =
        qPow (4 * k + 3) * qPow (jExp 3 2 n) := by
      unfold jExp; rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    have hq3 : qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) * qPow (6 * (k - 2 - n) + 9) =
        qPow (6 * k) * qPow (3 * (n * (n - 1) / 2)) := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    calc zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) *
            (2 - 2 * qPow (2 * (k - 2 - n) + 5) + 2 * qPow (4 * (k - 2 - n) + 8) -
              qPow (6 * (k - 2 - n) + 9) * cInt (k - 2 - n)) +
          qPow (6 * k) * (zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n))
        = 2 * zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) -
          2 * zSignPow (-1) n * (qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) * qPow (2 * (k - 2 - n) + 5)) +
          2 * zSignPow (-1) n * (qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) * qPow (4 * (k - 2 - n) + 8)) -
          zSignPow (-1) n * (qPow (3 * (n * (n - 1) / 2) + 6 * n + 3) * qPow (6 * (k - 2 - n) + 9)) *
            cInt (k - 2 - n) +
          qPow (6 * k) * zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n) := by ring
      _ = _ := by rw [hq1, hq2, hq3, hq0]; ring
  rw [hLHS]
  have hj6 : jTheta 1 6 3 h3 = 0 := by
    have hs := jTheta_shift h1 3 h3
    rw [show (3 : ℤ) + 3 = 6 by norm_num] at hs
    have hs0 := jTheta_shift h1 0 h3
    rw [show (0 : ℤ) + 3 = 3 by norm_num, jTheta_zero_one h3, mul_zero] at hs0
    rw [hs, hs0, mul_zero]
  have hj1 : jTheta 1 1 3 h3 = toLSQ (eulerProd ℤ) := by
    simpa [eulerProdPow_one] using jTheta_euler (k := 1) (by decide)
  have hj4 : jTheta 1 4 3 h3 = -qPow (-1) * toLSQ (eulerProd ℤ) := by
    have hs := jTheta_shift h1 1 h3
    rw [show (1 : ℤ) + 3 = 4 by norm_num, zC_one, hj1] at hs
    simpa using hs
  have hj2 : jTheta 1 2 3 h3 = toLSQ (eulerProd ℤ) := by
    have hs := jTheta_shift h1 (-1) h3
    rw [show (-1 : ℤ) + 3 = 2 by norm_num, jTheta_neg h1 1 h3, zC_one, hj1] at hs
    have hq : qPow 1 * qPow (-1) = 1 := by rw [qPow_mul_qPow, add_neg_cancel, qPow_zero]
    rw [hs]
    calc -1 * qPow 1 * (-1 * qPow (-1) * toLSQ (eulerProd ℤ))
        = (qPow 1 * qPow (-1)) * toLSQ (eulerProd ℤ) := by ring
      _ = toLSQ (eulerProd ℤ) := by rw [hq, one_mul]
  rw [hj6, hj4, hj2, mul_zero, zero_sub]
  have hq : qPow (2 * k + 4) * qPow (-1) = qPow (2 * k + 3) := by
    rw [qPow_mul_qPow]; congr 1; ring
  calc -(2 * qPow (2 * k + 4) * (-qPow (-1) * toLSQ (eulerProd ℤ))) +
        2 * qPow (4 * k + 3) * toLSQ (eulerProd ℤ)
      = 2 * (qPow (2 * k + 4) * qPow (-1)) * toLSQ (eulerProd ℤ) +
        2 * qPow (4 * k + 3) * toLSQ (eulerProd ℤ) := by ring
    _ = _ := by rw [hq]; ring

lemma J1b_zero : J1b 0 = 2 * qPow 3 * toLSQ (eulerProd ℤ) := by
  have h := J1b_step5 0
  have hs := J1b_symm 0
  rw [show (0 : ℤ) + 5 = 5 by norm_num] at h
  rw [show (5 : ℤ) - 0 = 5 by norm_num] at hs
  rw [hs, mul_zero, qPow_zero, one_mul, show (2 * 0 + 3 : ℤ) = 3 by norm_num,
    show (4 * 0 + 3 : ℤ) = 3 by norm_num] at h
  have h2 : (2 : LSQ) * J1b 0 = (2 : LSQ) * (2 * qPow 3 * toLSQ (eulerProd ℤ)) := by
    linear_combination h
  exact mul_left_cancel₀ two_lsq_ne_zero h2

/-- Bridge `J1b 1 = q * (q; q)_∞ f₀(q)`. -/
lemma J1b_one : J1b 1 = qPow 1 * toLSQ (eulerProd ℤ * f0_5 ℤ) := by
  rw [eulerProd_mul_f0_5]
  have hord : ∀ (n : ℕ) (d : ℕ), d < n →
      ((1 - (X : ℤ⟦X⟧) ^ (4 * n + 2)) * (X : ℤ⟦X⟧) ^ (n * n) * P_poly n).coeff d = 0 := by
    intro n d hd
    have hre : (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2)) * (X : ℤ⟦X⟧) ^ (n * n) * P_poly n =
        (X : ℤ⟦X⟧) ^ (n * n) * ((1 - (X : ℤ⟦X⟧) ^ (4 * n + 2)) * P_poly n) := by ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  ext d
  unfold J1b
  set M : ℕ := d.natAbs + 3 with hM_eq
  have hMz : (M : ℤ) = (d.natAbs : ℤ) + 3 := by omega
  have hLHS : (lsSum (fun n : ℤ ↦ zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (1 - 2 - n))
      (isSummableLS_J1b 1)).coeff d =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (1 - 2 - n)).coeff d := by
    refine coeff_lsSum_eq_Icc (isSummableLS_J1b 1) fun n hn ↦ ?_
    rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
    have h2 := two_mul_div_two_mul_pred n
    have h1 : (d.natAbs : ℤ) + 4 ≤ (n.natAbs : ℤ) := by omega
    have hge : 2 * ((d.natAbs : ℤ) + 1) < n * (n - 1) := by
      rcases le_or_gt 0 n with h | h
      · have : (n.natAbs : ℤ) = n := by omega
        nlinarith
      · have : (n.natAbs : ℤ) = -n := by omega
        nlinarith
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    rw [cInt_coeff_neg _ (by omega), mul_zero]
  rw [hLHS, coeff_qPow_mul]
  have hsplit : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (1 - 2 - n)).coeff d =
      (∑ m ∈ Finset.range (M + 1),
        (zSignPow (-1) (m : ℤ) * qPow (3 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) * cInt (-(m : ℤ) - 1)).coeff d) +
      (∑ m ∈ Finset.range M,
        (zSignPow (-1) (-(m : ℤ) - 1) * qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) *
          cInt (m : ℤ)).coeff d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun n : ℤ ↦ 0 ≤ n)]
    congr 1
    · symm
      refine Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro a _ b _ h; exact Int.ofNat.inj h
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        exact ⟨n.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hn.2⟩
      · intro m _; congr 3; ring
    · symm
      refine Finset.sum_bij (fun (m : ℕ) _ ↦ -(m : ℤ) - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro a _ b _ h; omega
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        exact ⟨(-n - 1).toNat, Finset.mem_range.mpr (by omega), by
          have := Int.toNat_of_nonneg (show 0 ≤ -n - 1 by omega); omega⟩
      · intro m _; congr 3; ring
  rw [hsplit]
  have hpad : (zSignPow (-1) (-(M : ℤ) - 1) *
      qPow (3 * ((-(M : ℤ) - 1) * (-(M : ℤ) - 1 - 1) / 2)) * cInt (M : ℤ)).coeff d = 0 := by
    rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
    have h2 := two_mul_div_two_mul_pred (-(M : ℤ) - 1)
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    have hlt : d - 3 * ((-(M : ℤ) - 1) * (-(M : ℤ) - 1 - 1) / 2) < 0 := by nlinarith
    rw [cInt_coeff_neg _ hlt, mul_zero]
  have hpad_sum : ∑ m ∈ Finset.range M,
        (zSignPow (-1) (-(m : ℤ) - 1) * qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) *
          cInt (m : ℤ)).coeff d =
      ∑ m ∈ Finset.range (M + 1),
        (zSignPow (-1) (-(m : ℤ) - 1) * qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) *
          cInt (m : ℤ)).coeff d := by
    symm; rw [Finset.sum_range_succ, hpad, add_zero]
  rw [hpad_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ m : ℕ,
      zSignPow (-1) (m : ℤ) * qPow (3 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) * cInt (-(m : ℤ) - 1) +
      zSignPow (-1) (-(m : ℤ) - 1) * qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) *
        cInt (m : ℤ) =
      qPow 1 * toLSQ ((1 - (X : ℤ⟦X⟧) ^ (4 * m + 2)) * (X : ℤ⟦X⟧) ^ (m * m) * P_poly m) := by
    intro m
    rw [cInt_neg_succ m, cInt_ofNat m]
    have hsgn2 : zSignPow (-1 : ℤ) (-(m : ℤ) - 1) = -zSignPow (-1 : ℤ) (m : ℤ) := by
      rw [show -(m : ℤ) - 1 = -(m : ℤ) + (-1) by ring, zSignPow_add (by norm_num),
        zSignPow_neg, zSignPow_neg, zSignPow_one, zC_neg, zC_one]; ring
    have htz : (2 : ℤ) * (triNat m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast two_mul_triNat m
    have he1 : 3 * ((m : ℤ) * ((m : ℤ) - 1) / 2) + (2 * (m : ℤ) + 1) =
        1 + ((m * m : ℕ) : ℤ) + (triNat m : ℤ) := by
      have h2 := two_mul_div_two_mul_pred (m : ℤ); push_cast; nlinarith
    have he2 : 3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2) =
        1 + ((4 * m + 2 : ℕ) : ℤ) + ((m * m : ℕ) : ℤ) + (triNat m : ℤ) := by
      have h2 := two_mul_div_two_mul_pred (-(m : ℤ) - 1); push_cast; nlinarith
    have hq1 : qPow (3 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) * qPow (2 * (m : ℤ) + 1) =
        qPow 1 * qPow ((m * m : ℕ) : ℤ) * qPow (triNat m : ℤ) := by
      rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow, he1]
    have hq2 : qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) =
        qPow 1 * qPow ((4 * m + 2 : ℕ) : ℤ) * qPow ((m * m : ℕ) : ℤ) * qPow (triNat m : ℤ) := by
      rw [he2, ← qPow_mul_qPow, ← qPow_mul_qPow, ← qPow_mul_qPow]
    unfold P_poly
    simp only [map_sub, map_mul, map_one, toLSQ_X_pow, toLSQ_neg_one_pow]
    rw [hsgn2]
    calc zSignPow (-1) (m : ℤ) * qPow (3 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) *
            (qPow (2 * (m : ℤ) + 1) * toLSQ (cNat m)) +
          -zSignPow (-1) (m : ℤ) * qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) *
            toLSQ (cNat m)
        = zSignPow (-1) (m : ℤ) *
            (qPow (3 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) * qPow (2 * (m : ℤ) + 1)) * toLSQ (cNat m) -
          zSignPow (-1) (m : ℤ) * qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) *
            toLSQ (cNat m) := by ring
      _ = _ := by rw [hq1, hq2]; ring
  have hsum_eq : ∑ m ∈ Finset.range (M + 1),
      ((zSignPow (-1) (m : ℤ) * qPow (3 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) * cInt (-(m : ℤ) - 1)).coeff d +
       (zSignPow (-1) (-(m : ℤ) - 1) * qPow (3 * ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) / 2)) *
         cInt (m : ℤ)).coeff d) =
      ∑ m ∈ Finset.range (M + 1),
        (toLSQ ((1 - (X : ℤ⟦X⟧) ^ (4 * m + 2)) * (X : ℤ⟦X⟧) ^ (m * m) * P_poly m)).coeff (d - 1) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← HahnSeries.coeff_add, hterm m, coeff_qPow_mul]
  rw [hsum_eq]
  cases hd1 : d - 1 with
  | negSucc k =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)]
    refine Finset.sum_eq_zero fun m _ ↦ coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)
  | ofNat k =>
    have hk_eq : (k : ℤ) = d - 1 := by rw [← Int.ofNat_eq_natCast, ← hd1]
    have hk_lt : k < M + 1 := by
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      omega
    simp only [Int.ofNat_eq_natCast]
    rw [coeff_toLSQ_ofNat, coeff_psSum_eq_sum hord (N := M + 1) hk_lt, map_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ coeff_toLSQ_ofNat _ k

/-- Bridge `J1b 2 = (q; q)_∞ f₁(q)`. -/
lemma J1b_two : J1b 2 = toLSQ (eulerProd ℤ * f1_5 ℤ) := by
  rw [eulerProd_mul_f1_5]
  have hord : ∀ (n : ℕ) (d : ℕ), d < n →
      ((1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) * (X : ℤ⟦X⟧) ^ (n * (n + 1)) * P_poly n).coeff d = 0 := by
    intro n d hd
    have hre : (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) * (X : ℤ⟦X⟧) ^ (n * (n + 1)) * P_poly n =
        (X : ℤ⟦X⟧) ^ (n * (n + 1)) * ((1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) * P_poly n) := by ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  ext d
  unfold J1b
  set M : ℕ := d.natAbs + 3 with hM_eq
  have hMz : (M : ℤ) = (d.natAbs : ℤ) + 3 := by omega
  have hLHS : (lsSum (fun n : ℤ ↦ zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (2 - 2 - n))
      (isSummableLS_J1b 2)).coeff d =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (2 - 2 - n)).coeff d := by
    refine coeff_lsSum_eq_Icc (isSummableLS_J1b 2) fun n hn ↦ ?_
    rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
    have h2 := two_mul_div_two_mul_pred n
    have h1 : (d.natAbs : ℤ) + 4 ≤ (n.natAbs : ℤ) := by omega
    have hge : 2 * ((d.natAbs : ℤ) + 1) < n * (n - 1) := by
      rcases le_or_gt 0 n with h | h
      · have : (n.natAbs : ℤ) = n := by omega
        nlinarith
      · have : (n.natAbs : ℤ) = -n := by omega
        nlinarith
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    rw [cInt_coeff_neg _ (by omega), mul_zero]
  rw [hLHS]
  have hsplit : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (2 - 2 - n)).coeff d =
      (∑ m ∈ Finset.range (M + 1),
        (zSignPow (-1) (-(m : ℤ)) * qPow (3 * ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) * cInt (m : ℤ)).coeff d) +
      (∑ m ∈ Finset.range M,
        (zSignPow (-1) ((m : ℤ) + 1) * qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) *
          cInt (-(m : ℤ) - 1)).coeff d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun n : ℤ ↦ n ≤ 0)]
    congr 1
    · symm
      refine Finset.sum_bij (fun (m : ℕ) _ ↦ -(m : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro a _ b _ h; omega
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        exact ⟨(-n).toNat, Finset.mem_range.mpr (by omega), by
          have := Int.toNat_of_nonneg (show 0 ≤ -n by omega); omega⟩
      · intro m _; congr 3; ring
    · symm
      refine Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ) + 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro a _ b _ h; omega
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        exact ⟨(n - 1).toNat, Finset.mem_range.mpr (by omega), by
          have := Int.toNat_of_nonneg (show 0 ≤ n - 1 by omega); omega⟩
      · intro m _; congr 3; ring
  rw [hsplit]
  have hpad : (zSignPow (-1) ((M : ℤ) + 1) *
      qPow (3 * (((M : ℤ) + 1) * ((M : ℤ) + 1 - 1) / 2)) * cInt (-(M : ℤ) - 1)).coeff d = 0 := by
    rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
    have h2 := two_mul_div_two_mul_pred ((M : ℤ) + 1)
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    have hlt : d - 3 * (((M : ℤ) + 1) * ((M : ℤ) + 1 - 1) / 2) < 0 := by nlinarith
    rw [cInt_coeff_neg _ hlt, mul_zero]
  have hpad_sum : ∑ m ∈ Finset.range M,
        (zSignPow (-1) ((m : ℤ) + 1) * qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) *
          cInt (-(m : ℤ) - 1)).coeff d =
      ∑ m ∈ Finset.range (M + 1),
        (zSignPow (-1) ((m : ℤ) + 1) * qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) *
          cInt (-(m : ℤ) - 1)).coeff d := by
    symm; rw [Finset.sum_range_succ, hpad, add_zero]
  rw [hpad_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ m : ℕ,
      zSignPow (-1) (-(m : ℤ)) * qPow (3 * ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) * cInt (m : ℤ) +
      zSignPow (-1) ((m : ℤ) + 1) * qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) *
        cInt (-(m : ℤ) - 1) =
      toLSQ ((1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) * (X : ℤ⟦X⟧) ^ (m * (m + 1)) * P_poly m) := by
    intro m
    rw [cInt_neg_succ m, cInt_ofNat m]
    have hsgn_neg : zSignPow (-1 : ℤ) (-(m : ℤ)) = zSignPow (-1 : ℤ) (m : ℤ) := zSignPow_neg _ _
    have hsgn_succ : zSignPow (-1 : ℤ) ((m : ℤ) + 1) = -zSignPow (-1 : ℤ) (m : ℤ) := by
      rw [zSignPow_add (by norm_num), zSignPow_one, zC_neg, zC_one]; ring
    have htz : (2 : ℤ) * (triNat m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast two_mul_triNat m
    have he1 : 3 * ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2) =
        ((m * (m + 1) : ℕ) : ℤ) + (triNat m : ℤ) := by
      have h2 := two_mul_div_two_mul_pred (-(m : ℤ)); push_cast; nlinarith
    have he2 : 3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2) + (2 * (m : ℤ) + 1) =
        ((2 * m + 1 : ℕ) : ℤ) + ((m * (m + 1) : ℕ) : ℤ) + (triNat m : ℤ) := by
      have h2 := two_mul_div_two_mul_pred ((m : ℤ) + 1); push_cast; nlinarith
    have hq1 : qPow (3 * ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) =
        qPow ((m * (m + 1) : ℕ) : ℤ) * qPow (triNat m : ℤ) := by
      rw [he1, ← qPow_mul_qPow]
    have hq2 : qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) * qPow (2 * (m : ℤ) + 1) =
        qPow ((2 * m + 1 : ℕ) : ℤ) * qPow ((m * (m + 1) : ℕ) : ℤ) * qPow (triNat m : ℤ) := by
      rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow, he2]
    unfold P_poly
    simp only [map_sub, map_mul, map_one, toLSQ_X_pow, toLSQ_neg_one_pow]
    rw [hsgn_neg, hsgn_succ]
    calc zSignPow (-1) (m : ℤ) * qPow (3 * ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) * toLSQ (cNat m) +
          -zSignPow (-1) (m : ℤ) * qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) *
            (qPow (2 * (m : ℤ) + 1) * toLSQ (cNat m))
        = zSignPow (-1) (m : ℤ) * qPow (3 * ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) * toLSQ (cNat m) -
          zSignPow (-1) (m : ℤ) *
            (qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) * qPow (2 * (m : ℤ) + 1)) *
            toLSQ (cNat m) := by ring
      _ = _ := by rw [hq1, hq2]; ring
  have hsum_eq : ∑ m ∈ Finset.range (M + 1),
      ((zSignPow (-1) (-(m : ℤ)) * qPow (3 * ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) * cInt (m : ℤ)).coeff d +
       (zSignPow (-1) ((m : ℤ) + 1) * qPow (3 * (((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) *
         cInt (-(m : ℤ) - 1)).coeff d) =
      ∑ m ∈ Finset.range (M + 1),
        (toLSQ ((1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) * (X : ℤ⟦X⟧) ^ (m * (m + 1)) * P_poly m)).coeff d := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← HahnSeries.coeff_add, hterm m]
  rw [hsum_eq]
  cases hd0 : d with
  | negSucc k =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)]
    refine Finset.sum_eq_zero fun m _ ↦ coeff_toLSQ_neg _ (Int.negSucc_lt_zero k)
  | ofNat k =>
    have hk_lt : k < M + 1 := by
      have : (k : ℤ) = d := by rw [← Int.ofNat_eq_natCast, ← hd0]
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      omega
    simp only [Int.ofNat_eq_natCast]
    rw [coeff_toLSQ_ofNat, coeff_psSum_eq_sum hord (N := M + 1) hk_lt, map_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ coeff_toLSQ_ofNat _ k

lemma J1b_coeff_bound_neg {k : ℤ} (_hk : k ≤ 0) {d : ℤ} (hd : d < -2 * k + 3) :
    (J1b k).coeff d = 0 := by
  unfold J1b
  obtain ⟨M, hM⟩ := (isSummableLS_J1b k).finCutoff d
  rw [coeff_lsSum_eq_Icc (isSummableLS_J1b k) hM]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
  have h2 := two_mul_div_two_mul_pred n
  have hquad : 0 ≤ 3 * (n * (n - 1) / 2) + 2 * n := by
    rcases le_or_gt 0 n with h | h
    · nlinarith
    · have : n ≤ -1 := by omega
      nlinarith
  rw [cInt_coeff_neg_bound (k - 2 - n) (by omega), mul_zero]

lemma J1b_coeff_bound_pos {k : ℤ} (hk : 5 ≤ k) {d : ℤ} (hd : d < 2 * k - 7) :
    (J1b k).coeff d = 0 := by
  rw [← J1b_symm k]
  exact J1b_coeff_bound_neg (by omega) (by omega)

lemma J1b_coeff_neg (k : ℤ) {d : ℤ} (hd : d < 0) : (J1b k).coeff d = 0 := by
  unfold J1b
  obtain ⟨M, hM⟩ := (isSummableLS_J1b k).finCutoff d
  rw [coeff_lsSum_eq_Icc (isSummableLS_J1b k) hM]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
  have h2 := two_mul_div_two_mul_pred n
  have hnn : 0 ≤ 3 * (n * (n - 1) / 2) := by
    have : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
    omega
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
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    rcases le_or_gt 0 m with hm0 | hm0
    · have : (d.natAbs : ℤ) + 2 ≤ m := by omega
      rw [cInt_coeff_neg m (by omega), mul_zero]
    · have : m ≤ -((d.natAbs : ℤ) + 2) := by omega
      rw [cInt_coeff_neg_bound m (by omega), mul_zero]⟩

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
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    rcases le_or_gt k 0 with hk0 | hk0
    · have : k ≤ -((d.natAbs : ℤ) + 11) := by omega
      rw [J1b_coeff_bound_neg hk0 (by omega), mul_zero]
    · have : (d.natAbs : ℤ) + 11 ≤ k := by omega
      rw [J1b_coeff_bound_pos (by omega) (by omega), mul_zero]⟩

/-- Double-sum factorization:
`∑_k J1b k (s q)^k = q² * j(s q; q³) * ∑_m cInt m (s q)^m`. -/
lemma lsSum_J1b_eval_eq_prod {s : ℤ} (hs : s ^ 2 = 1) :
    lsSum (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) (isSummableLS_J1b_eval s) =
      qPow 2 * jTheta s 1 3 (by omega) *
        lsSum (fun m : ℤ ↦ cInt m * zSignPow s m * qPow m) (isSummableLS_cInt_eval s) := by
  have h3 : (0 : ℤ) < 3 := by omega
  ext d
  set M : ℕ := d.natAbs + 12 with hM_eq
  have hMz : (M : ℤ) = (d.natAbs : ℤ) + 12 := by omega
  have hL : (lsSum (fun k : ℤ ↦ J1b k * zSignPow s k * qPow k) (isSummableLS_J1b_eval s)).coeff d =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (J1b k * zSignPow s k * qPow k).coeff d := by
    refine coeff_lsSum_eq_Icc (isSummableLS_J1b_eval s) fun k hk ↦ ?_
    rw [show J1b k * zSignPow s k * qPow k = zSignPow s k * (qPow k * J1b k) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
    rcases le_or_gt k 0 with hk0 | hk0
    · rw [J1b_coeff_bound_neg hk0 (by omega), mul_zero]
    · rw [J1b_coeff_bound_pos (by omega) (by omega), mul_zero]
  set N : ℕ := 3 * M + 5 with hN_eq
  have hNz : (N : ℤ) = 3 * (M : ℤ) + 5 := by omega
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
        lsSum (fun n : ℤ ↦ (zSignPow (-s) n * qPow (jExp 3 1 n + 2)) *
          lsSum (fun m : ℤ ↦ cInt m * zSignPow s m * qPow m) (isSummableLS_cInt_eval s))
          (isSummableLS_mul_right (by
            have h := isSummableLS_mul_left (qPow 2) (isSummableLS_jTheta s 1 h3)
            refine { bddBelow := ?_, finCutoff := ?_ }
            · obtain ⟨B, hB⟩ := h.bddBelow
              exact ⟨B, fun n e he ↦ by
                have := hB n e he
                rwa [show qPow 2 * (zSignPow (-s) n * qPow (jExp 3 1 n)) =
                  zSignPow (-s) n * qPow (jExp 3 1 n + 2) by
                  rw [← qPow_mul_qPow (jExp 3 1 n) 2]; ring] at this⟩
            · intro e; obtain ⟨L, hL'⟩ := h.finCutoff e
              exact ⟨L, fun n hn ↦ by
                have := hL' n hn
                rwa [show qPow 2 * (zSignPow (-s) n * qPow (jExp 3 1 n)) =
                  zSignPow (-s) n * qPow (jExp 3 1 n + 2) by
                  rw [← qPow_mul_qPow (jExp 3 1 n) 2]; ring] at this⟩) _) := by
      have hq2j : qPow 2 * jTheta s 1 3 h3 =
          lsSum (fun n : ℤ ↦ qPow 2 * (zSignPow (-s) n * qPow (jExp 3 1 n)))
            (isSummableLS_mul_left (qPow 2) (isSummableLS_jTheta s 1 h3)) := by
        unfold jTheta; rw [← lsSum_mul_left]
      rw [hq2j, ← lsSum_mul_right]
      refine lsSum_congr _ _ fun n ↦ ?_
      rw [show qPow (jExp 3 1 n + 2) = qPow 2 * qPow (jExp 3 1 n) by
        rw [qPow_mul_qPow]; congr 1; ring]
      ring
    rw [hmul]
    rw [coeff_lsSum_eq_Icc _ (M := M) fun n hn ↦ ?_]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← lsSum_mul_left]
      refine coeff_lsSum_eq_Icc _ (M := N) fun m hm ↦ ?_
      rw [hterm_re n m, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
      have hjn : 0 ≤ jExp 3 1 n + 2 := by
        unfold jExp
        have h2 := two_mul_div_two_mul_pred n
        have hnn : 0 ≤ n * (n - 1) := by
          rcases le_or_gt 1 n with h | h
          · nlinarith
          · rcases eq_or_lt_of_le (show n ≤ 0 by omega) with rfl | hneg
            · norm_num
            · nlinarith
        nlinarith [sq_nonneg n]
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      rcases le_or_gt 0 m with hm0 | hm0
      · have : (d.natAbs : ℤ) + 1 ≤ m := by omega
        rw [cInt_coeff_neg m (by omega), mul_zero, mul_zero]
      · have : m ≤ -((d.natAbs : ℤ) + 1) := by omega
        rw [cInt_coeff_neg_bound m (by omega), mul_zero, mul_zero]
    · have h2 := two_mul_div_two_mul_pred n
      have h1 : (d.natAbs : ℤ) + 13 ≤ (n.natAbs : ℤ) := by omega
      have hjn : d < jExp 3 1 n + 2 := by
        unfold jExp
        have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
        rcases le_or_gt 0 n with h | h
        · have : (n.natAbs : ℤ) = n := by omega
          nlinarith
        · have : (n.natAbs : ℤ) = -n := by omega
          nlinarith
      rw [← lsSum_mul_left]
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
        (zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n) *
          zSignPow s k * qPow k).coeff d := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    unfold J1b
    rw [mul_assoc (lsSum _ _), ← lsSum_mul_right]
    rw [coeff_lsSum_eq_Icc _ (M := M) fun n hn ↦ ?_]
    · exact Finset.sum_congr rfl fun n _ ↦ by congr 1; ring
    · have hre : zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n) *
            (zSignPow s k * qPow k) =
          zSignPow (-1) n * (zSignPow s k * (qPow (3 * (n * (n - 1) / 2) + k) * cInt (k - 2 - n))) := by
        rw [← qPow_mul_qPow (3 * (n * (n - 1) / 2)) k]; ring
      rw [hre, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
      have h2 := two_mul_div_two_mul_pred n
      have h1 : (d.natAbs : ℤ) + 13 ≤ (n.natAbs : ℤ) := by omega
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      have hsq : 2 * ((d.natAbs : ℤ) + 1) + 2 * (M : ℤ) < 3 * (n * (n - 1)) := by
        rcases le_or_gt 0 n with h | h
        · have : (n.natAbs : ℤ) = n := by omega
          nlinarith
        · have : (n.natAbs : ℤ) = -n := by omega
          nlinarith
      simp only [Finset.mem_Icc] at hk
      rcases le_or_gt 0 (k - 2 - n) with hpos | hneg
      · rw [cInt_coeff_neg _ (by omega), mul_zero, mul_zero]
      · have hsq2 : 2 * ((d.natAbs : ℤ) + 2) + 2 * (M : ℤ) < 3 * (n * (n - 1)) + 4 * n := by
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
      zSignPow (-s) n * qPow (jExp 3 1 n + 2) * (cInt (k - 2 - n) * zSignPow s (k - 2 - n) * qPow (k - 2 - n)) := by
    intro k
    have hsgn : zSignPow (-1 : ℤ) n * zSignPow s k =
        zSignPow (-s) n * zSignPow s (k - 2 - n) := by
      have hk_split : k = (k - 2 - n) + n + 2 := by ring
      have hs2 : zSignPow s 2 = 1 := by
        rw [show (2 : ℤ) = 1 + 1 by norm_num, zSignPow_add hs, zSignPow_one, ← zC_mul, ← sq, hs, zC_one]
      conv_lhs => rw [hk_split, zSignPow_add hs, zSignPow_add hs, hs2, mul_one]
      calc zSignPow (-1) n * (zSignPow s (k - 2 - n) * zSignPow s n)
          = (zSignPow (-1) n * zSignPow s n) * zSignPow s (k - 2 - n) := by ring
        _ = zSignPow (-s) n * zSignPow s (k - 2 - n) := by rw [zSignPow_neg_one_mul_self]
    have hexp : 3 * (n * (n - 1) / 2) + k = (jExp 3 1 n + 2) + (k - 2 - n) := by
      unfold jExp; ring
    calc zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n) * zSignPow s k * qPow k
        = (zSignPow (-1) n * zSignPow s k) *
            (qPow (3 * (n * (n - 1) / 2)) * qPow k) * cInt (k - 2 - n) := by ring
      _ = (zSignPow (-s) n * zSignPow s (k - 2 - n)) *
            (qPow (jExp 3 1 n + 2) * qPow (k - 2 - n)) * cInt (k - 2 - n) := by
            rw [hsgn, qPow_mul_qPow, hexp, ← qPow_mul_qPow]
      _ = _ := by ring
  have hsub : (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun k : ℤ ↦ k - 2 - n) ⊆
      Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    simp only [Finset.mem_Icc] at hk ⊢; omega
  have himg : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (zSignPow (-1) n * qPow (3 * (n * (n - 1) / 2)) * cInt (k - 2 - n) *
          zSignPow s k * qPow k).coeff d =
      ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun k : ℤ ↦ k - 2 - n),
        (zSignPow (-s) n * qPow (jExp 3 1 n + 2) * (cInt m * zSignPow s m * qPow m)).coeff d := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hterm_eq k]
  rw [himg]
  refine Finset.sum_subset hsub fun m hm hnot ↦ ?_
  have hk_out : ¬ (-(M : ℤ) ≤ m + 2 + n ∧ m + 2 + n ≤ (M : ℤ)) := by
    intro hk_in
    apply hnot
    exact Finset.mem_image.mpr ⟨m + 2 + n, Finset.mem_Icc.mpr hk_in, by ring⟩
  rw [hterm_re n m, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul]
  have h2 := two_mul_div_two_mul_pred n
  have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
  have hpos_j : 0 ≤ 3 * (n * (n - 1) / 2) := by
    have : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
    omega
  unfold jExp
  rcases lt_or_ge (m + 2 + n) (-(M : ℤ)) with hk_lt | hk_ge
  · have hquad : 0 ≤ 3 * (n * (n - 1) / 2) + 2 * n := by
      rcases le_or_gt 0 n with h | h
      · nlinarith
      · have : n ≤ -1 := by omega
        nlinarith
    rw [cInt_coeff_neg_bound m (by omega), mul_zero, mul_zero]
  · have hk_gt : (M : ℤ) < m + 2 + n := by omega
    rw [cInt_coeff_neg m (by omega), mul_zero, mul_zero]

/-- At `z = -q`, `∑_k J1b k (-q)^k = 0` (by 1-line pairing `m ↔ -m - 1`). -/
theorem lsSum_J1b_eval_neg :
    lsSum (fun k : ℤ ↦ J1b k * zSignPow (-1) k * qPow k) (isSummableLS_J1b_eval (-1)) = 0 := by
  rw [lsSum_J1b_eval_eq_prod (by norm_num : (-1 : ℤ) ^ 2 = 1)]
  have hzero : lsSum (fun m : ℤ ↦ cInt m * zSignPow (-1) m * qPow m) (isSummableLS_cInt_eval (-1)) = 0 := by
    set S := lsSum (fun m : ℤ ↦ cInt m * zSignPow (-1) m * qPow m) (isSummableLS_cInt_eval (-1))
    have hneg : S = -S := by
      dsimp only [S]
      conv_lhs =>
        rw [← lsSum_neg_idx (isSummableLS_cInt_eval (-1)),
          ← lsSum_shift (isSummableLS_neg_idx (isSummableLS_cInt_eval (-1))) 1]
      conv_rhs => rw [← lsSum_neg]
      refine lsSum_congr _ _ fun m ↦ ?_
      have hidx : -(m + 1) = -m - 1 := by ring
      have hsgn : zSignPow (-1 : ℤ) (-m - 1) = -zSignPow (-1 : ℤ) m := by
        rw [show -m - 1 = -m + (-1) by ring, zSignPow_add (by norm_num),
          zSignPow_neg, zSignPow_neg, zSignPow_one, zC_neg, zC_one]; ring
      rw [hidx, cInt_symm m, hsgn]
      have hq : qPow (2 * m + 1) * qPow (-m - 1) = qPow m := by
        rw [qPow_mul_qPow]; congr 1; ring
      calc qPow (2 * m + 1) * cInt m * -zSignPow (-1) m * qPow (-m - 1)
          = -(cInt m * zSignPow (-1) m * (qPow (2 * m + 1) * qPow (-m - 1))) := by ring
        _ = -(cInt m * zSignPow (-1) m * qPow m) := by rw [hq]
    have h2 : (2 : LSQ) * S = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left two_lsq_ne_zero
  rw [hzero, mul_zero]

/-- At `z = q`, `∑_m cInt m q^m = 2 * kroneckerSum 1 1 2`. -/
lemma lsSum_cInt_eval_pos :
    lsSum (fun m : ℤ ↦ cInt m * zSignPow 1 m * qPow m) (isSummableLS_cInt_eval 1) =
      2 * kroneckerSum (by norm_num : (1 : ℤ) ^ 2 = 1) 1 2 (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h2pos : (0 : ℤ) < 2 := by omega
  ext d
  set M : ℕ := d.natAbs + 4 with hM_eq
  have hMz : (M : ℤ) = (d.natAbs : ℤ) + 4 := by omega
  have hLHS : (lsSum (fun m : ℤ ↦ cInt m * zSignPow 1 m * qPow m) (isSummableLS_cInt_eval 1)).coeff d =
      2 * ∑ m ∈ Finset.range (M + 1), (toLSQ (cNat m) * qPow (m : ℤ)).coeff d := by
    rw [coeff_lsSum_eq_Icc (isSummableLS_cInt_eval 1) (M := M) fun m hm ↦ ?_]
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun m : ℤ ↦ 0 ≤ m)]
      have hpos_part : ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ ↦ 0 ≤ m),
            (cInt m * zSignPow 1 m * qPow m).coeff d =
          ∑ m ∈ Finset.range (M + 1), (toLSQ (cNat m) * qPow (m : ℤ)).coeff d := by
        symm
        refine Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ)) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
        · intro a _ b _ h; exact Int.ofNat.inj h
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          exact ⟨m.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hm.2⟩
        · intro m _; rw [cInt_ofNat, zSignPow_one_base, mul_one]
      have hneg_part : ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ ↦ ¬ 0 ≤ m),
            (cInt m * zSignPow 1 m * qPow m).coeff d =
          ∑ m ∈ Finset.range M, (toLSQ (cNat m) * qPow (m : ℤ)).coeff d := by
        symm
        refine Finset.sum_bij (fun (m : ℕ) _ ↦ -(m : ℤ) - 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
        · intro a _ b _ h; omega
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          exact ⟨(-m - 1).toNat, Finset.mem_range.mpr (by omega), by
            have := Int.toNat_of_nonneg (show 0 ≤ -m - 1 by omega); omega⟩
        · intro m _
          rw [cInt_neg_succ m, zSignPow_one_base, mul_one]
          have hq : qPow (2 * (m : ℤ) + 1) * qPow (-(m : ℤ) - 1) = qPow (m : ℤ) := by
            rw [qPow_mul_qPow]; congr 1; ring
          congr 1
          calc toLSQ (cNat m) * qPow (m : ℤ)
              = toLSQ (cNat m) * (qPow (2 * (m : ℤ) + 1) * qPow (-(m : ℤ) - 1)) := by rw [hq]
            _ = _ := by ring
      have htop : (toLSQ (cNat M) * qPow (M : ℤ)).coeff d = 0 := by
        rw [mul_comm, coeff_qPow_mul]
        have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
        exact coeff_toLSQ_neg _ (by omega)
      have hneg_pad : ∑ m ∈ Finset.range M, (toLSQ (cNat m) * qPow (m : ℤ)).coeff d =
          ∑ m ∈ Finset.range (M + 1), (toLSQ (cNat m) * qPow (m : ℤ)).coeff d := by
        symm; rw [Finset.sum_range_succ, htop, add_zero]
      rw [hpos_part, hneg_part, hneg_pad, two_mul]
    · rw [zSignPow_one_base, mul_one, mul_comm, coeff_qPow_mul]
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      rcases le_or_gt 0 m with hm0 | hm0
      · exact cInt_coeff_neg m (by omega)
      · exact cInt_coeff_neg_bound m (by omega)
  have hRHS : (2 * kroneckerSum h1 1 2 h2pos).coeff d =
      2 * ∑ r ∈ Finset.range (M + 1),
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
          (1 + 2 * ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ)))).coeff d := by
    conv_lhs => rw [← zC_two_eq]
    rw [coeff_zC_mul, Int.cast_ofNat]
    congr 1
    unfold kroneckerSum
    rw [coeff_lsSum_eq_Icc _ (M := M) fun r hr ↦ ?_]
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun r : ℤ ↦ 0 ≤ r)]
      have hpos_r : ∑ r ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun r : ℤ ↦ 0 ≤ r),
            (zSignPow (-1) r * qPow (jExp 2 2 r) * invOneSub 1 (1 + 2 * r)).coeff d =
          ∑ r ∈ Finset.range (M + 1),
            (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
              (1 + ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ)))).coeff d := by
        symm
        refine Finset.sum_bij (fun (r : ℕ) _ ↦ (r : ℤ)) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
        · intro a _ b _ h; exact Int.ofNat.inj h
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_Icc] at hr
          exact ⟨r.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hr.2⟩
        · intro r _
          have hj : jExp 2 2 (r : ℤ) = (r : ℤ) * ((r : ℤ) + 1) := by
            unfold jExp; nlinarith [two_mul_div_two_mul_pred (r : ℤ)]
          rw [hj, mul_assoc, mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_mul,
            coeff_qPow_mul, coeff_qPow_mul]
          congr 1
          set e := d - (r : ℤ) * ((r : ℤ) + 1)
          rw [coeff_invOneSub_pos h1 (by omega : (0 : ℤ) < 1 + 2 * (r : ℤ)) e,
            HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_sum]
          simp only [coeff_qPow, Int.cast_one, ite_self]
          by_cases he0 : e = 0
          · rw [he0, ite_eq_left rfl, ite_eq_left ⟨le_rfl, dvd_zero _⟩]
            have hz : ∑ t ∈ Finset.Icc 1 M, (if (2 * (r : ℤ) + 1) * (t : ℤ) = 0 then (1 : ℚ) else 0) = 0 :=
              Finset.sum_eq_zero fun t ht ↦ by
                simp only [Finset.mem_Icc] at ht
                exact ite_eq_right (by nlinarith)
            rw [hz, add_zero]
          · rw [ite_eq_right he0, zero_add]
            by_cases hcond : 0 ≤ e ∧ (1 + 2 * (r : ℤ)) ∣ e
            · rw [ite_eq_left hcond]
              rcases hcond with ⟨he_nn, ⟨q, hq⟩⟩
              have he_pos : 0 < e := by omega
              have hq_pos : 1 ≤ q := by nlinarith
              have hq_le : q ≤ (M : ℤ) := by
                have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
                have : 0 ≤ (r : ℤ) * ((r : ℤ) + 1) := by positivity
                nlinarith
              rw [Finset.sum_eq_single q.toNat]
              · have hqt : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
                rw [hqt, ite_eq_left (by linarith)]
              · intro t _ hne
                refine ite_eq_right fun heq ↦ hne ?_
                have hqt : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
                have : (t : ℤ) = q := by nlinarith
                omega
              · intro hnot
                exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
            · rw [ite_eq_right hcond]
              refine Finset.sum_eq_zero fun t ht ↦ ite_eq_right fun heq ↦ hcond ?_
              simp only [Finset.mem_Icc] at ht
              exact ⟨by nlinarith, ⟨(t : ℤ), by linarith⟩⟩
      have hneg_r : ∑ r ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun r : ℤ ↦ ¬ 0 ≤ r),
            (zSignPow (-1) r * qPow (jExp 2 2 r) * invOneSub 1 (1 + 2 * r)).coeff d =
          ∑ r ∈ Finset.range (M + 1),
            (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
              (∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ)))).coeff d := by
        have htop_r : (zSignPow (-1) (M : ℤ) * qPow ((M : ℤ) * ((M : ℤ) + 1)) *
            (∑ t ∈ Finset.Icc 1 M, qPow ((2 * (M : ℤ) + 1) * (t : ℤ)))).coeff d = 0 := by
          rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul, HahnSeries.coeff_sum]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t ht ↦ ?_)
          rw [coeff_qPow, ite_eq_right]
          have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
          simp only [Finset.mem_Icc] at ht
          nlinarith
        symm
        rw [Finset.sum_range_succ, htop_r, add_zero]
        refine Finset.sum_bij (fun (r : ℕ) _ ↦ -(r : ℤ) - 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
        · intro a _ b _ h; omega
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_Icc] at hr
          exact ⟨(-r - 1).toNat, Finset.mem_range.mpr (by omega), by
            have := Int.toNat_of_nonneg (show 0 ≤ -r - 1 by omega); omega⟩
        · intro r _
          have hj : jExp 2 2 (-(r : ℤ) - 1) = (r : ℤ) * ((r : ℤ) + 1) := by
            unfold jExp; nlinarith [two_mul_div_two_mul_pred (-(r : ℤ) - 1)]
          have hsgn : zSignPow (-1 : ℤ) (-(r : ℤ) - 1) = -zSignPow (-1 : ℤ) (r : ℤ) := by
            rw [show -(r : ℤ) - 1 = -(r : ℤ) + (-1) by ring, zSignPow_add (by norm_num),
              zSignPow_neg, zSignPow_neg, zSignPow_one, zC_neg, zC_one]; ring
          have hinv : invOneSub 1 (1 + 2 * (-(r : ℤ) - 1)) =
              -qPow (2 * (r : ℤ) + 1) * invOneSub 1 (2 * (r : ℤ) + 1) := by
            have h := invOneSub_neg_arg h1 (2 * (r : ℤ) + 1)
            rw [show -(2 * (r : ℤ) + 1) = 1 + 2 * (-(r : ℤ) - 1) by ring, zC_one] at h
            simpa using h
          rw [hj, hsgn, hinv,
            show -zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
                (-qPow (2 * (r : ℤ) + 1) * invOneSub 1 (2 * (r : ℤ) + 1)) =
              zSignPow (-1) (r : ℤ) * (qPow ((r : ℤ) * ((r : ℤ) + 1)) *
                (qPow (2 * (r : ℤ) + 1) * invOneSub 1 (2 * (r : ℤ) + 1))) by ring,
            mul_assoc (zSignPow (-1) (r : ℤ)), coeff_zSignPow_mul, coeff_zSignPow_mul,
            coeff_qPow_mul, coeff_qPow_mul]
          congr 1
          set e := d - (r : ℤ) * ((r : ℤ) + 1)
          rw [coeff_qPow_mul, coeff_invOneSub_pos h1 (by omega : (0 : ℤ) < 2 * (r : ℤ) + 1),
            HahnSeries.coeff_sum]
          simp only [coeff_qPow, Int.cast_one, ite_self]
          by_cases hcond : 0 ≤ e - (2 * (r : ℤ) + 1) ∧ (2 * (r : ℤ) + 1) ∣ (e - (2 * (r : ℤ) + 1))
          · rw [ite_eq_left hcond]
            rcases hcond with ⟨hnn, ⟨q, hq⟩⟩
            have hq1 : 1 ≤ q + 1 := by nlinarith
            have hq_le : q + 1 ≤ (M : ℤ) := by
              have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
              have : 0 ≤ (r : ℤ) * ((r : ℤ) + 1) := by positivity
              nlinarith
            rw [Finset.sum_eq_single (q + 1).toNat]
            · have hqt : ((q + 1).toNat : ℤ) = q + 1 := Int.toNat_of_nonneg (by omega)
              rw [hqt, ite_eq_left (by linarith)]
            · intro t _ hne
              refine ite_eq_right fun heq ↦ hne ?_
              have : (t : ℤ) = q + 1 := by nlinarith
              omega
            · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
          · rw [ite_eq_right hcond]
            refine Finset.sum_eq_zero fun t ht ↦ ite_eq_right fun heq ↦ hcond ?_
            simp only [Finset.mem_Icc] at ht
            exact ⟨by nlinarith, ⟨(t : ℤ) - 1, by linarith⟩⟩
      rw [hpos_r, hneg_r, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← HahnSeries.coeff_add]; congr 1; ring
    · have hre : zSignPow (-1) r * qPow (jExp 2 2 r) * invOneSub 1 (1 + 2 * r) =
          zSignPow (-1) r * (qPow (jExp 2 2 r) * invOneSub 1 (1 + 2 * r)) := by ring
      rw [hre, coeff_zSignPow_mul, coeff_qPow_mul]
      have h2 := two_mul_div_two_mul_pred r
      have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
      have hje : d < jExp 2 2 r := by
        unfold jExp
        rcases le_or_gt 0 r with h | h
        · have : (d.natAbs : ℤ) + 5 ≤ r := by omega
          nlinarith
        · have : r ≤ -((d.natAbs : ℤ) + 5) := by omega
          nlinarith
      rw [coeff_invOneSub_eq_zero_of_lt_zero h1 (1 + 2 * r) _ (by omega), mul_zero]
  rw [hLHS, hRHS]
  congr 1
  have hL_exp : ∑ m ∈ Finset.range (M + 1), (toLSQ (cNat m) * qPow (m : ℤ)).coeff d =
      (∑ m ∈ Finset.range (M + 1),
        (zSignPow (-1) (m : ℤ) * qPow ((m : ℤ) * ((m : ℤ) + 1))).coeff d) +
      2 * ∑ m ∈ Finset.range (M + 1), ∑ r ∈ Finset.range m,
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * ((m - r : ℕ) : ℤ))).coeff d := by
    have hterm_c : ∀ m : ℕ,
        toLSQ (cNat m) * qPow (m : ℤ) =
        zSignPow (-1) (m : ℤ) * qPow ((m : ℤ) * ((m : ℤ) + 1)) +
        2 * ∑ r ∈ Finset.range m,
          zSignPow (-1) (r : ℤ) *
            qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * ((m - r : ℕ) : ℤ)) := by
      intro m
      rw [cNat_eq_sum m, map_add, map_mul, map_mul, map_ofNat, map_sum, add_mul,
        toLSQ_neg_one_pow, toLSQ_X_pow, mul_assoc (zSignPow (-1) (m : ℤ)), qPow_mul_qPow,
        show ((m * m : ℕ) : ℤ) + (m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) by push_cast; ring,
        mul_assoc (2 : LSQ), Finset.sum_mul]
      congr 2
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < m := Finset.mem_range.mp hr
      rw [map_mul, toLSQ_neg_one_pow, toLSQ_X_pow, mul_assoc, qPow_mul_qPow]
      congr 2
      zify [le_of_lt hrlt]; ring
    have hstep : ∀ m : ℕ, (toLSQ (cNat m) * qPow (m : ℤ)).coeff d =
        (zSignPow (-1) (m : ℤ) * qPow ((m : ℤ) * ((m : ℤ) + 1))).coeff d +
        2 * ∑ r ∈ Finset.range m,
          (zSignPow (-1) (r : ℤ) *
            qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * ((m - r : ℕ) : ℤ))).coeff d := by
      intro m
      rw [hterm_c m, HahnSeries.coeff_add, ← zC_two_eq, coeff_zC_mul, Int.cast_ofNat,
        HahnSeries.coeff_sum]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hR_exp : ∑ r ∈ Finset.range (M + 1),
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
          (1 + 2 * ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ)))).coeff d =
      (∑ r ∈ Finset.range (M + 1),
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1))).coeff d) +
      2 * ∑ r ∈ Finset.range (M + 1), ∑ t ∈ Finset.Icc 1 M,
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * (t : ℤ))).coeff d := by
    have hdist : ∀ r : ℕ,
        zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
          (1 + 2 * ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ))) =
        zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) +
        2 * ∑ t ∈ Finset.Icc 1 M,
          zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * (t : ℤ)) := by
      intro r
      rw [mul_add, mul_one, mul_left_comm _ (2 : LSQ), Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mul_assoc, qPow_mul_qPow]
    have hstep : ∀ r : ℕ,
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1)) *
          (1 + 2 * ∑ t ∈ Finset.Icc 1 M, qPow ((2 * (r : ℤ) + 1) * (t : ℤ)))).coeff d =
        (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1))).coeff d +
        2 * ∑ t ∈ Finset.Icc 1 M,
          (zSignPow (-1) (r : ℤ) * qPow ((r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * (t : ℤ))).coeff d := by
      intro r
      rw [hdist r, HahnSeries.coeff_add, ← zC_two_eq, coeff_zC_mul, Int.cast_ofNat,
        HahnSeries.coeff_sum]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hL_exp, hR_exp]
  congr 2
  rw [← Finset.sum_sigma (Finset.range (M + 1)) (fun m ↦ Finset.range m)
      (fun x ↦ (zSignPow (-1) (x.2 : ℤ) *
        qPow ((x.2 : ℤ) * ((x.2 : ℤ) + 1) + (2 * (x.2 : ℤ) + 1) * ((x.1 - x.2 : ℕ) : ℤ))).coeff d),
    ← Finset.sum_sigma (Finset.range (M + 1)) (fun _ ↦ Finset.Icc 1 M)
      (fun y ↦ (zSignPow (-1) (y.1 : ℤ) *
        qPow ((y.1 : ℤ) * ((y.1 : ℤ) + 1) + (2 * (y.1 : ℤ) + 1) * (y.2 : ℤ))).coeff d)]
  have hbij : ∑ x ∈ (Finset.range (M + 1)).sigma (fun m ↦ Finset.range m),
        (zSignPow (-1) (x.2 : ℤ) *
          qPow ((x.2 : ℤ) * ((x.2 : ℤ) + 1) + (2 * (x.2 : ℤ) + 1) * ((x.1 - x.2 : ℕ) : ℤ))).coeff d =
      ∑ y ∈ ((Finset.range (M + 1)).sigma (fun _ ↦ Finset.Icc 1 M)).filter (fun y ↦ y.1 + y.2 ≤ M),
        (zSignPow (-1) (y.1 : ℤ) *
          qPow ((y.1 : ℤ) * ((y.1 : ℤ) + 1) + (2 * (y.1 : ℤ) + 1) * (y.2 : ℤ))).coeff d := by
    refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨m, r⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      omega
    · intro ⟨m1, r1⟩ h1' ⟨m2, r2⟩ h2' heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h1' h2'
      have hr_eq : r1 = r2 := by simpa using congrArg Sigma.fst heq
      have hd_eq : m1 - r1 = m2 - r2 := by simpa using congrArg Sigma.snd heq
      have hm_eq : m1 = m2 := by omega
      subst hr_eq; subst hm_eq; rfl
    · intro ⟨r, t⟩ hy
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy
      refine ⟨⟨r + t, r⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp
    · intro ⟨m, r⟩ _; rfl
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ ?_
  rcases y with ⟨r, t⟩
  dsimp only
  simp only [Finset.mem_filter] at hnot
  have hgt : M < r + t := by
    by_contra hle
    exact hnot ⟨hy, by omega⟩
  rw [coeff_zSignPow_mul, coeff_qPow]
  have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy
  have hge : d < (r : ℤ) * ((r : ℤ) + 1) + (2 * (r : ℤ) + 1) * (t : ℤ) := by nlinarith
  rw [ite_eq_right (ne_of_gt hge), mul_zero]

/-- At `z = q`, `∑_k J1b k q^k = 2 q² (q; q)_∞ K(q, q²)`. -/
theorem lsSum_J1b_eval_pos :
    lsSum (fun k : ℤ ↦ J1b k * zSignPow 1 k * qPow k) (isSummableLS_J1b_eval 1) =
      2 * qPow 2 * toLSQ (eulerProd ℤ) *
        kroneckerSum (by norm_num : (1 : ℤ) ^ 2 = 1) 1 2 (by omega) := by
  rw [lsSum_J1b_eval_eq_prod (by norm_num : (1 : ℤ) ^ 2 = 1), lsSum_cInt_eval_pos]
  have hj1 : jTheta 1 1 3 (by omega) = toLSQ (eulerProd ℤ) := by
    simpa [eulerProdPow_one] using jTheta_euler (k := 1) (by decide)
  rw [hj1]; ring

end LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof
