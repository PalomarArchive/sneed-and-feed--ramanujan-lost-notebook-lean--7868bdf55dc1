/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG
public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra
public import LostNotebook.MockTheta.SixthOrder.Phi6Appell
public import LostNotebook.MockTheta.SixthOrder.Psi6Appell

/-!
# Appell–Lerch Change-of-`z` Theorem at `x = 1` and Bridges to `φ₆` / `ψ₆`

Extends `Core.HickersonG.appellM_change_z` to the boundary parameter `sx = 1, ax = 0`
(`appellM_change_z_ax0`) by evaluating `cH 1 0 Q 0 * e₀₀ + cH 1 0 Q 1 * e₁₀ = -(q^Q; q^Q)_∞^3`
via `cHRow_zero_eq_tailJ` + `eulerProdPow_cube_eq_jacobiCube`, and connects the proved
Lost Notebook p. 4 Appell–Lerch identities `LN_p004_mt6_01` and `LN_p004_mt6_03` directly to
`Core.HickersonG.appellM`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook.Core.HickersonG

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

section AppellChangeZAx0

private lemma jExp_zero_nonneg {Q : ℤ} (hQ : 0 < Q) (m : ℤ) : 0 ≤ jExp Q 0 m := by
  unfold jExp
  have h2 := two_mul_div_two_mul_pred m
  have : 0 ≤ m * (m - 1) := by rcases le_or_gt m 0 with h | h <;> nlinarith
  have : 0 ≤ m * (m - 1) / 2 := by omega
  nlinarith

private lemma coeff_lsSum_eq_zero_of_forall {f : ℤ → LSQ} (hf : IsSummableLS f) {d : ℤ}
    (h0 : ∀ n, (f n).coeff d = 0) : (lsSum f hf).coeff d = 0 := by
  rw [coeff_lsSum_eq_Icc hf (M := 0) (fun n _ ↦ h0 n)]
  simp [h0 0]

private lemma coeff_neg_tailJ_eq_zero_of_forall {Q : ℤ} (hQ : 0 < Q) {n d : ℤ}
    (h0 : ∀ m : ℤ, (if n ≤ 0 then m ≤ n - 1 else n ≤ m) →
      (zSignPow (-1) m * qPow (jExp Q 0 m)).coeff d = 0) :
    (-tailJ Q hQ n).coeff d = 0 := by
  rw [HahnSeries.coeff_neg]
  by_cases hn0 : n ≤ 0
  · rw [show (tailJ Q hQ n).coeff d = 0 from coeff_lsSum_eq_zero_of_forall (isSummableLS_tailJ Q hQ n) fun m ↦ by
      split_ifs with hm
      · exact h0 m (by simpa [hn0] using hm)
      · simp, neg_zero]
  · rw [tailJ_eq_neg_upper Q hQ n, HahnSeries.coeff_neg, neg_neg]
    exact coeff_lsSum_eq_zero_of_forall (isSummableLS_upperJ Q hQ n) fun m ↦ by
      split_ifs with hm
      · exact h0 m (by simpa [hn0] using hm)
      · simp

lemma isSummableLS_neg_tailJ (Q : ℤ) (hQ : 0 < Q) :
    IsSummableLS (fun n : ℤ ↦ -tailJ Q hQ n) := by
  obtain ⟨_, C, hBC⟩ := quad_exp_ge_linear_jExp' hQ 0
  refine ⟨⟨0, fun n d hd ↦ coeff_neg_tailJ_eq_zero_of_forall hQ fun m _ ↦
      coeff_zSignPow_qPow_zero' (-1) m _ d (by have := jExp_zero_nonneg hQ m; omega)⟩,
    fun d ↦ ⟨d.natAbs + C + 2, fun n hn ↦ coeff_neg_tailJ_eq_zero_of_forall hQ fun m hm ↦ ?_⟩⟩
  have : (d.natAbs : ℤ) + C + 2 < m.natAbs := by split_ifs at hm <;> omega
  exact coeff_zSignPow_qPow_zero' (-1) m _ d (by have := (hBC m).2 d (by omega); omega)

/-- `∑_{n ∈ ℤ} (-tailJ Q n) = -(q^Q; q^Q)_∞^3` via `eulerProdPow_cube_eq_jacobiCube`. -/
lemma lsSum_neg_tailJ_eq_neg_eulerProd_cube (Q : ℤ) (hQ : 0 < Q) :
    lsSum (fun n : ℤ ↦ -tailJ Q hQ n) (isSummableLS_neg_tailJ Q hQ) =
      -((toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3) := by
  rw [eulerProdPow_cube_eq_jacobiCube hQ]
  have hsum_neg := isSummableLS_neg (isSummableLS_jacobiCube Q hQ)
  rw [← lsSum_neg (isSummableLS_jacobiCube Q hQ)]
  ext d
  obtain ⟨_, C, hBC⟩ := quad_exp_ge_linear_jExp' hQ 0
  set M : ℕ := d.natAbs + C + 2
  have hbig : ∀ m : ℤ, M < m.natAbs → (zSignPow (-1) m * qPow (jExp Q 0 m)).coeff d = 0 := fun m hm ↦
    coeff_zSignPow_qPow_zero' (-1) m _ d (by have := (hBC m).2 d (by omega); omega)
  have hL : (lsSum (fun n : ℤ ↦ -tailJ Q hQ n) (isSummableLS_neg_tailJ Q hQ)).coeff d =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (-tailJ Q hQ n).coeff d :=
    coeff_lsSum_eq_Icc (isSummableLS_neg_tailJ Q hQ) (M := M) fun n hn ↦
      coeff_neg_tailJ_eq_zero_of_forall hQ fun m hm ↦ hbig m (by split_ifs at hm <;> omega)
  have hterm : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (-tailJ Q hQ n).coeff d =
      ∑ u ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if n ≤ 0 then (if u ≤ n - 1 then -(zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d else 0)
        else (if n ≤ u then (zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d else 0) := fun n _ ↦ by
    rw [HahnSeries.coeff_neg]
    by_cases hn0 : n ≤ 0
    · simp only [hn0, ↓reduceIte]; unfold tailJ
      rw [coeff_lsSum_eq_Icc (isSummableLS_tailJ Q hQ n) (M := M) (fun u hu ↦ by split_ifs; exact hbig u hu; simp),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
    · simp only [hn0, ↓reduceIte]
      rw [tailJ_eq_neg_upper Q hQ n, HahnSeries.coeff_neg, neg_neg,
        coeff_lsSum_eq_Icc (isSummableLS_upperJ Q hQ n) (M := M) (fun u hu ↦ by split_ifs; exact hbig u hu; simp)]
      exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
  rw [hL, Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ u ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if n ≤ 0 then (if u ≤ n - 1 then -(zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d else 0)
        else (if n ≤ u then (zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d else 0)) =
      (u : ℚ) * (zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d := fun u hu ↦ by
    simp only [Finset.mem_Icc] at hu
    set a : ℚ := (zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d
    by_cases hu0 : u ≤ 0
    · have hfil : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if n ≤ 0 then (if u ≤ n - 1 then -a else 0) else (if n ≤ u then a else 0)) =
          ∑ n ∈ Finset.Icc (u + 1) 0, (-a) := by
        refine (Finset.sum_subset (s₁ := Finset.Icc (u + 1) 0) (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega) ?_).symm.trans ?_
        · intro n _ hnot; simp only [Finset.mem_Icc] at hnot
          split_ifs with h1 h2 h3
          · exfalso; exact hnot ⟨by omega, h1⟩
          · rfl
          · omega
          · rfl
        · exact Finset.sum_congr rfl fun n hn ↦ by
            simp only [Finset.mem_Icc] at hn; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      rw [hfil, Finset.sum_const, Int.card_Icc, show (0 : ℤ) + 1 - (u + 1) = -u by ring, nsmul_eq_mul]
      have h2 : (((-u).toNat : ℤ) : ℚ) = ((-u : ℤ) : ℚ) := congrArg Int.cast (Int.toNat_of_nonneg (by omega))
      simp only [Int.cast_natCast, Int.cast_neg] at h2; rw [h2]; ring
    · have hfil : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if n ≤ 0 then (if u ≤ n - 1 then -a else 0) else (if n ≤ u then a else 0)) =
          ∑ n ∈ Finset.Icc 1 u, a := by
        refine (Finset.sum_subset (s₁ := Finset.Icc 1 u) (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega) ?_).symm.trans ?_
        · intro n _ hnot; simp only [Finset.mem_Icc] at hnot
          split_ifs with h1 h2 h3
          · omega
          · rfl
          · exfalso; exact hnot ⟨by omega, h3⟩
          · rfl
        · exact Finset.sum_congr rfl fun n hn ↦ by
            simp only [Finset.mem_Icc] at hn; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hfil, Finset.sum_const, Int.card_Icc, show u + 1 - 1 = u by ring, nsmul_eq_mul]
      have h2 : ((u.toNat : ℤ) : ℚ) = (u : ℚ) := congrArg Int.cast (Int.toNat_of_nonneg (by omega))
      simp only [Int.cast_natCast] at h2; rw [h2]
  rw [Finset.sum_congr rfl hinner]
  have hj0_d : (∑ u ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d) = 0 := by
    have h := congrArg (fun f : LSQ ↦ f.coeff d) (jTheta_zero_one hQ)
    rw [HahnSeries.coeff_zero] at h; rw [← h]; unfold jTheta
    exact (coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 0 hQ) (M := M) hbig).symm
  have hR : (lsSum (fun u : ℤ ↦ -(zSignPow (-1) u * zC (1 - u) * qPow (jExp Q 0 u))) hsum_neg).coeff d =
      ∑ u ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        -((1 - (u : ℚ)) * (zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d) := by
    rw [coeff_lsSum_eq_Icc hsum_neg (M := M) fun u hu ↦ by
      rw [HahnSeries.coeff_neg, show zSignPow (-1) u * zC (1 - u) * qPow (jExp Q 0 u) =
        zC (1 - u) * (zSignPow (-1) u * qPow (jExp Q 0 u)) by ring, coeff_zC_mul, hbig u hu, mul_zero, neg_zero]]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [HahnSeries.coeff_neg, show zSignPow (-1) u * zC (1 - u) * qPow (jExp Q 0 u) =
        zC (1 - u) * (zSignPow (-1) u * qPow (jExp Q 0 u)) by ring, coeff_zC_mul]
      simp only [Int.cast_sub, Int.cast_one]
  rw [hR]
  have hdiff : (∑ u ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (u : ℚ) * (zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d) -
      (∑ u ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), -((1 - (u : ℚ)) * (zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d)) =
      ∑ u ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (zSignPow (-1) u * qPow (jExp Q 0 u)).coeff d := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by ring
  linarith [hdiff, hj0_d]

/-- At `sx = 1, ax = 0, sz = 1, az = 0`, the `r' ≠ 0` part of `∑_n cH(1, 0, Q, n)` vanishes
because it equals `jTheta 1 0 Q * M_{r ≠ 1} = 0`. -/
private lemma lsSum_cH_sub_cHRow_zero_ax0 (Q : ℤ) (hQ : 0 < Q)
    (hsum : IsSummableLS (fun n : ℤ ↦ cH 1 0 Q hQ n - cHRow 1 0 Q hQ n 0)) :
    lsSum (fun n : ℤ ↦ cH 1 0 Q hQ n - cHRow 1 0 Q hQ n 0) hsum = 0 := by
  obtain ⟨Bm, Cm, hBm⟩ := quad_exp_ge_linear_jExp' hQ 0
  have hsum_Mne : IsSummableLS (fun r : ℤ ↦
      if r = 1 then (0 : LSQ)
      else zSignPow (-1) r * qPow (jExp Q 0 r) * invOneSub 1 (Q * (r - 1))) :=
    ⟨⟨Bm, fun r d hd ↦ by
        split_ifs
        · simp
        · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
            coeff_invOneSub_eq_zero_of_lt_zero (by norm_num) _ _ (by have := (hBm r).1; omega), mul_zero]⟩,
      fun d ↦ ⟨d.natAbs + Cm + 1, fun r hr ↦ by
        split_ifs
        · simp
        · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
            coeff_invOneSub_eq_zero_of_lt_zero (by norm_num) _ _ (by have := (hBm r).2 d (by omega); omega), mul_zero]⟩⟩
  suffices hEq : jTheta 1 0 Q hQ * lsSum _ hsum_Mne = lsSum (fun n : ℤ ↦ cH 1 0 Q hQ n - cHRow 1 0 Q hQ n 0) hsum by
    rw [← hEq, jTheta_zero_one hQ, zero_mul]
  ext d
  have hlowJ : ∀ e < 0, (jTheta 1 0 Q hQ).coeff e = 0 := fun e he ↦
    coeff_lsSum_eq_zero_of_forall (isSummableLS_jTheta 1 0 hQ) fun m ↦
      coeff_zSignPow_qPow_zero' (-1) m _ e (by have := jExp_zero_nonneg hQ m; omega)
  have hlowM : ∀ e < Bm, (lsSum _ hsum_Mne).coeff e = 0 := fun e he ↦
    coeff_lsSum_eq_zero_of_forall hsum_Mne fun r ↦ by
      split_ifs
      · simp
      · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
          coeff_invOneSub_eq_zero_of_lt_zero (by norm_num) _ _ (by have := (hBm r).1; omega), mul_zero]
  obtain ⟨Ln, hLn⟩ := hsum.2 d
  set M : ℕ := max (d.natAbs + Bm.natAbs + Cm + 3) (Ln + 2)
  set N : ℕ := 3 * M + 2
  let T : ℤ → ℤ → ℤ → ℚ := fun m r' k ↦
    if 1 ≤ r' ∧ 0 ≤ k then
      (zSignPow (-1) m * zSignPow (-1) (r' + 1) * qPow (jExp Q 0 m + jExp Q 0 (r' + 1) + Q * r' * k)).coeff d
    else if r' < 0 ∧ k < 0 then
      -(zSignPow (-1) m * zSignPow (-1) (r' + 1) * qPow (jExp Q 0 m + jExp Q 0 (r' + 1) + Q * r' * k)).coeff d
    else 0
  have hLHS_eq : (jTheta 1 0 Q hQ * lsSum _ hsum_Mne).coeff d =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T m r' k := by
    rw [coeff_mul_eq_sum_Icc _ _ hlowJ hlowM d]
    have hJ_e : ∀ e ∈ Finset.Icc (0 : ℤ) (d - Bm), (jTheta 1 0 Q hQ).coeff e =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (zSignPow (-1) m * qPow (jExp Q 0 m)).coeff e := fun e he ↦ by
      simp only [Finset.mem_Icc] at he
      exact coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 0 hQ) (M := M) fun m hm ↦
        coeff_zSignPow_qPow_zero' (-1) m _ e (by have := (hBm m).2 e (by omega); omega)
    have hM_e : ∀ e ∈ Finset.Icc (0 : ℤ) (d - Bm), (lsSum _ hsum_Mne).coeff (d - e) =
        ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if 1 ≤ r' ∧ 0 ≤ k then
            (zSignPow (-1) (r' + 1) * qPow (jExp Q 0 (r' + 1) + Q * r' * k)).coeff (d - e)
          else if r' < 0 ∧ k < 0 then
            -(zSignPow (-1) (r' + 1) * qPow (jExp Q 0 (r' + 1) + Q * r' * k)).coeff (d - e)
          else 0 := fun e he ↦ by
      simp only [Finset.mem_Icc] at he
      rw [← lsSum_shift hsum_Mne 1,
        coeff_lsSum_eq_Icc (isSummableLS_shift hsum_Mne 1) (M := M) fun r' hr' ↦ by
          split_ifs
          · simp
          · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
              coeff_invOneSub_eq_zero_of_lt_zero (by norm_num) _ _ (by
                have := (hBm (r' + 1)).2 (d - e) (by omega); omega), mul_zero]]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      by_cases hr'z : r' = 0
      · subst hr'z; rw [ite_eq_left (by omega : (0 : ℤ) + 1 = 1), HahnSeries.coeff_zero]
        exact (Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> [omega; omega; rfl]).symm
      · rw [ite_eq_right (by omega : r' + 1 ≠ 1), show Q * (r' + 1 - 1) = Q * r' by ring]
        by_cases hr'1 : 1 ≤ r'
        · have har_pos : 0 < Q * r' := by nlinarith
          rw [invOneSub_pos (by norm_num) har_pos, ← lsSum_mul_left,
            coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_geom_pos 1 har_pos)) (M := M) fun k hk ↦ by
              split_ifs with hk0
              · rw [zSignPow_one_base, one_mul, mul_assoc, qPow_mul_qPow,
                  coeff_zSignPow_qPow_zero' (-1) _ _ (d - e) (by
                    have hge : k ≤ Q * r' * k := by nlinarith
                    have hB := (hBm (r' + 1)).1; omega)]
              · simp]
          exact Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk0 : 0 ≤ k
            · rw [ite_eq_left hk0, ite_eq_left ⟨hr'1, hk0⟩, zSignPow_one_base, one_mul, mul_assoc, qPow_mul_qPow]
            · simp [hk0, show ¬ (r' < 0 ∧ k < 0) by omega]
        · have hr'le : r' ≤ -1 := by omega
          have har_neg : Q * r' < 0 := by nlinarith
          rw [invOneSub_neg (by norm_num) har_neg, ← lsSum_mul_left,
            coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_geom_neg 1 har_neg)) (M := M) fun k hk ↦ by
              split_ifs with hk0
              · rw [zSignPow_one_base, one_mul, mul_neg, HahnSeries.coeff_neg, mul_assoc, qPow_mul_qPow,
                  coeff_zSignPow_qPow_zero' (-1) _ _ (d - e) (by
                    have hge : -k ≤ Q * r' * k := by nlinarith
                    have hB := (hBm (r' + 1)).1; omega), neg_zero]
              · simp]
          exact Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk0 : k < 0
            · rw [ite_eq_left hk0, ite_eq_right (by omega), ite_eq_left ⟨by omega, hk0⟩,
                zSignPow_one_base, one_mul, mul_neg, HahnSeries.coeff_neg, mul_assoc, qPow_mul_qPow]
            · simp [hk0, show ¬ (1 ≤ r' ∧ 0 ≤ k) by omega]
    rw [Finset.sum_congr rfl fun e he ↦ by rw [hJ_e e he, hM_e e he]]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm_eq : ∀ (sg : ℚ), ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)) →
        (∑ e ∈ Finset.Icc (0 : ℤ) (d - Bm),
          (zSignPow (-1) m * qPow (jExp Q 0 m)).coeff e *
          (sg * (zSignPow (-1) (r' + 1) * qPow (jExp Q 0 (r' + 1) + Q * r' * k)).coeff (d - e))) =
        sg * (zSignPow (-1) m * zSignPow (-1) (r' + 1) *
          qPow (jExp Q 0 m + jExp Q 0 (r' + 1) + Q * r' * k)).coeff d := fun sg hrk ↦ by
      by_cases hmem : jExp Q 0 m ∈ Finset.Icc (0 : ℤ) (d - Bm)
      · rw [Finset.sum_eq_single (jExp Q 0 m)]
        · rw [coeff_zSignPow_mul, coeff_qPow, ite_eq_left rfl, mul_one, coeff_zSignPow_mul, coeff_qPow,
            show zSignPow (-1) m * zSignPow (-1) (r' + 1) * qPow (jExp Q 0 m + jExp Q 0 (r' + 1) + Q * r' * k) =
              zSignPow (-1) m * (zSignPow (-1) (r' + 1) * qPow (jExp Q 0 m + jExp Q 0 (r' + 1) + Q * r' * k)) by ring,
            coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow]
          by_cases heq : jExp Q 0 (r' + 1) + Q * r' * k = d - jExp Q 0 m
          · rw [ite_eq_left heq, ite_eq_left (show jExp Q 0 m + jExp Q 0 (r' + 1) + Q * r' * k = d by omega)]; ring
          · rw [ite_eq_right heq, ite_eq_right (show jExp Q 0 m + jExp Q 0 (r' + 1) + Q * r' * k ≠ d by omega)]; ring
        · intro e _ hne; rw [coeff_zSignPow_qPow_zero' (-1) m _ e hne.symm, zero_mul]
        · intro hnot; exact (hnot hmem).elim
      · have hgt : d - Bm < jExp Q 0 m := by simp only [Finset.mem_Icc] at hmem; have := jExp_zero_nonneg hQ m; omega
        rw [Finset.sum_eq_zero fun e he ↦ by
          simp only [Finset.mem_Icc] at he
          rw [coeff_zSignPow_qPow_zero' (-1) m _ e (by omega), zero_mul]]
        have hB := (hBm (r' + 1)).1
        have hnn2 : 0 ≤ Q * r' * k := by
          rcases hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact mul_nonneg (mul_nonneg (by omega) (by omega)) h2
          · have : Q * r' ≤ 0 := by nlinarith
            nlinarith
        rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_qPow_zero' (-1) _ _ d (by omega), mul_zero, mul_zero]
    dsimp only [T]
    split_ifs with h1 h2
    · simpa only [one_mul] using hterm_eq 1 (Or.inl h1)
    · simpa only [neg_one_mul] using hterm_eq (-1) (Or.inr h2)
    · simp
  have hRHS_eq : (lsSum (fun n : ℤ ↦ cH 1 0 Q hQ n - cHRow 1 0 Q hQ n 0) hsum).coeff d =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T (n - 1 - r' - k) r' k := by
    rw [coeff_lsSum_eq_Icc hsum (M := N) (fun n hn ↦ hLn n (by omega))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hterm_rk_zero : ∀ r' k : ℤ, ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)) →
        (M < r'.natAbs ∨ M < k.natAbs) →
        (zSignPow (-1) (n - 1 - k) * zSignPow 1 (n - 1 - r') * qPow (cHExp Q 0 n r' k)).coeff d = 0 := by
      intro r' k hrk hbig
      rw [zSignPow_one_base, mul_one]
      refine coeff_zSignPow_qPow_zero' (-1) _ _ d fun heq ↦ ?_
      have heq' : jExp Q 0 (n - 1 - r' - k) + jExp Q 0 (r' + 1) + Q * r' * k = d := by
        have := @cHExp_eq_appell Q 0 0 n r' k; simp only [zero_mul, add_zero, zero_add] at this; omega
      have hnn1 := jExp_zero_nonneg hQ (n - 1 - r' - k)
      have hB := (hBm (r' + 1)).1
      have hnn3 : (k.natAbs : ℤ) ≤ Q * r' * k := by
        rcases hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hQr : 1 ≤ Q * r' := by nlinarith
          have hk : (k.natAbs : ℤ) = k := by omega
          nlinarith
        · have hQr : Q * r' ≤ -1 := by nlinarith
          have hk : (k.natAbs : ℤ) = -k := by omega
          nlinarith
      rcases hbig with hr_big | hk_big
      · have := (hBm (r' + 1)).2 d (by omega); omega
      · omega
    have hcH_sub : (cH 1 0 Q hQ n - cHRow 1 0 Q hQ n 0).coeff d =
        ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if r' = 0 then 0 else (cHRow 1 0 Q hQ n r').coeff d := by
      rw [HahnSeries.coeff_sub]; unfold cH
      rw [coeff_lsSum_eq_Icc (isSummableLS_cH 1 0 Q hQ n) (M := M) fun r' hr' ↦
        coeff_lsSum_eq_zero_of_forall (isSummableLS_cHRow hQ 1 0 n r') fun k ↦ by
          split_ifs with h1 h2 h3
          · rw [HahnSeries.coeff_neg, hterm_rk_zero r' k (Or.inl ⟨by omega, h2⟩) (Or.inl hr'), neg_zero]
          · simp
          · exact hterm_rk_zero r' k (Or.inr ⟨by omega, h3⟩) (Or.inl hr')
          · simp]
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by simp only [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem, ite_eq_left rfl,
        zero_add, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun r' hr' ↦ (ite_eq_right (Finset.mem_erase.mp hr').1).symm
    rw [hcH_sub]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    by_cases hr'0 : r' = 0
    · subst hr'0; rw [ite_eq_left rfl]
      exact (Finset.sum_eq_zero fun k _ ↦ by dsimp only [T]; split_ifs <;> [omega; omega; rfl]).symm
    · rw [ite_eq_right hr'0]; unfold cHRow
      rw [coeff_lsSum_eq_Icc (isSummableLS_cHRow hQ 1 0 n r') (M := M) fun k hk ↦ by
        split_ifs with h1 h2 h3
        · rw [HahnSeries.coeff_neg, hterm_rk_zero r' k (Or.inl ⟨by omega, h2⟩) (Or.inr hk), neg_zero]
        · simp
        · exact hterm_rk_zero r' k (Or.inr ⟨by omega, h3⟩) (Or.inr hk)
        · simp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [T]
      have hsign : -(zSignPow (-1) (n - 1 - k)) = zSignPow (-1) (n - 1 - r' - k) * zSignPow (-1) (r' + 1) := by
        rw [← zSignPow_add (by norm_num : (-1 : ℤ) ^ 2 = 1),
          show (n - 1 - r' - k) + (r' + 1) = (n - 1 - k) + 1 by ring,
          zSignPow_add (by norm_num), zSignPow_one, zC_neg, zC_one]; ring
      have hexp : cHExp Q 0 n r' k = jExp Q 0 (n - 1 - r' - k) + jExp Q 0 (r' + 1) + Q * r' * k := by
        simpa only [zero_mul, add_zero, zero_add] using @cHExp_eq_appell Q 0 0 n r' k
      by_cases h1 : 0 ≤ r'
      · by_cases h2 : 0 ≤ k
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨by omega, h2⟩, zSignPow_one_base, mul_one, ← neg_mul, hsign, hexp]
        · simp [h1, h2, show ¬ (r' < 0 ∧ k < 0) by omega]
      · by_cases h3 : k < 0
        · rw [ite_eq_right h1, ite_eq_left h3, ite_eq_right (by omega), ite_eq_left ⟨by omega, h3⟩,
            zSignPow_one_base, mul_one, ← HahnSeries.coeff_neg, ← hsign, hexp]; congr 1; ring
        · simp [h1, h3, show ¬ (1 ≤ r' ∧ 0 ≤ k) by omega]
  rw [hLHS_eq, hRHS_eq]
  let S₁ := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
  let S₂ := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
  let φ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun p ↦ (p.1 + 1 + p.2.1 + p.2.2, p.2.1, p.2.2)
  have hsub : S₁.image φ ⊆ S₂ := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [S₁, S₂, φ, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  have hinj : Set.InjOn φ (S₁ : Set (ℤ × ℤ × ℤ)) := fun p₁ _ p₂ _ h ↦ by
    simp only [φ, Prod.mk.injEq] at h; exact Prod.ext (by omega) (Prod.ext h.2.1 h.2.2)
  have h1 : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T m r' k) =
      ∑ q ∈ S₁.image φ, T (q.1 - 1 - q.2.1 - q.2.2) q.2.1 q.2.2 := by
    rw [Finset.sum_image hinj]; simp only [S₁, φ, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [show m + 1 + r' + k - 1 - r' - k = m by ring]
  rw [h1, show (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T (n - 1 - r' - k) r' k) =
      ∑ q ∈ S₂, T (q.1 - 1 - q.2.1 - q.2.2) q.2.1 q.2.2 by simp only [S₂, Finset.sum_product]]
  refine Finset.sum_subset hsub fun ⟨n, r', k⟩ hq hnot ↦ ?_
  simp only [S₂, Finset.mem_product, Finset.mem_Icc] at hq
  dsimp only [T]
  by_cases hcond : (1 ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)
  · have hzero : (zSignPow (-1) (n - 1 - r' - k) * zSignPow (-1) (r' + 1) *
        qPow (jExp Q 0 (n - 1 - r' - k) + jExp Q 0 (r' + 1) + Q * r' * k)).coeff d = 0 := by
      rw [mul_assoc, coeff_zSignPow_mul]
      refine mul_eq_zero_of_right _ (coeff_zSignPow_qPow_zero' (-1) _ _ d fun heq ↦ ?_)
      have hB := (hBm (r' + 1)).1
      have hnn3 : 0 ≤ Q * r' * k := by
        rcases hcond with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact mul_nonneg (mul_nonneg (by omega) (by omega)) h2'
        · have : Q * r' ≤ 0 := by nlinarith
          nlinarith
      have hm_bd : (n - 1 - r' - k).natAbs ≤ M := by
        by_contra hgt; have := (hBm (n - 1 - r' - k)).2 (d - Bm) (by omega); omega
      exact hnot (Finset.mem_image.mpr ⟨(n - 1 - r' - k, r', k),
        by simp only [S₁, Finset.mem_product, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hq.2.1, hq.2.2⟩,
        by simp only [φ, Prod.mk.injEq, and_true]; ring⟩)
    split_ifs <;> simp [hzero]
  · split_ifs with ha hb
    · exact absurd (Or.inl ha) hcond
    · exact absurd (Or.inr hb) hcond
    · rfl

/-- **Master Change-of-`z` Theorem at `x = 1` (`sx = 1, ax = 0`)**:
for ALL `Q > 0` and `(sz₁, az₁), (sz₂, az₂)` with `¬(sz₁ = 1 ∧ Q ∣ az₁)` and `¬(sz₂ = 1 ∧ Q ∣ az₂)`:
`j(z₁; q^Q) j(z₂; q^Q) (j(z₂; q^Q) M(1, Q, z₁) - j(z₁; q^Q) M(1, Q, z₂))`
`= z₂ (q^Q; q^Q)_∞³ j(z₁ / z₂; q^Q) j(z₁ z₂; q^Q)`. -/
theorem appellM_change_z_ax0 {sz₁ sz₂ : ℤ} (hsz₁ : sz₁ ^ 2 = 1) (hsz₂ : sz₂ ^ 2 = 1)
    (az₁ az₂ : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd₁ : ¬ (sz₁ = 1 ∧ Q ∣ az₁))
    (hnd₂ : ¬ (sz₂ = 1 ∧ Q ∣ az₂)) :
    jTheta sz₁ az₁ Q hQ * jTheta sz₂ az₂ Q hQ *
      (jTheta sz₂ az₂ Q hQ * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 0 Q hsz₁ az₁ hQ -
       jTheta sz₁ az₁ Q hQ * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 0 Q hsz₂ az₂ hQ) =
    zC sz₂ * qPow az₂ * (toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3 *
      jTheta (sz₁ * sz₂) (az₁ - az₂) Q hQ * jTheta (sz₁ * sz₂) (az₁ + az₂) Q hQ := by
  have h1sq : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h2Q : 0 < 2 * Q := by omega
  set e₀₀ := jTheta (-1) 0 (2 * Q) h2Q
  set e₁₀ := jTheta (-1) Q (2 * Q) h2Q
  set e₀₁ := jTheta (-1) (2 * az₁) (2 * Q) h2Q
  set e₁₁ := zC sz₁ * qPow az₁ * jTheta (-1) (Q + 2 * az₁) (2 * Q) h2Q
  set e₀₂ := jTheta (-1) (2 * az₂) (2 * Q) h2Q
  set e₁₂ := zC sz₂ * qPow az₂ * jTheta (-1) (Q + 2 * az₂) (2 * Q) h2Q
  have hH₁ := jTheta_mul_appellM_eq_basis h1sq 0 hsz₁ az₁ hQ (by simpa using hnd₁)
  have hH₂ := jTheta_mul_appellM_eq_basis h1sq 0 hsz₂ az₂ hQ (by simpa using hnd₂)
  simp only [one_mul, zero_add, add_zero] at hH₁ hH₂
  have hH₀ : cH 1 0 Q hQ 0 * e₀₀ + cH 1 0 Q hQ 1 * e₁₀ = -((toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3) := by
    have heval := theta_deg2_evalZ_eq_basis h1sq 0 hQ (cH 1 0 Q hQ)
      (fun n ↦ cH_rec h1sq 0 hQ n) 1 0 h1sq (isSummableLS_cH_evalZ h1sq 0 hQ h1sq 0)
    simp only [zSignPow_one_base, mul_one, zero_mul, qPow_zero, zC_one, one_mul, add_zero, mul_zero] at heval
    rw [← heval]
    have hrow0 : ∀ n : ℤ, cHRow 1 0 Q hQ n 0 = -tailJ Q hQ n := fun n ↦ by
      rw [cHRow_zero_eq_tailJ 1 0 Q hQ n, zSignPow_one_base, zero_mul, qPow_zero, mul_one, neg_one_mul]
    have hsum0 : IsSummableLS (fun n : ℤ ↦ cHRow 1 0 Q hQ n 0) := by
      rw [show (fun n : ℤ ↦ cHRow 1 0 Q hQ n 0) = (fun n : ℤ ↦ -tailJ Q hQ n) from funext hrow0]
      exact isSummableLS_neg_tailJ Q hQ
    have hsum_ne := isSummableLS_sub (by simpa [zSignPow_one_base, qPow_zero] using isSummableLS_cH_evalZ h1sq 0 hQ h1sq 0) hsum0
    have hsplit : lsSum (fun n : ℤ ↦ cH 1 0 Q hQ n)
          (by simpa [zSignPow_one_base, qPow_zero] using isSummableLS_cH_evalZ h1sq 0 hQ h1sq 0) =
        lsSum (fun n : ℤ ↦ cH 1 0 Q hQ n - cHRow 1 0 Q hQ n 0) hsum_ne +
        lsSum (fun n : ℤ ↦ cHRow 1 0 Q hQ n 0) hsum0 := by
      rw [← lsSum_add]; exact lsSum_congr _ _ fun n ↦ by ring
    rw [hsplit, lsSum_cH_sub_cHRow_zero_ax0 Q hQ hsum_ne, zero_add,
      lsSum_congr hsum0 (isSummableLS_neg_tailJ Q hQ) hrow0, lsSum_neg_tailJ_eq_neg_eulerProd_cube Q hQ]
  have hG : ∀ (sz : ℤ) (hsz : sz ^ 2 = 1) (az : ℤ),
      jTheta sz az Q hQ * jTheta sz az Q hQ =
        jTheta (-1) (2 * az) (2 * Q) h2Q * e₁₀ -
        (zC sz * qPow az * jTheta (-1) (Q + 2 * az) (2 * Q) h2Q) * e₀₀ := fun sz hsz az ↦ by
    have hsch := schroeter_identity hsz hsz az az hQ
    rw [show sz * sz = 1 by rw [← sq, hsz], sub_self, show Q + az - az = Q by ring,
      show az + az = 2 * az by ring, show Q + az + az = Q + 2 * az by ring] at hsch
    exact hsch
  have hdet := schroeter_det h1sq hsz₂ hsz₁ 0 az₂ az₁ hQ
  simp only [one_mul, zero_add, add_zero, show sz₂ * sz₁ = sz₁ * sz₂ by ring,
    show az₂ + az₁ = az₁ + az₂ by ring] at hdet
  have hG₁ := hG sz₁ hsz₁ az₁; have hG₂ := hG sz₂ hsz₂ az₂
  linear_combination (jTheta sz₂ az₂ Q hQ * jTheta sz₂ az₂ Q hQ) * hH₁ -
    (jTheta sz₁ az₁ Q hQ * jTheta sz₁ az₁ Q hQ) * hH₂ +
    (cH 1 0 Q hQ 0 * e₀₁ + cH 1 0 Q hQ 1 * e₁₁) * hG₂ -
    (cH 1 0 Q hQ 0 * e₀₂ + cH 1 0 Q hQ 1 * e₁₂) * hG₁ +
    (e₀₂ * e₁₁ - e₁₂ * e₀₁) * hH₀ -
    (toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3 * hdet

end AppellChangeZAx0

/-! ### Bridges from `LN_p004_mt6_01` and `LN_p004_mt6_03` to `Core.HickersonG.appellM` -/

section SixthOrderAppellBridges

/-- `toLSQ (fTheta X (X²)) = jTheta (-1) 1 3`. -/
lemma toLSQ_fTheta12_eq_jTheta :
    toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) = jTheta (-1) 1 3 (by omega) := by
  have h := jTheta_neg_one_eq_toLSQ_fTheta (a := 1) (Q := 3) (by decide) (by decide)
  rw [pow_one] at h; exact h.symm

private lemma toLSQ_invOneSub_negOne (k : ℕ) (hk : 0 < k) :
    toLSQ (PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ k) 1) = invOneSub (-1) (k : ℤ) := by
  have hm1sq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hcc : (1 + (X : ℤ⟦X⟧) ^ k).constantCoeff = 1 := by simp [show k ≠ 0 by omega]
  have hmul : (1 + qPow (k : ℤ)) * toLSQ (PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ k) 1) = 1 := by
    rw [show (1 : LSQ) + qPow (k : ℤ) = toLSQ (1 + (X : ℤ⟦X⟧) ^ k) by rw [map_add, map_one, toLSQ_X_pow],
      ← map_mul, mul_invOfUnit_of_eq_one hcc, map_one]
  have hmul2 : invOneSub (-1) (k : ℤ) * (1 + qPow (k : ℤ)) = 1 := by
    simpa [zC_neg, zC_one, neg_one_mul, sub_neg_eq_add] using invOneSub_mul hm1sq (k : ℤ) (by omega)
  linear_combination invOneSub (-1) (k : ℤ) * hmul - toLSQ (PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ k) 1) * hmul2

private lemma two_dvd_mul_3m_add (m c : ℕ) (hc : Even c) : 2 ∣ (m + 1) * (3 * m + c) := by
  obtain ⟨t, rfl⟩ := hc
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨(k + k + 1) * (3 * k + t), by ring⟩
  · exact ⟨(k + 1) * (6 * k + 3 + 2 * t), by ring⟩

private lemma jExp_three_bounds {a : ℤ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (r : ℤ) :
    0 ≤ jExp 3 a r ∧ ∀ k : ℕ, k + 1 < r.natAbs → (k : ℤ) < jExp 3 a r := by
  unfold jExp
  have h1 := two_mul_div_two_mul_pred r
  refine ⟨?_, fun k hr ↦ ?_⟩
  · rcases lt_trichotomy r 0 with h | rfl | h
    · have : r ≤ -1 := by omega
      nlinarith
    · norm_num at h1 ⊢
    · have : 1 ≤ r := by omega
      nlinarith
  · rcases le_or_gt r 0 with h | h
    · have : r ≤ -(k : ℤ) - 2 := by omega
      nlinarith
    · have : (k : ℤ) + 2 ≤ r := by omega
      nlinarith

private lemma Icc_neg_succ (n : ℕ) :
    Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
      insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Bridge from `LN_p004_mt6_01` to `Core.HickersonG.appellM`:
`toLSQ (fTheta X (X²)) * toLSQ (phi6 ℤ) = 2 * appellM (sx := 1) 1 3 (sz := -1) 2`. -/
theorem toLSQ_fTheta12_mul_phi6_eq_appellM :
    toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) * toLSQ (phi6 ℤ) =
      2 * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 1 3 (by norm_num : (-1 : ℤ) ^ 2 = 1) 2 (by omega) := by
  have h01 := LN_p004_mt6_01 ℤ; unfold LN_p004_mt6_01_statement at h01
  rw [← map_mul, h01]
  have h1sq : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1sq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  let f : ℤ → LSQ := fun r ↦ qPow (jExp 3 2 r) * invOneSub (-1) (3 * r)
  have hsum_f : IsSummableLS f := by
    convert isSummableLS_appellM h1sq 1 hm1sq 2 (by omega : (0 : ℤ) < 3) using 1
    funext r; simp only [f, neg_neg, zSignPow_one_base, one_mul]; congr 2; ring
  rw [show appellM h1sq 1 3 hm1sq 2 (by omega) = lsSum f hsum_f from
    lsSum_congr _ _ fun r ↦ by simp only [f, neg_neg, zSignPow_one_base, one_mul]; congr 2; ring]
  have hord : ∀ m d, d < m →
      ((X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) * (1 + X ^ (2 * (m + 1))) *
        PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (3 * (m + 1))) 1).coeff d = 0 := fun m d hd ↦ by
    rw [mul_assoc, mul_comm ((X : ℤ⟦X⟧) ^ _)]
    have e := Nat.mul_div_cancel' (two_dvd_mul_3m_add m 4 ⟨2, rfl⟩)
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hpair : ∀ m : ℕ, f (m + 1 : ℤ) + f (-(m + 1 : ℤ)) =
      toLSQ ((X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) * (1 + X ^ (2 * (m + 1))) *
        PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (3 * (m + 1))) 1) := fun m ↦ by
    dsimp only [f]
    have e : 2 * (((m + 1) * (3 * m + 4) / 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) * (3 * (m : ℤ) + 4) := by
      exact_mod_cast Nat.mul_div_cancel' (two_dvd_mul_3m_add m 4 ⟨2, rfl⟩)
    have hpos_exp : jExp 3 2 ((m + 1 : ℕ) : ℤ) = (((m + 1) * (3 * m + 4) / 2 : ℕ) : ℤ) := by
      unfold jExp; have h1 := two_mul_div_two_mul_pred ((m + 1 : ℕ) : ℤ); push_cast at h1 e ⊢; nlinarith
    have hneg_exp : jExp 3 2 (-((m + 1 : ℕ) : ℤ)) + 3 * ((m + 1 : ℕ) : ℤ) =
        (((m + 1) * (3 * m + 4) / 2 : ℕ) : ℤ) + 2 * ((m + 1 : ℕ) : ℤ) := by
      unfold jExp; have h1 := two_mul_div_two_mul_pred (-((m + 1 : ℕ) : ℤ)); push_cast at h1 e ⊢; nlinarith
    have hinv_neg : invOneSub (-1) (3 * -((m + 1 : ℕ) : ℤ)) =
        qPow (3 * ((m + 1 : ℕ) : ℤ)) * invOneSub (-1) (3 * ((m + 1 : ℕ) : ℤ)) := by
      simpa only [show -(3 * ((m + 1 : ℕ) : ℤ)) = 3 * -((m + 1 : ℕ) : ℤ) by ring, zC_neg, zC_one, neg_neg, one_mul] using
        invOneSub_neg_arg hm1sq (a := 3 * ((m + 1 : ℕ) : ℤ))
    rw [map_mul, map_mul, map_add, map_one, toLSQ_X_pow, toLSQ_X_pow,
      toLSQ_invOneSub_negOne (3 * (m + 1)) (by omega),
      show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      hpos_exp, hinv_neg, ← mul_assoc, qPow_mul_qPow, hneg_exp, qPow_add]
    push_cast; ring
  have hf0 : (2 : LSQ) * f 0 = 1 := by
    dsimp only [f]
    rw [show jExp 3 2 0 = 0 by unfold jExp; decide, mul_zero, qPow_zero, one_mul,
      invOneSub_neg_one_zero, show (2 : LSQ) = HahnSeries.C (2 : ℚ) by rw [← map_ofNat HahnSeries.C 2],
      ← map_mul]; norm_num
  ext d
  by_cases hd : d < 0
  · rw [coeff_toLSQ_neg _ hd, show (2 : LSQ) = zC 2 by rfl, coeff_zC_mul,
      coeff_lsSum_eq_zero_of_forall hsum_f fun r ↦ by
        dsimp only [f]; rw [coeff_qPow_mul]
        exact coeff_invOneSub_eq_zero_of_lt_zero hm1sq _ _ (by have := (jExp_three_bounds (a := 2) (by omega) (by omega) r).1; omega),
      mul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = (k : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have h2z : (2 : LSQ) = zC 2 := rfl
    rw [map_add, map_one, map_mul, map_ofNat, HahnSeries.coeff_add,
      show (2 : LSQ) * toLSQ _ = zC 2 * toLSQ _ by rfl,
      coeff_zC_mul, coeff_toLSQ_ofNat, coeff_psSum_eq_sum hord (Nat.lt_succ_self k),
      map_sum, Int.cast_sum, h2z, coeff_zC_mul,
      coeff_lsSum_eq_Icc hsum_f (M := k + 1) fun r hr ↦ by
        dsimp only [f]; rw [coeff_qPow_mul]
        exact coeff_invOneSub_eq_zero_of_lt_zero hm1sq _ _ (by have := (jExp_three_bounds (a := 2) (by omega) (by omega) r).2 k hr; omega)]
    have hpair_sum : ∑ r ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ), (f r).coeff (k : ℤ) =
        (f 0).coeff (k : ℤ) + ∑ m ∈ Finset.range (k + 1),
          ((f (m + 1 : ℤ)).coeff (k : ℤ) + (f (-(m + 1 : ℤ))).coeff (k : ℤ)) := by
      induction (k + 1) with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih, Icc_neg_succ,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        push_cast; ring
    rw [hpair_sum, mul_add, show ((2 : ℤ) : ℚ) * (f 0).coeff (k : ℤ) = ((2 : LSQ) * f 0).coeff (k : ℤ) by
        rw [h2z, coeff_zC_mul], hf0]
    simp only [Int.cast_ofNat]
    congr 2
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← HahnSeries.coeff_add, hpair m, coeff_toLSQ_ofNat]

/-- Bridge from `LN_p004_mt6_03` to `Core.HickersonG.appellM`:
`toLSQ (fTheta X (X²)) * toLSQ (psi6 ℤ) = appellM (sx := 1) 0 3 (sz := -1) 1`. -/
theorem toLSQ_fTheta12_mul_psi6_eq_appellM :
    toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) * toLSQ (psi6 ℤ) =
      appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 0 3 (by norm_num : (-1 : ℤ) ^ 2 = 1) 1 (by omega) := by
  have h03 := LN_p004_mt6_03 ℤ; unfold LN_p004_mt6_03_statement at h03
  rw [← map_mul, h03]
  have h1sq : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1sq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  let f : ℤ → LSQ := fun r ↦ qPow (jExp 3 1 r) * invOneSub (-1) (3 * r - 2)
  have hsum_f : IsSummableLS f := by
    convert isSummableLS_appellM h1sq 0 hm1sq 1 (by omega : (0 : ℤ) < 3) using 1
    funext r; simp only [f, neg_neg, zSignPow_one_base, one_mul]; congr 2; ring
  rw [show appellM h1sq 0 3 hm1sq 1 (by omega) = lsSum f hsum_f from
    lsSum_congr _ _ fun r ↦ by simp only [f, neg_neg, zSignPow_one_base, one_mul]; congr 2; ring]
  have hord : ∀ n d, d < n →
      ((X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 2) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
        (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 4) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1).coeff d = 0 := fun n d hd ↦ by
    rw [map_add, mul_comm ((X : ℤ⟦X⟧) ^ _), mul_comm ((X : ℤ⟦X⟧) ^ _)]
    have ea := Nat.mul_div_cancel' (two_dvd_mul_3m_add n 2 ⟨1, rfl⟩)
    have eb := Nat.mul_div_cancel' (two_dvd_mul_3m_add n 4 ⟨2, rfl⟩)
    rw [coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith),
      coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith), add_zero]
  have hpair : ∀ n : ℕ, f ((n + 1 : ℕ) : ℤ) + f (-(n : ℤ)) =
      toLSQ ((X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 2) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
        (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 4) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1) := fun n ↦ by
    dsimp only [f]
    have ea : 2 * (((n + 1) * (3 * n + 2) / 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) * (3 * (n : ℤ) + 2) := by
      exact_mod_cast Nat.mul_div_cancel' (two_dvd_mul_3m_add n 2 ⟨1, rfl⟩)
    have eb : 2 * (((n + 1) * (3 * n + 4) / 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) * (3 * (n : ℤ) + 4) := by
      exact_mod_cast Nat.mul_div_cancel' (two_dvd_mul_3m_add n 4 ⟨2, rfl⟩)
    have he_pos : jExp 3 1 ((n + 1 : ℕ) : ℤ) = (((n + 1) * (3 * n + 2) / 2 : ℕ) : ℤ) := by
      unfold jExp; have h1 := two_mul_div_two_mul_pred ((n + 1 : ℕ) : ℤ); push_cast at h1 ea ⊢; nlinarith
    have he_neg : jExp 3 1 (-(n : ℤ)) + ((3 * n + 2 : ℕ) : ℤ) = (((n + 1) * (3 * n + 4) / 2 : ℕ) : ℤ) := by
      unfold jExp; have h1 := two_mul_div_two_mul_pred (-(n : ℤ)); push_cast at h1 eb ⊢; nlinarith
    have hinv_b : invOneSub (-1) (3 * -(n : ℤ) - 2) =
        qPow ((3 * n + 2 : ℕ) : ℤ) * toLSQ (PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (3 * n + 2)) 1) := by
      rw [toLSQ_invOneSub_negOne (3 * n + 2) (by omega)]
      simpa only [zC_neg, zC_one, neg_neg, one_mul, show -((3 * n + 2 : ℕ) : ℤ) = 3 * -(n : ℤ) - 2 by push_cast; ring] using
        invOneSub_neg_arg hm1sq (a := ((3 * n + 2 : ℕ) : ℤ))
    rw [map_add, map_mul, map_mul, toLSQ_X_pow, toLSQ_X_pow, toLSQ_invOneSub_negOne (3 * n + 1) (by omega),
      show ((3 * n + 1 : ℕ) : ℤ) = 3 * ((n + 1 : ℕ) : ℤ) - 2 by push_cast; ring,
      he_pos, hinv_b, ← mul_assoc, qPow_mul_qPow, he_neg]
  ext d
  by_cases hd : d < 0
  · rw [coeff_toLSQ_neg _ hd, coeff_lsSum_eq_zero_of_forall hsum_f fun r ↦ by
      dsimp only [f]; rw [coeff_qPow_mul]
      exact coeff_invOneSub_eq_zero_of_lt_zero hm1sq _ _ (by have := (jExp_three_bounds (a := 1) (by omega) (by omega) r).1; omega)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = (k : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [coeff_toLSQ_ofNat, coeff_psSum_eq_sum hord (Nat.lt_succ_self k), map_sum, Int.cast_sum,
      coeff_lsSum_eq_Icc hsum_f (M := k + 1) fun r hr ↦ by
        dsimp only [f]; rw [coeff_qPow_mul]
        exact coeff_invOneSub_eq_zero_of_lt_zero hm1sq _ _ (by have := (jExp_three_bounds (a := 1) (by omega) (by omega) r).2 k hr; omega)]
    have hpair_sum : ∑ r ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ), (f r).coeff (k : ℤ) =
        (f (-((k + 1 : ℕ) : ℤ))).coeff (k : ℤ) +
        ∑ n ∈ Finset.range (k + 1), ((f ((n + 1 : ℕ) : ℤ)).coeff (k : ℤ) + (f (-(n : ℤ))).coeff (k : ℤ)) := by
      induction (k + 1) with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc, Icc_neg_succ,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]; ring
    have hlast0 : (f (-((k + 1 : ℕ) : ℤ))).coeff (k : ℤ) = 0 := by
      dsimp only [f]; rw [coeff_qPow_mul]
      refine coeff_invOneSub_eq_zero_of_lt_zero hm1sq _ _ (by
        unfold jExp; have h1 := two_mul_div_two_mul_pred (-((k + 1 : ℕ) : ℤ))
        have h : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
        nlinarith)
    rw [hpair_sum, hlast0, zero_add]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← HahnSeries.coeff_add, hpair n, coeff_toLSQ_ofNat]

end SixthOrderAppellBridges

end LostNotebook.MockTheta.SixthOrder
