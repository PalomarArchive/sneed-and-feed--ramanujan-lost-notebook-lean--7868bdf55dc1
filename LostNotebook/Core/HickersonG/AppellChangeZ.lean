/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG.AppellFamily

/-!
# Hickerson–Mortenson Change-of-`z` Theorem for `appellM`

Proves the unconditional degree-2 theta basis expansion `jTheta_mul_appellM_eq_basis`
and Hickerson–Mortenson's cleared-denominator change-of-`z` theorem `appellM_change_z`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.Core.HickersonG

/-- **Core Basis Expansion (Strip Case 1: `0 < ax + az < Q`)**. -/
private lemma jTheta_mul_appellM_eq_basis_strip_pos {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hpos : 0 < ax + az) (hlt : ax + az < Q) :
    jTheta (sx * sz) (ax + az) Q hQ * appellM hsx ax Q hsz az hQ =
      cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * az) (2 * Q) (by omega) +
      cH sx ax Q hQ 1 * (zC sz * qPow az * jTheta (-sx) (Q + ax + 2 * az) (2 * Q) (by omega)) := by
  have hRHS := theta_deg2_evalZ_eq_basis hsx ax hQ (cH sx ax Q hQ) (cH_rec hsx ax hQ) sz az hsz
    (isSummableLS_cH_evalZ hsx ax hQ hsz az)
  rw [← hRHS]
  have hsxz : (sx * sz) ^ 2 = 1 := by
    calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
      _ = 1 := by rw [hsx, hsz, mul_one]
  have hj_nn : ∀ m : ℤ, 0 ≤ jExp Q (ax + az) m := fun m ↦ by
    unfold jExp
    have h2 := two_mul_div_two_mul_pred m
    rcases le_or_gt 0 m with hm | hm
    · have : 0 ≤ m * (m - 1) := by rcases eq_or_lt_of_le hm with rfl | h <;> nlinarith
      have : 0 ≤ m * (m - 1) / 2 := by omega
      nlinarith
    · have : 2 * (-m) ≤ m * (m - 1) := by nlinarith
      have : -m ≤ m * (m - 1) / 2 := by omega
      nlinarith
  ext d
    obtain ⟨Bm, Cm, hBm⟩ := quad_exp_ge_linear_jExp' hQ (ax + az)
    obtain ⟨Br, Cr, hBr⟩ := quad_exp_ge_linear_jExp' hQ az
    have hlowJ : ∀ e < 0, (jTheta (sx * sz) (ax + az) Q hQ).coeff e = 0 := fun e he ↦ by
      unfold jTheta
      rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta _ _ hQ) (M := 0) (fun m _ ↦
        coeff_zSignPow_qPow_zero' _ m _ e (by have := hj_nn m; omega))]
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
      exact coeff_zSignPow_qPow_zero' _ 0 _ e (by have := hj_nn 0; omega)
    have hlowM : ∀ e < Br, (appellM hsx ax Q hsz az hQ).coeff e = 0 := fun e he ↦ by
      unfold appellM
      rw [coeff_lsSum_eq_Icc (isSummableLS_appellM hsx ax hsz az hQ) (M := 0) (fun r _ ↦ by
        rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
          coeff_invOneSub_eq_zero_of_lt_zero hsxz _ _ (by have := (hBr r).1; omega), mul_zero])]
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
      rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
        coeff_invOneSub_eq_zero_of_lt_zero hsxz _ _ (by have := (hBr 0).1; omega), mul_zero]
    obtain ⟨Ln, hLn⟩ := (isSummableLS_cH_evalZ hsx ax hQ hsz az).finCutoff d
    set M : ℕ := d.natAbs + Br.natAbs + Cm + Cr + Ln + 4
    set N : ℕ := 3 * M + 4
    -- Helper: term (m, r', k) with r' = r - 1
    let T : ℤ → ℤ → ℤ → ℚ := fun m r' k ↦
      if 0 ≤ r' ∧ 0 ≤ k then
        (zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
          qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d
      else if r' < 0 ∧ k < 0 then
        -(zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
          qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d
      else 0
    -- Show LHS = ∑_{m, r', k ∈ Icc (-M) M} T m r' k
    have hLHS_eq : (jTheta (sx * sz) (ax + az) Q hQ * appellM hsx ax Q hsz az hQ).coeff d =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T m r' k := by
      rw [coeff_mul_eq_sum_Icc _ _ hlowJ hlowM d]
      have hJ_e : ∀ e ∈ Finset.Icc (0 : ℤ) (d - Br), (jTheta (sx * sz) (ax + az) Q hQ).coeff e =
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (zSignPow (-(sx * sz)) m * qPow (jExp Q (ax + az) m)).coeff e := by
        intro e he; simp only [Finset.mem_Icc] at he
        exact coeff_lsSum_eq_Icc (isSummableLS_jTheta _ _ hQ) (M := M) fun m hm ↦
          coeff_zSignPow_qPow_zero' _ m _ e (by have := (hBm m).2 e (by omega); omega)
      have hM_e : ∀ e ∈ Finset.Icc (0 : ℤ) (d - Br), (appellM hsx ax Q hsz az hQ).coeff (d - e) =
          ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            if 0 ≤ r' ∧ 0 ≤ k then
              (zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
                qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e)
            else if r' < 0 ∧ k < 0 then
              -(zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
                qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e)
            else 0 := by
        intro e he; simp only [Finset.mem_Icc] at he
        unfold appellM
        rw [← lsSum_shift (isSummableLS_appellM hsx ax hsz az hQ) 1]
        rw [coeff_lsSum_eq_Icc (isSummableLS_shift (isSummableLS_appellM hsx ax hsz az hQ) 1) (M := M) fun r' hr' ↦ by
          rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
            coeff_invOneSub_eq_zero_of_lt_zero hsxz _ _ (by
              have : (r' + 1).natAbs ≥ r'.natAbs - 1 := by omega
              have := (hBr (r' + 1)).2 (d - e) (by omega); omega), mul_zero]]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        rw [show ax + az + Q * (r' + 1 - 1) = ax + az + Q * r' by ring]
        by_cases hr'0 : 0 ≤ r'
        · have har_pos : 0 < ax + az + Q * r' := by nlinarith
          rw [invOneSub_pos hsxz har_pos, ← lsSum_mul_left]
          rw [coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_geom_pos (sx * sz) har_pos)) (M := M) fun k hk ↦ by
            split_ifs with hk0
            · rw [show zSignPow (-sz) (r' + 1) * qPow (jExp Q az (r' + 1)) * (zSignPow (sx * sz) k * qPow ((ax + az + Q * r') * k)) =
                  zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k * qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)) by
                    rw [← qPow_mul_qPow]; ring,
                coeff_zSignPow_mul, coeff_zSignPow_qPow_zero' _ k _ (d - e) (by
                  have hge : k ≤ (ax + az + Q * r') * k := by nlinarith
                  have hB := (hBr (r' + 1)).1; omega), mul_zero]
            · simp]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk0 : 0 ≤ k
          · rw [ite_eq_left hk0, ite_eq_left ⟨hr'0, hk0⟩]; congr 1; rw [← qPow_mul_qPow]; ring
          · rw [ite_eq_right hk0, ite_eq_right (by intro h; exact hk0 h.2),
              ite_eq_right (by intro h; omega), mul_zero, HahnSeries.coeff_zero]
        · have har_neg : ax + az + Q * r' < 0 := by nlinarith
          rw [invOneSub_neg hsxz har_neg, ← lsSum_mul_left]
          rw [coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_geom_neg (sx * sz) har_neg)) (M := M) fun k hk ↦ by
            split_ifs with hk0
            · rw [show zSignPow (-sz) (r' + 1) * qPow (jExp Q az (r' + 1)) * -(zSignPow (sx * sz) k * qPow ((ax + az + Q * r') * k)) =
                  -(zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k * qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k))) by
                    rw [← qPow_mul_qPow]; ring,
                HahnSeries.coeff_neg, coeff_zSignPow_mul, coeff_zSignPow_qPow_zero' _ k _ (d - e) (by
                  have hge : -k ≤ (ax + az + Q * r') * k := by nlinarith
                  have hB := (hBr (r' + 1)).1; omega), mul_zero, neg_zero]
            · simp]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk0 : k < 0
          · rw [ite_eq_left hk0, ite_eq_right (by intro h; omega), ite_eq_left ⟨by omega, hk0⟩]
            rw [← HahnSeries.coeff_neg]; congr 1; rw [← qPow_mul_qPow]; ring
          · rw [ite_eq_right hk0, ite_eq_right (by intro h; omega),
              ite_eq_right (by intro h; exact hk0 h.2), mul_zero, HahnSeries.coeff_zero]
      rw [Finset.sum_congr rfl fun e he ↦ by rw [hJ_e e he, hM_e e he]]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm_eq : ∀ (sg : ℚ), ((0 ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)) →
          (∑ e ∈ Finset.Icc (0 : ℤ) (d - Br),
            (zSignPow (-(sx * sz)) m * qPow (jExp Q (ax + az) m)).coeff e *
            (sg * (zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
              qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e))) =
          sg * (zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
            qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d := by
        intro sg hrk
        by_cases hmem : jExp Q (ax + az) m ∈ Finset.Icc (0 : ℤ) (d - Br)
        · rw [Finset.sum_eq_single (jExp Q (ax + az) m)]
          · rw [coeff_zSignPow_mul, coeff_qPow,
              show (if jExp Q (ax + az) m = jExp Q (ax + az) m then (1 : ℚ) else 0) = 1 from ite_eq_left rfl,
              mul_one,
              show zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
                qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
                zSignPow (-(sx * sz)) m * (zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
                  qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k))) by ring,
              show zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
                qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
                zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
                  qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)) by ring,
              coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_zSignPow_mul,
              coeff_zSignPow_mul, coeff_qPow, coeff_qPow]
            by_cases heq : jExp Q az (r' + 1) + (ax + az + Q * r') * k = d - jExp Q (ax + az) m
            · rw [show (if jExp Q az (r' + 1) + (ax + az + Q * r') * k = d - jExp Q (ax + az) m then (1 : ℚ) else 0) = 1
                    from ite_eq_left heq,
                  show (if jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k = d then (1 : ℚ) else 0) = 1
                    from ite_eq_left (by omega)]; ring
            · rw [show (if jExp Q az (r' + 1) + (ax + az + Q * r') * k = d - jExp Q (ax + az) m then (1 : ℚ) else 0) = 0
                    from ite_eq_right heq,
                  show (if jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k = d then (1 : ℚ) else 0) = 0
                    from ite_eq_right (by omega)]; ring
          · intro e _ hne
            rw [coeff_zSignPow_qPow_zero' _ m _ e (Ne.symm hne), zero_mul]
          · intro hnot; exact absurd hmem hnot
        · have hgt : d - Br < jExp Q (ax + az) m := by
            simp only [Finset.mem_Icc] at hmem; have := hj_nn m; omega
          have hlhs0 : ∑ e ∈ Finset.Icc (0 : ℤ) (d - Br),
              (zSignPow (-(sx * sz)) m * qPow (jExp Q (ax + az) m)).coeff e *
              (sg * (zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
                qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e)) = 0 :=
            Finset.sum_eq_zero fun e he ↦ by
              simp only [Finset.mem_Icc] at he
              rw [coeff_zSignPow_qPow_zero' _ m _ e (by omega), zero_mul]
          rw [hlhs0]
          have hB := (hBr (r' + 1)).1
          have hnn2 : 0 ≤ (ax + az + Q * r') * k := by
            rcases hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have : 0 < ax + az + Q * r' := by nlinarith
              nlinarith
            · have : ax + az + Q * r' < 0 := by nlinarith
              nlinarith
          rw [show zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
              qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
              zSignPow (-(sx * sz)) m * (zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
                qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k))) by ring,
            coeff_zSignPow_mul, coeff_zSignPow_mul,
            coeff_zSignPow_qPow_zero' _ k _ d (by omega)]; ring
      dsimp only [T]
      split_ifs with h1 h2
      · simpa only [one_mul] using hterm_eq 1 (Or.inl h1)
      · simpa only [neg_one_mul] using hterm_eq (-1) (Or.inr h2)
      · simp
    -- Show RHS = ∑_{n ∈ Icc (-N) N, r' ∈ Icc (-M) M, k ∈ Icc (-M) M} T (n - 1 - r' - k) r' k
    have hRHS_eq : (lsSum (fun n : ℤ ↦ cH sx ax Q hQ n * zSignPow sz n * qPow (az * n))
        (isSummableLS_cH_evalZ hsx ax hQ hsz az)).coeff d =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T (n - 1 - r' - k) r' k := by
      rw [coeff_lsSum_eq_Icc (isSummableLS_cH_evalZ hsx ax hQ hsz az) (M := N) (fun n hn ↦ hLn n (by omega))]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show cH sx ax Q hQ n * zSignPow sz n * qPow (az * n) =
          zSignPow sz n * (qPow (az * n) * cH sx ax Q hQ n) by ring,
        coeff_zSignPow_mul, coeff_qPow_mul]
      -- Each (r', k) with |r'| > M or |k| > M has exponent > d!
      have hterm_rk_zero : ∀ r' k : ℤ,
          ((0 ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)) →
          (M < r'.natAbs ∨ M < k.natAbs) →
          (zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k)).coeff (d - az * n) = 0 := by
        intro r' k hrk hbig
        rw [mul_assoc, coeff_zSignPow_mul]
        have hne : cHExp Q ax n r' k ≠ d - az * n := by
          intro heq
          have heq' : jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k = d := by
            have := @cHExp_eq_appell Q ax az n r' k; omega
          have hnn1 := hj_nn (n - 1 - r' - k)
          have hB := (hBr (r' + 1)).1
          have hnn3 : (k.natAbs : ℤ) ≤ (ax + az + Q * r') * k := by
            rcases hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have : 1 ≤ ax + az + Q * r' := by nlinarith
              have : (k.natAbs : ℤ) = k := by omega
              nlinarith
            · have : ax + az + Q * r' ≤ -1 := by nlinarith
              have : (k.natAbs : ℤ) = -k := by omega
              nlinarith
          rcases hbig with hr_big | hk_big
          · have : (r' + 1).natAbs ≥ r'.natAbs - 1 := by omega
            have := (hBr (r' + 1)).2 d (by omega)
            omega
          · omega
        rw [coeff_zSignPow_qPow_zero' sx _ _ (d - az * n) hne, mul_zero]
      unfold cH
      rw [coeff_lsSum_eq_Icc (isSummableLS_cH sx ax Q hQ n) (M := M) (fun r' hr' ↦ by
        unfold cHRow
        have h0 : ∀ k : ℤ, (if 0 ≤ r' then
              if 0 ≤ k then -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k)) else 0
            else if k < 0 then zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k) else 0).coeff (d - az * n) = 0 := fun k ↦ by
          split_ifs with h1 h2 h3
          · rw [HahnSeries.coeff_neg, hterm_rk_zero r' k (Or.inl ⟨h1, h2⟩) (Or.inl hr'), neg_zero]
          · simp
          · exact hterm_rk_zero r' k (Or.inr ⟨by omega, h3⟩) (Or.inl hr')
          · simp
        rw [coeff_lsSum_eq_Icc (isSummableLS_cHRow hQ sx ax n r') (M := 0) (fun k _ ↦ h0 k)]
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
        exact h0 0)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      unfold cHRow
      rw [coeff_lsSum_eq_Icc (isSummableLS_cHRow hQ sx ax n r') (M := M) (fun k hk ↦ by
        split_ifs with h1 h2 h3
        · rw [HahnSeries.coeff_neg, hterm_rk_zero r' k (Or.inl ⟨h1, h2⟩) (Or.inr hk), neg_zero]
        · simp
        · exact hterm_rk_zero r' k (Or.inr ⟨by omega, h3⟩) (Or.inr hk)
        · simp)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [T]
      have hconv : ∀ (f : LSQ),
          (if n % 2 = 0 then (1 : ℚ) else (sz : ℚ)) * f.coeff (d - az * n) =
          (f * zSignPow sz n * qPow (az * n)).coeff d := fun f ↦ by
        rw [show f * zSignPow sz n * qPow (az * n) = zSignPow sz n * (qPow (az * n) * f) by ring,
          coeff_zSignPow_mul, coeff_qPow_mul]
      by_cases h1 : 0 ≤ r'
      · rw [ite_eq_left h1]
        by_cases h2 : 0 ≤ k
        · rw [ite_eq_left h2, hconv, ite_eq_left ⟨h1, h2⟩]
          congr 1
          have hsign := cH_sign_eq_appell hsx hsz n r' k
          have hexp := @cHExp_eq_appell Q ax az n r' k
          calc -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k)) *
                zSignPow sz n * qPow (az * n)
              = -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * zSignPow sz n) *
                (qPow (cHExp Q ax n r' k) * qPow (az * n)) := by ring
            _ = _ := by rw [hsign, qPow_mul_qPow, hexp]
        · rw [ite_eq_right h2, HahnSeries.coeff_zero, mul_zero,
            ite_eq_right (by intro h; exact h2 h.2),
            ite_eq_right (by intro h; omega)]
      · rw [ite_eq_right h1]
        by_cases h3 : k < 0
        · rw [ite_eq_left h3, hconv, ← HahnSeries.coeff_neg,
            ite_eq_right (by intro h; exact h1 h.1),
            ite_eq_left ⟨by omega, h3⟩]
          congr 1
          have hsign := cH_sign_eq_appell hsx hsz n r' k
          have hexp := @cHExp_eq_appell Q ax az n r' k
          calc zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k) *
                zSignPow sz n * qPow (az * n)
              = -(-(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * zSignPow sz n) *
                (qPow (cHExp Q ax n r' k) * qPow (az * n))) := by ring
            _ = _ := by rw [hsign, qPow_mul_qPow, hexp]
        · rw [ite_eq_right h3, HahnSeries.coeff_zero, mul_zero,
            ite_eq_right (by intro h; exact h1 h.1),
            ite_eq_right (by intro h; exact h3 h.2)]
    -- Connect LHS and RHS via exact bijection (m, r', k) ↦ (m + 1 + r' + k, r', k)!
    rw [hLHS_eq, hRHS_eq]
    let S₁ := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
    let S₂ := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
    let φ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun p ↦ (p.1 + 1 + p.2.1 + p.2.2, p.2.1, p.2.2)
    have hsub : S₁.image φ ⊆ S₂ := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      simp only [S₁, S₂, φ, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
    have h1 : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T m r' k) =
        ∑ q ∈ S₁.image φ, T (q.1 - 1 - q.2.1 - q.2.2) q.2.1 q.2.2 := by
      rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ by
        simp only [φ, Prod.mk.injEq] at h
        rcases p₁ with ⟨m1, r1, k1⟩; rcases p₂ with ⟨m2, r2, k2⟩
        simp only [Prod.mk.injEq] at h ⊢; omega)]
      simp only [S₁, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [φ, show m + 1 + r' + k - 1 - r' - k = m by ring]
    have h2 : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T (n - 1 - r' - k) r' k) =
        ∑ q ∈ S₂, T (q.1 - 1 - q.2.1 - q.2.2) q.2.1 q.2.2 := by
      simp only [S₂, Finset.sum_product]
    rw [h1, h2]
    refine Finset.sum_subset hsub fun q hq hnot ↦ ?_
    rcases q with ⟨n, r', k⟩
    simp only [S₂, Finset.mem_product, Finset.mem_Icc] at hq
    dsimp only [T]
    by_cases hcond : (0 ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)
    · have hzero : (zSignPow (-(sx * sz)) (n - 1 - r' - k) * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
          qPow (jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d = 0 := by
        rw [show zSignPow (-(sx * sz)) (n - 1 - r' - k) * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
            qPow (jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
            zSignPow (-(sx * sz)) (n - 1 - r' - k) * (zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
              qPow (jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k))) by ring,
          coeff_zSignPow_mul, coeff_zSignPow_mul]
        have hne : jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k ≠ d := by
          intro heq
          have hB := (hBr (r' + 1)).1
          have hnn3 : 0 ≤ (ax + az + Q * r') * k := by
            rcases hcond with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · have : 0 < ax + az + Q * r' := by nlinarith
              nlinarith
            · have : ax + az + Q * r' < 0 := by nlinarith
              nlinarith
          have hm_bd : (n - 1 - r' - k).natAbs ≤ M := by
            by_contra hgt
            have := (hBm (n - 1 - r' - k)).2 (d - Br) (by omega); omega
          apply hnot
          refine Finset.mem_image.mpr ⟨(n - 1 - r' - k, r', k), ?_, ?_⟩
          · simp only [S₁, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, hq.2.1, hq.2.2⟩
          · simp only [φ, Prod.mk.injEq, and_true]; ring
        rw [coeff_zSignPow_qPow_zero' _ k _ d hne, mul_zero, mul_zero]
      split_ifs <;> simp [hzero]
    · split_ifs with ha hb
      · exact absurd (Or.inl ha) hcond
      · exact absurd (Or.inr hb) hcond
      · rfl

/-- **Core Basis Expansion (Strip Case 2: `sx * sz = -1 ∧ ax + az = 0`)**. -/
private lemma jTheta_mul_appellM_eq_basis_strip_neg_zero {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hsneg : sx * sz = -1) (h0 : ax + az = 0) :
    jTheta (sx * sz) (ax + az) Q hQ * appellM hsx ax Q hsz az hQ =
      cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * az) (2 * Q) (by omega) +
      cH sx ax Q hQ 1 * (zC sz * qPow az * jTheta (-sx) (Q + ax + 2 * az) (2 * Q) (by omega)) := by
  have hRHS := theta_deg2_evalZ_eq_basis hsx ax hQ (cH sx ax Q hQ) (cH_rec hsx ax hQ) sz az hsz
    (isSummableLS_cH_evalZ hsx ax hQ hsz az)
  rw [← hRHS]
  have hsxz : (sx * sz) ^ 2 = 1 := by
    calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
      _ = 1 := by rw [hsx, hsz, mul_one]
  have hj_nn : ∀ m : ℤ, 0 ≤ jExp Q (ax + az) m := fun m ↦ by
    unfold jExp
    have h2 := two_mul_div_two_mul_pred m
    rw [h0, zero_mul, add_zero]
    have : 0 ≤ m * (m - 1) := by rcases le_or_gt m 0 with h | h <;> nlinarith
    have : 0 ≤ m * (m - 1) / 2 := by omega
    nlinarith
  have hsz_eq : sz = -sx := by
    have : sx * (sx * sz) = sx * (-1) := congrArg (sx * ·) hsneg
    have hsx2 : sx * sx = 1 := by rw [← sq]; exact hsx
    nlinarith
  have haz_eq : az = -ax := by omega
  -- Split appellM = appellM_ne + (r = 1 term)
  have hsum_Mne : IsSummableLS (fun r : ℤ ↦
      if r = 1 then 0 else zSignPow (-sz) r * qPow (jExp Q az r) * invOneSub (sx * sz) (ax + az + Q * (r - 1))) := by
    obtain ⟨B, hB⟩ := (isSummableLS_appellM hsx ax hsz az hQ).bddBelow
    refine ⟨⟨B, fun r d hd ↦ ?_⟩, fun d ↦ ?_⟩
    · split_ifs
      · simp
      · exact hB r d hd
    · obtain ⟨M, hM⟩ := (isSummableLS_appellM hsx ax hsz az hQ).finCutoff d
      refine ⟨M, fun r hr ↦ ?_⟩
      split_ifs
      · simp
      · exact hM r hr
  have hM_split : appellM hsx ax Q hsz az hQ =
      lsSum _ hsum_Mne + zSignPow (-sz) 1 * qPow (jExp Q az 1) * invOneSub (-1) 0 := by
    ext d
    unfold appellM
    rw [HahnSeries.coeff_add]
    obtain ⟨M1, hM1⟩ := (isSummableLS_appellM hsx ax hsz az hQ).finCutoff d
    set M : ℕ := M1 + 2
    rw [coeff_lsSum_eq_Icc (isSummableLS_appellM hsx ax hsz az hQ) (M := M) (fun r hr ↦ hM1 r (by omega)),
      coeff_lsSum_eq_Icc hsum_Mne (M := M) (fun r hr ↦ by
        split_ifs
        · simp
        · exact hM1 r (by omega))]
    have h1mem : (1 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by simp only [Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h1mem, ite_eq_left rfl,
      HahnSeries.coeff_zero, zero_add, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne : r ≠ 1 := (Finset.mem_erase.mp hr).1
      rw [ite_eq_right hne]
    · rw [hsneg, h0, show 0 + Q * (1 - 1) = 0 by ring]
  -- Split cH n * z^n = cH_ne n * z^n + cHRow n 0 * z^n
  have hsum_cH0 : IsSummableLS (fun n : ℤ ↦ cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) := by
    have hrew : (fun n : ℤ ↦ cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) =
        (fun n : ℤ ↦ (zC sx * qPow (-ax)) * -(zSignPow (-1) n * tailJ Q hQ n)) := by
      funext n
      rw [cHRow_zero_eq_tailJ sx ax Q hQ n, hsz_eq, haz_eq]
      have hsign : zSignPow sx (n - 1) * zSignPow (-sx) n = zC sx * zSignPow (-1) n := by
        rw [show -sx = (-1) * sx by ring, zSignPow_mul_sign,
          show zSignPow sx (n - 1) * (zSignPow (-1) n * zSignPow sx n) =
            zSignPow (-1) n * (zSignPow sx (n - 1) * zSignPow sx n) by ring,
          ← zSignPow_add hsx, show (n - 1) + n = 2 * (n - 1) + 1 by ring, zSignPow_two_mul_add_one]; ring
      have hq : qPow (ax * (n - 1)) * qPow (-ax * n) = qPow (-ax) := by
        rw [qPow_mul_qPow]; congr 1; ring
      calc -(zSignPow sx (n - 1) * qPow (ax * (n - 1))) * tailJ Q hQ n * zSignPow (-sx) n * qPow (-ax * n)
          = -((zSignPow sx (n - 1) * zSignPow (-sx) n) * (qPow (ax * (n - 1)) * qPow (-ax * n)) * tailJ Q hQ n) := by ring
        _ = -((zC sx * zSignPow (-1) n) * qPow (-ax) * tailJ Q hQ n) := by rw [hsign, hq]
        _ = _ := by ring
    rw [hrew]
    exact isSummableLS_mul_left _ (isSummableLS_alt_tailJ Q hQ)
  have hr0_eq : lsSum (fun n : ℤ ↦ cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) hsum_cH0 =
      jTheta (sx * sz) (ax + az) Q hQ * (zSignPow (-sz) 1 * qPow (jExp Q az 1) * invOneSub (-1) 0) := by
    have hcongr : lsSum (fun n : ℤ ↦ cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) hsum_cH0 =
        lsSum (fun n : ℤ ↦ (zC sx * qPow (-ax)) * -(zSignPow (-1) n * tailJ Q hQ n))
          (isSummableLS_mul_left (zC sx * qPow (-ax)) (isSummableLS_alt_tailJ Q hQ)) := by
      refine lsSum_congr _ _ fun n ↦ ?_
      rw [cHRow_zero_eq_tailJ sx ax Q hQ n, hsz_eq, haz_eq]
      have hsign : zSignPow sx (n - 1) * zSignPow (-sx) n = zC sx * zSignPow (-1) n := by
        rw [show -sx = (-1) * sx by ring, zSignPow_mul_sign,
          show zSignPow sx (n - 1) * (zSignPow (-1) n * zSignPow sx n) =
            zSignPow (-1) n * (zSignPow sx (n - 1) * zSignPow sx n) by ring,
          ← zSignPow_add hsx, show (n - 1) + n = 2 * (n - 1) + 1 by ring, zSignPow_two_mul_add_one]; ring
      have hq : qPow (ax * (n - 1)) * qPow (-ax * n) = qPow (-ax) := by
        rw [qPow_mul_qPow]; congr 1; ring
      calc -(zSignPow sx (n - 1) * qPow (ax * (n - 1))) * tailJ Q hQ n * zSignPow (-sx) n * qPow (-ax * n)
          = -((zSignPow sx (n - 1) * zSignPow (-sx) n) * (qPow (ax * (n - 1)) * qPow (-ax * n)) * tailJ Q hQ n) := by ring
        _ = -((zC sx * zSignPow (-1) n) * qPow (-ax) * tailJ Q hQ n) := by rw [hsign, hq]
        _ = _ := by ring
    rw [hcongr, lsSum_mul_left (zC sx * qPow (-ax)) (isSummableLS_alt_tailJ Q hQ),
      lsSum_alt_tailJ Q hQ, hsneg, h0, hsz_eq, haz_eq, neg_neg,
      zSignPow_one, show jExp Q (-ax) 1 = -ax by unfold jExp; simp]
    ring
  -- Now prove the r ≠ 1 (r' ≠ 0) part!
  have hsum_cHne : IsSummableLS (fun n : ℤ ↦
      (cH sx ax Q hQ n - cHRow sx ax Q hQ n 0) * zSignPow sz n * qPow (az * n)) := by
    have hrew : (fun n : ℤ ↦ (cH sx ax Q hQ n - cHRow sx ax Q hQ n 0) * zSignPow sz n * qPow (az * n)) =
        (fun n : ℤ ↦ cH sx ax Q hQ n * zSignPow sz n * qPow (az * n) -
          cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) := by funext n; ring
    rw [hrew]
    exact isSummableLS_sub (isSummableLS_cH_evalZ hsx ax hQ hsz az) hsum_cH0
  have hRHS_split : lsSum (fun n : ℤ ↦ cH sx ax Q hQ n * zSignPow sz n * qPow (az * n))
      (isSummableLS_cH_evalZ hsx ax hQ hsz az) =
      lsSum _ hsum_cHne + lsSum (fun n : ℤ ↦ cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) hsum_cH0 := by
    rw [← lsSum_add]
    exact lsSum_congr _ _ fun n ↦ by ring
  rw [hM_split, mul_add, hRHS_split, hr0_eq]
  congr 1
  -- Match jTheta (-1) 0 Q hQ * lsSum_Mne = lsSum_cHne coefficientwise via (m, r', k) ↔ (n, r', k) with r' ≠ 0!
  ext d
  obtain ⟨Bm, Cm, hBm⟩ := quad_exp_ge_linear_jExp' hQ (ax + az)
  obtain ⟨Br, Cr, hBr⟩ := quad_exp_ge_linear_jExp' hQ az
  have hlowJ : ∀ e < 0, (jTheta (sx * sz) (ax + az) Q hQ).coeff e = 0 := fun e he ↦ by
    unfold jTheta
    rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta _ _ hQ) (M := 0) (fun m _ ↦
      coeff_zSignPow_qPow_zero' _ m _ e (by have := hj_nn m; omega))]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    exact coeff_zSignPow_qPow_zero' _ 0 _ e (by have := hj_nn 0; omega)
  have hlowM : ∀ e < Br, (lsSum _ hsum_Mne).coeff e = 0 := fun e he ↦ by
    rw [coeff_lsSum_eq_Icc hsum_Mne (M := 0) (fun r _ ↦ by
      split_ifs
      · simp
      · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
          coeff_invOneSub_eq_zero_of_lt_zero hsxz _ _ (by have := (hBr r).1; omega), mul_zero])]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    split_ifs
    · simp
    · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
        coeff_invOneSub_eq_zero_of_lt_zero hsxz _ _ (by have := (hBr 0).1; omega), mul_zero]
  obtain ⟨Ln, hLn⟩ := hsum_cHne.finCutoff d
  set M : ℕ := d.natAbs + Br.natAbs + Cm + Cr + Ln + 4
  set N : ℕ := 3 * M + 4
  let T : ℤ → ℤ → ℤ → ℚ := fun m r' k ↦
    if 1 ≤ r' ∧ 0 ≤ k then
      (zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
        qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d
    else if r' < 0 ∧ k < 0 then
      -(zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
        qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d
    else 0
  have hLHS_eq : (jTheta (sx * sz) (ax + az) Q hQ * lsSum _ hsum_Mne).coeff d =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T m r' k := by
    rw [coeff_mul_eq_sum_Icc _ _ hlowJ hlowM d]
    have hJ_e : ∀ e ∈ Finset.Icc (0 : ℤ) (d - Br), (jTheta (sx * sz) (ax + az) Q hQ).coeff e =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (zSignPow (-(sx * sz)) m * qPow (jExp Q (ax + az) m)).coeff e := by
      intro e he; simp only [Finset.mem_Icc] at he
      exact coeff_lsSum_eq_Icc (isSummableLS_jTheta _ _ hQ) (M := M) fun m hm ↦
        coeff_zSignPow_qPow_zero' _ m _ e (by have := (hBm m).2 e (by omega); omega)
    have hM_e : ∀ e ∈ Finset.Icc (0 : ℤ) (d - Br), (lsSum _ hsum_Mne).coeff (d - e) =
        ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if 1 ≤ r' ∧ 0 ≤ k then
            (zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
              qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e)
          else if r' < 0 ∧ k < 0 then
            -(zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
              qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e)
          else 0 := by
      intro e he; simp only [Finset.mem_Icc] at he
      rw [← lsSum_shift hsum_Mne 1]
      rw [coeff_lsSum_eq_Icc (isSummableLS_shift hsum_Mne 1) (M := M) fun r' hr' ↦ by
        split_ifs
        · simp
        · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
            coeff_invOneSub_eq_zero_of_lt_zero hsxz _ _ (by
              have : (r' + 1).natAbs ≥ r'.natAbs - 1 := by omega
              have := (hBr (r' + 1)).2 (d - e) (by omega); omega), mul_zero]]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      by_cases hr'z : r' = 0
      · subst hr'z
        rw [ite_eq_left (by omega : (0 : ℤ) + 1 = 1), HahnSeries.coeff_zero]
        refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
        split_ifs
        · omega
        · omega
        · rfl
      · rw [ite_eq_right (by omega : r' + 1 ≠ 1), show ax + az + Q * (r' + 1 - 1) = ax + az + Q * r' by ring]
        by_cases hr'1 : 1 ≤ r'
        · have har_pos : 0 < ax + az + Q * r' := by rw [h0]; nlinarith
          rw [invOneSub_pos hsxz har_pos, ← lsSum_mul_left]
          rw [coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_geom_pos (sx * sz) har_pos)) (M := M) fun k hk ↦ by
            split_ifs with hk0
            · rw [show zSignPow (-sz) (r' + 1) * qPow (jExp Q az (r' + 1)) * (zSignPow (sx * sz) k * qPow ((ax + az + Q * r') * k)) =
                  zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k * qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)) by
                    rw [← qPow_mul_qPow]; ring,
                coeff_zSignPow_mul, coeff_zSignPow_qPow_zero' _ k _ (d - e) (by
                  have hge : k ≤ (ax + az + Q * r') * k := by nlinarith
                  have hB := (hBr (r' + 1)).1; omega), mul_zero]
            · simp]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk0 : 0 ≤ k
          · rw [ite_eq_left hk0, ite_eq_left ⟨hr'1, hk0⟩]; congr 1; rw [← qPow_mul_qPow]; ring
          · rw [ite_eq_right hk0, ite_eq_right (by intro h; exact hk0 h.2),
              ite_eq_right (by intro h; omega), mul_zero, HahnSeries.coeff_zero]
        · have hr'le : r' ≤ -1 := by omega
          have har_neg : ax + az + Q * r' < 0 := by rw [h0]; nlinarith
          rw [invOneSub_neg hsxz har_neg, ← lsSum_mul_left]
          rw [coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_geom_neg (sx * sz) har_neg)) (M := M) fun k hk ↦ by
            split_ifs with hk0
            · rw [show zSignPow (-sz) (r' + 1) * qPow (jExp Q az (r' + 1)) * -(zSignPow (sx * sz) k * qPow ((ax + az + Q * r') * k)) =
                  -(zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k * qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k))) by
                    rw [← qPow_mul_qPow]; ring,
                HahnSeries.coeff_neg, coeff_zSignPow_mul, coeff_zSignPow_qPow_zero' _ k _ (d - e) (by
                  have hge : -k ≤ (ax + az + Q * r') * k := by nlinarith
                  have hB := (hBr (r' + 1)).1; omega), mul_zero, neg_zero]
            · simp]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk0 : k < 0
          · rw [ite_eq_left hk0, ite_eq_right (by intro h; omega), ite_eq_left ⟨by omega, hk0⟩]
            rw [← HahnSeries.coeff_neg]; congr 1; rw [← qPow_mul_qPow]; ring
          · rw [ite_eq_right hk0, ite_eq_right (by intro h; omega),
              ite_eq_right (by intro h; exact hk0 h.2), mul_zero, HahnSeries.coeff_zero]
    rw [Finset.sum_congr rfl fun e he ↦ by rw [hJ_e e he, hM_e e he]]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm_eq : ∀ (sg : ℚ), ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)) →
        (∑ e ∈ Finset.Icc (0 : ℤ) (d - Br),
          (zSignPow (-(sx * sz)) m * qPow (jExp Q (ax + az) m)).coeff e *
          (sg * (zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
            qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e))) =
        sg * (zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
          qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d := by
      intro sg hrk
      by_cases hmem : jExp Q (ax + az) m ∈ Finset.Icc (0 : ℤ) (d - Br)
      · rw [Finset.sum_eq_single (jExp Q (ax + az) m)]
        · rw [coeff_zSignPow_mul, coeff_qPow,
            show (if jExp Q (ax + az) m = jExp Q (ax + az) m then (1 : ℚ) else 0) = 1 from ite_eq_left rfl,
            mul_one,
            show zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
              qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
              zSignPow (-(sx * sz)) m * (zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
                qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k))) by ring,
            show zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
              qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
              zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
                qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)) by ring,
            coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_zSignPow_mul,
            coeff_zSignPow_mul, coeff_qPow, coeff_qPow]
          by_cases heq : jExp Q az (r' + 1) + (ax + az + Q * r') * k = d - jExp Q (ax + az) m
          · rw [show (if jExp Q az (r' + 1) + (ax + az + Q * r') * k = d - jExp Q (ax + az) m then (1 : ℚ) else 0) = 1
                  from ite_eq_left heq,
                show (if jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k = d then (1 : ℚ) else 0) = 1
                  from ite_eq_left (by omega)]; ring
          · rw [show (if jExp Q az (r' + 1) + (ax + az + Q * r') * k = d - jExp Q (ax + az) m then (1 : ℚ) else 0) = 0
                  from ite_eq_right heq,
                show (if jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k = d then (1 : ℚ) else 0) = 0
                  from ite_eq_right (by omega)]; ring
        · intro e _ hne
          rw [coeff_zSignPow_qPow_zero' _ m _ e (Ne.symm hne), zero_mul]
        · intro hnot; exact absurd hmem hnot
      · have hgt : d - Br < jExp Q (ax + az) m := by
          simp only [Finset.mem_Icc] at hmem; have := hj_nn m; omega
        have hlhs0 : ∑ e ∈ Finset.Icc (0 : ℤ) (d - Br),
            (zSignPow (-(sx * sz)) m * qPow (jExp Q (ax + az) m)).coeff e *
            (sg * (zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
              qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e)) = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            simp only [Finset.mem_Icc] at he
            rw [coeff_zSignPow_qPow_zero' _ m _ e (by omega), zero_mul]
        rw [hlhs0]
        have hB := (hBr (r' + 1)).1
        have hnn2 : 0 ≤ (ax + az + Q * r') * k := by
          rcases hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : 0 < ax + az + Q * r' := by rw [h0]; nlinarith
            nlinarith
          · have : ax + az + Q * r' < 0 := by rw [h0]; nlinarith
            nlinarith
        rw [show zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
            qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
            zSignPow (-(sx * sz)) m * (zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
              qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k))) by ring,
          coeff_zSignPow_mul, coeff_zSignPow_mul,
          coeff_zSignPow_qPow_zero' _ k _ d (by omega)]; ring
    dsimp only [T]
    split_ifs with h1 h2
    · simpa only [one_mul] using hterm_eq 1 (Or.inl h1)
    · simpa only [neg_one_mul] using hterm_eq (-1) (Or.inr h2)
    · simp
  have hRHS_eq : (lsSum _ hsum_cHne).coeff d =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T (n - 1 - r' - k) r' k := by
    rw [coeff_lsSum_eq_Icc hsum_cHne (M := N) (fun n hn ↦ hLn n (by omega))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show (cH sx ax Q hQ n - cHRow sx ax Q hQ n 0) * zSignPow sz n * qPow (az * n) =
        zSignPow sz n * (qPow (az * n) * (cH sx ax Q hQ n - cHRow sx ax Q hQ n 0)) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    have hterm_rk_zero : ∀ r' k : ℤ,
        ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)) →
        (M < r'.natAbs ∨ M < k.natAbs) →
        (zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k)).coeff (d - az * n) = 0 := by
      intro r' k hrk hbig
      rw [mul_assoc, coeff_zSignPow_mul]
      have hne : cHExp Q ax n r' k ≠ d - az * n := by
        intro heq
        have heq' : jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k = d := by
          have := @cHExp_eq_appell Q ax az n r' k; omega
        have hnn1 := hj_nn (n - 1 - r' - k)
        have hB := (hBr (r' + 1)).1
        have hnn3 : (k.natAbs : ℤ) ≤ (ax + az + Q * r') * k := by
          rcases hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : 1 ≤ ax + az + Q * r' := by rw [h0]; nlinarith
            have : (k.natAbs : ℤ) = k := by omega
            nlinarith
          · have : ax + az + Q * r' ≤ -1 := by rw [h0]; nlinarith
            have : (k.natAbs : ℤ) = -k := by omega
            nlinarith
        rcases hbig with hr_big | hk_big
        · have : (r' + 1).natAbs ≥ r'.natAbs - 1 := by omega
          have := (hBr (r' + 1)).2 d (by omega)
          omega
        · omega
      rw [coeff_zSignPow_qPow_zero' sx _ _ (d - az * n) hne, mul_zero]
    have hcH_sub : (cH sx ax Q hQ n - cHRow sx ax Q hQ n 0).coeff (d - az * n) =
        ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if r' = 0 then 0 else (cHRow sx ax Q hQ n r').coeff (d - az * n) := by
      rw [HahnSeries.coeff_sub]
      unfold cH
      rw [coeff_lsSum_eq_Icc (isSummableLS_cH sx ax Q hQ n) (M := M) (fun r' hr' ↦ by
        have hr'ne : r' ≠ 0 := by omega
        unfold cHRow
        have h0' : ∀ k : ℤ, (if 0 ≤ r' then
              if 0 ≤ k then -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k)) else 0
            else if k < 0 then zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k) else 0).coeff (d - az * n) = 0 := fun k ↦ by
          split_ifs with h1 h2 h3
          · rw [HahnSeries.coeff_neg, hterm_rk_zero r' k (Or.inl ⟨by omega, h2⟩) (Or.inl hr'), neg_zero]
          · simp
          · exact hterm_rk_zero r' k (Or.inr ⟨by omega, h3⟩) (Or.inl hr')
          · simp
        rw [coeff_lsSum_eq_Icc (isSummableLS_cHRow hQ sx ax n r') (M := 0) (fun k _ ↦ h0' k)]
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
        exact h0' 0)]
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by simp only [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem, ite_eq_left rfl,
        zero_add, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun r' hr' ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hr').1]
    rw [hcH_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    by_cases hr'0 : r' = 0
    · subst hr'0
      rw [ite_eq_left rfl, mul_zero]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      dsimp only [T]
      split_ifs
      · omega
      · omega
      · rfl
    · rw [ite_eq_right hr'0]
      unfold cHRow
      rw [coeff_lsSum_eq_Icc (isSummableLS_cHRow hQ sx ax n r') (M := M) (fun k hk ↦ by
        split_ifs with h1 h2 h3
        · rw [HahnSeries.coeff_neg, hterm_rk_zero r' k (Or.inl ⟨by omega, h2⟩) (Or.inr hk), neg_zero]
        · simp
        · exact hterm_rk_zero r' k (Or.inr ⟨by omega, h3⟩) (Or.inr hk)
        · simp)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [T]
      have hconv : ∀ (f : LSQ),
          (if n % 2 = 0 then (1 : ℚ) else (sz : ℚ)) * f.coeff (d - az * n) =
          (f * zSignPow sz n * qPow (az * n)).coeff d := fun f ↦ by
        rw [show f * zSignPow sz n * qPow (az * n) = zSignPow sz n * (qPow (az * n) * f) by ring,
          coeff_zSignPow_mul, coeff_qPow_mul]
      by_cases h1 : 0 ≤ r'
      · rw [ite_eq_left h1]
        have hr'1 : 1 ≤ r' := by omega
        by_cases h2 : 0 ≤ k
        · rw [ite_eq_left h2, hconv, ite_eq_left ⟨hr'1, h2⟩]
          congr 1
          have hsign := cH_sign_eq_appell hsx hsz n r' k
          have hexp := @cHExp_eq_appell Q ax az n r' k
          calc -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k)) *
                zSignPow sz n * qPow (az * n)
              = -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * zSignPow sz n) *
                (qPow (cHExp Q ax n r' k) * qPow (az * n)) := by ring
            _ = _ := by rw [hsign, qPow_mul_qPow, hexp]
        · rw [ite_eq_right h2, HahnSeries.coeff_zero, mul_zero,
            ite_eq_right (by intro h; exact h2 h.2),
            ite_eq_right (by intro h; omega)]
      · rw [ite_eq_right h1]
        by_cases h3 : k < 0
        · rw [ite_eq_left h3, hconv, ← HahnSeries.coeff_neg,
            ite_eq_right (by intro h; omega),
            ite_eq_left ⟨by omega, h3⟩]
          congr 1
          have hsign := cH_sign_eq_appell hsx hsz n r' k
          have hexp := @cHExp_eq_appell Q ax az n r' k
          calc zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k) *
                zSignPow sz n * qPow (az * n)
              = -(-(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * zSignPow sz n) *
                (qPow (cHExp Q ax n r' k) * qPow (az * n))) := by ring
            _ = _ := by rw [hsign, qPow_mul_qPow, hexp]
        · rw [ite_eq_right h3, HahnSeries.coeff_zero, mul_zero,
            ite_eq_right (by intro h; omega),
            ite_eq_right (by intro h; exact h3 h.2)]
  rw [hLHS_eq, hRHS_eq]
  let S₁ := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
  let S₂ := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
  let φ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun p ↦ (p.1 + 1 + p.2.1 + p.2.2, p.2.1, p.2.2)
  have hsub : S₁.image φ ⊆ S₂ := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [S₁, S₂, φ, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  have h1 : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T m r' k) =
      ∑ q ∈ S₁.image φ, T (q.1 - 1 - q.2.1 - q.2.2) q.2.1 q.2.2 := by
    rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ by
      simp only [φ, Prod.mk.injEq] at h
      rcases p₁ with ⟨m1, r1, k1⟩; rcases p₂ with ⟨m2, r2, k2⟩
      simp only [Prod.mk.injEq] at h ⊢; omega)]
    simp only [S₁, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [φ, show m + 1 + r' + k - 1 - r' - k = m by ring]
  have h2 : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T (n - 1 - r' - k) r' k) =
      ∑ q ∈ S₂, T (q.1 - 1 - q.2.1 - q.2.2) q.2.1 q.2.2 := by
    simp only [S₂, Finset.sum_product]
  rw [h1, h2]
  refine Finset.sum_subset hsub fun q hq hnot ↦ ?_
  rcases q with ⟨n, r', k⟩
  simp only [S₂, Finset.mem_product, Finset.mem_Icc] at hq
  dsimp only [T]
  by_cases hcond : (1 ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)
  · have hzero : (zSignPow (-(sx * sz)) (n - 1 - r' - k) * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
        qPow (jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d = 0 := by
      rw [show zSignPow (-(sx * sz)) (n - 1 - r' - k) * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
          qPow (jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
          zSignPow (-(sx * sz)) (n - 1 - r' - k) * (zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
            qPow (jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k))) by ring,
        coeff_zSignPow_mul, coeff_zSignPow_mul]
      have hne : jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k ≠ d := by
        intro heq
        have hB := (hBr (r' + 1)).1
        have hnn3 : 0 ≤ (ax + az + Q * r') * k := by
          rcases hcond with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · have : 0 < ax + az + Q * r' := by rw [h0]; nlinarith
            nlinarith
          · have : ax + az + Q * r' < 0 := by rw [h0]; nlinarith
            nlinarith
        have hm_bd : (n - 1 - r' - k).natAbs ≤ M := by
          by_contra hgt
          have := (hBm (n - 1 - r' - k)).2 (d - Br) (by omega); omega
        apply hnot
        refine Finset.mem_image.mpr ⟨(n - 1 - r' - k, r', k), ?_, ?_⟩
        · simp only [S₁, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hq.2.1, hq.2.2⟩
        · simp only [φ, Prod.mk.injEq, and_true]; ring
      rw [coeff_zSignPow_qPow_zero' _ k _ d hne, mul_zero, mul_zero]
    split_ifs <;> simp [hzero]
  · split_ifs with ha hb
    · exact absurd (Or.inl ha) hcond
    · exact absurd (Or.inr hb) hcond
    · rfl

/-- **Core Basis Expansion (Unified)**: for ALL `(sx, ax, sz, az)` with `sx² = sz² = 1`, `0 < Q`,
and EITHER `0 < ax + az < Q` OR `(sx * sz = -1 ∧ ax + az = 0)`,
$$j(x z; q^Q) \cdot M(x, Q, z) = c_H(0) e_0(z) + c_H(1) e_1(z).$$ -/
lemma jTheta_mul_appellM_eq_basis_strip {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hstrip : (0 < ax + az ∧ ax + az < Q) ∨ (sx * sz = -1 ∧ ax + az = 0)) :
    jTheta (sx * sz) (ax + az) Q hQ * appellM hsx ax Q hsz az hQ =
      cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * az) (2 * Q) (by omega) +
      cH sx ax Q hQ 1 * (zC sz * qPow az * jTheta (-sx) (Q + ax + 2 * az) (2 * Q) (by omega)) := by
  rcases hstrip with ⟨hpos, hlt⟩ | ⟨hsneg, h0⟩
  · exact jTheta_mul_appellM_eq_basis_strip_pos hsx ax hsz az hQ hpos hlt
  · exact jTheta_mul_appellM_eq_basis_strip_neg_zero hsx ax hsz az hQ hsneg h0

/-- **Unconditional Degree-2 Basis Expansion** for `j(x z; q^Q) * appellM(x, Q, z)`:
holds for EVERY `(sz, az)` with `¬(sx * sz = 1 ∧ Q ∣ (ax + az))`. -/
theorem jTheta_mul_appellM_eq_basis {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd : ¬ (sx * sz = 1 ∧ Q ∣ (ax + az))) :
    jTheta (sx * sz) (ax + az) Q hQ * appellM hsx ax Q hsz az hQ =
      cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * az) (2 * Q) (by omega) +
      cH sx ax Q hQ 1 * (zC sz * qPow az * jTheta (-sx) (Q + ax + 2 * az) (2 * Q) (by omega)) := by
  have hnsx : (-sx) ^ 2 = 1 := by
    calc (-sx) ^ 2 = sx ^ 2 := by ring
      _ = 1 := hsx
  have h2Q : 0 < 2 * Q := by omega
  -- Shift law: if identity holds at az0, it holds at az0 + k * Q for all k : ℤ!
  have hshift_eq : ∀ (az0 : ℤ) (k : ℤ),
      (jTheta (sx * sz) (ax + az0) Q hQ * appellM hsx ax Q hsz az0 hQ =
        cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * az0) (2 * Q) h2Q +
        cH sx ax Q hQ 1 * (zC sz * qPow az0 * jTheta (-sx) (Q + ax + 2 * az0) (2 * Q) h2Q)) →
      jTheta (sx * sz) (ax + (az0 + k * Q)) Q hQ * appellM hsx ax Q hsz (az0 + k * Q) hQ =
        cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * (az0 + k * Q)) (2 * Q) h2Q +
        cH sx ax Q hQ 1 * (zC sz * qPow (az0 + k * Q) * jTheta (-sx) (Q + ax + 2 * (az0 + k * Q)) (2 * Q) h2Q) := by
    have hstep_one : ∀ b : ℤ,
        (jTheta (sx * sz) (ax + b) Q hQ * appellM hsx ax Q hsz b hQ =
          cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * b) (2 * Q) h2Q +
          cH sx ax Q hQ 1 * (zC sz * qPow b * jTheta (-sx) (Q + ax + 2 * b) (2 * Q) h2Q)) ↔
        (jTheta (sx * sz) (ax + (b + Q)) Q hQ * appellM hsx ax Q hsz (b + Q) hQ =
          cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * (b + Q)) (2 * Q) h2Q +
          cH sx ax Q hQ 1 * (zC sz * qPow (b + Q) * jTheta (-sx) (Q + ax + 2 * (b + Q)) (2 * Q) h2Q)) := by
      intro b
      have hL := jTheta_mul_appellM_shift_z hsx ax hsz b hQ
      have hR0 : jTheta (-sx) (ax + 2 * (b + Q)) (2 * Q) h2Q =
          zC sx * qPow (-ax - 2 * b) * jTheta (-sx) (ax + 2 * b) (2 * Q) h2Q := by
        rw [show ax + 2 * (b + Q) = (ax + 2 * b) + 2 * Q by ring, jTheta_shift hnsx _ h2Q,
          zC_neg, neg_neg, show -(ax + 2 * b) = -ax - 2 * b by ring]
      have hR1 : zC sz * qPow (b + Q) * jTheta (-sx) (Q + ax + 2 * (b + Q)) (2 * Q) h2Q =
          zC sx * qPow (-ax - 2 * b) * (zC sz * qPow b * jTheta (-sx) (Q + ax + 2 * b) (2 * Q) h2Q) := by
        rw [show Q + ax + 2 * (b + Q) = (Q + ax + 2 * b) + 2 * Q by ring, jTheta_shift hnsx _ h2Q,
          zC_neg, neg_neg]
        have hq : qPow (b + Q) * qPow (-(Q + ax + 2 * b)) = qPow (-ax - 2 * b) * qPow b := by
          rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
        linear_combination (zC sz * zC sx * jTheta (-sx) (Q + ax + 2 * b) (2 * Q) h2Q) * hq
      have hunit : zC sx * qPow (-ax - 2 * b) ≠ 0 :=
        mul_ne_zero (zC_ne_zero (by intro h; rw [h] at hsx; norm_num at hsx)) (qPow_ne_zero _)
      rw [hL, hR0, hR1]
      constructor
      · intro heq; rw [heq]; ring
      · intro heq
        have hdiff : zC sx * qPow (-ax - 2 * b) *
            (jTheta (sx * sz) (ax + b) Q hQ * appellM hsx ax Q hsz b hQ -
              (cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * b) (2 * Q) h2Q +
               cH sx ax Q hQ 1 * (zC sz * qPow b * jTheta (-sx) (Q + ax + 2 * b) (2 * Q) h2Q))) = 0 := by
          linear_combination heq
        have hz := (mul_eq_zero.mp hdiff).resolve_left hunit
        linear_combination hz
    intro az0 k h0
    induction k using Int.induction_on with
    | zero => simpa using h0
    | succ m ih =>
      rw [show az0 + ((m : ℤ) + 1) * Q = (az0 + (m : ℤ) * Q) + Q by ring]
      exact (hstep_one _).mp ih
    | pred m ih =>
      have hstep := (hstep_one (az0 + (-(m : ℤ) - 1) * Q)).mpr
      rw [show az0 + (-(m : ℤ) - 1) * Q + Q = az0 + -(m : ℤ) * Q by ring] at hstep
      exact hstep ih
  set k : ℤ := (ax + az) / Q
  set az0 : ℤ := az - k * Q
  have haz_eq : az = az0 + k * Q := by dsimp only [az0]; ring
  have hmod : ax + az0 = (ax + az) % Q := by
    have := Int.mul_ediv_add_emod (ax + az) Q
    dsimp only [az0, k]; linarith
  have hmod_nn : 0 ≤ ax + az0 := by rw [hmod]; exact Int.emod_nonneg _ (by omega)
  have hmod_lt : ax + az0 < Q := by rw [hmod]; exact Int.emod_lt_of_pos _ hQ
  have hstrip : (0 < ax + az0 ∧ ax + az0 < Q) ∨ (sx * sz = -1 ∧ ax + az0 = 0) := by
    rcases eq_or_lt_of_le hmod_nn with hzero | hpos
    · right
      have hdvd : Q ∣ (ax + az) := Int.dvd_of_emod_eq_zero (by rw [← hmod, ← hzero])
      have hsne : sx * sz ≠ 1 := fun hs1 ↦ hnd ⟨hs1, hdvd⟩
      have hsxz : (sx * sz) ^ 2 = 1 := by
        calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
          _ = 1 := by rw [hsx, hsz, mul_one]
      have hsneg : sx * sz = -1 := by
        have : (sx * sz - 1) * (sx * sz + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h1 | h1 <;> omega
      exact ⟨hsneg, hzero.symm⟩
    · exact Or.inl ⟨hpos, hmod_lt⟩
  rw [haz_eq]
  exact hshift_eq az0 k (jTheta_mul_appellM_eq_basis_strip hsx ax hsz az0 hQ hstrip)

/-! ### Section 4: Hickerson–Mortenson Cleared-Denominator Change-of-`z` Theorem -/

/-- **Hickerson–Mortenson Appell–Lerch Change-of-`z` Theorem** (cleared denominators, over `LSQ`):
for `sx² = sz₁² = sz₂² = 1`, `0 < Q`, `¬(Q ∣ ax)`, `¬(sx * sz₁ = 1 ∧ Q ∣ (ax + az₁))`, and
`¬(sx * sz₂ = 1 ∧ Q ∣ (ax + az₂))`:
$$j(x z_1; q^Q) j(x z_2; q^Q) \bigl(j(z_2; q^Q) M(x, Q, z_1) - j(z_1; q^Q) M(x, Q, z_2)\bigr)
  = z_2 (q^Q; q^Q)_\infty^3 j(z_1 / z_2; q^Q) j(x z_1 z_2; q^Q).$$ -/
theorem appellM_change_z {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz₁ sz₂ : ℤ} (hsz₁ : sz₁ ^ 2 = 1) (hsz₂ : sz₂ ^ 2 = 1) (az₁ az₂ : ℤ)
    {Q : ℤ} (hQ : 0 < Q)
    (hnd_x : ¬ (Q ∣ ax))
    (hnd₁ : ¬ (sx * sz₁ = 1 ∧ Q ∣ (ax + az₁)))
    (hnd₂ : ¬ (sx * sz₂ = 1 ∧ Q ∣ (ax + az₂))) :
    jTheta (sx * sz₁) (ax + az₁) Q hQ * jTheta (sx * sz₂) (ax + az₂) Q hQ *
      (jTheta sz₂ az₂ Q hQ * appellM hsx ax Q hsz₁ az₁ hQ -
       jTheta sz₁ az₁ Q hQ * appellM hsx ax Q hsz₂ az₂ hQ) =
    zC sz₂ * qPow az₂ * (toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3 *
      jTheta (sz₁ * sz₂) (az₁ - az₂) Q hQ * jTheta (sx * sz₁ * sz₂) (ax + az₁ + az₂) Q hQ := by
  have h2Q : 0 < 2 * Q := by omega
  set e₀₀ := jTheta (-sx) ax (2 * Q) h2Q
  set e₁₀ := jTheta (-sx) (Q + ax) (2 * Q) h2Q
  set e₀₁ := jTheta (-sx) (ax + 2 * az₁) (2 * Q) h2Q
  set e₁₁ := zC sz₁ * qPow az₁ * jTheta (-sx) (Q + ax + 2 * az₁) (2 * Q) h2Q
  set e₀₂ := jTheta (-sx) (ax + 2 * az₂) (2 * Q) h2Q
  set e₁₂ := zC sz₂ * qPow az₂ * jTheta (-sx) (Q + ax + 2 * az₂) (2 * Q) h2Q
  -- Basis expansions of H(z₁), H(z₂), and H(1)
  have hH₁ := jTheta_mul_appellM_eq_basis hsx ax hsz₁ az₁ hQ hnd₁
  have hH₂ := jTheta_mul_appellM_eq_basis hsx ax hsz₂ az₂ hQ hnd₂
  have hH₀ : cH sx ax Q hQ 0 * e₀₀ + cH sx ax Q hQ 1 * e₁₀ =
      -((toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3) := by
    have hnd₀ : ¬ (sx * 1 = 1 ∧ Q ∣ (ax + 0)) := by intro ⟨_, hd⟩; exact hnd_x (by simpa using hd)
    have hb := jTheta_mul_appellM_eq_basis hsx ax (by norm_num : (1 : ℤ) ^ 2 = 1) 0 hQ hnd₀
    rw [mul_one, add_zero, appellM_at_one hsx ax hQ, mul_neg, kronecker_appell hsx hQ hnd_x,
      zC_one, qPow_zero, one_mul, one_mul, mul_zero, add_zero, add_zero] at hb
    exact hb.symm
  -- Schröter expansions of G(z) = j(x z; Q) * j(z; Q)
  have hG : ∀ (sz : ℤ) (hsz : sz ^ 2 = 1) (az : ℤ),
      jTheta (sx * sz) (ax + az) Q hQ * jTheta sz az Q hQ =
        jTheta (-sx) (ax + 2 * az) (2 * Q) h2Q * e₁₀ -
        (zC sz * qPow az * jTheta (-sx) (Q + ax + 2 * az) (2 * Q) h2Q) * e₀₀ := by
    intro sz hsz az
    have hsxz : (sx * sz) ^ 2 = 1 := by
      calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
        _ = 1 := by rw [hsx, hsz, mul_one]
    have hsch := schroeter_identity hsxz hsz (ax + az) az hQ
    have hsign : -(sx * sz * sz) = -sx := by
      calc -(sx * sz * sz) = -sx * sz ^ 2 := by ring
        _ = -sx := by rw [hsz, mul_one]
    rw [hsign, show ax + az + az = ax + 2 * az by ring, show Q + (ax + az) - az = Q + ax by ring,
      show Q + (ax + az) + az = Q + ax + 2 * az by ring, show ax + az - az = ax by ring] at hsch
    simpa only [e₀₀, e₁₀] using hsch
  have hG₁ := hG sz₁ hsz₁ az₁
  have hG₂ := hG sz₂ hsz₂ az₂
  -- Schröter determinant for (z₂, z₁)
  have hdet := schroeter_det hsx hsz₂ hsz₁ ax az₂ az₁ hQ
  have hdet' : e₀₂ * e₁₁ - e₁₂ * e₀₁ =
      -(zC sz₂ * qPow az₂) * jTheta (sz₁ * sz₂) (az₁ - az₂) Q hQ *
        jTheta (sx * sz₁ * sz₂) (ax + az₁ + az₂) Q hQ := by
    have hs1 : sz₂ * sz₁ = sz₁ * sz₂ := mul_comm sz₂ sz₁
    have hs2 : sx * sz₂ * sz₁ = sx * sz₁ * sz₂ := by ring
    have ha2 : ax + az₂ + az₁ = ax + az₁ + az₂ := by ring
    simpa only [e₀₂, e₁₁, e₁₂, e₀₁, hs1, hs2, ha2] using hdet
  -- Combine by pure commutative ring algebra!
  calc jTheta (sx * sz₁) (ax + az₁) Q hQ * jTheta (sx * sz₂) (ax + az₂) Q hQ *
        (jTheta sz₂ az₂ Q hQ * appellM hsx ax Q hsz₁ az₁ hQ -
         jTheta sz₁ az₁ Q hQ * appellM hsx ax Q hsz₂ az₂ hQ)
      = (jTheta (sx * sz₂) (ax + az₂) Q hQ * jTheta sz₂ az₂ Q hQ) *
          (jTheta (sx * sz₁) (ax + az₁) Q hQ * appellM hsx ax Q hsz₁ az₁ hQ) -
        (jTheta (sx * sz₁) (ax + az₁) Q hQ * jTheta sz₁ az₁ Q hQ) *
          (jTheta (sx * sz₂) (ax + az₂) Q hQ * appellM hsx ax Q hsz₂ az₂ hQ) := by ring
    _ = (e₀₂ * e₁₀ - e₁₂ * e₀₀) * (cH sx ax Q hQ 0 * e₀₁ + cH sx ax Q hQ 1 * e₁₁) -
        (e₀₁ * e₁₀ - e₁₁ * e₀₀) * (cH sx ax Q hQ 0 * e₀₂ + cH sx ax Q hQ 1 * e₁₂) := by
          rw [hG₁, hG₂, hH₁, hH₂]
    _ = (cH sx ax Q hQ 0 * e₀₀ + cH sx ax Q hQ 1 * e₁₀) * (e₀₂ * e₁₁ - e₁₂ * e₀₁) := by ring
    _ = (-((toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3)) *
        (-(zC sz₂ * qPow az₂) * jTheta (sz₁ * sz₂) (az₁ - az₂) Q hQ *
          jTheta (sx * sz₁ * sz₂) (ax + az₁ + az₂) Q hQ) := by rw [hH₀, hdet']
    _ = zC sz₂ * qPow az₂ * (toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3 *
        jTheta (sz₁ * sz₂) (az₁ - az₂) Q hQ * jTheta (sx * sz₁ * sz₂) (ax + az₁ + az₂) Q hQ := by ring

end LostNotebook.Core.HickersonG
