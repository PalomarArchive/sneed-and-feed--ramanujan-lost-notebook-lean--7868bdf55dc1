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

private lemma coeff_lsSum_eq_zero_of_all {f : ℤ → LSQ} (hf : IsSummableLS f) {d : ℤ}
    (h0 : ∀ k : ℤ, (f k).coeff d = 0) : (lsSum f hf).coeff d = 0 := by
  rw [coeff_lsSum_eq_Icc hf (M := 0) (fun k _ ↦ h0 k)]; simp [h0 0]

private lemma jTheta_mul_appellM_strip_core {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (skip0 : Bool)
    (hpos : ∀ r' : ℤ, (if skip0 then 1 else 0) ≤ r' → 0 < ax + az + Q * r')
    (hneg : ∀ r' : ℤ, r' < 0 → ax + az + Q * r' < 0)
    (hj_nn : ∀ m : ℤ, 0 ≤ jExp Q (ax + az) m)
    {fM : ℤ → LSQ} (hfM : IsSummableLS fM)
    (hfM_eq : ∀ r : ℤ, fM r = if skip0 = true ∧ r = 1 then 0
      else zSignPow (-sz) r * qPow (jExp Q az r) * invOneSub (sx * sz) (ax + az + Q * (r - 1)))
    {gC : ℤ → LSQ} (hgC : IsSummableLS gC)
    (hgC_eq : ∀ n : ℤ, gC n = (if skip0 then cH sx ax Q hQ n - cHRow sx ax Q hQ n 0 else cH sx ax Q hQ n) *
      zSignPow sz n * qPow (az * n)) :
    jTheta (sx * sz) (ax + az) Q hQ * lsSum fM hfM = lsSum gC hgC := by
  have hsxz : (sx * sz) ^ 2 = 1 := by rw [mul_pow, hsx, hsz, mul_one]
  set rmin : ℤ := if skip0 then 1 else 0
  ext d
  obtain ⟨Bm, Cm, hBm⟩ := quad_exp_ge_linear_jExp' hQ (ax + az)
  obtain ⟨Br, Cr, hBr⟩ := quad_exp_ge_linear_jExp' hQ az
  have hlowJ : ∀ e < 0, (jTheta (sx * sz) (ax + az) Q hQ).coeff e = 0 := fun e he ↦
    coeff_lsSum_eq_zero_of_all (isSummableLS_jTheta _ _ hQ) fun m ↦
      coeff_zSignPow_qPow_zero' _ m _ e (by have := hj_nn m; omega)
  have hlowM : ∀ e < Br, (lsSum fM hfM).coeff e = 0 := fun e he ↦
    coeff_lsSum_eq_zero_of_all hfM fun r ↦ by
      rw [hfM_eq r]; split_ifs
      · simp
      · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
          coeff_invOneSub_eq_zero_of_lt_zero hsxz _ _ (by have := (hBr r).1; omega), mul_zero]
  obtain ⟨Ln, hLn⟩ := hgC.finCutoff d
  set M : ℕ := d.natAbs + Br.natAbs + Cm + Cr + Ln + 4
  set N : ℕ := 3 * M + 4
  let T : ℤ → ℤ → ℤ → ℚ := fun m r' k ↦
    if rmin ≤ r' ∧ 0 ≤ k then
      (zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
        qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d
    else if r' < 0 ∧ k < 0 then
      -(zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
        qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d
    else 0
  have hnn_rk : ∀ {r' k : ℤ}, ((rmin ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)) →
      (k.natAbs : ℤ) ≤ (ax + az + Q * r') * k := by
    intro r' k hrk
    rcases hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 1 ≤ ax + az + Q * r' := by have := hpos r' h1; omega
      have : (k.natAbs : ℤ) = k := by omega
      nlinarith
    · have : ax + az + Q * r' ≤ -1 := by have := hneg r' h1; omega
      have : (k.natAbs : ℤ) = -k := by omega
      nlinarith
  have hLHS_eq : (jTheta (sx * sz) (ax + az) Q hQ * lsSum fM hfM).coeff d =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T m r' k := by
    rw [coeff_mul_eq_sum_Icc _ _ hlowJ hlowM d]
    have hJ_e : ∀ e ∈ Finset.Icc (0 : ℤ) (d - Br), (jTheta (sx * sz) (ax + az) Q hQ).coeff e =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (zSignPow (-(sx * sz)) m * qPow (jExp Q (ax + az) m)).coeff e := by
      intro e he; simp only [Finset.mem_Icc] at he
      exact coeff_lsSum_eq_Icc (isSummableLS_jTheta _ _ hQ) (M := M) fun m hm ↦
        coeff_zSignPow_qPow_zero' _ m _ e (by have := (hBm m).2 e (by omega); omega)
    have hM_e : ∀ e ∈ Finset.Icc (0 : ℤ) (d - Br), (lsSum fM hfM).coeff (d - e) =
        ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if rmin ≤ r' ∧ 0 ≤ k then
            (zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
              qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e)
          else if r' < 0 ∧ k < 0 then
            -(zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
              qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e)
          else 0 := by
      intro e he; simp only [Finset.mem_Icc] at he
      rw [← lsSum_shift hfM 1, coeff_lsSum_eq_Icc (isSummableLS_shift hfM 1) (M := M) fun r' hr' ↦ by
        rw [hfM_eq (r' + 1)]; split_ifs
        · simp
        · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
            coeff_invOneSub_eq_zero_of_lt_zero hsxz _ _ (by
              have : (r' + 1).natAbs ≥ r'.natAbs - 1 := by omega
              have := (hBr (r' + 1)).2 (d - e) (by omega); omega), mul_zero]]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [hfM_eq (r' + 1)]
      by_cases hskip : skip0 = true ∧ r' + 1 = 1
      · rw [ite_eq_left hskip, HahnSeries.coeff_zero]
        refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
        have hr0 : r' = 0 := by omega
        have hrm1 : rmin = 1 := by simp [rmin, hskip.1]
        split_ifs <;> first | omega | rfl
      · rw [ite_eq_right hskip, show ax + az + Q * (r' + 1 - 1) = ax + az + Q * r' by ring]
        by_cases hr'p : rmin ≤ r'
        · have har_pos : 0 < ax + az + Q * r' := hpos r' hr'p
          rw [invOneSub_pos hsxz har_pos, ← lsSum_mul_left,
            coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_geom_pos (sx * sz) har_pos)) (M := M) fun k hk ↦ by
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
          · rw [ite_eq_left hk0, ite_eq_left ⟨hr'p, hk0⟩]; congr 1; rw [← qPow_mul_qPow]; ring
          · rw [ite_eq_right hk0, ite_eq_right (by intro h; exact hk0 h.2),
              ite_eq_right (by intro h; cases skip0 <;> simp [rmin] at hr'p <;> omega),
              mul_zero, HahnSeries.coeff_zero]
        · have hr'lt : r' < 0 := by cases skip0 <;> simp [rmin] at hr'p hskip <;> omega
          have har_neg : ax + az + Q * r' < 0 := hneg r' hr'lt
          rw [invOneSub_neg hsxz har_neg, ← lsSum_mul_left,
            coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_geom_neg (sx * sz) har_neg)) (M := M) fun k hk ↦ by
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
          · rw [ite_eq_left hk0, ite_eq_right (by intro h; exact hr'p h.1), ite_eq_left ⟨hr'lt, hk0⟩,
              ← HahnSeries.coeff_neg]; congr 1; rw [← qPow_mul_qPow]; ring
          · rw [ite_eq_right hk0, ite_eq_right (by intro h; exact hr'p h.1),
              ite_eq_right (by intro h; exact hk0 h.2), mul_zero, HahnSeries.coeff_zero]
    rw [Finset.sum_congr rfl fun e he ↦ by rw [hJ_e e he, hM_e e he]]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm_eq : ∀ (sg : ℚ), ((rmin ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)) →
        (∑ e ∈ Finset.Icc (0 : ℤ) (d - Br),
          (zSignPow (-(sx * sz)) m * qPow (jExp Q (ax + az) m)).coeff e *
          (sg * (zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
            qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff (d - e))) =
        sg * (zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
          qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d := by
      intro sg hrk
      have hre : zSignPow (-(sx * sz)) m * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
          qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
          zSignPow (-(sx * sz)) m * (zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
            qPow (jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k))) := by ring
      by_cases hmem : jExp Q (ax + az) m ∈ Finset.Icc (0 : ℤ) (d - Br)
      · rw [Finset.sum_eq_single (jExp Q (ax + az) m)]
        · rw [hre, show zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
              qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
              zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
                qPow (jExp Q az (r' + 1) + (ax + az + Q * r') * k)) by ring]
          simp only [coeff_zSignPow_mul, coeff_qPow, ite_true, mul_one]
          by_cases heq : jExp Q az (r' + 1) + (ax + az + Q * r') * k = d - jExp Q (ax + az) m
          · rw [ite_eq_left heq, ite_eq_left (by omega : jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k = d)]; ring
          · rw [ite_eq_right heq, ite_eq_right (by omega : jExp Q (ax + az) m + jExp Q az (r' + 1) + (ax + az + Q * r') * k ≠ d)]; ring
        · intro e _ hne; rw [coeff_zSignPow_qPow_zero' _ m _ e (Ne.symm hne), zero_mul]
        · intro hnot; exact absurd hmem hnot
      · have hgt : d - Br < jExp Q (ax + az) m := by
          simp only [Finset.mem_Icc] at hmem; have := hj_nn m; omega
        rw [Finset.sum_eq_zero fun e he ↦ by
            simp only [Finset.mem_Icc] at he
            rw [coeff_zSignPow_qPow_zero' _ m _ e (by omega), zero_mul],
          hre, coeff_zSignPow_mul, coeff_zSignPow_mul,
          coeff_zSignPow_qPow_zero' _ k _ d (by
            have hB := (hBr (r' + 1)).1; have := hnn_rk hrk; omega)]; ring
    dsimp only [T]
    split_ifs with h1 h2
    · simpa only [one_mul] using hterm_eq 1 (Or.inl h1)
    · simpa only [neg_one_mul] using hterm_eq (-1) (Or.inr h2)
    · simp
  have hRHS_eq : (lsSum gC hgC).coeff d =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T (n - 1 - r' - k) r' k := by
    rw [coeff_lsSum_eq_Icc hgC (M := N) (fun n hn ↦ hLn n (by omega))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hgC_eq n, show (if skip0 then cH sx ax Q hQ n - cHRow sx ax Q hQ n 0 else cH sx ax Q hQ n) *
        zSignPow sz n * qPow (az * n) =
        zSignPow sz n * (qPow (az * n) * (if skip0 then cH sx ax Q hQ n - cHRow sx ax Q hQ n 0 else cH sx ax Q hQ n)) by ring,
      coeff_zSignPow_mul, coeff_qPow_mul]
    have hterm_rk_zero : ∀ r' k : ℤ, ((rmin ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)) →
        (M < r'.natAbs ∨ M < k.natAbs) →
        (zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k)).coeff (d - az * n) = 0 := by
      intro r' k hrk hbig
      rw [mul_assoc, coeff_zSignPow_mul, coeff_zSignPow_qPow_zero' sx _ _ (d - az * n) (by
        intro heq
        have heq' : jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k = d := by
          have := @cHExp_eq_appell Q ax az n r' k; omega
        have hnn1 := hj_nn (n - 1 - r' - k)
        have hB := (hBr (r' + 1)).1
        have hnn3 := hnn_rk hrk
        rcases hbig with hr_big | hk_big
        · have : (r' + 1).natAbs ≥ r'.natAbs - 1 := by omega
          have := (hBr (r' + 1)).2 d (by omega); omega
        · omega), mul_zero]
    have hcH_trunc : (if skip0 then cH sx ax Q hQ n - cHRow sx ax Q hQ n 0 else cH sx ax Q hQ n).coeff (d - az * n) =
        ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if skip0 = true ∧ r' = 0 then 0 else (cHRow sx ax Q hQ n r').coeff (d - az * n) := by
      have hfull : (cH sx ax Q hQ n).coeff (d - az * n) =
          ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (cHRow sx ax Q hQ n r').coeff (d - az * n) := by
        unfold cH
        exact coeff_lsSum_eq_Icc (isSummableLS_cH sx ax Q hQ n) (M := M) fun r' hr' ↦
          coeff_lsSum_eq_zero_of_all (isSummableLS_cHRow hQ sx ax n r') fun k ↦ by
            have hr'rm : 0 ≤ r' → rmin ≤ r' := by cases skip0; · simp [rmin]
                                                  · simp [rmin]; omega
            split_ifs with h1 h2 h3
            · rw [HahnSeries.coeff_neg, hterm_rk_zero r' k (Or.inl ⟨hr'rm h1, h2⟩) (Or.inl hr'), neg_zero]
            · simp
            · exact hterm_rk_zero r' k (Or.inr ⟨by omega, h3⟩) (Or.inl hr')
            · simp
      cases skip0
      · simp [hfull]
      · simp only [ite_true, true_and, HahnSeries.coeff_sub, hfull]
        have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by simp only [Finset.mem_Icc]; omega
        rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem, ite_eq_left rfl,
          zero_add, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun x hx ↦ (ite_eq_right (Finset.mem_erase.mp hx).1).symm
    rw [hcH_trunc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    by_cases hskip0 : skip0 = true ∧ r' = 0
    · rw [ite_eq_left hskip0, mul_zero]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      have hrm1 : rmin = 1 := by simp [rmin, hskip0.1]
      dsimp only [T]; split_ifs <;> first | omega | rfl
    · rw [ite_eq_right hskip0]
      have hr'iff : 0 ≤ r' ↔ rmin ≤ r' := by cases skip0; · simp [rmin]
                                             · simp [rmin] at hskip0 ⊢; omega
      unfold cHRow
      rw [coeff_lsSum_eq_Icc (isSummableLS_cHRow hQ sx ax n r') (M := M) (fun k hk ↦ by
        split_ifs with h1 h2 h3
        · rw [HahnSeries.coeff_neg, hterm_rk_zero r' k (Or.inl ⟨hr'iff.mp h1, h2⟩) (Or.inr hk), neg_zero]
        · simp
        · exact hterm_rk_zero r' k (Or.inr ⟨by omega, h3⟩) (Or.inr hk)
        · simp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [T]
      have hconv : ∀ (f : LSQ),
          (if n % 2 = 0 then (1 : ℚ) else (sz : ℚ)) * f.coeff (d - az * n) =
          (f * zSignPow sz n * qPow (az * n)).coeff d := fun f ↦ by
        rw [show f * zSignPow sz n * qPow (az * n) = zSignPow sz n * (qPow (az * n) * f) by ring,
          coeff_zSignPow_mul, coeff_qPow_mul]
      have hsign := cH_sign_eq_appell hsx hsz n r' k
      have hexp := @cHExp_eq_appell Q ax az n r' k
      by_cases h1 : 0 ≤ r'
      · rw [ite_eq_left h1]
        by_cases h2 : 0 ≤ k
        · rw [ite_eq_left h2, hconv, ite_eq_left ⟨hr'iff.mp h1, h2⟩]; congr 1
          calc -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k)) *
                zSignPow sz n * qPow (az * n)
              = -(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * zSignPow sz n) *
                (qPow (cHExp Q ax n r' k) * qPow (az * n)) := by ring
            _ = _ := by rw [hsign, qPow_mul_qPow, hexp]
        · rw [ite_eq_right h2, HahnSeries.coeff_zero, mul_zero,
            ite_eq_right (by intro h; exact h2 h.2), ite_eq_right (by intro h; omega)]
      · rw [ite_eq_right h1]
        by_cases h3 : k < 0
        · rw [ite_eq_left h3, hconv, ← HahnSeries.coeff_neg,
            ite_eq_right (by intro h; exact h1 (hr'iff.mpr h.1)), ite_eq_left ⟨by omega, h3⟩]; congr 1
          calc zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * qPow (cHExp Q ax n r' k) *
                zSignPow sz n * qPow (az * n)
              = -(-(zSignPow (-1) (n - 1 - k) * zSignPow sx (n - 1 - r') * zSignPow sz n) *
                (qPow (cHExp Q ax n r' k) * qPow (az * n))) := by ring
            _ = _ := by rw [hsign, qPow_mul_qPow, hexp]
        · rw [ite_eq_right h3, HahnSeries.coeff_zero, mul_zero,
            ite_eq_right (by intro h; exact h1 (hr'iff.mpr h.1)), ite_eq_right (by intro h; exact h3 h.2)]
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
      rcases p₁ with ⟨m1, r1, k1⟩; rcases p₂ with ⟨m2, r2, k2⟩
      simp only [φ, Prod.mk.injEq] at h ⊢; omega)]
    simp only [S₁, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [φ, show m + 1 + r' + k - 1 - r' - k = m by ring]
  rw [h1, show (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r' ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), T (n - 1 - r' - k) r' k) =
      ∑ q ∈ S₂, T (q.1 - 1 - q.2.1 - q.2.2) q.2.1 q.2.2 by simp only [S₂, Finset.sum_product]]
  refine Finset.sum_subset hsub fun q hq hnot ↦ ?_
  rcases q with ⟨n, r', k⟩
  simp only [S₂, Finset.mem_product, Finset.mem_Icc] at hq
  dsimp only [T]
  by_cases hcond : (rmin ≤ r' ∧ 0 ≤ k) ∨ (r' < 0 ∧ k < 0)
  · have hzero : (zSignPow (-(sx * sz)) (n - 1 - r' - k) * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
        qPow (jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k)).coeff d = 0 := by
      rw [show zSignPow (-(sx * sz)) (n - 1 - r' - k) * zSignPow (-sz) (r' + 1) * zSignPow (sx * sz) k *
          qPow (jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k) =
          zSignPow (-(sx * sz)) (n - 1 - r' - k) * (zSignPow (-sz) (r' + 1) * (zSignPow (sx * sz) k *
            qPow (jExp Q (ax + az) (n - 1 - r' - k) + jExp Q az (r' + 1) + (ax + az + Q * r') * k))) by ring,
        coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_zSignPow_qPow_zero' _ k _ d (by
          intro heq
          have hB := (hBr (r' + 1)).1; have hnn3 := hnn_rk hcond
          have hm_bd : (n - 1 - r' - k).natAbs ≤ M := by
            by_contra hgt; have := (hBm (n - 1 - r' - k)).2 (d - Br) (by omega); omega
          apply hnot
          refine Finset.mem_image.mpr ⟨(n - 1 - r' - k, r', k), ?_, ?_⟩
          · simp only [S₁, Finset.mem_product, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hq.2.1, hq.2.2⟩
          · simp only [φ, Prod.mk.injEq, and_true]; ring), mul_zero, mul_zero]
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
  rw [← theta_deg2_evalZ_eq_basis hsx ax hQ (cH sx ax Q hQ) (cH_rec hsx ax hQ) sz az hsz
    (isSummableLS_cH_evalZ hsx ax hQ hsz az)]
  rcases hstrip with ⟨hpos, hlt⟩ | ⟨hsneg, h0⟩
  · exact jTheta_mul_appellM_strip_core hsx ax hsz az hQ false
      (fun r' hr' ↦ by simp at hr'; nlinarith) (fun r' hr' ↦ by nlinarith)
      (fun m ↦ by
        unfold jExp; have h2 := two_mul_div_two_mul_pred m
        rcases le_or_gt 0 m with hm | hm
        · have : 0 ≤ m * (m - 1) := by rcases eq_or_lt_of_le hm with rfl | h <;> nlinarith
          have : 0 ≤ m * (m - 1) / 2 := by omega
          nlinarith
        · have : 2 * (-m) ≤ m * (m - 1) := by nlinarith
          have : -m ≤ m * (m - 1) / 2 := by omega
          nlinarith)
      (isSummableLS_appellM hsx ax hsz az hQ) (fun _ ↦ by simp)
      (isSummableLS_cH_evalZ hsx ax hQ hsz az) (fun _ ↦ by simp)
  · have hsz_eq : sz = -sx := by
      have := congrArg (sx * ·) hsneg; have hsx2 : sx * sx = 1 := by rw [← sq]; exact hsx
      nlinarith
    have haz_eq : az = -ax := by omega
    have hsum_Mne : IsSummableLS (fun r : ℤ ↦
        if r = 1 then 0 else zSignPow (-sz) r * qPow (jExp Q az r) * invOneSub (sx * sz) (ax + az + Q * (r - 1))) := by
      obtain ⟨B, hB⟩ := (isSummableLS_appellM hsx ax hsz az hQ).bddBelow
      refine ⟨⟨B, fun r d hd ↦ ?_⟩, fun d ↦ ?_⟩
      · split_ifs; · simp
        · exact hB r d hd
      · obtain ⟨M, hM⟩ := (isSummableLS_appellM hsx ax hsz az hQ).finCutoff d
        refine ⟨M, fun r hr ↦ ?_⟩
        split_ifs; · simp
        · exact hM r hr
    have hM_split : appellM hsx ax Q hsz az hQ =
        lsSum _ hsum_Mne + zSignPow (-sz) 1 * qPow (jExp Q az 1) * invOneSub (-1) 0 := by
      ext d; unfold appellM; rw [HahnSeries.coeff_add]
      obtain ⟨M1, hM1⟩ := (isSummableLS_appellM hsx ax hsz az hQ).finCutoff d
      set M : ℕ := M1 + 2
      rw [coeff_lsSum_eq_Icc (isSummableLS_appellM hsx ax hsz az hQ) (M := M) (fun r hr ↦ hM1 r (by omega)),
        coeff_lsSum_eq_Icc hsum_Mne (M := M) (fun r hr ↦ by split_ifs; · simp
                                                            · exact hM1 r (by omega))]
      have h1mem : (1 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by simp only [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h1mem, ite_eq_left rfl,
        HahnSeries.coeff_zero, zero_add, add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun r hr ↦ by rw [ite_eq_right (Finset.mem_erase.mp hr).1]
      · rw [hsneg, h0, show 0 + Q * (1 - 1) = 0 by ring]
    have hcH0_rew : ∀ n : ℤ, cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n) =
        (zC sx * qPow (-ax)) * -(zSignPow (-1) n * tailJ Q hQ n) := fun n ↦ by
      rw [cHRow_zero_eq_tailJ sx ax Q hQ n, hsz_eq, haz_eq]
      have hsign : zSignPow sx (n - 1) * zSignPow (-sx) n = zC sx * zSignPow (-1) n := by
        rw [show -sx = (-1) * sx by ring, zSignPow_mul_sign,
          show zSignPow sx (n - 1) * (zSignPow (-1) n * zSignPow sx n) =
            zSignPow (-1) n * (zSignPow sx (n - 1) * zSignPow sx n) by ring,
          ← zSignPow_add hsx, show (n - 1) + n = 2 * (n - 1) + 1 by ring, zSignPow_two_mul_add_one]; ring
      have hq : qPow (ax * (n - 1)) * qPow (-ax * n) = qPow (-ax) := by rw [qPow_mul_qPow]; congr 1; ring
      linear_combination -(qPow (-ax) * tailJ Q hQ n) * hsign
        -(zSignPow sx (n - 1) * zSignPow (-sx) n * tailJ Q hQ n) * hq
    have hsum_cH0 : IsSummableLS (fun n : ℤ ↦ cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) := by
      rw [show (fun n : ℤ ↦ cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) =
          (fun n : ℤ ↦ (zC sx * qPow (-ax)) * -(zSignPow (-1) n * tailJ Q hQ n)) from funext hcH0_rew]
      exact isSummableLS_mul_left _ (isSummableLS_alt_tailJ Q hQ)
    have hr0_eq : lsSum (fun n : ℤ ↦ cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) hsum_cH0 =
        jTheta (sx * sz) (ax + az) Q hQ * (zSignPow (-sz) 1 * qPow (jExp Q az 1) * invOneSub (-1) 0) := by
      rw [lsSum_congr hsum_cH0 (isSummableLS_mul_left (zC sx * qPow (-ax)) (isSummableLS_alt_tailJ Q hQ)) hcH0_rew,
        lsSum_mul_left (zC sx * qPow (-ax)) (isSummableLS_alt_tailJ Q hQ), lsSum_alt_tailJ Q hQ, hsneg, h0, hsz_eq, haz_eq, neg_neg,
        zSignPow_one, show jExp Q (-ax) 1 = -ax by unfold jExp; simp]; ring
    have hsum_cHne : IsSummableLS (fun n : ℤ ↦
        (cH sx ax Q hQ n - cHRow sx ax Q hQ n 0) * zSignPow sz n * qPow (az * n)) := by
      rw [show (fun n : ℤ ↦ (cH sx ax Q hQ n - cHRow sx ax Q hQ n 0) * zSignPow sz n * qPow (az * n)) =
          (fun n : ℤ ↦ cH sx ax Q hQ n * zSignPow sz n * qPow (az * n) -
            cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) by funext n; ring]
      exact isSummableLS_sub (isSummableLS_cH_evalZ hsx ax hQ hsz az) hsum_cH0
    have hRHS_split : lsSum (fun n : ℤ ↦ cH sx ax Q hQ n * zSignPow sz n * qPow (az * n))
        (isSummableLS_cH_evalZ hsx ax hQ hsz az) =
        lsSum _ hsum_cHne + lsSum (fun n : ℤ ↦ cHRow sx ax Q hQ n 0 * zSignPow sz n * qPow (az * n)) hsum_cH0 := by
      rw [← lsSum_add]; exact lsSum_congr _ _ fun n ↦ by ring
    rw [hM_split, mul_add, hRHS_split, hr0_eq]; congr 1
    exact jTheta_mul_appellM_strip_core hsx ax hsz az hQ true
      (fun r' hr' ↦ by simp at hr'; rw [h0]; nlinarith) (fun r' hr' ↦ by rw [h0]; nlinarith)
      (fun m ↦ by
        unfold jExp; have h2 := two_mul_div_two_mul_pred m; rw [h0, zero_mul, add_zero]
        have : 0 ≤ m * (m - 1) := by rcases le_or_gt m 0 with h | h <;> nlinarith
        have : 0 ≤ m * (m - 1) / 2 := by omega
        nlinarith)
      hsum_Mne (fun _ ↦ by simp) hsum_cHne (fun _ ↦ by simp)

/-- **Unconditional Degree-2 Basis Expansion** for `j(x z; q^Q) * appellM(x, Q, z)`:
holds for EVERY `(sz, az)` with `¬(sx * sz = 1 ∧ Q ∣ (ax + az))`. -/
theorem jTheta_mul_appellM_eq_basis {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd : ¬ (sx * sz = 1 ∧ Q ∣ (ax + az))) :
    jTheta (sx * sz) (ax + az) Q hQ * appellM hsx ax Q hsz az hQ =
      cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * az) (2 * Q) (by omega) +
      cH sx ax Q hQ 1 * (zC sz * qPow az * jTheta (-sx) (Q + ax + 2 * az) (2 * Q) (by omega)) := by
  have hnsx : (-sx) ^ 2 = 1 := by rw [neg_sq, hsx]
  have h2Q : 0 < 2 * Q := by omega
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
    exact ⟨fun heq ↦ by linear_combination zC sx * qPow (-ax - 2 * b) * heq, fun heq ↦ by
      have hdiff : zC sx * qPow (-ax - 2 * b) *
          (jTheta (sx * sz) (ax + b) Q hQ * appellM hsx ax Q hsz b hQ -
            (cH sx ax Q hQ 0 * jTheta (-sx) (ax + 2 * b) (2 * Q) h2Q +
             cH sx ax Q hQ 1 * (zC sz * qPow b * jTheta (-sx) (Q + ax + 2 * b) (2 * Q) h2Q))) = 0 := by
        linear_combination heq
      linear_combination (mul_eq_zero.mp hdiff).resolve_left hunit⟩
  set k : ℤ := (ax + az) / Q
  set az0 : ℤ := az - k * Q
  have hmod : ax + az0 = (ax + az) % Q := by
    have := Int.mul_ediv_add_emod (ax + az) Q; dsimp only [az0, k]; linarith
  have hmod_nn : 0 ≤ ax + az0 := by rw [hmod]; exact Int.emod_nonneg _ (by omega)
  have hmod_lt : ax + az0 < Q := by rw [hmod]; exact Int.emod_lt_of_pos _ hQ
  have hstrip : (0 < ax + az0 ∧ ax + az0 < Q) ∨ (sx * sz = -1 ∧ ax + az0 = 0) := by
    rcases eq_or_lt_of_le hmod_nn with hzero | hpos
    · right
      have hsne : sx * sz ≠ 1 := fun hs1 ↦ hnd ⟨hs1, Int.dvd_of_emod_eq_zero (by rw [← hmod, ← hzero])⟩
      have hsxz : (sx * sz) ^ 2 = 1 := by rw [mul_pow, hsx, hsz, mul_one]
      have : (sx * sz - 1) * (sx * sz + 1) = 0 := by nlinarith
      exact ⟨by rcases mul_eq_zero.mp this with h1 | h1 <;> omega, hzero.symm⟩
    · exact Or.inl ⟨hpos, hmod_lt⟩
  rw [show az = az0 + k * Q by dsimp only [az0]; ring]
  have hbase := jTheta_mul_appellM_eq_basis_strip hsx ax hsz az0 hQ hstrip
  induction k using Int.induction_on with
  | zero => simpa using hbase
  | succ m ih =>
    rw [show az0 + ((m : ℤ) + 1) * Q = (az0 + (m : ℤ) * Q) + Q by ring]
    exact (hstep_one _).mp ih
  | pred m ih =>
    have hstep := (hstep_one (az0 + (-(m : ℤ) - 1) * Q)).mpr
    rw [show az0 + (-(m : ℤ) - 1) * Q + Q = az0 + -(m : ℤ) * Q by ring] at hstep
    exact hstep ih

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
  have hH₁ := jTheta_mul_appellM_eq_basis hsx ax hsz₁ az₁ hQ hnd₁
  have hH₂ := jTheta_mul_appellM_eq_basis hsx ax hsz₂ az₂ hQ hnd₂
  have hH₀ : cH sx ax Q hQ 0 * e₀₀ + cH sx ax Q hQ 1 * e₁₀ =
      -((toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3) := by
    have hb := jTheta_mul_appellM_eq_basis hsx ax (by norm_num : (1 : ℤ) ^ 2 = 1) 0 hQ
      (fun ⟨_, hd⟩ ↦ hnd_x (by simpa using hd))
    rw [mul_one, add_zero, appellM_at_one hsx ax hQ, mul_neg, kronecker_appell hsx hQ hnd_x,
      zC_one, qPow_zero, one_mul, one_mul, mul_zero, add_zero, add_zero] at hb
    exact hb.symm
  have hG : ∀ (sz : ℤ) (hsz : sz ^ 2 = 1) (az : ℤ),
      jTheta (sx * sz) (ax + az) Q hQ * jTheta sz az Q hQ =
        jTheta (-sx) (ax + 2 * az) (2 * Q) h2Q * e₁₀ -
        (zC sz * qPow az * jTheta (-sx) (Q + ax + 2 * az) (2 * Q) h2Q) * e₀₀ := fun sz hsz az ↦ by
    have hsch := schroeter_identity (by rw [mul_pow, hsx, hsz, mul_one] : (sx * sz) ^ 2 = 1) hsz (ax + az) az hQ
    rw [show -(sx * sz * sz) = -sx by linear_combination -sx * hsz,
      show ax + az + az = ax + 2 * az by ring, show Q + (ax + az) - az = Q + ax by ring,
      show Q + (ax + az) + az = Q + ax + 2 * az by ring, show ax + az - az = ax by ring] at hsch
    simpa only [e₀₀, e₁₀] using hsch
  have hdet' : e₀₂ * e₁₁ - e₁₂ * e₀₁ =
      -(zC sz₂ * qPow az₂) * jTheta (sz₁ * sz₂) (az₁ - az₂) Q hQ *
        jTheta (sx * sz₁ * sz₂) (ax + az₁ + az₂) Q hQ := by
    simpa only [e₀₂, e₁₁, e₁₂, e₀₁, mul_comm sz₂ sz₁,
      show sx * sz₂ * sz₁ = sx * sz₁ * sz₂ by ring,
      show ax + az₂ + az₁ = ax + az₁ + az₂ by ring] using schroeter_det hsx hsz₂ hsz₁ ax az₂ az₁ hQ
  have hG₁ := hG sz₁ hsz₁ az₁; have hG₂ := hG sz₂ hsz₂ az₂
  calc jTheta (sx * sz₁) (ax + az₁) Q hQ * jTheta (sx * sz₂) (ax + az₂) Q hQ *
        (jTheta sz₂ az₂ Q hQ * appellM hsx ax Q hsz₁ az₁ hQ -
         jTheta sz₁ az₁ Q hQ * appellM hsx ax Q hsz₂ az₂ hQ)
      = (jTheta (sx * sz₂) (ax + az₂) Q hQ * jTheta sz₂ az₂ Q hQ) *
          (jTheta (sx * sz₁) (ax + az₁) Q hQ * appellM hsx ax Q hsz₁ az₁ hQ) -
        (jTheta (sx * sz₁) (ax + az₁) Q hQ * jTheta sz₁ az₁ Q hQ) *
          (jTheta (sx * sz₂) (ax + az₂) Q hQ * appellM hsx ax Q hsz₂ az₂ hQ) := by ring
    _ = (cH sx ax Q hQ 0 * e₀₀ + cH sx ax Q hQ 1 * e₁₀) * (e₀₂ * e₁₁ - e₁₂ * e₀₁) := by
          rw [hG₁, hG₂, hH₁, hH₂]; ring
    _ = _ := by rw [hH₀, hdet']; ring

end LostNotebook.Core.HickersonG
