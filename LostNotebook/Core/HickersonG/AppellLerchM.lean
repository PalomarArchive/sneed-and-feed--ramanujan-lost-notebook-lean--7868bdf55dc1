/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG.ThetaJ

/-!
# Hickerson's Formal Appell–Lerch Calculus (`invOneSub`, `kroneckerSum`, `appellM`)

Builds the formal Appell–Lerch machinery over `LSQ = HahnSeries ℤ ℚ`:
* `invOneSub s a`: `(1 - s · q^a)⁻¹` in `LSQ` with exact geometric expansions for `a > 0`, `a < 0`,
  and `s = -1, a = 0`, and unconditional support `[0, ∞)`.
* `kroneckerSum hs a Q hQ`: `∑_{r ∈ ℤ} (-1)^r q^{Q r(r+1)/2} / (1 - s q^{a + Q r})`.
* `kronecker_appell`: `j(s q^a; q^Q) · kroneckerSum hs a Q hQ = (q^Q; q^Q)_∞^3` for `¬(Q ∣ a)`.
* `appellM hsx ax Q hsz az hQ`:
  `∑_{r ∈ ℤ} (-sz)^r q^{Q r(r-1)/2 + az r} / (1 - sx sz q^{ax + az + Q(r-1)})`.
* `appellM_shift_z`, `appellM_at_one`, `appellM_inv`: fundamental functional equations.
* `appellM_change_z`: Hickerson–Mortenson cleared-denominator change-of-`z` theorem:
  `j(x z₁; q^Q) j(x z₂; q^Q) (j(z₂; q^Q) M(x, Q, z₁) - j(z₁; q^Q) M(x, Q, z₂))`
  `= z₂ (q^Q; q^Q)_∞^3 j(z₁/z₂; q^Q) j(x z₁ z₂; q^Q)`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.Core.HickersonG

/-! ### Section 1: Formal Geometric Inverses `invOneSub` -/

private lemma coeff_zSignPow_qPow_zero (s n e d : ℤ) (h : e ≠ d) :
    (zSignPow s n * qPow e).coeff d = 0 := by
  rw [coeff_zSignPow_mul, coeff_qPow, show (if e = d then (1 : ℚ) else 0) = 0 from ite_eq_right h,
    mul_zero]

lemma oneSub_ne_zero {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) (h : ¬ (s = 1 ∧ a = 0)) :
    (1 - zC s * qPow a : LSQ) ≠ 0 := fun hz ↦ by
  have hc := congrArg (fun f : LSQ ↦ f.coeff 0) hz
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_zero, coeff_zC_mul, coeff_qPow] at hc
  rcases eq_or_ne a 0 with rfl | ha
  · have : s = -1 := by
      have : (s - 1) * (s + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h1 <;> [exact absurd (by omega) (fun hs1 ↦ h ⟨hs1, rfl⟩); omega]
    rw [this] at hc; norm_num at hc
  · rw [ite_eq_left rfl, ite_eq_right ha] at hc; norm_num at hc

/-- Formal inverse `(1 - s · q^a)⁻¹` in `LSQ`. -/
noncomputable def invOneSub (s a : ℤ) : LSQ :=
  (1 - zC s * qPow a)⁻¹

lemma mul_invOneSub {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) (h : ¬ (s = 1 ∧ a = 0)) :
    (1 - zC s * qPow a) * invOneSub s a = 1 :=
  mul_inv_cancel₀ (oneSub_ne_zero hs a h)

lemma invOneSub_mul {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) (h : ¬ (s = 1 ∧ a = 0)) :
    invOneSub s a * (1 - zC s * qPow a) = 1 :=
  inv_mul_cancel₀ (oneSub_ne_zero hs a h)

lemma invOneSub_one_zero : invOneSub 1 0 = 0 := by
  simp [invOneSub]

lemma invOneSub_neg_one_zero : invOneSub (-1) 0 = HahnSeries.C (2⁻¹ : ℚ) := by
  unfold invOneSub
  have h1 : (1 - zC (-1) * qPow 0 : LSQ) = HahnSeries.C (2 : ℚ) := by
    rw [zC_neg, zC_one, qPow_zero, mul_one, sub_neg_eq_add, ← map_one HahnSeries.C, ← map_add HahnSeries.C]
    norm_num
  rw [h1]
  exact inv_eq_of_mul_eq_one_right (by rw [← map_mul]; norm_num)

lemma coeff_invOneSub_neg_one_zero (d : ℤ) :
    (invOneSub (-1) 0).coeff d = if d = 0 then (2⁻¹ : ℚ) else 0 := by
  rw [invOneSub_neg_one_zero, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases h : d = 0 <;> simp [h]

lemma invOneSub_neg_arg {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) :
    invOneSub s (-a) = -zC s * qPow a * invOneSub s a := by
  by_cases h : s = 1 ∧ a = 0
  · rcases h with ⟨rfl, rfl⟩; simp [invOneSub_one_zero]
  · have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
    have hfac : (1 - zC s * qPow (-a)) * (-zC s * qPow a) = 1 - zC s * qPow a := by
      linear_combination qPow (-a) * qPow a * hs2 +
        (by rw [qPow_mul_qPow, neg_add_cancel, qPow_zero] : qPow (-a) * qPow a = 1)
    exact inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hfac, mul_invOneSub hs a h])

lemma isSummableLS_geom_pos (s : ℤ) {a : ℤ} (ha : 0 < a) :
    IsSummableLS (fun k : ℤ ↦ if 0 ≤ k then zSignPow s k * qPow (a * k) else 0) where
  bddBelow := ⟨0, fun k d hd ↦ by
    split_ifs with hk
    · exact coeff_zSignPow_qPow_zero s k _ d (by have := mul_nonneg ha.le hk; omega)
    · simp⟩
  finCutoff d := ⟨d.natAbs + 1, fun k hk ↦ by
    split_ifs with h0
    · have : d ≤ (d.natAbs : ℤ) := (le_abs_self d).trans (by rw [Int.abs_eq_natAbs])
      have : (k.natAbs : ℤ) = k := by omega
      have : (d.natAbs : ℤ) + 1 < (k.natAbs : ℤ) := by omega
      exact coeff_zSignPow_qPow_zero s k _ d (by nlinarith)
    · simp⟩

lemma isSummableLS_geom_neg (s : ℤ) {a : ℤ} (ha : a < 0) :
    IsSummableLS (fun k : ℤ ↦ if k < 0 then -(zSignPow s k * qPow (a * k)) else 0) where
  bddBelow := ⟨-a, fun k d hd ↦ by
    split_ifs with hk
    · rw [HahnSeries.coeff_neg, coeff_zSignPow_qPow_zero s k _ d (by nlinarith), neg_zero]
    · simp⟩
  finCutoff d := ⟨d.natAbs + 1, fun k hk ↦ by
    split_ifs with hk0
    · have : d ≤ (d.natAbs : ℤ) := (le_abs_self d).trans (by rw [Int.abs_eq_natAbs])
      have : (k.natAbs : ℤ) = -k := by omega
      have : (d.natAbs : ℤ) + 1 < (k.natAbs : ℤ) := by omega
      rw [HahnSeries.coeff_neg, coeff_zSignPow_qPow_zero s k _ d (by nlinarith), neg_zero]
    · simp⟩

lemma coeff_lsSum_geom_pos (s : ℤ) {a : ℤ} (ha : 0 < a) (d : ℤ) :
    (lsSum (fun k : ℤ ↦ if 0 ≤ k then zSignPow s k * qPow (a * k) else 0)
      (isSummableLS_geom_pos s ha)).coeff d =
      if 0 ≤ d ∧ a ∣ d then (if (d / a) % 2 = 0 then (1 : ℚ) else (s : ℚ)) else 0 := by
  rw [coeff_lsSum_eq_Icc (isSummableLS_geom_pos s ha) (M := d.natAbs + 1) fun k hk ↦ by
    split_ifs with h0
    · have : d ≤ (d.natAbs : ℤ) := (le_abs_self d).trans (by rw [Int.abs_eq_natAbs])
      have : (k.natAbs : ℤ) = k := by omega
      have : (d.natAbs : ℤ) + 1 < (k.natAbs : ℤ) := by omega
      exact coeff_zSignPow_qPow_zero s k _ d (by nlinarith)
    · simp]
  by_cases hcond : 0 ≤ d ∧ a ∣ d
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨hd0, ⟨q, hq⟩⟩
    have hq_eq : d / a = q := by rw [hq, Int.mul_ediv_cancel_left q (by omega)]
    have hmem : q ∈ Finset.Icc (-((d.natAbs + 1 : ℕ) : ℤ)) ((d.natAbs + 1 : ℕ) : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      have : d = (d.natAbs : ℤ) := by omega
      constructor <;> nlinarith
    rw [Finset.sum_eq_single q]
    · rw [ite_eq_left (by nlinarith : 0 ≤ q), coeff_zSignPow_mul, coeff_qPow,
        show (if a * q = d then (1 : ℚ) else 0) = 1 from ite_eq_left hq.symm, mul_one, hq_eq]
    · intro k _ hne; split_ifs with hk0
      · exact coeff_zSignPow_qPow_zero s k _ d (fun h ↦ hne (by nlinarith))
      · simp
    · exact fun hnot ↦ absurd hmem hnot
  · rw [ite_eq_right hcond]
    exact Finset.sum_eq_zero fun k _ ↦ by
      split_ifs with hk0
      · exact coeff_zSignPow_qPow_zero s k _ d fun heq ↦ hcond ⟨by nlinarith, ⟨k, heq.symm⟩⟩
      · simp

lemma invOneSub_pos {s : ℤ} (hs : s ^ 2 = 1) {a : ℤ} (ha : 0 < a) :
    invOneSub s a =
      lsSum (fun k : ℤ ↦ if 0 ≤ k then zSignPow s k * qPow (a * k) else 0)
        (isSummableLS_geom_pos s ha) := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext d
  rw [sub_mul, one_mul, mul_assoc, HahnSeries.coeff_sub, coeff_zC_mul, coeff_qPow_mul,
    HahnSeries.coeff_one, coeff_lsSum_geom_pos s ha d, coeff_lsSum_geom_pos s ha (d - a)]
  have hs2q : (s : ℚ) * (s : ℚ) = 1 := by exact_mod_cast (by rw [← sq]; exact hs : s * s = 1)
  rcases eq_or_ne d 0 with rfl | hd0
  · simp; omega
  · rw [ite_eq_right hd0]
    by_cases hcond : 0 ≤ d ∧ a ∣ d
    · rcases hcond with ⟨hd_ge, ⟨q, hq⟩⟩
      have hq1 : 1 ≤ q := by
        rcases lt_trichotomy q 0 with h | rfl | h
        · nlinarith
        · simp at hq; exact absurd hq hd0
        · omega
      have hcond2 : 0 ≤ d - a ∧ a ∣ d - a := ⟨by nlinarith, ⟨q - 1, by linarith⟩⟩
      rw [ite_eq_left ⟨hd_ge, ⟨q, hq⟩⟩, ite_eq_left hcond2,
        show d / a = q by rw [hq, Int.mul_ediv_cancel_left q (by omega)],
        show (d - a) / a = q - 1 by rw [show d - a = a * (q - 1) by linarith, Int.mul_ediv_cancel_left _ (by omega)]]
      rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hpar | hpar
      · simp [hpar, show (q - 1) % 2 ≠ 0 by omega, hs2q]
      · simp [show q % 2 ≠ 0 by omega, show (q - 1) % 2 = 0 by omega]
    · rw [ite_eq_right hcond, ite_eq_right (fun ⟨hge, ⟨q, hq⟩⟩ ↦ hcond ⟨by omega, ⟨q + 1, by linarith⟩⟩),
        mul_zero, sub_self]

lemma coeff_invOneSub_pos {s : ℤ} (hs : s ^ 2 = 1) {a : ℤ} (ha : 0 < a) (d : ℤ) :
    (invOneSub s a).coeff d =
      if 0 ≤ d ∧ a ∣ d then (if (d / a) % 2 = 0 then (1 : ℚ) else (s : ℚ)) else 0 := by
  rw [invOneSub_pos hs ha, coeff_lsSum_geom_pos s ha d]

lemma invOneSub_neg {s : ℤ} (hs : s ^ 2 = 1) {a : ℤ} (ha : a < 0) :
    invOneSub s a =
      lsSum (fun k : ℤ ↦ if k < 0 then -(zSignPow s k * qPow (a * k)) else 0)
        (isSummableLS_geom_neg s ha) := by
  rw [show invOneSub s a = -zC s * qPow (-a) * invOneSub s (-a) by
      simpa [neg_neg] using invOneSub_neg_arg hs (-a),
    invOneSub_pos hs (by omega), ← lsSum_mul_left, ← lsSum_neg_idx (isSummableLS_geom_neg s ha),
    ← lsSum_shift (isSummableLS_neg_idx (isSummableLS_geom_neg s ha)) 1]
  refine lsSum_congr _ _ fun k ↦ ?_
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk, ite_eq_left (by omega : -(k + 1) < 0),
      show zSignPow s (-(k + 1)) = zC s * zSignPow s k by rw [zSignPow_neg, zSignPow_add hs, zSignPow_one]; ring,
      show qPow (a * -(k + 1)) = qPow (-a) * qPow (-a * k) by rw [qPow_mul_qPow]; congr 1; ring]; ring
  · rw [ite_eq_right hk, ite_eq_right (by omega : ¬ (-(k + 1) < 0)), mul_zero]

lemma coeff_invOneSub_eq_zero_of_lt_zero {s : ℤ} (hs : s ^ 2 = 1) (a d : ℤ) (hd : d < 0) :
    (invOneSub s a).coeff d = 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [show invOneSub s a = zC (-s) * (qPow (-a) * invOneSub s (-a)) by
        have := invOneSub_neg_arg hs (-a); rw [neg_neg] at this; rw [this, zC_neg]; ring,
      coeff_zC_mul, coeff_qPow_mul, coeff_invOneSub_pos hs (by omega),
      show (if 0 ≤ d - -a ∧ -a ∣ d - -a then _ else (0 : ℚ)) = 0 from ite_eq_right (by intro ⟨h, _⟩; omega),
      mul_zero]
  · have : s = 1 ∨ s = -1 := by
      have : (s - 1) * (s + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
    rcases this with rfl | rfl
    · rw [invOneSub_one_zero, HahnSeries.coeff_zero]
    · rw [coeff_invOneSub_neg_one_zero, ite_eq_right (by omega)]
  · rw [coeff_invOneSub_pos hs ha d, ite_eq_right (by intro ⟨h, _⟩; omega)]

/-! ### Section 2: Kronecker's Appell–Lerch Sum `kroneckerSum` and `kronecker_appell` -/

lemma isSummableLS_kroneckerSum {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    IsSummableLS (fun r : ℤ ↦ zSignPow (-1) r * qPow (jExp Q Q r) * invOneSub s (a + Q * r)) := by
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear hQ Q
  refine ⟨⟨B, fun r d hd ↦ ?_⟩, fun d ↦ ⟨d.natAbs + C + 1, fun r hr ↦ ?_⟩⟩
  · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
      coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by have := (hBC r).1; unfold jExp; omega), mul_zero]
  · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
      coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by have := (hBC r).2 d (by omega); unfold jExp; omega), mul_zero]

/-- Kronecker's Appell–Lerch sum `∑_{r ∈ ℤ} (-1)^r q^{Q r(r+1)/2} / (1 - s q^{a + Q r})`. -/
noncomputable def kroneckerSum {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) (Q : ℤ) (hQ : 0 < Q) : LSQ :=
  lsSum (fun r : ℤ ↦ zSignPow (-1) r * qPow (jExp Q Q r) * invOneSub s (a + Q * r))
    (isSummableLS_kroneckerSum hs a hQ)

lemma jExp_Q_pred (Q r : ℤ) : jExp Q Q (r - 1) = jExp Q 0 r := by
  unfold jExp
  have h1 := two_mul_div_two_mul_pred (r - 1)
  have h2 := two_mul_div_two_mul_pred r
  have hmul : 2 * (Q * ((r - 1) * (r - 1 - 1) / 2) + Q * (r - 1)) =
      2 * (Q * (r * (r - 1) / 2) + 0 * r) := by
    linear_combination Q * h1 - Q * h2
  omega

lemma jExp_Q_eq_jExp_zero_add (Q r : ℤ) : jExp Q Q r = jExp Q 0 r + Q * r := by
  unfold jExp; ring

lemma kroneckerSum_shift {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd : ¬ (s = 1 ∧ Q ∣ a)) :
    kroneckerSum hs (a + Q) Q hQ = -zC s * qPow a * kroneckerSum hs a Q hQ := by
  suffices hsum : kroneckerSum hs (a + Q) Q hQ + zC s * qPow a * kroneckerSum hs a Q hQ = 0 by
    linear_combination hsum
  unfold kroneckerSum
  rw [← lsSum_shift (isSummableLS_kroneckerSum hs (a + Q) hQ) (-1),
    ← lsSum_mul_left, ← lsSum_add]
  have hcongr : lsSum
      (fun u : ℤ ↦
        zSignPow (-1) (u + -1) * qPow (jExp Q Q (u + -1)) * invOneSub s (a + Q + Q * (u + -1)) +
        zC s * qPow a * (zSignPow (-1) u * qPow (jExp Q Q u) * invOneSub s (a + Q * u)))
      (isSummableLS_add (isSummableLS_shift (isSummableLS_kroneckerSum hs (a + Q) hQ) (-1))
        (isSummableLS_mul_left (zC s * qPow a) (isSummableLS_kroneckerSum hs a hQ))) =
      lsSum (fun u : ℤ ↦ -(zSignPow (-1) u * qPow (jExp Q 0 u)))
        (isSummableLS_neg (isSummableLS_jTheta 1 0 hQ)) := by
    refine lsSum_congr _ _ fun u ↦ ?_
    have harg : a + Q + Q * (u + -1) = a + Q * u := by ring
    have hexp1 : jExp Q Q (u + -1) = jExp Q 0 u := by
      simpa [sub_eq_add_neg] using jExp_Q_pred Q u
    have hexp2 : a + jExp Q Q u = jExp Q 0 u + (a + Q * u) := by
      rw [jExp_Q_eq_jExp_zero_add]; ring
    have hsign : zSignPow (-1) (u + -1) = -zSignPow (-1) u := by
      have hm1 : zSignPow (-1 : ℤ) (-1) = -1 := by rw [zSignPow_neg, zSignPow_one, zC_neg, zC_one]
      rw [zSignPow_add (by norm_num), hm1]; ring
    have hne : ¬ (s = 1 ∧ a + Q * u = 0) := by
      intro ⟨hs1, h0⟩; apply hnd; exact ⟨hs1, ⟨-u, by linarith⟩⟩
    rw [harg, hexp1, hsign]
    have hq : qPow a * qPow (jExp Q Q u) = qPow (jExp Q 0 u) * qPow (a + Q * u) := by
      rw [qPow_mul_qPow, qPow_mul_qPow, hexp2]
    calc -zSignPow (-1) u * qPow (jExp Q 0 u) * invOneSub s (a + Q * u) +
          zC s * qPow a * (zSignPow (-1) u * qPow (jExp Q Q u) * invOneSub s (a + Q * u))
        = -zSignPow (-1) u * qPow (jExp Q 0 u) * invOneSub s (a + Q * u) +
          zC s * zSignPow (-1) u * (qPow a * qPow (jExp Q Q u)) * invOneSub s (a + Q * u) := by ring
      _ = -(zSignPow (-1) u * qPow (jExp Q 0 u)) *
          ((1 - zC s * qPow (a + Q * u)) * invOneSub s (a + Q * u)) := by rw [hq]; ring
      _ = -(zSignPow (-1) u * qPow (jExp Q 0 u)) := by rw [mul_invOneSub hs _ hne, mul_one]
  rw [hcongr, lsSum_neg]
  change -(jTheta 1 0 Q hQ) = 0
  rw [jTheta_zero_one hQ, neg_zero]

lemma jTheta_mul_kroneckerSum_shift_one {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd : ¬ (s = 1 ∧ Q ∣ a)) :
    jTheta s (a + Q) Q hQ * kroneckerSum hs (a + Q) Q hQ =
      jTheta s a Q hQ * kroneckerSum hs a Q hQ := by
  rw [jTheta_shift hs a hQ, kroneckerSum_shift hs a hQ hnd]
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  calc -zC s * qPow (-a) * jTheta s a Q hQ * (-zC s * qPow a * kroneckerSum hs a Q hQ)
      = (zC s * zC s) * (qPow (-a) * qPow a) * (jTheta s a Q hQ * kroneckerSum hs a Q hQ) := by ring
    _ = jTheta s a Q hQ * kroneckerSum hs a Q hQ := by
        rw [hs2, qPow_mul_qPow, neg_add_cancel, qPow_zero, one_mul, one_mul]

lemma jTheta_mul_kroneckerSum_shift {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd : ¬ (s = 1 ∧ Q ∣ a)) (k : ℤ) :
    jTheta s (a + k * Q) Q hQ * kroneckerSum hs (a + k * Q) Q hQ =
      jTheta s a Q hQ * kroneckerSum hs a Q hQ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hnd' : ¬ (s = 1 ∧ Q ∣ (a + (m : ℤ) * Q)) := by
      intro ⟨h1, ⟨t, ht⟩⟩; exact hnd ⟨h1, ⟨t - m, by linarith⟩⟩
    rw [show a + ((m : ℤ) + 1) * Q = (a + (m : ℤ) * Q) + Q by ring,
      jTheta_mul_kroneckerSum_shift_one hs _ hQ hnd', ih]
  | pred m ih =>
    have hnd' : ¬ (s = 1 ∧ Q ∣ (a + (-(m : ℤ) - 1) * Q)) := by
      intro ⟨h1, ⟨t, ht⟩⟩; exact hnd ⟨h1, ⟨t + m + 1, by linarith⟩⟩
    have hstep := jTheta_mul_kroneckerSum_shift_one hs (a + (-(m : ℤ) - 1) * Q) hQ hnd'
    rw [show a + (-(m : ℤ) - 1) * Q + Q = a + -(m : ℤ) * Q by ring] at hstep
    rw [← hstep, ih]

lemma isSummableLS_jacobiCube (Q : ℤ) (hQ : 0 < Q) :
    IsSummableLS (fun u : ℤ ↦ zSignPow (-1) u * zC (1 - u) * qPow (jExp Q 0 u)) := by
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear hQ 0
  have hvan (u d : ℤ) (h : jExp Q 0 u ≠ d) :
      (zSignPow (-1) u * zC (1 - u) * qPow (jExp Q 0 u)).coeff d = 0 := by
    rw [mul_assoc, coeff_zSignPow_mul, coeff_zC_mul, coeff_qPow,
      show (if jExp Q 0 u = d then (1 : ℚ) else 0) = 0 from ite_eq_right h]; ring
  exact ⟨⟨B, fun u d hd ↦ hvan u d (by have := (hBC u).1; unfold jExp; omega)⟩,
    fun d ↦ ⟨d.natAbs + C + 1, fun u hu ↦ hvan u d (by have := (hBC u).2 d (by omega); unfold jExp; omega)⟩⟩

lemma eulerProdPow_cube_eq_jacobiCube {Q : ℤ} (hQ : 0 < Q) :
    (toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3 =
      lsSum (fun u : ℤ ↦ zSignPow (-1) u * zC (1 - u) * qPow (jExp Q 0 u))
        (isSummableLS_jacobiCube Q hQ) := by
  have hk0 : Q.toNat ≠ 0 := by omega
  have hcube : (eulerProdPow ℤ Q.toNat) ^ 3 = (jacobiCubeSeries ℤ).expand Q.toNat hk0 := by
    rw [show eulerProdPow ℤ Q.toNat = (eulerProd ℤ).expand Q.toNat hk0 by
      unfold eulerProdPow eulerProd
      rw [expand_qPochhammerInf hk0 PowerSeries.constantCoeff_X, PowerSeries.expand_X],
      ← map_pow, jacobi_cube_identity]
  rw [← map_pow, hcube]
  ext d
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear hQ 0
  set M : ℕ := d.natAbs + C + 1
  have hvan (u e : ℤ) (h : jExp Q 0 u ≠ e) :
      (zSignPow (-1) u * zC (1 - u) * qPow (jExp Q 0 u)).coeff e = 0 := by
    rw [mul_assoc, coeff_zSignPow_mul, coeff_zC_mul, coeff_qPow,
      show (if jExp Q 0 u = e then (1 : ℚ) else 0) = 0 from ite_eq_right h]; ring
  rw [coeff_lsSum_eq_Icc (isSummableLS_jacobiCube Q hQ) (M := M) fun u hu ↦
    hvan u d (by have := (hBC u).2 d (by omega); unfold jExp; omega)]
  have hQ_cast : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg (by omega)
  have hjExp_nonneg : ∀ u : ℤ, 0 ≤ jExp Q 0 u := fun u ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred u
    have : 0 ≤ u * (u - 1) := by rcases le_or_gt u 0 with h | h <;> nlinarith
    have : 0 ≤ u * (u - 1) / 2 := by omega
    nlinarith
  cases d with
  | negSucc m =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m)]
    exact (Finset.sum_eq_zero fun u _ ↦ hvan u _ (by have := hjExp_nonneg u; omega)).symm
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast]; rw [coeff_toLSQ_ofNat]
    by_cases hdiv : Q.toNat ∣ m
    · rcases hdiv with ⟨r, rfl⟩
      rw [PowerSeries.coeff_expand_mul Q.toNat hk0 (jacobiCubeSeries ℤ) r]
      unfold jacobiCubeSeries; rw [PowerSeries.coeff_mk]
      have htri_eq (k : ℕ) (u : ℤ) (hk : triNat k = r) (hu : u * (u - 1) = (k : ℤ) * ((k : ℤ) + 1)) :
          jExp Q 0 u = ((Q.toNat * r : ℕ) : ℤ) := by
        unfold jExp; unfold triNat at hk
        have h2 := two_mul_div_two_mul_pred u
        have ht' : 2 * (r : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
          exact_mod_cast (hk ▸ Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd)
        rw [show u * (u - 1) / 2 = (r : ℤ) by omega]; push_cast; rw [hQ_cast]; ring
      by_cases htri : ∃ k : ℕ, triNat k = r
      · rw [dite_eq_left htri]
        set k := htri.choose; have hk : triNat k = r := htri.choose_spec
        have hj_neg : jExp Q 0 (-(k : ℤ)) = ((Q.toNat * r : ℕ) : ℤ) := htri_eq k _ hk (by ring)
        have hj_pos : jExp Q 0 ((k : ℤ) + 1) = ((Q.toNat * r : ℕ) : ℤ) := htri_eq k _ hk (by ring)
        have hmem (u : ℤ) (hu : jExp Q 0 u = ((Q.toNat * r : ℕ) : ℤ)) :
            u ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
          simp only [Finset.mem_Icc]; by_contra hnot
          have hM_eq : (M : ℤ) = ((Q.toNat * r : ℕ) : ℤ) + C + 1 := by
            dsimp only [M]; rw [Int.ofNat_eq_natCast, Int.natAbs_natCast]; omega
          have := (hBC u).2 ((Q.toNat * r : ℕ) : ℤ) (by omega)
          unfold jExp at hu; omega
        have hsub : ({-(k : ℤ), (k : ℤ) + 1} : Finset ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl; exacts [hmem _ hj_neg, hmem _ hj_pos]
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega : -(k : ℤ) ≠ (k : ℤ) + 1), mul_assoc, mul_assoc,
            coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_zC_mul, coeff_zC_mul, coeff_qPow, coeff_qPow,
            ite_eq_left hj_neg, ite_eq_left hj_pos]
          simp only [mul_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_add,
            Int.cast_ofNat, Int.cast_natCast, Int.cast_sub]
          rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; simp only [Even.neg_one_pow ⟨t, rfl⟩, one_mul, show (-(↑(t + t) : ℤ)) % 2 = 0 by omega,
              show ((↑(t + t) : ℤ) + 1) % 2 ≠ 0 by omega, ↓reduceIte]; push_cast; ring
          · rw [ht]; simp only [Odd.neg_one_pow ⟨t, rfl⟩, show (-(↑(2 * t + 1) : ℤ)) % 2 ≠ 0 by omega,
              show ((↑(2 * t + 1) : ℤ) + 1) % 2 = 0 by omega, ↓reduceIte]; push_cast; ring
        · intro u _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          refine hvan u _ fun heq ↦ ?_
          unfold jExp at heq; unfold triNat at hk
          have h2 := two_mul_div_two_mul_pred u
          have ht' : 2 * (r : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
            exact_mod_cast (hk ▸ Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd)
          have hq_eq : u * (u - 1) / 2 = (r : ℤ) := mul_left_cancel₀ (a := Q) (by omega)
            (by have : ((Q.toNat * r : ℕ) : ℤ) = Q * (r : ℤ) := by push_cast; rw [hQ_cast]
                linarith)
          rcases mul_eq_zero.mp (by linarith : (u + (k : ℤ)) * (u - ((k : ℤ) + 1)) = 0) with h1 | h1
          · exact hnot.1 (by omega)
          · exact hnot.2 (by omega)
      · rw [dite_eq_right htri, Int.cast_zero]
        refine (Finset.sum_eq_zero fun u _ ↦ hvan u _ fun heq ↦ htri ?_).symm
        unfold jExp at heq; have h2 := two_mul_div_two_mul_pred u
        have hq_eq : u * (u - 1) / 2 = (r : ℤ) := mul_left_cancel₀ (a := Q) (by omega)
          (by have : ((Q.toNat * r : ℕ) : ℤ) = Q * (r : ℤ) := by push_cast; rw [hQ_cast]
              linarith)
        have hmk (n : ℕ) (hn : (n : ℤ) * ((n : ℤ) + 1) = u * (u - 1)) : triNat n = r := by
          unfold triNat
          have h2' : 2 * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
            exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
          exact_mod_cast (by linarith : ((n * (n + 1) / 2 : ℕ) : ℤ) = (r : ℤ))
        rcases le_or_gt u 0 with hu | hu
        · exact ⟨(-u).toNat, hmk _ (by rw [Int.toNat_of_nonneg (by omega)]; ring)⟩
        · exact ⟨(u - 1).toNat, hmk _ (by rw [Int.toNat_of_nonneg (by omega)]; ring)⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd Q.toNat hk0 (jacobiCubeSeries ℤ) hdiv, Int.cast_zero]
      refine (Finset.sum_eq_zero fun u _ ↦ hvan u _ fun heq ↦ hdiv ?_).symm
      unfold jExp at heq
      have hnn : 0 ≤ u * (u - 1) / 2 := by have := hjExp_nonneg u; unfold jExp at this; nlinarith
      exact ⟨(u * (u - 1) / 2).toNat, by zify; rw [hQ_cast, Int.toNat_of_nonneg hnn]; linarith⟩

/-- Inner finite geometric slice in the coefficient of `x^n` in `j(x; q^Q) * kroneckerSum(x; q^Q)`. -/
noncomputable def kronSub (Q : ℤ) (n u : ℤ) : LSQ :=
  if u ≤ n then
    zSignPow (-1) u * qPow (jExp Q 0 u) * ∑ r ∈ Finset.Icc (0 : ℤ) (n - u), qPow (Q * n * r)
  else if n + 2 ≤ u then
    -(zSignPow (-1) u * qPow (jExp Q 0 u) * ∑ r ∈ Finset.Icc (n - u + 1) (-1), qPow (Q * n * r))
  else 0

lemma kronSub_zero (Q u : ℤ) :
    kronSub Q 0 u = zSignPow (-1) u * zC (1 - u) * qPow (jExp Q 0 u) := by
  unfold kronSub
  have hcast_sum : ∀ (a b : ℤ), a ≤ b →
      (∑ _r ∈ Finset.Icc a b, qPow 0 : LSQ) = zC (b - a + 1) := by
    intro a b hab
    rw [qPow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.Icc a b).card : ℤ) = b - a + 1 := by
      rw [Int.card_Icc]; omega
    unfold zC
    rw [← hcard, Int.cast_natCast, ← HahnSeries.C_apply]
    exact (map_natCast (HahnSeries.C : ℚ →+* LSQ) _).symm
  by_cases h1 : u ≤ 0
  · rw [ite_eq_left h1]
    simp only [mul_zero, zero_mul, zero_sub]
    rw [hcast_sum 0 (-u) (by omega), show -u - 0 + 1 = 1 - u by ring]; ring
  · rw [ite_eq_right h1]
    by_cases h2 : 0 + 2 ≤ u
    · rw [ite_eq_left h2]
      simp only [mul_zero, zero_mul, zero_sub]
      rw [hcast_sum (-u + 1) (-1) (by omega), show -1 - (-u + 1) + 1 = u - 1 by ring,
        show -(zSignPow (-1) u * qPow (jExp Q 0 u) * zC (u - 1)) =
          zSignPow (-1) u * (-zC (u - 1)) * qPow (jExp Q 0 u) by ring,
        ← zC_neg, show -(u - 1) = 1 - u by ring]
    · rw [ite_eq_right h2]
      have hu1 : u = 1 := by omega
      subst hu1; simp [zC]

lemma oneSub_mul_kronSub (Q n u : ℤ) :
    (1 - qPow (Q * n)) * kronSub Q n u =
      zSignPow (-1) u * qPow (jExp Q 0 u) -
      zSignPow (-1) u * qPow (jExp Q 0 u + Q * n * (n - u + 1)) := by
  have htele : ∀ (a b : ℤ), a ≤ b →
      (1 - qPow (Q * n)) * ∑ r ∈ Finset.Icc a b, qPow (Q * n * r) =
        qPow (Q * n * a) - qPow (Q * n * (b + 1)) := by
    intro a b hab
    have h1 : ∀ k : ℕ, (1 - qPow (Q * n)) * ∑ r ∈ Finset.Icc a (a + k), qPow (Q * n * r) =
        qPow (Q * n * a) - qPow (Q * n * (a + k + 1)) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
        rw [sub_mul, one_mul, qPow_mul_qPow, show Q * n + Q * n * a = Q * n * (a + 1) by ring]
      | succ k ih =>
        have hIcc : Finset.Icc a (a + ((k + 1 : ℕ) : ℤ)) =
            insert (a + (k : ℤ) + 1) (Finset.Icc a (a + (k : ℤ))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : a + (k : ℤ) + 1 ∉ Finset.Icc a (a + (k : ℤ)) := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
        have hstep : (1 - qPow (Q * n)) * qPow (Q * n * (a + (k : ℤ) + 1)) =
            qPow (Q * n * (a + (k : ℤ) + 1)) - qPow (Q * n * (a + ((k + 1 : ℕ) : ℤ) + 1)) := by
          rw [sub_mul, one_mul, qPow_mul_qPow]
          congr 2; push_cast; ring
        rw [hstep]; ring
    have hb : b = a + ((b - a).toNat : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]; ring
    conv_lhs => rw [hb]
    conv_rhs => rw [hb]
    exact h1 (b - a).toNat
  unfold kronSub
  by_cases h1 : u ≤ n
  · rw [ite_eq_left h1]
    have ht := htele 0 (n - u) (by omega)
    rw [mul_zero, qPow_zero, show n - u + 1 = n - u + 1 from rfl] at ht
    calc (1 - qPow (Q * n)) * (zSignPow (-1) u * qPow (jExp Q 0 u) * ∑ r ∈ Finset.Icc 0 (n - u), qPow (Q * n * r))
        = zSignPow (-1) u * qPow (jExp Q 0 u) * ((1 - qPow (Q * n)) * ∑ r ∈ Finset.Icc 0 (n - u), qPow (Q * n * r)) := by ring
      _ = zSignPow (-1) u * qPow (jExp Q 0 u) * (1 - qPow (Q * n * (n - u + 1))) := by rw [ht]
      _ = zSignPow (-1) u * qPow (jExp Q 0 u) -
          zSignPow (-1) u * (qPow (jExp Q 0 u) * qPow (Q * n * (n - u + 1))) := by ring
      _ = _ := by rw [qPow_mul_qPow]
  · rw [ite_eq_right h1]
    by_cases h2 : n + 2 ≤ u
    · rw [ite_eq_left h2]
      have ht := htele (n - u + 1) (-1) (by omega)
      rw [show (-1 : ℤ) + 1 = 0 by ring, mul_zero, qPow_zero] at ht
      calc (1 - qPow (Q * n)) * -(zSignPow (-1) u * qPow (jExp Q 0 u) * ∑ r ∈ Finset.Icc (n - u + 1) (-1), qPow (Q * n * r))
          = -(zSignPow (-1) u * qPow (jExp Q 0 u) * ((1 - qPow (Q * n)) * ∑ r ∈ Finset.Icc (n - u + 1) (-1), qPow (Q * n * r))) := by ring
        _ = -(zSignPow (-1) u * qPow (jExp Q 0 u) * (qPow (Q * n * (n - u + 1)) - 1)) := by rw [ht]
        _ = zSignPow (-1) u * qPow (jExp Q 0 u) -
            zSignPow (-1) u * (qPow (jExp Q 0 u) * qPow (Q * n * (n - u + 1))) := by ring
        _ = _ := by rw [qPow_mul_qPow]
    · rw [ite_eq_right h2, mul_zero]
      have hu : u = n + 1 := by omega
      rw [hu, show n - (n + 1) + 1 = 0 by ring, mul_zero, add_zero, sub_self]

lemma isSummableLS_kronSub {Q : ℤ} (hQ : 0 < Q) (n : ℤ) :
    IsSummableLS (kronSub Q n) := by
  have h1 : ∀ u r : ℤ,
      ((u ≤ n ∧ 0 ≤ r ∧ r ≤ n - u) ∨ (n + 2 ≤ u ∧ n - u + 1 ≤ r ∧ r ≤ -1)) →
      jExp Q 0 u + Q * n * r ≥ min (jExp Q 0 u) (jExp Q 0 (n - u + 1) + jExp Q Q n) := fun u r hcond ↦ by
    have hident : jExp Q 0 u + Q * n * (n - u + 1) = jExp Q 0 (n - u + 1) + jExp Q Q n := by
      unfold jExp
      have h1 := two_mul_div_two_mul_pred u; have h2 := two_mul_div_two_mul_pred (n - u + 1)
      have h3 := two_mul_div_two_mul_pred n
      have : 2 * (Q * (u * (u - 1) / 2) + 0 * u + Q * n * (n - u + 1)) =
          2 * (Q * ((n - u + 1) * (n - u + 1 - 1) / 2) + 0 * (n - u + 1) +
            (Q * (n * (n - 1) / 2) + Q * n)) := by linear_combination Q * h1 - Q * h2 - Q * h3
      omega
    rcases hcond with ⟨_, hr0, hru⟩ | ⟨_, hru, hr1⟩ <;> rcases le_or_gt 0 n with hn | hn
    · exact le_trans (min_le_left _ _) (by have := mul_nonneg hQ.le hn; nlinarith)
    · exact le_trans (min_le_right _ _) (by rw [← hident]; have := mul_nonpos_of_nonneg_of_nonpos hQ.le hn.le; nlinarith)
    · exact le_trans (min_le_right _ _) (by rw [← hident]; have := mul_nonneg hQ.le hn; nlinarith)
    · exact le_trans (min_le_left _ _) (by have := mul_nonpos_of_nonneg_of_nonpos hQ.le hn.le; nlinarith)
  obtain ⟨B0, C0, hBC0⟩ := quad_exp_ge_linear hQ 0
  have hvan (u d : ℤ)
      (hcase : d < min B0 (B0 + jExp Q Q n) ∨ d.natAbs + n.natAbs + (jExp Q Q n).natAbs + C0 + 2 < u.natAbs) :
      (kronSub Q n u).coeff d = 0 := by
    have hbound (r : ℤ) (hcond : (u ≤ n ∧ 0 ≤ r ∧ r ≤ n - u) ∨ (n + 2 ≤ u ∧ n - u + 1 ≤ r ∧ r ≤ -1)) :
        (zSignPow (-1) u * qPow (jExp Q 0 u) * qPow (Q * n * r)).coeff d = 0 := by
      rw [mul_assoc, qPow_mul_qPow]
      refine coeff_zSignPow_qPow_zero (-1) u _ d (by
        have hge := h1 u r hcond
        rcases hcase with hlow | hbig
        · have := (hBC0 u).1; have := (hBC0 (n - u + 1)).1; unfold jExp at hge hlow ⊢; omega
        · have := (hBC0 u).2 d (by omega)
          have := (hBC0 (n - u + 1)).2 (d - jExp Q Q n) (by omega)
          unfold jExp at hge this ⊢; omega)
    unfold kronSub; split_ifs with h1' h2'
    · rw [Finset.mul_sum, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun r hr ↦ hbound r (Or.inl ⟨h1', (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2⟩)
    · rw [Finset.mul_sum, HahnSeries.coeff_neg, HahnSeries.coeff_sum,
        Finset.sum_eq_zero fun r hr ↦ hbound r (Or.inr ⟨h2', (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2⟩),
        neg_zero]
    · simp
  exact ⟨⟨min B0 (B0 + jExp Q Q n), fun u d hd ↦ hvan u d (Or.inl hd)⟩,
    fun d ↦ ⟨d.natAbs + n.natAbs + (jExp Q Q n).natAbs + C0 + 2, fun u hu ↦ hvan u d (Or.inr hu)⟩⟩

lemma lsSum_kronSub_eq_zero {Q : ℤ} (hQ : 0 < Q) {n : ℤ} (hn : n ≠ 0) :
    lsSum (kronSub Q n) (isSummableLS_kronSub hQ n) = 0 := by
  have hne : (1 - qPow (Q * n) : LSQ) ≠ 0 := by
    have h := oneSub_ne_zero (by norm_num : (1 : ℤ) ^ 2 = 1) (Q * n)
      (by intro ⟨_, h0⟩; exact mul_ne_zero (by omega) hn h0)
    rwa [zC_one, one_mul] at h
  suffices hmul : (1 - qPow (Q * n)) * lsSum (kronSub Q n) (isSummableLS_kronSub hQ n) = 0 from
    (mul_eq_zero.mp hmul).resolve_left hne
  rw [← lsSum_mul_left]
  have hterm : ∀ u : ℤ,
      zSignPow (-1) u * qPow (jExp Q 0 u + Q * n * (n - u + 1)) =
        (zSignPow (-1) (n + 1) * qPow (jExp Q Q n)) *
          (zSignPow (-1) (-(u + -(n + 1))) * qPow (jExp Q 0 (-(u + -(n + 1))))) := fun u ↦ by
    rw [show -(u + -(n + 1)) = n + 1 - u by ring]
    have hexp : jExp Q 0 u + Q * n * (n - u + 1) = jExp Q Q n + jExp Q 0 (n + 1 - u) := by
      unfold jExp
      have h1 := two_mul_div_two_mul_pred u; have h2 := two_mul_div_two_mul_pred (n + 1 - u)
      have h3 := two_mul_div_two_mul_pred n
      have : 2 * (Q * (u * (u - 1) / 2) + 0 * u + Q * n * (n - u + 1)) =
          2 * (Q * (n * (n - 1) / 2) + Q * n + (Q * ((n + 1 - u) * (n + 1 - u - 1) / 2) + 0 * (n + 1 - u))) := by
        linear_combination Q * h1 - Q * h2 - Q * h3
      omega
    have hsign : zSignPow (-1) u = zSignPow (-1) (n + 1) * zSignPow (-1) (n + 1 - u) := by
      rw [← zSignPow_add (by norm_num), show (n + 1) + (n + 1 - u) = 2 * (n + 1) + (-u) by ring,
        zSignPow_add (by norm_num), zSignPow_two_mul, zSignPow_neg, one_mul]
    rw [hsign, hexp, ← qPow_mul_qPow]; ring
  have hshift := isSummableLS_shift (isSummableLS_neg_idx (isSummableLS_jTheta 1 0 hQ)) (-(n + 1))
  have hsum2 : IsSummableLS (fun u : ℤ ↦ zSignPow (-1) u * qPow (jExp Q 0 u + Q * n * (n - u + 1))) := by
    simpa only [← hterm] using isSummableLS_mul_left (zSignPow (-1) (n + 1) * qPow (jExp Q Q n)) hshift
  rw [lsSum_congr (isSummableLS_mul_left (1 - qPow (Q * n)) (isSummableLS_kronSub hQ n))
      (isSummableLS_sub (isSummableLS_jTheta 1 0 hQ) hsum2) (oneSub_mul_kronSub Q n),
    lsSum_sub (isSummableLS_jTheta 1 0 hQ) hsum2,
    show lsSum (fun u ↦ zSignPow (-1) u * qPow (jExp Q 0 u)) (isSummableLS_jTheta 1 0 hQ) = 0 from jTheta_zero_one hQ,
    lsSum_congr hsum2 (isSummableLS_mul_left _ hshift) hterm,
    lsSum_mul_left _ hshift,
    lsSum_shift (f := fun u : ℤ ↦ zSignPow (-1) (-u) * qPow (jExp Q 0 (-u)))
      (isSummableLS_neg_idx (isSummableLS_jTheta 1 0 hQ)) (-(n + 1)),
    lsSum_neg_idx (f := fun u : ℤ ↦ zSignPow (-1) u * qPow (jExp Q 0 u))
      (isSummableLS_jTheta 1 0 hQ)]
  change 0 - zSignPow (-1) (n + 1) * qPow (jExp Q Q n) * jTheta 1 0 Q hQ = 0
  rw [jTheta_zero_one hQ, mul_zero, sub_self]

lemma kronecker_appell_of_between {s : ℤ} (hs : s ^ 2 = 1) {a Q : ℤ}
    (ha0 : 0 < a) (haQ : a < Q) :
    jTheta s a Q (by omega) * kroneckerSum hs a Q (by omega) =
      (toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3 := by
  have hQ : 0 < Q := by omega
  rw [eulerProdPow_cube_eq_jacobiCube hQ]
  ext d
  -- Non-negativity of jExp Q a m and jExp Q Q r
  have hj_nn : ∀ m : ℤ, 0 ≤ jExp Q a m := fun m ↦ by
    unfold jExp
    have h2 := two_mul_div_two_mul_pred m
    rcases le_or_gt 0 m with hm | hm
    · have hnn : 0 ≤ m * (m - 1) := by
        rcases eq_or_lt_of_le hm with rfl | hm'
        · simp
        · nlinarith
      have : 0 ≤ m * (m - 1) / 2 := by omega
      nlinarith
    · have : 2 * (-m) ≤ m * (m - 1) := by nlinarith
      have : -m ≤ m * (m - 1) / 2 := by omega
      nlinarith
  have hk_nn : ∀ r : ℤ, 0 ≤ jExp Q Q r := fun r ↦ by
    unfold jExp
    have h2 := two_mul_div_two_mul_pred r
    have hnn : 0 ≤ r * (r + 1) := by rcases le_or_gt r (-1) with h | h <;> nlinarith
    have h2' : 2 * (r * (r - 1) / 2 + r) = r * (r + 1) := by linarith
    have : 0 ≤ r * (r - 1) / 2 + r := by omega
    nlinarith
  have hlowJ : ∀ e < 0, (jTheta s a Q hQ).coeff e = 0 := fun e he ↦ by
    unfold jTheta
    rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta s a hQ) (M := 0) (fun m _ ↦
      coeff_zSignPow_qPow_zero _ m _ e (by have := hj_nn m; omega))]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    exact coeff_zSignPow_qPow_zero _ 0 _ e (by have := hj_nn 0; omega)
  have hlowK : ∀ e < 0, (kroneckerSum hs a Q hQ).coeff e = 0 := fun e he ↦ by
    unfold kroneckerSum
    rw [coeff_lsSum_eq_Icc (isSummableLS_kroneckerSum hs a hQ) (M := 0) (fun r _ ↦ by
      rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
        coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by have := hk_nn r; omega), mul_zero])]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
      coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by have := hk_nn 0; omega), mul_zero]
  by_cases hd0 : d < 0
  · rw [coeff_mul_eq_sum_Icc _ _ hlowJ hlowK d]
    have hemp : Finset.Icc (0 : ℤ) (d - 0) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    rw [coeff_lsSum_eq_Icc (isSummableLS_jacobiCube Q hQ) (M := 0) (fun u _ ↦ by
      rw [mul_assoc, coeff_zSignPow_mul, coeff_zC_mul, coeff_qPow]
      have h2 := two_mul_div_two_mul_pred u
      have hnn : 0 ≤ jExp Q 0 u := by
        unfold jExp
        have : 0 ≤ u * (u - 1) := by rcases le_or_gt u 0 with h | h <;> nlinarith
        have : 0 ≤ u * (u - 1) / 2 := by omega
        nlinarith
      rw [show (if jExp Q 0 u = d then (1 : ℚ) else 0) = 0 from ite_eq_right (by omega)]; ring)]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    rw [mul_assoc, coeff_zSignPow_mul, coeff_zC_mul, coeff_qPow]
    unfold jExp; simp only [zero_mul, Int.zero_ediv, mul_zero, add_zero]
    rw [show (if (0 : ℤ) = d then (1 : ℚ) else 0) = 0 from ite_eq_right (by omega)]; ring
  · -- d ≥ 0: write LHS as a finite triple sum over (m, r, k) and re-index to (n, u, r)
    obtain ⟨Ba, Ca, hBa⟩ := quad_exp_ge_linear hQ a
    obtain ⟨BQ, CQ, hBQ⟩ := quad_exp_ge_linear hQ Q
    set M : ℕ := d.natAbs + Ca + CQ + 2
    have hprod_nn (r k : ℤ) (h : (0 ≤ r ∧ 0 ≤ k) ∨ (r < 0 ∧ k < 0)) : (k.natAbs : ℤ) ≤ (a + Q * r) * k := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : 1 ≤ a + Q * r := by nlinarith
        have : (k.natAbs : ℤ) = k := by omega
        nlinarith
      · have : a + Q * r ≤ -1 := by nlinarith
        have : (k.natAbs : ℤ) = -k := by omega
        nlinarith
    have hexp_tri (n u r : ℤ) :
        jExp Q 0 u + Q * n * r + a * n = jExp Q a (u + r) + jExp Q Q r + (a + Q * r) * (n - u - r) := by
      unfold jExp
      have h1 := two_mul_div_two_mul_pred u; have h2 := two_mul_div_two_mul_pred (u + r)
      have h3 := two_mul_div_two_mul_pred r
      have : 2 * (Q * (u * (u - 1) / 2) + 0 * u + Q * n * r + a * n) =
          2 * (Q * ((u + r) * (u + r - 1) / 2) + a * (u + r) +
            (Q * (r * (r - 1) / 2) + Q * r) + (a + Q * r) * (n - u - r)) := by
        linear_combination Q * h1 - Q * h2 - Q * h3
      omega
    have h4zero (m r k : ℤ) (hne : jExp Q a m + jExp Q Q r + (a + Q * r) * k ≠ d) :
        (zSignPow (-s) m * zSignPow (-1) r * zSignPow s k *
          qPow (jExp Q a m + jExp Q Q r + (a + Q * r) * k)).coeff d = 0 := by
      rw [show zSignPow (-s) m * zSignPow (-1) r * zSignPow s k * qPow (jExp Q a m + jExp Q Q r + (a + Q * r) * k) =
          zSignPow (-s) m * (zSignPow (-1) r * (zSignPow s k * qPow (jExp Q a m + jExp Q Q r + (a + Q * r) * k))) by ring,
        coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_zSignPow_qPow_zero s k _ d hne, mul_zero, mul_zero]
    let term (m r k : ℤ) : ℚ :=
      if 0 ≤ r ∧ 0 ≤ k then
        (zSignPow (-s) m * zSignPow (-1) r * zSignPow s k *
          qPow (jExp Q a m + jExp Q Q r + (a + Q * r) * k)).coeff d
      else if r < 0 ∧ k < 0 then
        -(zSignPow (-s) m * zSignPow (-1) r * zSignPow s k *
          qPow (jExp Q a m + jExp Q Q r + (a + Q * r) * k)).coeff d
      else 0
    have hLHS_triple : (jTheta s a Q hQ * kroneckerSum hs a Q hQ).coeff d =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term m r k := by
      rw [coeff_mul_eq_sum_Icc _ _ hlowJ hlowK d]
      have hJ_eq : ∀ e ∈ Finset.Icc (0 : ℤ) (d - 0), (jTheta s a Q hQ).coeff e =
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (zSignPow (-s) m * qPow (jExp Q a m)).coeff e := fun e he ↦ by
        simp only [Finset.mem_Icc] at he
        exact coeff_lsSum_eq_Icc (isSummableLS_jTheta s a hQ) (M := M) fun m hm ↦
          coeff_zSignPow_qPow_zero _ m _ e (by have := (hBa m).2 e (by omega); unfold jExp; omega)
      have hK_eq : ∀ e ∈ Finset.Icc (0 : ℤ) (d - 0), (kroneckerSum hs a Q hQ).coeff (d - e) =
          ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            if (0 ≤ r ∧ 0 ≤ k) then
              (zSignPow (-1) r * zSignPow s k * qPow (jExp Q Q r + (a + Q * r) * k)).coeff (d - e)
            else if (r < 0 ∧ k < 0) then
              -(zSignPow (-1) r * zSignPow s k * qPow (jExp Q Q r + (a + Q * r) * k)).coeff (d - e)
            else 0 := fun e he ↦ by
        simp only [Finset.mem_Icc] at he; unfold kroneckerSum
        rw [coeff_lsSum_eq_Icc (isSummableLS_kroneckerSum hs a hQ) (M := M) fun r hr ↦ by
          rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
            coeff_invOneSub_eq_zero_of_lt_zero hs _ _ (by have := (hBQ r).2 (d - e) (by omega); unfold jExp; omega),
            mul_zero]]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr0 : 0 ≤ r
        · have har_pos : 0 < a + Q * r := by nlinarith
          rw [invOneSub_pos hs har_pos, ← lsSum_mul_left,
            coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_geom_pos s har_pos)) (M := M) fun k hk ↦ by
              split_ifs with hk0
              · rw [show zSignPow (-1) r * qPow (jExp Q Q r) * (zSignPow s k * qPow ((a + Q * r) * k)) =
                    zSignPow (-1) r * (zSignPow s k * qPow (jExp Q Q r + (a + Q * r) * k)) by rw [← qPow_mul_qPow]; ring,
                  coeff_zSignPow_mul, coeff_zSignPow_qPow_zero _ k _ (d - e) (by
                    have := hprod_nn r k (Or.inl ⟨hr0, hk0⟩); have := hk_nn r; omega), mul_zero]
              · simp]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk0 : 0 ≤ k
          · rw [ite_eq_left hk0, ite_eq_left ⟨hr0, hk0⟩]; congr 1; rw [← qPow_mul_qPow]; ring
          · rw [ite_eq_right hk0, ite_eq_right (fun h ↦ hk0 h.2), ite_eq_right (by intro h; omega), mul_zero, HahnSeries.coeff_zero]
        · have har_neg : a + Q * r < 0 := by nlinarith
          rw [invOneSub_neg hs har_neg, ← lsSum_mul_left,
            coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_geom_neg s har_neg)) (M := M) fun k hk ↦ by
              split_ifs with hk0
              · rw [show zSignPow (-1) r * qPow (jExp Q Q r) * -(zSignPow s k * qPow ((a + Q * r) * k)) =
                    -(zSignPow (-1) r * (zSignPow s k * qPow (jExp Q Q r + (a + Q * r) * k))) by rw [← qPow_mul_qPow]; ring,
                  HahnSeries.coeff_neg, coeff_zSignPow_mul, coeff_zSignPow_qPow_zero _ k _ (d - e) (by
                    have := hprod_nn r k (Or.inr ⟨by omega, hk0⟩); have := hk_nn r; omega), mul_zero, neg_zero]
              · simp]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk0 : k < 0
          · rw [ite_eq_left hk0, ite_eq_right (by intro h; omega), ite_eq_left ⟨by omega, hk0⟩,
              ← HahnSeries.coeff_neg]; congr 1; rw [← qPow_mul_qPow]; ring
          · rw [ite_eq_right hk0, ite_eq_right (by intro h; omega), ite_eq_right (fun h ↦ hk0 h.2), mul_zero, HahnSeries.coeff_zero]
      rw [Finset.sum_congr rfl fun e he ↦ by rw [hJ_eq e he, hK_eq e he]]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm_eq : ∀ (sg : ℚ), ((0 ≤ r ∧ 0 ≤ k) ∨ (r < 0 ∧ k < 0)) →
          (∑ e ∈ Finset.Icc (0 : ℤ) (d - 0),
            (zSignPow (-s) m * qPow (jExp Q a m)).coeff e *
            (sg * (zSignPow (-1) r * zSignPow s k * qPow (jExp Q Q r + (a + Q * r) * k)).coeff (d - e))) =
          sg * (zSignPow (-s) m * zSignPow (-1) r * zSignPow s k *
            qPow (jExp Q a m + jExp Q Q r + (a + Q * r) * k)).coeff d := fun sg hrk ↦ by
        by_cases hmem : jExp Q a m ∈ Finset.Icc (0 : ℤ) (d - 0)
        · rw [Finset.sum_eq_single (jExp Q a m)]
          · rw [coeff_zSignPow_mul, coeff_qPow,
              show (if jExp Q a m = jExp Q a m then (1 : ℚ) else 0) = 1 from ite_eq_left rfl, mul_one,
              show zSignPow (-s) m * zSignPow (-1) r * zSignPow s k * qPow (jExp Q a m + jExp Q Q r + (a + Q * r) * k) =
                zSignPow (-s) m * (zSignPow (-1) r * (zSignPow s k * qPow (jExp Q a m + jExp Q Q r + (a + Q * r) * k))) by ring,
              show zSignPow (-1) r * zSignPow s k * qPow (jExp Q Q r + (a + Q * r) * k) =
                zSignPow (-1) r * (zSignPow s k * qPow (jExp Q Q r + (a + Q * r) * k)) by ring,
              coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_zSignPow_mul,
              coeff_zSignPow_mul, coeff_qPow, coeff_qPow]
            by_cases heq : jExp Q Q r + (a + Q * r) * k = d - jExp Q a m
            · rw [show (if jExp Q Q r + (a + Q * r) * k = d - jExp Q a m then (1 : ℚ) else 0) = 1 from ite_eq_left heq,
                  show (if jExp Q a m + jExp Q Q r + (a + Q * r) * k = d then (1 : ℚ) else 0) = 1 from ite_eq_left (by omega)]
              ring
            · rw [show (if jExp Q Q r + (a + Q * r) * k = d - jExp Q a m then (1 : ℚ) else 0) = 0 from ite_eq_right heq,
                  show (if jExp Q a m + jExp Q Q r + (a + Q * r) * k = d then (1 : ℚ) else 0) = 0 from ite_eq_right (by omega)]
              ring
          · exact fun e _ hne ↦ by rw [coeff_zSignPow_qPow_zero _ m _ e (Ne.symm hne), zero_mul]
          · exact fun hnot ↦ absurd hmem hnot
        · have hgt : d < jExp Q a m := by simp only [Finset.mem_Icc] at hmem; have := hj_nn m; omega
          rw [Finset.sum_eq_zero fun e he ↦ by
              simp only [Finset.mem_Icc] at he
              rw [coeff_zSignPow_qPow_zero _ m _ e (by omega), zero_mul],
            h4zero m r k (by have := hk_nn r; have := hprod_nn r k hrk; omega), mul_zero]
      dsimp only [term]
      split_ifs with h1 h2
      · simpa only [one_mul] using hterm_eq 1 (Or.inl h1)
      · simpa only [neg_one_mul] using hterm_eq (-1) (Or.inr h2)
      · simp
    rw [hLHS_triple]
    set N : ℕ := 2 * M + 2
    have hcoeff_sum :
        (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term m r k) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (lsSum (kronSub Q n) (isSummableLS_kronSub hQ n) * zSignPow s n * qPow (a * n)).coeff d := by
      have hterm_n : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (lsSum (kronSub Q n) (isSummableLS_kronSub hQ n) * zSignPow s n * qPow (a * n)).coeff d =
          ∑ u ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (kronSub Q n u * zSignPow s n * qPow (a * n)).coeff d := fun n hn ↦ by
        simp only [Finset.mem_Icc] at hn
        rw [show lsSum (kronSub Q n) (isSummableLS_kronSub hQ n) * zSignPow s n * qPow (a * n) =
            zSignPow s n * (qPow (a * n) * lsSum (kronSub Q n) (isSummableLS_kronSub hQ n)) by ring,
          coeff_zSignPow_mul, coeff_qPow_mul]
        have hcut : ∀ u : ℤ, N < u.natAbs → (kronSub Q n u).coeff (d - a * n) = 0 := fun u hu ↦ by
          have hsub_zero (r : ℤ) (hr : (u ≤ n ∧ 0 ≤ r ∧ r ≤ n - u) ∨ (n + 2 ≤ u ∧ n - u + 1 ≤ r ∧ r ≤ -1)) :
              (zSignPow (-1) u * qPow (jExp Q 0 u) * qPow (Q * n * r)).coeff (d - a * n) = 0 := by
            rw [mul_assoc, qPow_mul_qPow]
            refine coeff_zSignPow_qPow_zero (-1) u _ (d - a * n) fun heq ↦ ?_
            have heq' : jExp Q a (u + r) + jExp Q Q r + (a + Q * r) * (n - u - r) = d := by
              have := hexp_tri n u r; omega
            have hnn1 := hj_nn (u + r); have hnn2 := hk_nn r
            have hnn3 := hprod_nn r (n - u - r) (by
              rcases hr with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
              · exact Or.inl ⟨h1, by omega⟩
              · exact Or.inr ⟨by omega, by omega⟩)
            have hm_bd : (u + r).natAbs ≤ M := by
              by_contra hgt; have := (hBa (u + r)).2 d (by omega); unfold jExp at heq' hnn1 hnn2; omega
            have hr_bd : r.natAbs ≤ M := by
              by_contra hgt; have := (hBQ r).2 d (by omega); unfold jExp at heq' hnn1 hnn2; omega
            omega
          unfold kronSub; split_ifs with h1' h2'
          · rw [Finset.mul_sum, HahnSeries.coeff_sum]
            exact Finset.sum_eq_zero fun r hr ↦ hsub_zero r (Or.inl ⟨h1', (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2⟩)
          · rw [Finset.mul_sum, HahnSeries.coeff_neg, HahnSeries.coeff_sum,
              Finset.sum_eq_zero fun r hr ↦ hsub_zero r (Or.inr ⟨h2', (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2⟩),
              neg_zero]
          · simp
        rw [coeff_lsSum_eq_Icc (isSummableLS_kronSub hQ n) hcut, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [show kronSub Q n u * zSignPow s n * qPow (a * n) =
            zSignPow s n * (qPow (a * n) * kronSub Q n u) by ring, coeff_zSignPow_mul, coeff_qPow_mul]
      rw [Finset.sum_congr rfl hterm_n]
      have hterm_nu : ∀ n u : ℤ,
          (kronSub Q n u * zSignPow s n * qPow (a * n)).coeff d =
          ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term (u + r) r (n - u - r) := fun n u ↦ by
        have hterm_eq (r : ℤ) :
            (zSignPow (-1) u * qPow (jExp Q 0 u) * qPow (Q * n * r) * zSignPow s n * qPow (a * n)).coeff d =
            (zSignPow (-s) (u + r) * zSignPow (-1) r * zSignPow s (n - u - r) *
              qPow (jExp Q a (u + r) + jExp Q Q r + (a + Q * r) * (n - u - r))).coeff d := by
          congr 1
          have hsign : zSignPow (-1) u * zSignPow s n =
              zSignPow (-s) (u + r) * zSignPow (-1) r * zSignPow s (n - u - r) := by
            rw [show -s = (-1) * s by ring, zSignPow_mul_sign]
            have h1 : zSignPow (-1) (u + r) * zSignPow (-1) r = zSignPow (-1) u := by
              rw [← zSignPow_add (by norm_num), show u + r + r = u + 2 * r by ring,
                zSignPow_add (by norm_num), zSignPow_two_mul, mul_one]
            have h2 : zSignPow s (u + r) * zSignPow s (n - u - r) = zSignPow s n := by
              rw [← zSignPow_add hs, show (u + r) + (n - u - r) = n by ring]
            linear_combination zSignPow s n * h1.symm + zSignPow (-1) (u + r) * zSignPow (-1) r * h2.symm
          calc zSignPow (-1) u * qPow (jExp Q 0 u) * qPow (Q * n * r) * zSignPow s n * qPow (a * n)
              = (zSignPow (-1) u * zSignPow s n) * (qPow (jExp Q 0 u) * qPow (Q * n * r) * qPow (a * n)) := by ring
            _ = _ := by rw [hsign, qPow_mul_qPow, qPow_mul_qPow, hexp_tri n u r]
        have hr_vanish (r : ℤ) (hr : M < r.natAbs)
            (hcond : (0 ≤ r ∧ 0 ≤ n - u - r) ∨ (r < 0 ∧ n - u - r < 0)) :
            (zSignPow (-s) (u + r) * zSignPow (-1) r * zSignPow s (n - u - r) *
              qPow (jExp Q a (u + r) + jExp Q Q r + (a + Q * r) * (n - u - r))).coeff d = 0 :=
          h4zero (u + r) r (n - u - r) (by
            have hnn1 := hj_nn (u + r); have := (hBQ r).2 d (by omega)
            have := hprod_nn r (n - u - r) hcond; unfold jExp at hnn1 ⊢; omega)
        unfold kronSub; dsimp only [term]
        by_cases h1 : u ≤ n
        · rw [ite_eq_left h1, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, HahnSeries.coeff_sum]
          have hrew1 : ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term (u + r) r (n - u - r) =
              ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ∩ Finset.Icc 0 (n - u),
                (zSignPow (-s) (u + r) * zSignPow (-1) r * zSignPow s (n - u - r) *
                  qPow (jExp Q a (u + r) + jExp Q Q r + (a + Q * r) * (n - u - r))).coeff d := by
            rw [← show (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun r ↦ 0 ≤ r ∧ 0 ≤ n - u - r) =
                Finset.Icc (-(M : ℤ)) (M : ℤ) ∩ Finset.Icc 0 (n - u) by
                  ext r; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]; omega,
              Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only [term]; split_ifs <;> first | rfl | omega
          rw [show ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), _ = _ from hrew1,
            ← Finset.sum_subset Finset.inter_subset_right]
          · exact Finset.sum_congr rfl fun r _ ↦ hterm_eq r
          · intro r hr hnot; rw [hterm_eq r]
            simp only [Finset.mem_Icc, Finset.mem_inter] at hr hnot
            exact hr_vanish r (by have : ¬ (-(M : ℤ) ≤ r ∧ r ≤ (M : ℤ)) := fun h ↦ hnot ⟨h, hr⟩; omega)
              (Or.inl ⟨hr.1, by omega⟩)
        · rw [ite_eq_right h1]
          by_cases h2 : n + 2 ≤ u
          · rw [ite_eq_left h2, neg_mul, neg_mul, HahnSeries.coeff_neg, Finset.mul_sum, Finset.sum_mul,
              Finset.sum_mul, HahnSeries.coeff_sum, ← Finset.sum_neg_distrib]
            have hrew2 : ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term (u + r) r (n - u - r) =
                ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ∩ Finset.Icc (n - u + 1) (-1),
                  -(zSignPow (-s) (u + r) * zSignPow (-1) r * zSignPow s (n - u - r) *
                    qPow (jExp Q a (u + r) + jExp Q Q r + (a + Q * r) * (n - u - r))).coeff d := by
              rw [← show (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun r ↦ r < 0 ∧ n - u - r < 0) =
                  Finset.Icc (-(M : ℤ)) (M : ℤ) ∩ Finset.Icc (n - u + 1) (-1) by
                    ext r; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]; omega,
                Finset.sum_filter]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp only [term]; split_ifs <;> first | rfl | omega
            rw [show ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), _ = _ from hrew2,
              ← Finset.sum_subset Finset.inter_subset_right]
            · exact Finset.sum_congr rfl fun r _ ↦ by rw [hterm_eq r]
            · intro r hr hnot; rw [hterm_eq r]
              simp only [Finset.mem_Icc, Finset.mem_inter] at hr hnot
              rw [hr_vanish r (by have : ¬ (-(M : ℤ) ≤ r ∧ r ≤ (M : ℤ)) := fun h ↦ hnot ⟨h, hr⟩; omega)
                (Or.inr ⟨by omega, by omega⟩), neg_zero]
          · rw [ite_eq_right h2, zero_mul, zero_mul, HahnSeries.coeff_zero]
            exact (Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> first | rfl | omega).symm
      simp_rw [hterm_nu]
      let S₁ := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
      let S₂ := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
      let φ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun p ↦ (p.1 + p.2.2, p.1 - p.2.1, p.2.1)
      let F : ℤ × ℤ × ℤ → ℚ := fun q ↦ term (q.2.1 + q.2.2) q.2.2 (q.1 - q.2.1 - q.2.2)
      have hsub : S₁.image φ ⊆ S₂ := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        simp only [S₁, S₂, φ, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
      have hLHS_eq :
          (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term m r k) = ∑ q ∈ S₁.image φ, F q := by
        rw [Finset.sum_image fun ⟨m1, r1, k1⟩ _ ⟨m2, r2, k2⟩ _ h ↦ by
          simp only [φ, Prod.mk.injEq] at h ⊢; omega]
        simp only [S₁, Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [φ, F, show m - r + r = m by ring, show m + k - (m - r) - r = k by ring]
      rw [hLHS_eq, show (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ u ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term (u + r) r (n - u - r)) = ∑ q ∈ S₂, F q by
            simp only [S₂, F, Finset.sum_product]]
      refine Finset.sum_subset hsub fun ⟨n, u, r⟩ hq hnot ↦ ?_
      simp only [S₂, Finset.mem_product, Finset.mem_Icc] at hq
      dsimp only [F, term]
      by_cases hcond : (0 ≤ r ∧ 0 ≤ n - u - r) ∨ (r < 0 ∧ n - u - r < 0)
      · have hzero := h4zero (u + r) r (n - u - r) fun heq ↦ by
          have hnn1 := hj_nn (u + r); have hnn2 := hk_nn r; have := hprod_nn r (n - u - r) hcond
          have hm_bd : (u + r).natAbs ≤ M := by
            by_contra hgt; have := (hBa (u + r)).2 d (by omega); unfold jExp at heq hnn1 hnn2; omega
          exact hnot (Finset.mem_image.mpr ⟨(u + r, r, n - u - r),
            by simp only [S₁, Finset.mem_product, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, ⟨hq.2.2.1, hq.2.2.2⟩, ⟨by omega, by omega⟩⟩,
            by simp only [φ, Prod.mk.injEq, and_true]; exact ⟨by ring, by ring⟩⟩)
        split_ifs <;> simp [hzero]
      · split_ifs with ha hb
        · exact absurd (Or.inl ha) hcond
        · exact absurd (Or.inr hb) hcond
        · rfl
    rw [hcoeff_sum, Finset.sum_eq_single (0 : ℤ)]
    · rw [zSignPow_zero, mul_zero, qPow_zero, mul_one, mul_one]; congr 1; exact lsSum_congr _ _ (kronSub_zero Q)
    · exact fun n _ hn ↦ by rw [lsSum_kronSub_eq_zero hQ hn, zero_mul, zero_mul, HahnSeries.coeff_zero]
    · exact fun hnot ↦ absurd (by simp only [Finset.mem_Icc]; omega) hnot

/-- **Kronecker's Appell–Lerch Theorem** over `LSQ`:
for `s² = 1`, `0 < Q`, and `¬(Q ∣ a)`,
$$j(s q^a; q^Q) \cdot \sum_{r \in \mathbb{Z}} \frac{(-1)^r q^{Q r(r+1)/2}}{1 - s q^{a + Q r}} = (q^Q; q^Q)_\infty^3.$$ -/
theorem kronecker_appell {s : ℤ} (hs : s ^ 2 = 1) {a Q : ℤ} (hQ : 0 < Q) (hnd : ¬ (Q ∣ a)) :
    jTheta s a Q hQ * kroneckerSum hs a Q hQ = (toLSQ (eulerProdPow ℤ Q.toNat)) ^ 3 := by
  have hmod_nn : 0 ≤ a % Q := Int.emod_nonneg a (by omega)
  have hmod_ne : a % Q ≠ 0 := fun h ↦ hnd (Int.dvd_of_emod_eq_zero h)
  have hmod_pos : 0 < a % Q := by omega
  have hmod_lt : a % Q < Q := Int.emod_lt_of_pos a hQ
  have hdecomp : a = a % Q + (a / Q) * Q := by
    have := Int.mul_ediv_add_emod a Q
    linarith
  have hnd_mod : ¬ (s = 1 ∧ Q ∣ (a % Q)) := by
    intro ⟨_, hdiv⟩
    have : (a % Q) % Q = 0 := Int.emod_eq_zero_of_dvd hdiv
    rw [Int.emod_emod] at this
    exact hmod_ne this
  conv_lhs => rw [hdecomp]
  rw [jTheta_mul_kroneckerSum_shift hs (a % Q) hQ hnd_mod (a / Q)]
  exact kronecker_appell_of_between hs hmod_pos hmod_lt

end LostNotebook.Core.HickersonG
