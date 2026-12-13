/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Bridge

/-!
# Proof of 10th-Order Mock Theta Identities `LN_p009_mt10_01` and `LN_p009_mt10_02`

Connects the 3-dissections of `T_psi, T_phi, G_psi, G_phi` (`Dissect3M`, `Theta12Core`,
`Theta34Norms`) to `master_FA_FE_psi_and_phi` (`lFA_psi + lFE_psi = 1` and
`lFA_phi + lFE_phi = 1`) in `Theta12Bridge`, establishing over any commutative ring `R`:
- `LN_p009_mt10_01` (Ramanujan's Lost Notebook p. 9, id (1)).
- `LN_p009_mt10_02` (Ramanujan's Lost Notebook p. 9, id (2)).
-/

@[expose] public section

open PowerSeries
open LostNotebook LostNotebook.Core.BilateralTheta LostNotebook.Core.HickersonG
open LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular
open LostNotebook.Wave3.Level5Dissections
open LostNotebook.MockTheta.SixthOrder (lsExpand lsExpand_toLSQ lsExpand_qPow)

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Elementary Prefactor, Ratio, and 3-Dissection Helpers -/

private lemma fTheta_eq_fo12 (a b : ℤ⟦X⟧) :
    LostNotebook.MockTheta.FifthOrderConjectures.fTheta a b = fTheta a b := rfl

private lemma lsDissect3_expand3_zero' (g : LSQ) : lsDissect3 0 (lsExpand 3 (by decide) g) = g := by
  have h := lsDissect3_expand3_mul 0 g 1
  have h1 : lsDissect3 0 (1 : LSQ) = 1 := by
    have h0 := lsDissect3_toLSQ_lt 0 (by omega) (1 : ℤ⟦X⟧)
    simp only [Nat.cast_zero, map_one] at h0
    rw [h0]
    have hex : dissect 3 0 (1 : ℤ⟦X⟧) = 1 := by ext n; rw [coeff_dissect]; cases n <;> simp
    rw [hex, map_one]
  simpa only [mul_one, h1] using h

private lemma d3_expand_mul (a0 a1 a2 b0 b1 b2 : LSQ) :
    (lsExpand 3 (by decide) a0 + qPow 1 * lsExpand 3 (by decide) a1 + qPow 2 * lsExpand 3 (by decide) a2) *
    (lsExpand 3 (by decide) b0 + qPow 1 * lsExpand 3 (by decide) b1 + qPow 2 * lsExpand 3 (by decide) b2) =
    lsExpand 3 (by decide) (lD3Mul (a0, a1, a2) (b0, b1, b2)).1 +
    qPow 1 * lsExpand 3 (by decide) (lD3Mul (a0, a1, a2) (b0, b1, b2)).2.1 +
    qPow 2 * lsExpand 3 (by decide) (lD3Mul (a0, a1, a2) (b0, b1, b2)).2.2 := by
  dsimp only [lD3Mul]
  simp only [map_add, map_mul, lsExpand_qPow, Nat.cast_ofNat, show (3 : ℤ) * 1 = 3 by norm_num]
  have h2 : qPow 1 * qPow 1 = qPow 2 := by rw [qPow_mul_qPow]; norm_num
  have h3 : qPow 1 * qPow 2 = qPow 3 := by rw [qPow_mul_qPow]; norm_num
  have h4 : qPow 2 * qPow 2 = qPow 1 * qPow 3 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
  linear_combination (lsExpand 3 (by decide) a1 * lsExpand 3 (by decide) b1) * h2 +
    (lsExpand 3 (by decide) a1 * lsExpand 3 (by decide) b2 +
      lsExpand 3 (by decide) a2 * lsExpand 3 (by decide) b1) * h3 +
    (lsExpand 3 (by decide) a2 * lsExpand 3 (by decide) b2) * h4

private lemma lsDissect3_of_triple_1 (z0 z1 z2 : LSQ) :
    lsDissect3 1 (lsExpand 3 (by decide) z0 + qPow 1 * lsExpand 3 (by decide) z1 +
      qPow 2 * lsExpand 3 (by decide) z2) = z1 := by
  rw [lsDissect3_add, lsDissect3_add, lsDissect3_qPow_mul, lsDissect3_qPow_mul,
    lsDissect3_expand3_eq_zero (by decide), show (1 : ℤ) - 1 = 0 by norm_num,
    lsDissect3_expand3_zero', show (1 : ℤ) - 2 = 2 + 3 * (-1) by norm_num,
    lsDissect3_shift, lsDissect3_expand3_eq_zero (by decide)]; ring

private lemma lsDissect3_of_triple_2 (z0 z1 z2 : LSQ) :
    lsDissect3 2 (lsExpand 3 (by decide) z0 + qPow 1 * lsExpand 3 (by decide) z1 +
      qPow 2 * lsExpand 3 (by decide) z2) = z2 := by
  rw [lsDissect3_add, lsDissect3_add, lsDissect3_qPow_mul, lsDissect3_qPow_mul,
    lsDissect3_expand3_eq_zero (by decide), show (2 : ℤ) - 1 = 1 by norm_num,
    lsDissect3_expand3_eq_zero (by decide), show (2 : ℤ) - 2 = 0 by norm_num,
    lsDissect3_expand3_zero']; ring

private noncomputable def lE12 : LSQ := lJ 2 ^ 2 * lJ 3 ^ 2 / (lJ 1 ^ 3 * lJ 6)
private noncomputable def lA2 : LSQ := lJ 4 * lJ 6 ^ 2 / (lJ 2 * lJ 12)
private noncomputable def lB2 : LSQ := lJ 12 ^ 2 / lJ 6

private lemma lE12_mul_j112_J1 :
    jTheta 1 1 2 (by omega) * lJ 1 * lE12 = jTheta 1 3 6 (by omega) * lJ 2 := by
  have h1 := jTheta_1_1_2_mul; have h3 := jTheta_1_3_6_mul
  have hne : lJ 2 * lJ 6 ≠ 0 := mul_ne_zero (lJ_ne 2 (by decide)) (lJ_ne 6 (by decide))
  apply mul_right_cancel₀ hne
  rw [lE12]
  have h1ne := lJ_ne 1 (by decide); have h2ne := lJ_ne 2 (by decide); have h6ne := lJ_ne 6 (by decide)
  calc jTheta 1 1 2 (by omega) * lJ 1 * (lJ 2 ^ 2 * lJ 3 ^ 2 / (lJ 1 ^ 3 * lJ 6)) * (lJ 2 * lJ 6)
      = (jTheta 1 1 2 (by omega) * lJ 2) * lJ 2 ^ 2 * lJ 3 ^ 2 / lJ 1 ^ 2 := by field_simp
    _ = lJ 1 ^ 2 * lJ 2 ^ 2 * lJ 3 ^ 2 / lJ 1 ^ 2 := by rw [h1]
    _ = lJ 2 ^ 2 * lJ 3 ^ 2 := by field_simp
    _ = lJ 2 ^ 2 * (jTheta 1 3 6 (by omega) * lJ 6) := by rw [← h3]
    _ = _ := by ring

private lemma rogers_ratio_all :
    lc1 * jTheta 1 2 5 (by omega) = jTheta 1 1 5 (by omega) ∧
    lc2 * jTheta 1 4 10 (by omega) = jTheta 1 2 10 (by omega) ∧
    lc4 * jTheta 1 8 20 (by omega) = jTheta 1 4 20 (by omega) ∧
    lc3 * lu0 = lv2t ∧ lc6 * lu0_2 = lv2t_2 ∧ lc12 * lu0_4 = lv2t_4 := by
  have h1 : lc1 * jTheta 1 2 5 (by omega) = jTheta 1 1 5 (by omega) := by
    have hj1 : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) := by
      simpa [pow_one, fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
    have hj2 : jTheta 1 2 5 (by omega) = toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))) := by
      simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
    rw [hj1, hj2]; exact toLSQ_rogersCF_eq_ratio
  have h2 : lc2 * jTheta 1 4 10 (by omega) = jTheta 1 2 10 (by omega) := by
    have h := congrArg (lsExpand 2 (by decide)) h1
    have ha : lsExpand 2 (by decide) (jTheta 1 1 5 (by omega)) = jTheta 1 2 10 (by omega) := by
      have x1 : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 1)) (-(X ^ 4))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
      have x2 : jTheta 1 2 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 8))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
      rw [x1, x2, lsExpand_toLSQ]; congr 1; exact fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)
    have hb : lsExpand 2 (by decide) (jTheta 1 2 5 (by omega)) = jTheta 1 4 10 (by omega) := by
      have x1 : jTheta 1 2 5 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 3))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
      have x2 : jTheta 1 4 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-(X ^ 6))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
      rw [x1, x2, lsExpand_toLSQ]; congr 1; exact fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)
    simpa only [map_mul, lc1, lc2, lsExpand_toLSQ, ha, hb] using h
  have h4 : lc4 * jTheta 1 8 20 (by omega) = jTheta 1 4 20 (by omega) := by
    have h := congrArg (lsExpand 2 (by decide)) h2
    have ha : lsExpand 2 (by decide) (jTheta 1 2 10 (by omega)) = jTheta 1 4 20 (by omega) := by
      have x1 : jTheta 1 2 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 8))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
      have x2 : jTheta 1 4 20 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-(X ^ 16))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 20) (by decide) (by decide)
      rw [x1, x2, lsExpand_toLSQ]; congr 1; exact fTheta_expand_eq 2 8 2 (by decide) (by decide) (by decide)
    have hb : lsExpand 2 (by decide) (jTheta 1 4 10 (by omega)) = jTheta 1 8 20 (by omega) := by
      have x1 : jTheta 1 4 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-(X ^ 6))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
      have x2 : jTheta 1 8 20 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 8)) (-(X ^ 12))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 8) (Q := 20) (by decide) (by decide)
      rw [x1, x2, lsExpand_toLSQ]; congr 1; exact fTheta_expand_eq 4 6 2 (by decide) (by decide) (by decide)
    have hex : lsExpand 2 (by decide) lc2 = lc4 := by
      rw [lc2, lc4, lsExpand_toLSQ, expand_expand_ls 2 2 (by decide) (by decide)]
    simpa only [map_mul, hex, ha, hb] using h
  have h3 : lc3 * lu0 = lv2t := by
    have h := congrArg (lsExpand 3 (by decide)) h1
    have ha : lsExpand 3 (by decide) (jTheta 1 1 5 (by omega)) = lv2t := by
      have x1 : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 1)) (-(X ^ 4))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
      rw [x1, lv2t, v2_15, lsExpand_toLSQ]; congr 1; exact fTheta_expand_eq 1 4 3 (by decide) (by decide) (by decide)
    have hb : lsExpand 3 (by decide) (jTheta 1 2 5 (by omega)) = lu0 := by
      have x1 : jTheta 1 2 5 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 3))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
      rw [x1, lu0, u0_15, lsExpand_toLSQ]; congr 1; exact fTheta_expand_eq 2 3 3 (by decide) (by decide) (by decide)
    simpa only [map_mul, lc1, lc3, lsExpand_toLSQ, ha, hb] using h
  have h6 : lc6 * lu0_2 = lv2t_2 := by
    have h := congrArg (lsExpand 2 (by decide)) h3
    have hex : lsExpand 2 (by decide) lc3 = lc6 := by
      rw [lc3, lc6, lsExpand_toLSQ, expand_expand_ls 3 2 (by decide) (by decide)]
    simpa only [map_mul, hex, lu0, lv2t, lu0_2, lv2t_2, lsExpand_toLSQ] using h
  have h12 : lc12 * lu0_4 = lv2t_4 := by
    have h := congrArg (lsExpand 4 (by decide)) h3
    have hex : lsExpand 4 (by decide) lc3 = lc12 := by
      rw [lc3, lc12, lsExpand_toLSQ, expand_expand_ls 3 4 (by decide) (by decide)]
    simpa only [map_mul, hex, lu0, lv2t, lu0_4, lv2t_4, lsExpand_toLSQ] using h
  exact ⟨h1, h2, h4, h3, h6, h12⟩

private lemma lu0_4_ne : lu0_4 ≠ 0 :=
  toLSQ_ne_zero_of_cc_one (by rw [PowerSeries.constantCoeff_expand]; exact cc_fTheta_neg (a := 6) (b := 9) (by decide) (by decide))

private lemma lv2t_4_ne : lv2t_4 ≠ 0 :=
  toLSQ_ne_zero_of_cc_one (by rw [PowerSeries.constantCoeff_expand]; exact cc_fTheta_neg (a := 3) (b := 12) (by decide) (by decide))

private lemma lu0_4_mul_lv2t_4 : lu0_4 * lv2t_4 = lJ 12 * lJ 60 := by
  have h := congrArg (lsExpand 4 (by decide)) lu0_mul_lv2t
  simp only [map_mul, lu0, lv2t, lsExpand_toLSQ,
    toLSQ_expand_euler 4 3 (by decide) (by decide),
    toLSQ_expand_euler 4 15 (by decide) (by decide)] at h
  exact h

private lemma C_triple_eq :
    lD3Mul (lD3Mul (lA2, 0, lB2)
      (toLSQ m0_30, toLSQ m1_30, toLSQ m2_30))
      (lA10 ^ 2, -(qPow 3 * lA10 * lB10), qPow 6 * lB10 ^ 2) =
    (lP12 p12_C0, lP12 p12_C1, lP12 p12_C2) := by
  have hm0 : toLSQ m0_30 = lJ 5 ^ (-1 : ℤ) * lJ 10 * lJ 15 ^ 4 * lJ 30 ^ (-2 : ℤ) := by
    simp only [m0_30, toLSQ_E30_eq, zpow_ofNat, pow_zero, pow_one, one_mul, mul_one, lJ]
  have hm1 : toLSQ m1_30 = -2 * qPow 3 * (lJ 5 * lJ 10 ^ (-1 : ℤ) * lJ 15 ^ (-2 : ℤ) * lJ 30 ^ 4) := by
    simp only [m1_30, map_mul, map_neg, map_ofNat, toLSQ_X_pow, toLSQ_E30_eq, zpow_ofNat,
      pow_zero, pow_one, one_mul, mul_one, Nat.cast_ofNat, lJ]
  have hm2 : toLSQ m2_30 = -qPow 1 * (lJ 15 * lJ 30) := by
    simp only [m2_30, map_mul, map_neg, toLSQ_X, toLSQ_E30_eq, zpow_ofNat, pow_zero, pow_one,
      one_mul, mul_one, lJ]
  have h2 := lJ_ne 2 (by decide); have h5 := lJ_ne 5 (by decide); have h6 := lJ_ne 6 (by decide)
  have h10 := lJ_ne 10 (by decide); have h12 := lJ_ne 12 (by decide); have h15 := lJ_ne 15 (by decide)
  have h20 := lJ_ne 20 (by decide); have h30 := lJ_ne 30 (by decide); have h60 := lJ_ne 60 (by decide)
  have hqp : ∀ n : ℕ, qPow (n : ℤ) = qPow 1 ^ n := by
    intro n; induction n with
    | zero => simp [qPow_zero]
    | succ k ih =>
      rw [Nat.cast_succ, add_comm, ← qPow_mul_qPow, ih, pow_succ']
  have hq2 : qPow 2 = qPow 1 ^ 2 := hqp 2
  have hq3 : qPow 3 = qPow 1 ^ 3 := hqp 3
  have hq4 : qPow 4 = qPow 1 ^ 4 := hqp 4
  have hq5 : qPow 5 = qPow 1 ^ 5 := hqp 5
  have hq6 : qPow 6 = qPow 1 ^ 6 := hqp 6
  have hq7 : qPow 7 = qPow 1 ^ 7 := hqp 7
  have hq8 : qPow 8 = qPow 1 ^ 8 := hqp 8
  have hq9 : qPow 9 = qPow 1 ^ 9 := hqp 9
  have hq10 : qPow 10 = qPow 1 ^ 10 := hqp 10
  dsimp only [lD3Mul, lA2, lB2, lA10, lB10]
  rw [hm0, hm1, hm2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [lP12, p12_C0, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero,
      toLSQ_E60_eq, qPow_nat0, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat,
      one_mul, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one,
      hq3, hq4, hq5, hq6, hq9, hq10]
    field_simp; ring
  · simp only [lP12, p12_C1, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero,
      toLSQ_E60_eq, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat,
      one_mul, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one,
      hq2, hq3, hq6, hq7, hq8]
    field_simp; ring
  · simp only [lP12, p12_C2, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero,
      toLSQ_E60_eq, qPow_nat0, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_one,
      Nat.cast_ofNat, one_mul, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one,
      hq3, hq5, hq6, hq10]
    field_simp; ring

/-! ### Section 2: Exact Prefactor Identities for `FA` and `FE` -/

private lemma pref_FA_psi_and_phi :
    lu0_2 * lu0 ^ 3 * lv2t_2 ^ 3 /
        (jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3 *
          jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3) =
      lE12 * lP12 p12_etaFA_E12 * lr_psi ∧
    lv2t_2 * lv2t ^ 3 * lu0_2 ^ 3 /
        (jTheta 1 2 5 (by omega) ^ 2 * jTheta 1 1 5 (by omega) ^ 3 *
          jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3) =
      lE12 * lP12 p12_etaFA_E12 * lr_phi := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have ⟨hr1, hr2, _, hr3, hr6, _⟩ := rogers_ratio_all
  have h15_ne := jTheta_ne_zero h1 1 (Q := 5) (by omega) (by omega)
  have h25_ne := jTheta_ne_zero h1 2 (Q := 5) (by omega) (by omega)
  have h210_ne := jTheta_ne_zero h1 2 (Q := 10) (by omega) (by omega)
  have h410_ne := jTheta_ne_zero h1 4 (Q := 10) (by omega) (by omega)
  have hJ1 := lJ_ne 1 (by decide); have hJ2 := lJ_ne 2 (by decide); have hJ3 := lJ_ne 3 (by decide)
  have hJ5 := lJ_ne 5 (by decide); have hJ6 := lJ_ne 6 (by decide); have hJ10 := lJ_ne 10 (by decide)
  have hJ15 := lJ_ne 15 (by decide); have hJ30 := lJ_ne 30 (by decide)
  have hlv1 := one_add_lv1_ne
  -- Key square-root identity: `lu0^3 / (j15^2 * j25^3) = (J3^2 / (J1^3 * J15)) * c1 / (1 + v1)`.
  have hcore : lu0 ^ 3 / (jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3) =
      lJ 3 ^ 2 / (lJ 1 ^ 3 * lJ 15) * (lc1 / (1 + lv1)) := by
    have hW := congrArg toLSQ (level15_eta_W ℤ)
    simp only [map_mul, map_add, map_one, map_pow, toLSQ_X, qPow1_sq, ← eulerProdPow_one] at hW
    change lJ 5 ^ 5 * lJ 3 * (lc1 * lc3 ^ 3) = lJ 1 * lJ 15 ^ 5 * (1 + lv1) ^ 2 at hW
    have hsq : (lu0 ^ 3 * lJ 1 ^ 3 * lJ 15 * (1 + lv1)) ^ 2 =
        (lJ 3 ^ 2 * lc1 * jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3) ^ 2 := by
      have hu2 : lu0 ^ 2 * lc3 = lJ 3 * lJ 15 := by
        rw [← lu0_mul_lv2t, ← hr3]; ring
      have hj25_2 : jTheta 1 2 5 (by omega) ^ 2 * lc1 = lJ 1 * lJ 5 := by
        rw [← jTheta_1_5_mul_2_5, ← hr1]; ring
      have hc1 := lc1_ne; have hc3 := lc3_ne
      apply mul_left_cancel₀ (mul_ne_zero hc1 (pow_ne_zero 3 hc3))
      calc lc1 * lc3 ^ 3 * (lu0 ^ 3 * lJ 1 ^ 3 * lJ 15 * (1 + lv1)) ^ 2
          = (lu0 ^ 2 * lc3) ^ 3 * lJ 1 ^ 6 * lJ 15 ^ 2 * (lc1 * (1 + lv1) ^ 2) := by ring
        _ = (lJ 3 * lJ 15) ^ 3 * lJ 1 ^ 6 * lJ 15 ^ 2 * (lc1 * (1 + lv1) ^ 2) := by rw [hu2]
        _ = lJ 3 ^ 3 * lJ 1 ^ 5 * lc1 * (lJ 1 * lJ 15 ^ 5 * (1 + lv1) ^ 2) := by ring
        _ = lJ 3 ^ 3 * lJ 1 ^ 5 * lc1 * (lJ 5 ^ 5 * lJ 3 * (lc1 * lc3 ^ 3)) := by rw [← hW]
        _ = lc3 ^ 3 * lJ 3 ^ 4 * lc1 ^ 2 * (lJ 1 * lJ 5) ^ 5 := by ring
        _ = lc3 ^ 3 * lJ 3 ^ 4 * lc1 ^ 2 * (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega)) ^ 4 *
              (jTheta 1 2 5 (by omega) ^ 2 * lc1) := by rw [jTheta_1_5_mul_2_5, hj25_2]; ring
        _ = _ := by ring
    have hj15_eq : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) := by
      simpa [pow_one, fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
    have hj25_eq : jTheta 1 2 5 (by omega) = toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))) := by
      simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
    set L : ℤ⟦X⟧ := u0_15 ^ 3 * eulerProdPow ℤ 1 ^ 3 * eulerProdPow ℤ 15 *
        (1 + X ^ 2 * rogersCF ℤ * ((rogersCF ℤ).expand 3 (by decide)) ^ 3)
    set R : ℤ⟦X⟧ := eulerProdPow ℤ 3 ^ 2 * rogersCF ℤ *
        fTheta (-X : ℤ⟦X⟧) (-(X ^ 4)) ^ 2 * fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3)) ^ 3
    have hL_eq : toLSQ L = lu0 ^ 3 * lJ 1 ^ 3 * lJ 15 * (1 + lv1) := by
      simp only [L, map_mul, map_pow, map_add, map_one, toLSQ_X, qPow1_sq]; rfl
    have hR_eq : toLSQ R = lJ 3 ^ 2 * lc1 * jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3 := by
      simp only [R, map_mul, map_pow, hj15_eq, hj25_eq]; rfl
    have hcc_e : ∀ d : ℕ, 0 < d → (eulerProdPow ℤ d).constantCoeff = 1 := fun d hd ↦ by
      unfold eulerProdPow
      exact constantCoeff_qPochhammerInf_eq_one (by simp [zero_pow (Nat.ne_of_gt hd)])
    have hLR : toLSQ L = toLSQ R := toLSQ_eq_of_sq_eq (by rwa [hL_eq, hR_eq])
      (by simp [L, u0_15, cc_fTheta_neg (a := 6) (b := 9) (by decide) (by decide),
        hcc_e 15 (by decide)])
      (by
        have hc14 : (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))).constantCoeff = 1 := by
          simpa [pow_one] using cc_fTheta_neg (a := 1) (b := 4) (by decide) (by decide)
        simp [R, hc14, cc_fTheta_neg (a := 2) (b := 3) (by decide) (by decide)])
    rw [hL_eq, hR_eq] at hLR
    field_simp; linear_combination hLR
  have hfac2_psi : lu0_2 * lv2t_2 ^ 3 / (jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3) =
      (lJ 6 * lJ 30) ^ 2 * lc6 / ((lJ 2 * lJ 10) ^ 2 * lc2) := by
    have hc2 := lc2_ne; have hc6 := lc6_ne
    have hA : lu0_2 * lv2t_2 ^ 3 = (lJ 6 * lJ 30) ^ 2 * lc6 := by
      rw [← lu0_2_mul_lv2t_2, ← hr6]; ring
    have hB : jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3 = (lJ 2 * lJ 10) ^ 2 * lc2 := by
      rw [← jTheta_1_2_10_mul_4_10, ← hr2]; ring
    rw [hA, hB]
  have hfac2_phi : lv2t_2 * lu0_2 ^ 3 / (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3) =
      (lJ 6 * lJ 30) ^ 2 * lc2 / ((lJ 2 * lJ 10) ^ 2 * lc6) := by
    have hc2 := lc2_ne; have hc6 := lc6_ne
    have hA : lv2t_2 * lu0_2 ^ 3 * lc6 = lJ 6 ^ 2 * lJ 30 ^ 2 := by
      have h : lv2t_2 * lu0_2 ^ 3 * lc6 = (lu0_2 * lv2t_2) ^ 2 := by rw [← hr6]; ring
      rw [h, lu0_2_mul_lv2t_2]; ring
    have hB : jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3 * lc2 = lJ 2 ^ 2 * lJ 10 ^ 2 := by
      have h : jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3 * lc2 =
          (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega)) ^ 2 := by rw [← hr2]; ring
      rw [h, jTheta_1_2_10_mul_4_10]; ring
    field_simp
    calc lv2t_2 * lu0_2 ^ 3 * lJ 2 ^ 2 * lJ 10 ^ 2 * lc6
        = (lv2t_2 * lu0_2 ^ 3 * lc6) * (lJ 2 ^ 2 * lJ 10 ^ 2) := by ring
      _ = (lJ 6 ^ 2 * lJ 30 ^ 2) * (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3 * lc2) := by
          rw [hA, hB]
      _ = _ := by ring
  have hEeta : lE12 * lP12 p12_etaFA_E12 =
      lJ 3 ^ 2 * lJ 6 ^ 2 * lJ 30 ^ 2 / (lJ 1 ^ 3 * lJ 2 ^ 2 * lJ 10 ^ 2 * lJ 15) := by
    rw [lE12]
    simp only [lP12, p12_etaFA_E12, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero,
      toLSQ_E60_eq, qPow_nat0, Int.cast_one, one_mul, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one]
    field_simp
  have h2ne : (2 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 2 (by decide)
  have hc_psi : lc1 * lc6 / (lc2 * (1 + lv1)) = lr_psi := by
    have hk := lc1_sq_div_lc2
    have hq1 := qPow_ne_zero 1; have hk1 := lk1_ne
    have hc1 := lc1_ne; have hc2 := lc2_ne; have hc6 := lc6_ne
    have hkp := one_add_lk1_ne
    have h1 : lc1 ^ 2 * (1 + lk1) = lc2 * (1 - lk1) := by field_simp at hk; linear_combination hk
    rw [lr_psi, ls2, lxi1, ← qPow1_sq]
    field_simp
    rw [lk1] at h1 ⊢
    linear_combination 2 * qPow 1 * lc2 ^ 2 * h1
  have hcore_phi : lv2t ^ 3 / (jTheta 1 2 5 (by omega) ^ 2 * jTheta 1 1 5 (by omega) ^ 3) =
      lJ 3 ^ 2 / (qPow 2 * lJ 1 ^ 3 * lJ 15) * ((1 - lxi1) / (2 * lc1)) := by
    have hprod : (lu0 ^ 3 / (jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3)) *
        (lv2t ^ 3 / (jTheta 1 2 5 (by omega) ^ 2 * jTheta 1 1 5 (by omega) ^ 3)) =
        (lJ 3 * lJ 15) ^ 3 / (lJ 1 * lJ 5) ^ 5 := by
      have hA : lu0 ^ 3 * lv2t ^ 3 = lJ 3 ^ 3 * lJ 15 ^ 3 := by
        have h : lu0 ^ 3 * lv2t ^ 3 = (lu0 * lv2t) ^ 3 := by ring
        rw [h, lu0_mul_lv2t]; ring
      have hB : jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3 *
          (jTheta 1 2 5 (by omega) ^ 2 * jTheta 1 1 5 (by omega) ^ 3) = lJ 1 ^ 5 * lJ 5 ^ 5 := by
        have h : jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3 *
            (jTheta 1 2 5 (by omega) ^ 2 * jTheta 1 1 5 (by omega) ^ 3) =
            (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega)) ^ 5 := by ring
        rw [h, jTheta_1_5_mul_2_5]; ring
      field_simp
      calc lu0 ^ 3 * lv2t ^ 3 * lJ 1 ^ 5 * lJ 5 ^ 5
          = (lu0 ^ 3 * lv2t ^ 3) * (lJ 1 ^ 5 * lJ 5 ^ 5) := by ring
        _ = (lJ 3 ^ 3 * lJ 15 ^ 3) *
              (jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3 *
                (jTheta 1 2 5 (by omega) ^ 2 * jTheta 1 1 5 (by omega) ^ 3)) := by rw [hA, hB]
        _ = _ := by ring
    have hW := congrArg toLSQ (level15_eta_W ℤ)
    simp only [map_mul, map_add, map_one, map_pow, toLSQ_X, qPow1_sq, ← eulerProdPow_one] at hW
    change lJ 5 ^ 5 * lJ 3 * (lc1 * lc3 ^ 3) = lJ 1 * lJ 15 ^ 5 * (1 + lv1) ^ 2 at hW
    have hv_eq : lJ 5 ^ 5 * lJ 3 * lv1 = qPow 2 * lJ 1 * lJ 15 ^ 5 * (1 + lv1) ^ 2 := by
      have hlv : lv1 = qPow 2 * (lc1 * lc3 ^ 3) := by
        rw [lv1, ← qPow1_sq]; ring
      calc lJ 5 ^ 5 * lJ 3 * lv1
          = qPow 2 * (lJ 5 ^ 5 * lJ 3 * (lc1 * lc3 ^ 3)) := by rw [hlv]; ring
        _ = qPow 2 * (lJ 1 * lJ 15 ^ 5 * (1 + lv1) ^ 2) := by rw [hW]
        _ = _ := by ring
    have hne : lJ 3 ^ 2 / (lJ 1 ^ 3 * lJ 15) * (lc1 / (1 + lv1)) ≠ 0 :=
      mul_ne_zero (div_ne_zero (pow_ne_zero 2 hJ3) (mul_ne_zero (pow_ne_zero 3 hJ1) hJ15))
        (div_ne_zero lc1_ne hlv1)
    apply mul_left_cancel₀ hne
    rw [← hcore, hprod, hcore, lxi1]
    have hq2 := qPow_ne_zero 2; have hc1 := lc1_ne
    field_simp
    linear_combination -2 * hv_eq
  have hc_phi : lc2 * (1 - lxi1) / (2 * qPow 2 * lc1 * lc6) = lr_phi := by
    have hk := lc1_sq_div_lc2
    have hq1 := qPow_ne_zero 1; have hk1 := lk1_ne
    have hc1 := lc1_ne; have hc2 := lc2_ne; have hc6 := lc6_ne
    have hkm := one_sub_lk1_ne; have hkp := one_add_lk1_ne
    have h1 : lc1 ^ 2 * (1 + lk1) = lc2 * (1 - lk1) := by field_simp at hk; linear_combination hk
    rw [lr_phi, ls2, ← qPow1_sq]
    field_simp
    rw [lk1] at h1 ⊢
    linear_combination -qPow 1 * lc2 ^ 2 * (1 - lxi1) * h1
  constructor
  · rw [show lu0_2 * lu0 ^ 3 * lv2t_2 ^ 3 /
        (jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3 *
          jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3) =
        (lu0 ^ 3 / (jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3)) *
        (lu0_2 * lv2t_2 ^ 3 / (jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3)) by ring,
      hcore, hfac2_psi, hEeta, ← hc_psi]
    have hc2 := lc2_ne; field_simp
  · rw [show lv2t_2 * lv2t ^ 3 * lu0_2 ^ 3 /
        (jTheta 1 2 5 (by omega) ^ 2 * jTheta 1 1 5 (by omega) ^ 3 *
          jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3) =
        (lv2t ^ 3 / (jTheta 1 2 5 (by omega) ^ 2 * jTheta 1 1 5 (by omega) ^ 3)) *
        (lv2t_2 * lu0_2 ^ 3 / (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3)) by ring,
      hcore_phi, hfac2_phi, hEeta, ← hc_phi]
    have hc1 := lc1_ne; have hc6 := lc6_ne; have hq2 := qPow_ne_zero 2; field_simp

private lemma pref_FE_psi :
    qPow (-2) * lJ 10 ^ 2 * lJ 20 * lu0_4 /
        (jTheta (-1) 3 10 (by omega) * lE12 * jTheta 1 1 5 (by omega)) =
      lP12 p12_N10_base_E12 / qPow 5 * lu⁻¹ * (ls4 / (1 + lv4)) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have ⟨hr1, _, hr4, _, _, hr12⟩ := rogers_ratio_all
  have h15_ne := jTheta_ne_zero h1 1 (Q := 5) (by omega) (by omega)
  have h25_ne := jTheta_ne_zero h1 2 (Q := 5) (by omega) (by omega)
  have hm110_ne := jTheta_ne_zero hm1 1 (Q := 10) (by omega) (by omega)
  have hm310_ne := jTheta_ne_zero hm1 3 (Q := 10) (by omega) (by omega)
  have h420_ne := jTheta_ne_zero h1 4 (Q := 20) (by omega) (by omega)
  have h820_ne := jTheta_ne_zero h1 8 (Q := 20) (by omega) (by omega)
  have hJ1 := lJ_ne 1 (by decide); have hJ2 := lJ_ne 2 (by decide); have hJ3 := lJ_ne 3 (by decide)
  have hJ4 := lJ_ne 4 (by decide); have hJ5 := lJ_ne 5 (by decide); have hJ6 := lJ_ne 6 (by decide)
  have hJ10 := lJ_ne 10 (by decide); have hJ12 := lJ_ne 12 (by decide)
  have hJ20 := lJ_ne 20 (by decide); have hJ60 := lJ_ne 60 (by decide)
  have hlv4 := one_add_lv4_ne; have hq5 := qPow_ne_zero 5
  have hE12_ne : lE12 ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hJ2) (pow_ne_zero 2 hJ3))
    (mul_ne_zero (pow_ne_zero 3 hJ1) hJ6)
  have hrat : jTheta (-1) 3 10 (by omega) * lc4 = jTheta (-1) 1 10 (by omega) * lc1 := by
    have hr := jTheta_neg_one_1_10_ratio
    apply mul_right_cancel₀ (mul_ne_zero h25_ne h820_ne)
    calc jTheta (-1) 3 10 (by omega) * lc4 * (jTheta 1 2 5 (by omega) * jTheta 1 8 20 (by omega))
        = jTheta (-1) 3 10 (by omega) * jTheta 1 2 5 (by omega) * (lc4 * jTheta 1 8 20 (by omega)) := by ring
      _ = jTheta (-1) 3 10 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 4 20 (by omega) := by rw [hr4]
      _ = jTheta (-1) 1 10 (by omega) * jTheta 1 1 5 (by omega) * jTheta 1 8 20 (by omega) := hr.symm
      _ = jTheta (-1) 1 10 (by omega) * (lc1 * jTheta 1 2 5 (by omega)) * jTheta 1 8 20 (by omega) := by rw [← hr1]
      _ = _ := by ring
  have hpsi : qPow (-2) * lJ 10 ^ 2 * lJ 20 * lu0_4 /
      (jTheta (-1) 3 10 (by omega) * lE12 * jTheta 1 1 5 (by omega)) =
      lP12 p12_N10_base_E12 / qPow 5 * lu⁻¹ * (ls4 / (1 + lv4)) := by
    have hW4 : lJ 20 ^ 5 * lJ 12 * (lc4 * lc12 ^ 3) = lJ 4 * lJ 60 ^ 5 * (1 + lv4) ^ 2 := by
      have hW0 := congrArg toLSQ (level15_eta_W ℤ)
      simp only [map_mul, map_add, map_one, map_pow, toLSQ_X, qPow1_sq, ← eulerProdPow_one] at hW0
      change lJ 5 ^ 5 * lJ 3 * (lc1 * lc3 ^ 3) = lJ 1 * lJ 15 ^ 5 * (1 + lv1) ^ 2 at hW0
      have hW := congrArg (lsExpand 4 (by decide)) hW0
      have h12 : ((rogersCF ℤ).expand 3 (by decide)).expand 4 (by decide) = (rogersCF ℤ).expand 12 (by decide) :=
        expand_expand_ls 3 4 (by decide) (by decide) (rogersCF ℤ)
      have hlv : lsExpand 4 (by decide) lv1 = lv4 := by
        simp only [lv1, lv4, lc1, lc3, lc4, lc12, map_mul, map_pow, lsExpand_qPow, lsExpand_toLSQ, h12]
        norm_num
      simp only [map_mul, map_add, map_one, map_pow, hlv,
        toLSQ_expand_euler 4 1 (by decide) (by decide),
        toLSQ_expand_euler 4 3 (by decide) (by decide),
        toLSQ_expand_euler 4 5 (by decide) (by decide),
        toLSQ_expand_euler 4 15 (by decide) (by decide)] at hW
      have hc1_4 : lsExpand 4 (by decide) lc1 = lc4 := lsExpand_toLSQ 4 (by decide) (rogersCF ℤ)
      have hc3_4 : lsExpand 4 (by decide) lc3 = lc12 := by
        rw [lc3, lc12, lsExpand_toLSQ, h12]
      rw [hc1_4, hc3_4] at hW
      exact hW
    have hNbase : lP12 p12_N10_base_E12 =
        lJ 1 ^ 3 * lJ 6 * lJ 10 ^ 2 * lJ 12 * lJ 20 ^ 3 / (lJ 2 ^ 3 * lJ 3 ^ 2 * lJ 5 * lJ 60 ^ 2) := by
      simp only [lP12, p12_N10_base_E12, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero,
        toLSQ_E60_eq, qPow_nat0, Int.cast_one, one_mul, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one]
      field_simp
    have hq_rel : qPow (-2) * qPow 5 * qPow 1 = qPow 4 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
    -- Simplify `lu⁻¹ * ls4 = qPow 3 * lc4 * lc12 / lc1`, multiply by `qPow 2` -> both sides cc = 1!
    have hsq : (lJ 2 * lJ 5 * lJ 60 ^ 2 * lu0_4 * lc1 * (1 + lv4)) ^ 2 =
        (lJ 12 * lJ 20 ^ 2 * lc4 * lc12 * jTheta (-1) 3 10 (by omega) * jTheta 1 1 5 (by omega)) ^ 2 := by
      have hm3_sq : jTheta (-1) 3 10 (by omega) ^ 2 * lJ 1 * lJ 4 * lc4 =
          lJ 2 ^ 2 * lJ 5 * lJ 20 * lc1 := by
        have h13 := jTheta_neg_one_1_10_mul_3_10
        calc jTheta (-1) 3 10 (by omega) ^ 2 * lJ 1 * lJ 4 * lc4
            = jTheta (-1) 3 10 (by omega) * (jTheta (-1) 3 10 (by omega) * lc4) * lJ 1 * lJ 4 := by ring
          _ = jTheta (-1) 3 10 (by omega) * (jTheta (-1) 1 10 (by omega) * lc1) * lJ 1 * lJ 4 := by rw [hrat]
          _ = (jTheta (-1) 1 10 (by omega) * jTheta (-1) 3 10 (by omega) * lJ 1 * lJ 4) * lc1 := by ring
          _ = _ := by rw [h13]
      have hj15_sq : jTheta 1 1 5 (by omega) ^ 2 = lJ 1 * lJ 5 * lc1 := by
        rw [← jTheta_1_5_mul_2_5, ← hr1]; ring
      have hu4_sq : lu0_4 ^ 2 * lc12 = lJ 12 * lJ 60 := by
        rw [← lu0_4_mul_lv2t_4, ← hr12]; ring
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hJ1 hJ4) (mul_ne_zero lc4_ne lc12_ne))
      calc lJ 1 * lJ 4 * (lc4 * lc12) * (lJ 2 * lJ 5 * lJ 60 ^ 2 * lu0_4 * lc1 * (1 + lv4)) ^ 2
          = lJ 1 * lJ 2 ^ 2 * lJ 5 ^ 2 * lc1 ^ 2 * lc4 * (lu0_4 ^ 2 * lc12) *
              (lJ 4 * lJ 60 ^ 5 * (1 + lv4) ^ 2) / lJ 60 := by field_simp
        _ = lJ 1 * lJ 2 ^ 2 * lJ 5 ^ 2 * lc1 ^ 2 * lc4 * (lJ 12 * lJ 60) *
              (lJ 20 ^ 5 * lJ 12 * (lc4 * lc12 ^ 3)) / lJ 60 := by rw [hu4_sq, ← hW4]
        _ = lJ 12 ^ 2 * lJ 20 ^ 4 * lc4 ^ 2 * lc12 ^ 3 * (lJ 2 ^ 2 * lJ 5 * lJ 20 * lc1) *
              (lJ 1 * lJ 5 * lc1) := by field_simp
        _ = lJ 12 ^ 2 * lJ 20 ^ 4 * lc4 ^ 2 * lc12 ^ 3 *
              (jTheta (-1) 3 10 (by omega) ^ 2 * lJ 1 * lJ 4 * lc4) * jTheta 1 1 5 (by omega) ^ 2 := by
                rw [← hm3_sq, ← hj15_sq]
        _ = _ := by ring
    have hj310 : jTheta (-1) 3 10 (by omega) = toLSQ (fTheta ((X : ℤ⟦X⟧) ^ 3) (X ^ 7)) := by
      simpa [fTheta_eq_fo12] using jTheta_neg_one_eq_toLSQ_fTheta (a := 3) (Q := 10) (by decide) (by decide)
    have hj15 : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) := by
      simpa [pow_one, fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
    set L : ℤ⟦X⟧ := eulerProdPow ℤ 2 * eulerProdPow ℤ 5 * eulerProdPow ℤ 60 ^ 2 *
        u0_15.expand 4 (by decide) * rogersCF ℤ *
        (1 + X ^ 8 * (rogersCF ℤ).expand 4 (by decide) * ((rogersCF ℤ).expand 12 (by decide)) ^ 3)
    set R : ℤ⟦X⟧ := eulerProdPow ℤ 12 * eulerProdPow ℤ 20 ^ 2 *
        (rogersCF ℤ).expand 4 (by decide) * (rogersCF ℤ).expand 12 (by decide) *
        fTheta ((X : ℤ⟦X⟧) ^ 3) (X ^ 7) * fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))
    have hL_eq : toLSQ L = lJ 2 * lJ 5 * lJ 60 ^ 2 * lu0_4 * lc1 * (1 + lv4) := by
      dsimp only [L]
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_add, map_one, map_mul,
        map_mul, toLSQ_X_pow, map_pow]
      rfl
    have hR_eq : toLSQ R = lJ 12 * lJ 20 ^ 2 * lc4 * lc12 *
        jTheta (-1) 3 10 (by omega) * jTheta 1 1 5 (by omega) := by
      simp only [R, map_mul, map_pow, hj310, hj15]; rfl
    have hcc_e : ∀ d : ℕ, 0 < d → (eulerProdPow ℤ d).constantCoeff = 1 := fun d hd ↦ by
      unfold eulerProdPow
      exact constantCoeff_qPochhammerInf_eq_one (by simp [zero_pow (Nat.ne_of_gt hd)])
    have hcc_37 : (fTheta ((X : ℤ⟦X⟧) ^ 3) (X ^ 7)).constantCoeff = 1 := by
      unfold fTheta
      have h1' : (-(X : ℤ⟦X⟧) ^ 3).constantCoeff = 0 := by simp
      have h2' : (-(X : ℤ⟦X⟧) ^ 7).constantCoeff = 0 := by simp
      have h3' : ((X : ℤ⟦X⟧) ^ 3 * X ^ 7).constantCoeff = 0 := by simp
      simp only [map_mul, constantCoeff_qPochhammerInf_eq_one h1',
        constantCoeff_qPochhammerInf_eq_one h2', constantCoeff_qPochhammerInf_eq_one h3', mul_one]
    have hcc_14 : (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))).constantCoeff = 1 := by
      simpa [pow_one] using cc_fTheta_neg (a := 1) (b := 4) (by decide) (by decide)
    have hLR : toLSQ L = toLSQ R := toLSQ_eq_of_sq_eq (by rwa [hL_eq, hR_eq])
      (by simp [L, u0_15, cc_fTheta_neg (a := 6) (b := 9) (by decide) (by decide),
        hcc_e 2 (by decide), hcc_e 5 (by decide), hcc_e 60 (by decide)])
      (by simp [R, hcc_37, hcc_14, hcc_e 12 (by decide), hcc_e 20 (by decide)])
    rw [hL_eq, hR_eq] at hLR
    have hE_Nb : lE12 * lP12 p12_N10_base_E12 =
        lJ 10 ^ 2 * lJ 12 * lJ 20 ^ 3 / (lJ 2 * lJ 5 * lJ 60 ^ 2) := by
      rw [lE12, hNbase]; field_simp
    apply mul_left_cancel₀ hE12_ne
    have hL1 : lE12 * (qPow (-2) * lJ 10 ^ 2 * lJ 20 * lu0_4 /
        (jTheta (-1) 3 10 (by omega) * lE12 * jTheta 1 1 5 (by omega))) =
        qPow (-2) * lJ 10 ^ 2 * lJ 20 * lu0_4 /
        (jTheta (-1) 3 10 (by omega) * jTheta 1 1 5 (by omega)) := by field_simp
    have hR1 : lE12 * (lP12 p12_N10_base_E12 / qPow 5 * lu⁻¹ * (ls4 / (1 + lv4))) =
        (lE12 * lP12 p12_N10_base_E12) / qPow 5 * lu⁻¹ * (ls4 / (1 + lv4)) := by ring
    rw [hL1, hR1, hE_Nb, lu, ls4]
    have hc1 := lc1_ne; have hc4 := lc4_ne; have hq1 := qPow_ne_zero 1
    field_simp
    rw [show qPow (-2) * lu0_4 * lJ 2 * lJ 5 * lJ 60 ^ 2 * qPow 5 * qPow 1 * lc1 * (1 + lv4) =
          (qPow (-2) * qPow 5 * qPow 1) * (lJ 2 * lJ 5 * lJ 60 ^ 2 * lu0_4 * lc1 * (1 + lv4)) by ring,
      hq_rel, hLR]
    ring
  exact hpsi

private lemma pref_FE_psi_and_phi :
    qPow (-2) * lJ 10 ^ 2 * lJ 20 * lu0_4 /
        (jTheta (-1) 3 10 (by omega) * lE12 * jTheta 1 1 5 (by omega)) =
      lP12 p12_N10_base_E12 / qPow 5 * lu⁻¹ * (ls4 / (1 + lv4)) ∧
    lJ 10 ^ 2 * lJ 20 * lv2t_4 /
        (jTheta (-1) 1 10 (by omega) * lE12 * jTheta 1 2 5 (by omega)) =
      lP12 p12_N10_base_E12 / qPow 5 * lu * ((lv4 / ls4) / (1 + lv4)) := by
  have hpsi := pref_FE_psi
  refine ⟨hpsi, ?_⟩
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have ⟨hr1, _, hr4, _, _, hr12⟩ := rogers_ratio_all
  have h15_ne := jTheta_ne_zero h1 1 (Q := 5) (by omega) (by omega)
  have h25_ne := jTheta_ne_zero h1 2 (Q := 5) (by omega) (by omega)
  have hm110_ne := jTheta_ne_zero hm1 1 (Q := 10) (by omega) (by omega)
  have hm310_ne := jTheta_ne_zero hm1 3 (Q := 10) (by omega) (by omega)
  have h820_ne := jTheta_ne_zero h1 8 (Q := 20) (by omega) (by omega)
  have hE12_ne : lE12 ≠ 0 := div_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (lJ_ne 2 (by decide))) (pow_ne_zero 2 (lJ_ne 3 (by decide))))
    (mul_ne_zero (pow_ne_zero 3 (lJ_ne 1 (by decide))) (lJ_ne 6 (by decide)))
  have hrat : jTheta (-1) 3 10 (by omega) * lc4 = jTheta (-1) 1 10 (by omega) * lc1 := by
    have hr := jTheta_neg_one_1_10_ratio
    apply mul_right_cancel₀ (mul_ne_zero h25_ne h820_ne)
    calc jTheta (-1) 3 10 (by omega) * lc4 * (jTheta 1 2 5 (by omega) * jTheta 1 8 20 (by omega))
        = jTheta (-1) 3 10 (by omega) * jTheta 1 2 5 (by omega) * (lc4 * jTheta 1 8 20 (by omega)) := by ring
      _ = jTheta (-1) 3 10 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 4 20 (by omega) := by rw [hr4]
      _ = jTheta (-1) 1 10 (by omega) * jTheta 1 1 5 (by omega) * jTheta 1 8 20 (by omega) := hr.symm
      _ = jTheta (-1) 1 10 (by omega) * (lc1 * jTheta 1 2 5 (by omega)) * jTheta 1 8 20 (by omega) := by rw [← hr1]
      _ = _ := by ring
  -- Deduce `phi` prefactor from `psi` prefactor in 4 lines of pure field algebra!
  have hrat_eq : (lJ 10 ^ 2 * lJ 20 * lv2t_4 / (jTheta (-1) 1 10 (by omega) * lE12 * jTheta 1 2 5 (by omega))) =
      (qPow (-2) * lJ 10 ^ 2 * lJ 20 * lu0_4 / (jTheta (-1) 3 10 (by omega) * lE12 * jTheta 1 1 5 (by omega))) *
      (qPow 2 * lc1 ^ 2 * lc12 / lc4) := by
    have hq0 : qPow (-2) * qPow 2 = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
    have hqm2 : qPow (-2) = (qPow 2)⁻¹ := eq_inv_of_mul_eq_one_left hq0
    have hc4 := lc4_ne; have hc1 := lc1_ne; have hq2 := qPow_ne_zero 2
    have h1' : jTheta (-1) 3 10 (by omega) = jTheta (-1) 1 10 (by omega) * lc1 / lc4 := by
      field_simp; exact hrat
    rw [← hr12, ← hr1, h1', hqm2]; field_simp
  rw [hrat_eq, hpsi, lu, lv4, ls4]
  have hq1 := qPow_ne_zero 1; have hq4 := qPow_ne_zero 4; have hq5 := qPow_ne_zero 5
  have hc1 := lc1_ne; have hc4 := lc4_ne; have hc12 := lc12_ne; have hlv4 := one_add_lv4_ne
  have hq2_e : qPow 1 ^ 2 = qPow 2 := qPow1_sq
  have hq8_e : qPow 4 ^ 2 = qPow 8 := by rw [sq, qPow_mul_qPow]; norm_num
  field_simp; rw [hq2_e, hq8_e]; ring

/-! ### Section 3: Exact 3-Dissections of `T_psi, T_phi, G_psi, G_phi` & Main Theorems -/

private noncomputable def lT_psi : LSQ :=
  (jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 2 5 (by omega) *
    jTheta 1 1 10 (by omega)) /
  (jTheta (-1) 0 10 (by omega) * jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega))

private noncomputable def lT_phi : LSQ :=
  (qPow (-1) * jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 1 5 (by omega) *
    jTheta 1 3 10 (by omega)) /
  (jTheta (-1) 0 10 (by omega) * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega))

private noncomputable def lG_psi : LSQ := jTheta 1 4 20 (by omega) / jTheta (-1) 0 10 (by omega)
private noncomputable def lG_phi : LSQ := jTheta 1 8 20 (by omega) / jTheta (-1) 0 10 (by omega)

private lemma lT_d3_setup :
    (jTheta (-1) 0 2 (by omega) =
      2 * (lsExpand 3 (by decide) lA2 + qPow 2 * lsExpand 3 (by decide) lB2)) ∧
    (jTheta (-1) 0 10 (by omega) *
      (lsExpand 3 (by decide) (lA10 ^ 2) + qPow 1 * lsExpand 3 (by decide) (-(qPow 3 * lA10 * lB10)) +
       qPow 2 * lsExpand 3 (by decide) (qPow 6 * lB10 ^ 2)) =
      2 * lsExpand 3 (by decide) (lP12 p12_N10)) ∧
    (lJ 5 * lJ 10 =
      lsExpand 3 (by decide) (toLSQ m0_30) + qPow 1 * lsExpand 3 (by decide) (toLSQ m1_30) +
        qPow 2 * lsExpand 3 (by decide) (toLSQ m2_30)) ∧
    (jTheta 1 1 5 (by omega) =
      lsExpand 3 (by decide) lu0 * (1 - qPow 1 * lsExpand 3 (by decide) la1)) ∧
    (jTheta 1 2 5 (by omega) =
      lsExpand 3 (by decide) lv2t * (lsExpand 3 (by decide) lb1 - qPow 2)) ∧
    (jTheta 1 2 10 (by omega) =
      lsExpand 3 (by decide) lu0_2 * (1 + qPow 2 * lsExpand 3 (by decide) (-lal))) ∧
    (jTheta 1 4 10 (by omega) =
      lsExpand 3 (by decide) lv2t_2 * (lsExpand 3 (by decide) lqb + qPow 1 * lsExpand 3 (by decide) (-qPow 1))) ∧
    ((1 - qPow 1 * la1 ^ 3) * lu0 ^ 4 = jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) ^ 3) ∧
    ((lb1 ^ 3 - qPow 2) * lv2t ^ 4 = jTheta 1 2 5 (by omega) * jTheta 1 1 5 (by omega) ^ 3) ∧
    ((1 - qPow 2 * lal ^ 3) * lu0_2 ^ 4 = jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3) ∧
    ((lqb ^ 3 - qPow 4) * lv2t_2 ^ 4 = jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3) := by
  -- 3-dissections of `ψ(q²)`, `ψ(q¹⁰)`, `J₅ J₁₀`, `j(1,5)`, `j(2,5)`, `j(2,10)`, `j(4,10)`:
  have hψ2 : jTheta (-1) 0 2 (by omega) =
      2 * (lsExpand 3 (by decide) lA2 + qPow 2 * lsExpand 3 (by decide) lB2) := by
    rw [show jTheta (-1) 0 2 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 2 (by decide)) from jTheta_psi (k := 2) (by decide),
      psi2_dissect3_LSQ]; rfl
  have hψ10 : jTheta (-1) 0 10 (by omega) =
      2 * (lsExpand 3 (by decide) lA10 + qPow 1 * lsExpand 3 (by decide) (qPow 3 * lB10)) := by
    rw [show jTheta (-1) 0 10 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) from jTheta_psi (k := 10) (by decide),
      psi10_dissect3_LSQ, map_mul, lsExpand_qPow]
    have hq10 : qPow 1 * qPow ((3 : ℕ) * 3) = qPow 10 := by rw [qPow_mul_qPow]; norm_num
    rw [← mul_assoc, hq10]; rfl
  have hJ510 : lJ 5 * lJ 10 =
      lsExpand 3 (by decide) (toLSQ m0_30) + qPow 1 * lsExpand 3 (by decide) (toLSQ m1_30) +
        qPow 2 * lsExpand 3 (by decide) (toLSQ m2_30) := by
    have h := congrArg toLSQ eulerProdPow_5_mul_10_dissect3
    simpa only [lJ, map_add, map_mul, toLSQ_X, toLSQ_X_pow, Nat.cast_ofNat, ← lsExpand_toLSQ 3 (by decide)] using h
  have hj15_d : jTheta 1 1 5 (by omega) =
      lsExpand 3 (by decide) lu0 * (1 - qPow 1 * lsExpand 3 (by decide) la1) := by
    have h := congrArg toLSQ fTheta_1_5_dissect3
    have hj : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) := by
      simpa [pow_one, fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
    rw [hj, h, map_sub, map_mul, toLSQ_X, ← lsExpand_toLSQ 3 (by decide), ← lsExpand_toLSQ 3 (by decide)]
    change lsExpand 3 (by decide) lu0 - qPow 1 * lsExpand 3 (by decide) lu1 = _
    rw [la1, map_div₀]; have hu : lsExpand 3 (by decide) lu0 ≠ 0 := (map_ne_zero _).mpr lu0_ne
    field_simp
  have hj25_d : jTheta 1 2 5 (by omega) =
      lsExpand 3 (by decide) lv2t * (lsExpand 3 (by decide) lb1 - qPow 2) := by
    have h := congrArg toLSQ fTheta_2_5_dissect3
    have hj : jTheta 1 2 5 (by omega) = toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))) := by
      simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
    rw [hj, h, map_sub, map_mul, toLSQ_X_pow, ← lsExpand_toLSQ 3 (by decide), ← lsExpand_toLSQ 3 (by decide)]
    change lsExpand 3 (by decide) lv0 - qPow 2 * lsExpand 3 (by decide) lv2t = _
    rw [lb1, map_div₀]; have hv : lsExpand 3 (by decide) lv2t ≠ 0 := (map_ne_zero _).mpr lv2t_ne
    field_simp
  have hj210_d : jTheta 1 2 10 (by omega) =
      lsExpand 3 (by decide) lu0_2 * (1 + qPow 2 * lsExpand 3 (by decide) (-lal)) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) fTheta_1_5_dissect3
    have hex : ∀ f : ℤ⟦X⟧, (f.expand 3 (by decide)).expand 2 (by decide) =
        (f.expand 2 (by decide)).expand 3 (by decide) := fun f ↦ by
      rw [expand_expand_ls 3 2 (by decide) (by decide), expand_expand_ls 2 3 (by decide) (by decide)]
    rw [map_sub, map_mul, PowerSeries.expand_X, hex, hex] at h
    have hj : jTheta 1 2 10 (by omega) = toLSQ ((fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))).expand 2 (by decide)) := by
      rw [show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp, fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)]
      simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
    rw [hj, congrArg toLSQ h, map_sub, map_mul, toLSQ_X_pow, ← lsExpand_toLSQ 3 (by decide),
      ← lsExpand_toLSQ 3 (by decide)]
    change lsExpand 3 (by decide) lu0_2 - qPow 2 * lsExpand 3 (by decide) lu1_2 = _
    rw [lal, map_neg, map_div₀]; have hu : lsExpand 3 (by decide) lu0_2 ≠ 0 := (map_ne_zero _).mpr lu0_2_ne
    field_simp; ring
  have hj410_d : jTheta 1 4 10 (by omega) =
      lsExpand 3 (by decide) lv2t_2 * (lsExpand 3 (by decide) lqb + qPow 1 * lsExpand 3 (by decide) (-qPow 1)) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) fTheta_2_5_dissect3
    have hex : ∀ f : ℤ⟦X⟧, (f.expand 3 (by decide)).expand 2 (by decide) =
        (f.expand 2 (by decide)).expand 3 (by decide) := fun f ↦ by
      rw [expand_expand_ls 3 2 (by decide) (by decide), expand_expand_ls 2 3 (by decide) (by decide)]
    rw [map_sub, map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, hex, hex] at h
    have hj : jTheta 1 4 10 (by omega) = toLSQ ((fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))).expand 2 (by decide)) := by
      rw [fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)]
      simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
    rw [hj, congrArg toLSQ h, map_sub, map_mul, toLSQ_X_pow, ← lsExpand_toLSQ 3 (by decide),
      ← lsExpand_toLSQ 3 (by decide)]
    change lsExpand 3 (by decide) lv0_2 - qPow 4 * lsExpand 3 (by decide) lv2t_2 = _
    rw [lqb, map_neg, map_div₀, lsExpand_qPow]
    have hv : lsExpand 3 (by decide) lv2t_2 ≠ 0 := (map_ne_zero _).mpr lv2t_2_ne
    have hq4 : qPow 1 * qPow ((3 : ℕ) * 1) = qPow 4 := by rw [qPow_mul_qPow]; norm_num
    field_simp
    calc lsExpand 3 (by decide) lv0_2 - qPow 4 * lsExpand 3 (by decide) lv2t_2
        = lsExpand 3 (by decide) lv0_2 + -(lsExpand 3 (by decide) lv2t_2 * (qPow 1 * qPow ((3 : ℕ) * 1))) := by
            rw [hq4]; ring
      _ = _ := by ring
  -- Cubic norm identities in `LSQ` (at `q` and `q²`)!
  have hn_u1 : (1 - qPow 1 * la1 ^ 3) * lu0 ^ 4 = jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) ^ 3 := by
    have h := congrArg toLSQ u0_cube_sub_X_u1_cube
    have hj1 : toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) = jTheta 1 1 5 (by omega) := by
      simpa [pow_one, fTheta_eq_fo12] using (jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)).symm
    have hj2 : toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))) = jTheta 1 2 5 (by omega) := by
      simpa [fTheta_eq_fo12] using (jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)).symm
    simp only [map_mul, map_sub, map_pow, toLSQ_X, hj1, hj2] at h
    change (lu0 ^ 3 - qPow 1 * lu1 ^ 3) * lu0 = _ at h
    rw [la1]; have hu := lu0_ne; field_simp; linear_combination h
  have hn_v1 : (lb1 ^ 3 - qPow 2) * lv2t ^ 4 = jTheta 1 2 5 (by omega) * jTheta 1 1 5 (by omega) ^ 3 := by
    have h := congrArg toLSQ v0_cube_sub_X2_v2_cube
    have hj1 : toLSQ (fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))) = jTheta 1 1 5 (by omega) := by
      simpa [pow_one, fTheta_eq_fo12] using (jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)).symm
    have hj2 : toLSQ (fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))) = jTheta 1 2 5 (by omega) := by
      simpa [fTheta_eq_fo12] using (jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)).symm
    simp only [map_mul, map_sub, map_pow, toLSQ_X, qPow1_sq, hj1, hj2] at h
    change (lv0 ^ 3 - qPow 2 * lv2t ^ 3) * lv2t = _ at h
    rw [lb1]; have hv := lv2t_ne; field_simp; linear_combination h
  have hn_u2 : (1 - qPow 2 * lal ^ 3) * lu0_2 ^ 4 = jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3 := by
    have h := congrArg (lsExpand 2 (by decide)) hn_u1
    have ha : lsExpand 2 (by decide) (jTheta 1 1 5 (by omega)) = jTheta 1 2 10 (by omega) := by
      have x1 : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 1)) (-(X ^ 4))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
      have x2 : jTheta 1 2 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 8))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
      rw [x1, x2, lsExpand_toLSQ]; congr 1; exact fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)
    have hb : lsExpand 2 (by decide) (jTheta 1 2 5 (by omega)) = jTheta 1 4 10 (by omega) := by
      have x1 : jTheta 1 2 5 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 3))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
      have x2 : jTheta 1 4 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-(X ^ 6))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
      rw [x1, x2, lsExpand_toLSQ]; congr 1; exact fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)
    simp only [map_mul, map_sub, map_one, map_pow, map_div₀, lsExpand_qPow, la1, lu0, lu1,
      lsExpand_toLSQ, ha, hb, Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] at h
    exact h
  have hn_v2 : (lqb ^ 3 - qPow 4) * lv2t_2 ^ 4 = jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3 := by
    have h := congrArg (lsExpand 2 (by decide)) hn_v1
    have ha : lsExpand 2 (by decide) (jTheta 1 1 5 (by omega)) = jTheta 1 2 10 (by omega) := by
      have x1 : jTheta 1 1 5 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 1)) (-(X ^ 4))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 1) (Q := 5) (by decide) (by decide)
      have x2 : jTheta 1 2 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 8))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
      rw [x1, x2, lsExpand_toLSQ]; congr 1; exact fTheta_expand_eq 1 4 2 (by decide) (by decide) (by decide)
    have hb : lsExpand 2 (by decide) (jTheta 1 2 5 (by omega)) = jTheta 1 4 10 (by omega) := by
      have x1 : jTheta 1 2 5 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-(X ^ 3))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 5) (by decide) (by decide)
      have x2 : jTheta 1 4 10 (by omega) = toLSQ (fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-(X ^ 6))) := by
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
      rw [x1, x2, lsExpand_toLSQ]; congr 1; exact fTheta_expand_eq 2 3 2 (by decide) (by decide) (by decide)
    simp only [map_mul, map_sub, map_pow, map_div₀, lsExpand_qPow, lb1, lv0, lv2t,
      lsExpand_toLSQ, ha, hb, Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 by norm_num] at h
    exact h
  -- Factor `ψ(q¹⁰) * (A10^2 - q (q^3 A10 B10) + q^2 (q^6 B10^2)) = 2 * N10(q^3)`!
  have hψ10_inv : jTheta (-1) 0 10 (by omega) *
      (lsExpand 3 (by decide) (lA10 ^ 2) + qPow 1 * lsExpand 3 (by decide) (-(qPow 3 * lA10 * lB10)) +
       qPow 2 * lsExpand 3 (by decide) (qPow 6 * lB10 ^ 2)) =
      2 * lsExpand 3 (by decide) (lP12 p12_N10) := by
    rw [hψ10, ← psi10_cubic_norm]
    have hmul := d3_expand_mul lA10 (qPow 3 * lB10) 0 (lA10 ^ 2) (-(qPow 3 * lA10 * lB10)) (qPow 6 * lB10 ^ 2)
    have hq10 : qPow 1 * (qPow 3 * lB10 * (qPow 6 * lB10 ^ 2)) = qPow 10 * lB10 ^ 3 := by
      have hq : qPow 1 * qPow 3 * qPow 6 = qPow 10 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
      rw [← hq]; ring
    dsimp only [lD3Mul] at hmul
    rw [map_zero, mul_zero, add_zero] at hmul
    rw [mul_assoc, hmul]
    simp only [zero_mul, mul_zero, add_zero, hq10,
      show lA10 * -(qPow 3 * lA10 * lB10) + qPow 3 * lB10 * lA10 ^ 2 = 0 by ring,
      show lA10 * (qPow 6 * lB10 ^ 2) + qPow 3 * lB10 * -(qPow 3 * lA10 * lB10) = 0 by
        have hq6 : qPow 3 * qPow 3 = qPow 6 := by rw [qPow_mul_qPow]; norm_num
        rw [← hq6]; ring, map_zero]
    congr 1; congr 1; ring
  exact ⟨hψ2, hψ10_inv, hJ510, hj15_d, hj25_d, hj210_d, hj410_d, hn_u1, hn_v1, hn_u2, hn_v2⟩

private lemma lsDissect3_lT_psi :
    lsDissect3 1 lT_psi = lE12 * jTheta 1 1 5 (by omega) * lFA_psi := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h15_ne := jTheta_ne_zero h1 1 (Q := 5) (by omega) (by omega)
  have h25_ne := jTheta_ne_zero h1 2 (Q := 5) (by omega) (by omega)
  have h210_ne := jTheta_ne_zero h1 2 (Q := 10) (by omega) (by omega)
  have h410_ne := jTheta_ne_zero h1 4 (Q := 10) (by omega) (by omega)
  have hm010_ne := jTheta_ne_zero hm1 0 (Q := 10) (by omega) (by omega)
  have hm25_ne := jTheta_ne_zero hm1 2 (Q := 5) (by omega) (by omega)
  have h112_ne := jTheta_ne_zero h1 1 (Q := 2) (by omega) (by omega)
  have hTpsi_def : jTheta (-1) 0 10 (by omega) * jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * lT_psi =
      jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 1 10 (by omega) := by
    rw [lT_psi]; field_simp
  have h6_psi := T_psi_six_factor lT_psi hTpsi_def
  obtain ⟨hψ2, hψ10_inv, hJ510, hj15_d, _, hj210_d, hj410_d, hn_u1, _, _, hn_v2⟩ := lT_d3_setup
  have hN10_ne : lP12 p12_N10 ≠ 0 := lP12_singleton_ne p12_N10 rfl one_ne_zero
  have hC := C_triple_eq
  have hg := g_psi_and_phi_eq
  have hpref := pref_FA_psi_and_phi
  have h15_inv : jTheta 1 1 5 (by omega) *
      (lsExpand 3 (by decide) (lu0 ^ 3) *
        (lsExpand 3 (by decide) 1 + qPow 1 * lsExpand 3 (by decide) la1 +
          qPow 2 * lsExpand 3 (by decide) (la1 ^ 2))) =
      lsExpand 3 (by decide) (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) ^ 3) := by
    rw [← hn_u1, hj15_d]
    have hmul := d3_expand_mul 1 (-la1) 0 1 la1 (la1 ^ 2)
    dsimp only [lD3Mul] at hmul
    simp only [map_one, map_neg, map_zero, mul_zero, add_zero] at hmul
    have hmid : (1 - qPow 1 * lsExpand 3 (by decide) la1) *
        (1 + qPow 1 * lsExpand 3 (by decide) la1 + qPow 2 * lsExpand 3 (by decide) (la1 ^ 2)) =
        lsExpand 3 (by decide) (1 - qPow 1 * la1 ^ 3) := by
      calc (1 - qPow 1 * lsExpand 3 (by decide) la1) *
            (1 + qPow 1 * lsExpand 3 (by decide) la1 + qPow 2 * lsExpand 3 (by decide) (la1 ^ 2))
          = (1 + qPow 1 * -lsExpand 3 (by decide) la1) *
              (1 + qPow 1 * lsExpand 3 (by decide) la1 + qPow 2 * lsExpand 3 (by decide) (la1 ^ 2)) := by ring
        _ = _ := by
            rw [hmul]; simp only [mul_one, one_mul, zero_mul, add_zero, neg_mul,
              show la1 + -la1 = 0 by ring, show la1 ^ 2 + -(la1 * la1) = 0 by ring, map_zero, mul_zero]
            congr 1; ring
    rw [show lsExpand 3 (by decide) lu0 * (1 - qPow 1 * lsExpand 3 (by decide) la1) *
          (lsExpand 3 (by decide) (lu0 ^ 3) * (lsExpand 3 (by decide) 1 + qPow 1 * lsExpand 3 (by decide) la1 +
            qPow 2 * lsExpand 3 (by decide) (la1 ^ 2))) =
        (lsExpand 3 (by decide) lu0 * lsExpand 3 (by decide) (lu0 ^ 3)) *
          ((1 - qPow 1 * lsExpand 3 (by decide) la1) *
            (1 + qPow 1 * lsExpand 3 (by decide) la1 + qPow 2 * lsExpand 3 (by decide) (la1 ^ 2))) by
          simp only [map_one]; ring,
      hmid, ← map_mul, ← map_mul]; congr 1; ring
  have h410_inv : jTheta 1 4 10 (by omega) *
      (lsExpand 3 (by decide) (lv2t_2 ^ 3) *
        (lsExpand 3 (by decide) (lqb ^ 2) + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lqb) +
          qPow 2 * lsExpand 3 (by decide) (qPow 2))) =
      lsExpand 3 (by decide) (jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3) := by
    rw [← hn_v2, hj410_d]
    have hmul := d3_expand_mul lqb (-qPow 1) 0 (lqb ^ 2) (qPow 1 * lqb) (qPow 2)
    dsimp only [lD3Mul] at hmul
    simp only [map_zero, mul_zero, add_zero] at hmul
    have hq3 : qPow 1 * qPow 2 = qPow 3 := by rw [qPow_mul_qPow]; norm_num
    have hq4 : qPow 1 * (-(qPow 1 * qPow 2)) = -qPow 4 := by rw [hq3, mul_neg, qPow_mul_qPow]; norm_num
    have hq2 : qPow 1 * qPow 1 = qPow 2 := by rw [← sq, qPow1_sq]
    have hmid : (lsExpand 3 (by decide) lqb + qPow 1 * lsExpand 3 (by decide) (-qPow 1)) *
        (lsExpand 3 (by decide) (lqb ^ 2) + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lqb) +
          qPow 2 * lsExpand 3 (by decide) (qPow 2)) =
        lsExpand 3 (by decide) (lqb ^ 3 - qPow 4) := by
      rw [hmul]
      simp only [zero_mul, mul_zero, add_zero, neg_mul, hq4,
        show lqb * (qPow 1 * lqb) + -(qPow 1 * lqb ^ 2) = 0 by ring,
        show lqb * qPow 2 + -(qPow 1 * (qPow 1 * lqb)) = 0 by rw [← mul_assoc, hq2]; ring, map_zero]
      congr 1; ring
    rw [show lsExpand 3 (by decide) lv2t_2 * (lsExpand 3 (by decide) lqb + qPow 1 * lsExpand 3 (by decide) (-qPow 1)) *
          (lsExpand 3 (by decide) (lv2t_2 ^ 3) * (lsExpand 3 (by decide) (lqb ^ 2) +
            qPow 1 * lsExpand 3 (by decide) (qPow 1 * lqb) + qPow 2 * lsExpand 3 (by decide) (qPow 2))) =
        (lsExpand 3 (by decide) lv2t_2 * lsExpand 3 (by decide) (lv2t_2 ^ 3)) *
          ((lsExpand 3 (by decide) lqb + qPow 1 * lsExpand 3 (by decide) (-qPow 1)) *
            (lsExpand 3 (by decide) (lqb ^ 2) + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lqb) +
              qPow 2 * lsExpand 3 (by decide) (qPow 2))) by ring,
      hmid, ← map_mul, ← map_mul]; congr 1; ring
  set D := lP12 p12_N10 * (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) ^ 3) *
      (jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3)
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero hN10_ne
    (mul_ne_zero h15_ne (pow_ne_zero 3 h25_ne))) (mul_ne_zero h410_ne (pow_ne_zero 3 h210_ne))
  have hD_T : lsExpand 3 (by decide) D * lT_psi =
      lsExpand 3 (by decide) (lu0_2 * lu0 ^ 3 * lv2t_2 ^ 3) *
      ((lsExpand 3 (by decide) (lP12 p12_C0) + qPow 1 * lsExpand 3 (by decide) (lP12 p12_C1) +
        qPow 2 * lsExpand 3 (by decide) (lP12 p12_C2)) *
       (lsExpand 3 (by decide) lF_psi_d3.1 + qPow 1 * lsExpand 3 (by decide) lF_psi_d3.2.1 +
        qPow 2 * lsExpand 3 (by decide) lF_psi_d3.2.2)) := by
    have h2ne : (2 : LSQ) ≠ 0 := lsq_nat_ne 2 (by decide)
    apply mul_left_cancel₀ h2ne
    set P1 := lsExpand 3 (by decide) lA2 + qPow 2 * lsExpand 3 (by decide) lB2
    set P2 := lsExpand 3 (by decide) (toLSQ m0_30) + qPow 1 * lsExpand 3 (by decide) (toLSQ m1_30) +
      qPow 2 * lsExpand 3 (by decide) (toLSQ m2_30)
    set P3 := lsExpand 3 (by decide) (lA10 ^ 2) + qPow 1 * lsExpand 3 (by decide) (-(qPow 3 * lA10 * lB10)) +
      qPow 2 * lsExpand 3 (by decide) (qPow 6 * lB10 ^ 2)
    set Q1 := 1 + qPow 2 * lsExpand 3 (by decide) (-lal)
    set Q2 := lsExpand 3 (by decide) 1 + qPow 1 * lsExpand 3 (by decide) la1 +
      qPow 2 * lsExpand 3 (by decide) (la1 ^ 2)
    set Q3 := lsExpand 3 (by decide) (lqb ^ 2) + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lqb) +
      qPow 2 * lsExpand 3 (by decide) (qPow 2)
    have h1_rhs : 2 * lsExpand 3 (by decide) D * lT_psi =
        (2 * P1) * P2 * P3 * (lsExpand 3 (by decide) lu0_2 * Q1) *
        (lsExpand 3 (by decide) (lu0 ^ 3) * Q2) * (lsExpand 3 (by decide) (lv2t_2 ^ 3) * Q3) := by
      dsimp only [D]; rw [map_mul, map_mul]
      calc 2 * (lsExpand 3 (by decide) (lP12 p12_N10) *
              lsExpand 3 (by decide) (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) ^ 3) *
              lsExpand 3 (by decide) (jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3)) * lT_psi
          = (2 * lsExpand 3 (by decide) (lP12 p12_N10)) *
              lsExpand 3 (by decide) (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) ^ 3) *
              lsExpand 3 (by decide) (jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3) * lT_psi := by ring
        _ = (jTheta (-1) 0 10 (by omega) * jTheta 1 1 5 (by omega) * jTheta 1 4 10 (by omega) * lT_psi) *
              P3 * (lsExpand 3 (by decide) (lu0 ^ 3) * Q2) * (lsExpand 3 (by decide) (lv2t_2 ^ 3) * Q3) := by
              rw [← hψ10_inv, ← h15_inv, ← h410_inv]; ring
        _ = (jTheta (-1) 0 2 (by omega) * (lJ 5 * lJ 10) * jTheta 1 2 10 (by omega)) *
              P3 * (lsExpand 3 (by decide) (lu0 ^ 3) * Q2) * (lsExpand 3 (by decide) (lv2t_2 ^ 3) * Q3) := by
              rw [h6_psi]; ring
        _ = _ := by rw [hψ2, hJ510, hj210_d]; ring
    rw [← mul_assoc, h1_rhs]
    have hC_prod : P1 * P2 * P3 =
        lsExpand 3 (by decide) (lP12 p12_C0) + qPow 1 * lsExpand 3 (by decide) (lP12 p12_C1) +
          qPow 2 * lsExpand 3 (by decide) (lP12 p12_C2) := by
      have h0' : P1 =
          lsExpand 3 (by decide) lA2 + qPow 1 * lsExpand 3 (by decide) 0 + qPow 2 * lsExpand 3 (by decide) lB2 := by
        simp [P1]
      rw [h0', d3_expand_mul, d3_expand_mul, hC]
    have hF_prod : Q1 * Q2 * Q3 =
        lsExpand 3 (by decide) lF_psi_d3.1 + qPow 1 * lsExpand 3 (by decide) lF_psi_d3.2.1 +
          qPow 2 * lsExpand 3 (by decide) lF_psi_d3.2.2 := by
      have h0' : Q1 =
          lsExpand 3 (by decide) 1 + qPow 1 * lsExpand 3 (by decide) 0 + qPow 2 * lsExpand 3 (by decide) (-lal) := by
        simp [Q1]
      rw [h0', d3_expand_mul, d3_expand_mul]; rfl
    rw [show (2 * P1) * P2 * P3 * (lsExpand 3 (by decide) lu0_2 * Q1) *
          (lsExpand 3 (by decide) (lu0 ^ 3) * Q2) * (lsExpand 3 (by decide) (lv2t_2 ^ 3) * Q3) =
        2 * (lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) (lu0 ^ 3) * lsExpand 3 (by decide) (lv2t_2 ^ 3)) *
          ((P1 * P2 * P3) * (Q1 * Q2 * Q3)) by ring,
      hC_prod, hF_prod, ← map_mul, ← map_mul, mul_assoc]
  have hd := congrArg (lsDissect3 1) hD_T
  rw [lsDissect3_expand3_mul, lsDissect3_expand3_mul, d3_expand_mul, lsDissect3_of_triple_1] at hd
  dsimp only [lD3Mul] at hd
  apply mul_left_cancel₀ hD_ne
  rw [hd, lFA_psi]
  have hD_e : lu0_2 * lu0 ^ 3 * lv2t_2 ^ 3 / D =
      lE12 * jTheta 1 1 5 (by omega) * (lP12 p12_etaFA_E12 / lP12 p12_N10) * lr_psi := by
    dsimp only [D]
    have h1' : lu0_2 * lu0 ^ 3 * lv2t_2 ^ 3 /
        (lP12 p12_N10 * (jTheta 1 1 5 (by omega) * jTheta 1 2 5 (by omega) ^ 3) *
          (jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3)) =
        jTheta 1 1 5 (by omega) / lP12 p12_N10 *
          (lu0_2 * lu0 ^ 3 * lv2t_2 ^ 3 /
            (jTheta 1 1 5 (by omega) ^ 2 * jTheta 1 2 5 (by omega) ^ 3 *
              jTheta 1 4 10 (by omega) * jTheta 1 2 10 (by omega) ^ 3)) := by field_simp
    rw [h1', hpref.1]; ring
  have hD_mul : lu0_2 * lu0 ^ 3 * lv2t_2 ^ 3 =
      D * (lE12 * jTheta 1 1 5 (by omega) * (lP12 p12_etaFA_E12 / lP12 p12_N10) * lr_psi) := by
    rw [← hD_e]; field_simp
  rw [hD_mul]
  calc D * (lE12 * jTheta 1 1 5 (by omega) * (lP12 p12_etaFA_E12 / lP12 p12_N10) * lr_psi) *
        (lP12 p12_C0 * lF_psi_d3.2.1 + lP12 p12_C1 * lF_psi_d3.1 + qPow 1 * (lP12 p12_C2 * lF_psi_d3.2.2))
      = D * (lE12 * jTheta 1 1 5 (by omega) * ((lP12 p12_etaFA_E12 / lP12 p12_N10) *
          (lP12 p12_C0 * (lr_psi * lF_psi_d3.2.1) + lP12 p12_C1 * (lr_psi * lF_psi_d3.1) +
            qPow 1 * lP12 p12_C2 * (lr_psi * lF_psi_d3.2.2)))) := by ring
    _ = _ := by rw [hg.1.1, hg.1.2.1, hg.1.2.2]

private lemma lsDissect3_lT_phi :
    lsDissect3 0 lT_phi = lE12 * jTheta 1 2 5 (by omega) * lFA_phi := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h15_ne := jTheta_ne_zero h1 1 (Q := 5) (by omega) (by omega)
  have h25_ne := jTheta_ne_zero h1 2 (Q := 5) (by omega) (by omega)
  have h210_ne := jTheta_ne_zero h1 2 (Q := 10) (by omega) (by omega)
  have h410_ne := jTheta_ne_zero h1 4 (Q := 10) (by omega) (by omega)
  have hm010_ne := jTheta_ne_zero hm1 0 (Q := 10) (by omega) (by omega)
  have hm15_ne := jTheta_ne_zero hm1 1 (Q := 5) (by omega) (by omega)
  have h112_ne := jTheta_ne_zero h1 1 (Q := 2) (by omega) (by omega)
  have hTphi_def : jTheta (-1) 0 10 (by omega) * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * lT_phi =
      qPow (-1) * jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) * jTheta 1 1 5 (by omega) * jTheta 1 3 10 (by omega) := by
    rw [lT_phi]; field_simp
  have h6_phi := qT_phi_six_factor lT_phi hTphi_def
  obtain ⟨hψ2, hψ10_inv, hJ510, _, hj25_d, hj210_d, hj410_d, _, hn_v1, hn_u2, _⟩ := lT_d3_setup
  have hN10_ne : lP12 p12_N10 ≠ 0 := lP12_singleton_ne p12_N10 rfl one_ne_zero
  have hC := C_triple_eq
  have hg := g_psi_and_phi_eq
  have hpref := pref_FA_psi_and_phi
  have h25_inv : jTheta 1 2 5 (by omega) *
      (lsExpand 3 (by decide) (lv2t ^ 3) *
        (lsExpand 3 (by decide) (lb1 ^ 2) + qPow 1 * lsExpand 3 (by decide) (qPow 1) +
          qPow 2 * lsExpand 3 (by decide) lb1)) =
      lsExpand 3 (by decide) (jTheta 1 2 5 (by omega) * jTheta 1 1 5 (by omega) ^ 3) := by
    rw [← hn_v1, hj25_d]
    have hmul := d3_expand_mul lb1 0 (-1) (lb1 ^ 2) (qPow 1) lb1
    dsimp only [lD3Mul] at hmul
    simp only [map_zero, map_neg, map_one, mul_zero, add_zero] at hmul
    have hq2 : qPow 1 * qPow 1 = qPow 2 := by rw [← sq, qPow1_sq]
    have hmid : (lsExpand 3 (by decide) lb1 - qPow 2) *
        (lsExpand 3 (by decide) (lb1 ^ 2) + qPow 1 * lsExpand 3 (by decide) (qPow 1) +
          qPow 2 * lsExpand 3 (by decide) lb1) =
        lsExpand 3 (by decide) (lb1 ^ 3 - qPow 2) := by
      calc (lsExpand 3 (by decide) lb1 - qPow 2) *
            (lsExpand 3 (by decide) (lb1 ^ 2) + qPow 1 * lsExpand 3 (by decide) (qPow 1) +
              qPow 2 * lsExpand 3 (by decide) lb1)
          = (lsExpand 3 (by decide) lb1 + qPow 2 * -1) *
              (lsExpand 3 (by decide) (lb1 ^ 2) + qPow 1 * lsExpand 3 (by decide) (qPow 1) +
                qPow 2 * lsExpand 3 (by decide) lb1) := by ring
        _ = _ := by
            rw [hmul]
            simp only [zero_mul, mul_zero, add_zero, neg_mul, one_mul,
              show lb1 * qPow 1 + qPow 1 * -lb1 = 0 by ring,
              show lb1 * lb1 + -(lb1 ^ 2) = 0 by ring, map_zero]
            congr 1; rw [← hq2]; ring
    rw [show lsExpand 3 (by decide) lv2t * (lsExpand 3 (by decide) lb1 - qPow 2) *
          (lsExpand 3 (by decide) (lv2t ^ 3) * (lsExpand 3 (by decide) (lb1 ^ 2) +
            qPow 1 * lsExpand 3 (by decide) (qPow 1) + qPow 2 * lsExpand 3 (by decide) lb1)) =
        (lsExpand 3 (by decide) lv2t * lsExpand 3 (by decide) (lv2t ^ 3)) *
          ((lsExpand 3 (by decide) lb1 - qPow 2) *
            (lsExpand 3 (by decide) (lb1 ^ 2) + qPow 1 * lsExpand 3 (by decide) (qPow 1) +
              qPow 2 * lsExpand 3 (by decide) lb1)) by ring,
      hmid, ← map_mul, ← map_mul]; congr 1; ring
  have h210_inv : jTheta 1 2 10 (by omega) *
      (lsExpand 3 (by decide) (lu0_2 ^ 3) *
        (lsExpand 3 (by decide) 1 + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lal ^ 2) +
          qPow 2 * lsExpand 3 (by decide) lal)) =
      lsExpand 3 (by decide) (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3) := by
    rw [← hn_u2, hj210_d]
    have hmul := d3_expand_mul 1 0 (-lal) 1 (qPow 1 * lal ^ 2) lal
    dsimp only [lD3Mul] at hmul
    simp only [map_one, map_zero, mul_zero, add_zero] at hmul
    have hq2 : qPow 1 * qPow 1 = qPow 2 := by rw [← sq, qPow1_sq]
    have hmid : (1 + qPow 2 * lsExpand 3 (by decide) (-lal)) *
        (1 + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lal ^ 2) + qPow 2 * lsExpand 3 (by decide) lal) =
        lsExpand 3 (by decide) (1 - qPow 2 * lal ^ 3) := by
      rw [hmul]
      simp only [one_mul, mul_one, zero_mul, add_zero, neg_mul,
        show qPow 1 * lal ^ 2 + qPow 1 * -(lal * lal) = 0 by ring,
        show lal + -lal = 0 by ring, map_zero, mul_zero]
      congr 1; rw [← hq2]; ring
    rw [show lsExpand 3 (by decide) lu0_2 * (1 + qPow 2 * lsExpand 3 (by decide) (-lal)) *
          (lsExpand 3 (by decide) (lu0_2 ^ 3) * (lsExpand 3 (by decide) 1 +
            qPow 1 * lsExpand 3 (by decide) (qPow 1 * lal ^ 2) + qPow 2 * lsExpand 3 (by decide) lal)) =
        (lsExpand 3 (by decide) lu0_2 * lsExpand 3 (by decide) (lu0_2 ^ 3)) *
          ((1 + qPow 2 * lsExpand 3 (by decide) (-lal)) *
            (1 + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lal ^ 2) +
              qPow 2 * lsExpand 3 (by decide) lal)) by simp only [map_one]; ring,
      hmid, ← map_mul, ← map_mul]; congr 1; ring
  set D := lP12 p12_N10 * (jTheta 1 2 5 (by omega) * jTheta 1 1 5 (by omega) ^ 3) *
      (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3)
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero hN10_ne
    (mul_ne_zero h25_ne (pow_ne_zero 3 h15_ne))) (mul_ne_zero h210_ne (pow_ne_zero 3 h410_ne))
  have hD_T : lsExpand 3 (by decide) D * (qPow 1 * lT_phi) =
      lsExpand 3 (by decide) (lv2t_2 * lv2t ^ 3 * lu0_2 ^ 3) *
      ((lsExpand 3 (by decide) (lP12 p12_C0) + qPow 1 * lsExpand 3 (by decide) (lP12 p12_C1) +
        qPow 2 * lsExpand 3 (by decide) (lP12 p12_C2)) *
       (lsExpand 3 (by decide) lF_phi_d3.1 + qPow 1 * lsExpand 3 (by decide) lF_phi_d3.2.1 +
        qPow 2 * lsExpand 3 (by decide) lF_phi_d3.2.2)) := by
    have h2ne : (2 : LSQ) ≠ 0 := lsq_nat_ne 2 (by decide)
    apply mul_left_cancel₀ h2ne
    set P1 := lsExpand 3 (by decide) lA2 + qPow 2 * lsExpand 3 (by decide) lB2
    set P2 := lsExpand 3 (by decide) (toLSQ m0_30) + qPow 1 * lsExpand 3 (by decide) (toLSQ m1_30) +
      qPow 2 * lsExpand 3 (by decide) (toLSQ m2_30)
    set P3 := lsExpand 3 (by decide) (lA10 ^ 2) + qPow 1 * lsExpand 3 (by decide) (-(qPow 3 * lA10 * lB10)) +
      qPow 2 * lsExpand 3 (by decide) (qPow 6 * lB10 ^ 2)
    set Q1 := lsExpand 3 (by decide) lqb + qPow 1 * lsExpand 3 (by decide) (-qPow 1)
    set Q2 := lsExpand 3 (by decide) (lb1 ^ 2) + qPow 1 * lsExpand 3 (by decide) (qPow 1) +
      qPow 2 * lsExpand 3 (by decide) lb1
    set Q3 := lsExpand 3 (by decide) 1 + qPow 1 * lsExpand 3 (by decide) (qPow 1 * lal ^ 2) +
      qPow 2 * lsExpand 3 (by decide) lal
    have h1_rhs : 2 * lsExpand 3 (by decide) D * (qPow 1 * lT_phi) =
        (2 * P1) * P2 * P3 * (lsExpand 3 (by decide) lv2t_2 * Q1) *
        (lsExpand 3 (by decide) (lv2t ^ 3) * Q2) * (lsExpand 3 (by decide) (lu0_2 ^ 3) * Q3) := by
      dsimp only [D]; rw [map_mul, map_mul]
      calc 2 * (lsExpand 3 (by decide) (lP12 p12_N10) *
              lsExpand 3 (by decide) (jTheta 1 2 5 (by omega) * jTheta 1 1 5 (by omega) ^ 3) *
              lsExpand 3 (by decide) (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3)) *
              (qPow 1 * lT_phi)
          = (2 * lsExpand 3 (by decide) (lP12 p12_N10)) *
              lsExpand 3 (by decide) (jTheta 1 2 5 (by omega) * jTheta 1 1 5 (by omega) ^ 3) *
              lsExpand 3 (by decide) (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3) *
              (qPow 1 * lT_phi) := by ring
        _ = (jTheta (-1) 0 10 (by omega) * jTheta 1 2 5 (by omega) * jTheta 1 2 10 (by omega) * (qPow 1 * lT_phi)) *
              P3 * (lsExpand 3 (by decide) (lv2t ^ 3) * Q2) * (lsExpand 3 (by decide) (lu0_2 ^ 3) * Q3) := by
              rw [← hψ10_inv, ← h25_inv, ← h210_inv]; ring
        _ = (jTheta (-1) 0 2 (by omega) * (lJ 5 * lJ 10) * jTheta 1 4 10 (by omega)) *
              P3 * (lsExpand 3 (by decide) (lv2t ^ 3) * Q2) * (lsExpand 3 (by decide) (lu0_2 ^ 3) * Q3) := by
              rw [h6_phi]; ring
        _ = _ := by rw [hψ2, hJ510, hj410_d]; ring
    rw [← mul_assoc, h1_rhs]
    have hC_prod : P1 * P2 * P3 =
        lsExpand 3 (by decide) (lP12 p12_C0) + qPow 1 * lsExpand 3 (by decide) (lP12 p12_C1) +
          qPow 2 * lsExpand 3 (by decide) (lP12 p12_C2) := by
      have h0' : P1 =
          lsExpand 3 (by decide) lA2 + qPow 1 * lsExpand 3 (by decide) 0 + qPow 2 * lsExpand 3 (by decide) lB2 := by
        simp [P1]
      rw [h0', d3_expand_mul, d3_expand_mul, hC]
    have hF_prod : Q1 * Q2 * Q3 =
        lsExpand 3 (by decide) lF_phi_d3.1 + qPow 1 * lsExpand 3 (by decide) lF_phi_d3.2.1 +
          qPow 2 * lsExpand 3 (by decide) lF_phi_d3.2.2 := by
      have h0' : Q1 =
          lsExpand 3 (by decide) lqb + qPow 1 * lsExpand 3 (by decide) (-qPow 1) +
            qPow 2 * lsExpand 3 (by decide) 0 := by simp [Q1]
      rw [h0', d3_expand_mul, d3_expand_mul]; rfl
    rw [show (2 * P1) * P2 * P3 * (lsExpand 3 (by decide) lv2t_2 * Q1) *
          (lsExpand 3 (by decide) (lv2t ^ 3) * Q2) * (lsExpand 3 (by decide) (lu0_2 ^ 3) * Q3) =
        2 * (lsExpand 3 (by decide) lv2t_2 * lsExpand 3 (by decide) (lv2t ^ 3) * lsExpand 3 (by decide) (lu0_2 ^ 3)) *
          ((P1 * P2 * P3) * (Q1 * Q2 * Q3)) by ring,
      hC_prod, hF_prod, ← map_mul, ← map_mul, mul_assoc]
  have hd := congrArg (lsDissect3 1) hD_T
  rw [lsDissect3_expand3_mul, lsDissect3_qPow_mul, show (1 : ℤ) - 1 = 0 by norm_num,
    lsDissect3_expand3_mul, d3_expand_mul, lsDissect3_of_triple_1] at hd
  dsimp only [lD3Mul] at hd
  apply mul_left_cancel₀ hD_ne
  rw [hd, lFA_phi]
  have hD_e : lv2t_2 * lv2t ^ 3 * lu0_2 ^ 3 / D =
      lE12 * jTheta 1 2 5 (by omega) * (lP12 p12_etaFA_E12 / lP12 p12_N10) * lr_phi := by
    dsimp only [D]
    have h1' : lv2t_2 * lv2t ^ 3 * lu0_2 ^ 3 /
        (lP12 p12_N10 * (jTheta 1 2 5 (by omega) * jTheta 1 1 5 (by omega) ^ 3) *
          (jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3)) =
        jTheta 1 2 5 (by omega) / lP12 p12_N10 *
          (lv2t_2 * lv2t ^ 3 * lu0_2 ^ 3 /
            (jTheta 1 2 5 (by omega) ^ 2 * jTheta 1 1 5 (by omega) ^ 3 *
              jTheta 1 2 10 (by omega) * jTheta 1 4 10 (by omega) ^ 3)) := by field_simp
    rw [h1', hpref.2]; ring
  have hD_mul : lv2t_2 * lv2t ^ 3 * lu0_2 ^ 3 =
      D * (lE12 * jTheta 1 2 5 (by omega) * (lP12 p12_etaFA_E12 / lP12 p12_N10) * lr_phi) := by
    rw [← hD_e]; field_simp
  rw [hD_mul]
  calc D * (lE12 * jTheta 1 2 5 (by omega) * (lP12 p12_etaFA_E12 / lP12 p12_N10) * lr_phi) *
        (lP12 p12_C0 * lF_phi_d3.2.1 + lP12 p12_C1 * lF_phi_d3.1 + qPow 1 * (lP12 p12_C2 * lF_phi_d3.2.2))
      = D * (lE12 * jTheta 1 2 5 (by omega) * ((lP12 p12_etaFA_E12 / lP12 p12_N10) *
          (lP12 p12_C0 * (lr_phi * lF_phi_d3.2.1) + lP12 p12_C1 * (lr_phi * lF_phi_d3.1) +
            qPow 1 * lP12 p12_C2 * (lr_phi * lF_phi_d3.2.2)))) := by ring
    _ = _ := by rw [hg.2.1, hg.2.2.1, hg.2.2.2]

private lemma lsDissect3_lT_both :
    lsDissect3 1 lT_psi = lE12 * jTheta 1 1 5 (by omega) * lFA_psi ∧
    lsDissect3 0 lT_phi = lE12 * jTheta 1 2 5 (by omega) * lFA_phi :=
  ⟨lsDissect3_lT_psi, lsDissect3_lT_phi⟩

private lemma lsDissect3_lG_both :
    4 * qPow (-2) * lJ 10 ^ 2 * lJ 20 * lsDissect3 2 lG_psi =
      -(jTheta (-1) 3 10 (by omega) * jTheta (-1) 0 30 (by omega) *
          (lE12 * jTheta 1 1 5 (by omega) * lFE_psi)) ∧
    4 * qPow (-3) * lJ 10 ^ 2 * lJ 20 * lsDissect3 1 lG_phi =
      -(jTheta (-1) 1 10 (by omega) * jTheta (-1) 0 30 (by omega) *
          (lE12 * jTheta 1 2 5 (by omega) * lFE_phi)) := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm010_ne := jTheta_ne_zero hm1 0 (Q := 10) (by omega) (by omega)
  have hN10_ne : lP12 p12_N10 ≠ 0 := lP12_singleton_ne p12_N10 rfl one_ne_zero
  have hψ10 : jTheta (-1) 0 10 (by omega) =
      2 * (lsExpand 3 (by decide) lA10 + qPow 1 * lsExpand 3 (by decide) (qPow 3 * lB10)) := by
    rw [show jTheta (-1) 0 10 (by omega) = 2 * toLSQ ((ramanujanPsi ℤ).expand 10 (by decide)) from jTheta_psi (k := 10) (by decide),
      psi10_dissect3_LSQ, map_mul, lsExpand_qPow]
    have hq10 : qPow 1 * qPow ((3 : ℕ) * 3) = qPow 10 := by rw [qPow_mul_qPow]; norm_num
    rw [← mul_assoc, hq10]; rfl
  have hψ10_inv : jTheta (-1) 0 10 (by omega) *
      (lsExpand 3 (by decide) (lA10 ^ 2) + qPow 1 * lsExpand 3 (by decide) (-(qPow 3 * lA10 * lB10)) +
       qPow 2 * lsExpand 3 (by decide) (qPow 6 * lB10 ^ 2)) =
      2 * lsExpand 3 (by decide) (lP12 p12_N10) := by
    rw [hψ10, ← psi10_cubic_norm]
    have hmul := d3_expand_mul lA10 (qPow 3 * lB10) 0 (lA10 ^ 2) (-(qPow 3 * lA10 * lB10)) (qPow 6 * lB10 ^ 2)
    have hq10 : qPow 1 * (qPow 3 * lB10 * (qPow 6 * lB10 ^ 2)) = qPow 10 * lB10 ^ 3 := by
      have hq : qPow 1 * qPow 3 * qPow 6 = qPow 10 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
      rw [← hq]; ring
    dsimp only [lD3Mul] at hmul
    rw [map_zero, mul_zero, add_zero] at hmul
    rw [mul_assoc, hmul]
    simp only [zero_mul, mul_zero, add_zero, hq10,
      show lA10 * -(qPow 3 * lA10 * lB10) + qPow 3 * lB10 * lA10 ^ 2 = 0 by ring,
      show lA10 * (qPow 6 * lB10 ^ 2) + qPow 3 * lB10 * -(qPow 3 * lA10 * lB10) = 0 by
        have hq6 : qPow 3 * qPow 3 = qPow 6 := by rw [qPow_mul_qPow]; norm_num
        rw [← hq6]; ring, map_zero]
    congr 1; congr 1; ring
  have hψ30 : jTheta (-1) 0 30 (by omega) = 2 * lB10 := by
    have h := jTheta_neg_one_0_k_mul 30 (by decide)
    have h30 := lJ_ne 30 (by decide)
    rw [lB10]; field_simp; simpa using h
  have hpref := pref_FE_psi_and_phi
  have h15_ne := jTheta_ne_zero h1 1 (Q := 5) (by omega) (by omega)
  have h25_ne := jTheta_ne_zero h1 2 (Q := 5) (by omega) (by omega)
  have hm110_ne := jTheta_ne_zero hm1 1 (Q := 10) (by omega) (by omega)
  have hm310_ne := jTheta_ne_zero hm1 3 (Q := 10) (by omega) (by omega)
  have hE12_ne : lE12 ≠ 0 := div_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (lJ_ne 2 (by decide))) (pow_ne_zero 2 (lJ_ne 3 (by decide))))
    (mul_ne_zero (pow_ne_zero 3 (lJ_ne 1 (by decide))) (lJ_ne 6 (by decide)))
  constructor
  · have hj420 : jTheta 1 4 20 (by omega) =
        lsExpand 3 (by decide) lu0_4 + qPow 1 * lsExpand 3 (by decide) (-(qPow 1 * lu1_4)) +
          qPow 2 * lsExpand 3 (by decide) 0 := by
      have h := congrArg (PowerSeries.expand 4 (by decide)) fTheta_1_5_dissect3
      have hex : ∀ f : ℤ⟦X⟧, (f.expand 3 (by decide)).expand 4 (by decide) =
          (f.expand 4 (by decide)).expand 3 (by decide) := fun f ↦ by
        rw [expand_expand_ls 3 4 (by decide) (by decide), expand_expand_ls 4 3 (by decide) (by decide)]
      rw [map_sub, map_mul, PowerSeries.expand_X, hex, hex] at h
      have hj : jTheta 1 4 20 (by omega) = toLSQ ((fTheta (-X : ℤ⟦X⟧) (-(X ^ 4))).expand 4 (by decide)) := by
        rw [show (-X : ℤ⟦X⟧) = -(X ^ 1) by simp, fTheta_expand_eq 1 4 4 (by decide) (by decide) (by decide)]
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 20) (by decide) (by decide)
      rw [hj, congrArg toLSQ h, map_sub, map_mul, toLSQ_X_pow, ← lsExpand_toLSQ 3 (by decide),
        ← lsExpand_toLSQ 3 (by decide)]
      change lsExpand 3 (by decide) lu0_4 - qPow 4 * lsExpand 3 (by decide) lu1_4 = _
      simp only [map_neg, map_mul, lsExpand_qPow, map_zero, mul_zero, add_zero]
      have hq4 : qPow 1 * qPow ((3 : ℕ) * 1) = qPow 4 := by rw [qPow_mul_qPow]; norm_num
      rw [mul_neg, ← mul_assoc, hq4]; ring
    have hmul : lsExpand 3 (by decide) (2 * lP12 p12_N10) * lG_psi =
        jTheta 1 4 20 (by omega) *
          (lsExpand 3 (by decide) (lA10 ^ 2) + qPow 1 * lsExpand 3 (by decide) (-(qPow 3 * lA10 * lB10)) +
            qPow 2 * lsExpand 3 (by decide) (qPow 6 * lB10 ^ 2)) := by
      rw [map_mul, map_ofNat, ← hψ10_inv, lG_psi]; field_simp
    rw [hj420, d3_expand_mul] at hmul
    have hd := congrArg (lsDissect3 2) hmul
    rw [lsDissect3_expand3_mul, lsDissect3_of_triple_2] at hd
    dsimp only [lD3Mul] at hd
    have hG2 : 2 * lP12 p12_N10 * lsDissect3 2 lG_psi =
        lu0_4 * lB10 * (qPow 6 * lB10 + qPow 4 * la4 * lA10) := by
      rw [hd, la4]; have hu := lu0_4_ne
      have hq4 : qPow 1 * qPow 3 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
      field_simp; rw [← hq4]; ring
    have h2N_ne : (2 : LSQ) * lP12 p12_N10 ≠ 0 := mul_ne_zero (lsq_nat_ne 2 (by decide)) hN10_ne
    apply mul_left_cancel₀ h2N_ne
    have hLHS : 2 * lP12 p12_N10 * (4 * qPow (-2) * lJ 10 ^ 2 * lJ 20 * lsDissect3 2 lG_psi) =
        4 * qPow (-2) * lJ 10 ^ 2 * lJ 20 * lu0_4 * lB10 * (qPow 6 * lB10 + qPow 4 * la4 * lA10) := by
      calc 2 * lP12 p12_N10 * (4 * qPow (-2) * lJ 10 ^ 2 * lJ 20 * lsDissect3 2 lG_psi)
          = 4 * qPow (-2) * lJ 10 ^ 2 * lJ 20 * (2 * lP12 p12_N10 * lsDissect3 2 lG_psi) := by ring
        _ = _ := by rw [hG2]; ring
    rw [hLHS, hψ30, lFE_psi]
    have hpref_m : qPow (-2) * lJ 10 ^ 2 * lJ 20 * lu0_4 =
        jTheta (-1) 3 10 (by omega) * lE12 * jTheta 1 1 5 (by omega) *
          (lP12 p12_N10_base_E12 / qPow 5 * lu⁻¹ * (ls4 / (1 + lv4))) := by
      rw [← hpref.1]; field_simp
    have hq5 := qPow_ne_zero 5
    rw [show 4 * qPow (-2) * lJ 10 ^ 2 * lJ 20 * lu0_4 * lB10 * (qPow 6 * lB10 + qPow 4 * la4 * lA10) =
      4 * (qPow (-2) * lJ 10 ^ 2 * lJ 20 * lu0_4) * lB10 * (qPow 6 * lB10 + qPow 4 * la4 * lA10) by ring,
      hpref_m]
    field_simp; ring
  · have hj820 : jTheta 1 8 20 (by omega) =
        lsExpand 3 (by decide) lv0_4 + qPow 1 * lsExpand 3 (by decide) 0 +
          qPow 2 * lsExpand 3 (by decide) (-(qPow 2 * lv2t_4)) := by
      have h := congrArg (PowerSeries.expand 4 (by decide)) fTheta_2_5_dissect3
      have hex : ∀ f : ℤ⟦X⟧, (f.expand 3 (by decide)).expand 4 (by decide) =
          (f.expand 4 (by decide)).expand 3 (by decide) := fun f ↦ by
        rw [expand_expand_ls 3 4 (by decide) (by decide), expand_expand_ls 4 3 (by decide) (by decide)]
      rw [map_sub, map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, hex, hex] at h
      have hj : jTheta 1 8 20 (by omega) = toLSQ ((fTheta (-(X ^ 2) : ℤ⟦X⟧) (-(X ^ 3))).expand 4 (by decide)) := by
        rw [fTheta_expand_eq 2 3 4 (by decide) (by decide) (by decide)]
        simpa [fTheta_eq_fo12] using jTheta_one_eq_toLSQ_fTheta (a := 8) (Q := 20) (by decide) (by decide)
      rw [hj, congrArg toLSQ h, map_sub, map_mul, toLSQ_X_pow, ← lsExpand_toLSQ 3 (by decide),
        ← lsExpand_toLSQ 3 (by decide)]
      change lsExpand 3 (by decide) lv0_4 - qPow 8 * lsExpand 3 (by decide) lv2t_4 = _
      simp only [map_neg, map_mul, lsExpand_qPow, map_zero, mul_zero, add_zero]
      have hq8 : qPow 2 * qPow ((3 : ℕ) * 2) = qPow 8 := by rw [qPow_mul_qPow]; norm_num
      rw [mul_neg, ← mul_assoc, hq8]; ring
    have hmul : lsExpand 3 (by decide) (2 * lP12 p12_N10) * lG_phi =
        jTheta 1 8 20 (by omega) *
          (lsExpand 3 (by decide) (lA10 ^ 2) + qPow 1 * lsExpand 3 (by decide) (-(qPow 3 * lA10 * lB10)) +
            qPow 2 * lsExpand 3 (by decide) (qPow 6 * lB10 ^ 2)) := by
      rw [map_mul, map_ofNat, ← hψ10_inv, lG_phi]; field_simp
    rw [hj820, d3_expand_mul] at hmul
    have hd := congrArg (lsDissect3 1) hmul
    rw [lsDissect3_expand3_mul, lsDissect3_of_triple_1] at hd
    dsimp only [lD3Mul] at hd
    have hG1 : 2 * lP12 p12_N10 * lsDissect3 1 lG_phi =
        -(qPow 3 * lv2t_4 * lB10 * (qPow 6 * lB10 + lb4 * lA10)) := by
      rw [hd, lb4]; have hv := lv2t_4_ne
      have hq3 : qPow 1 * qPow 2 = qPow 3 := by rw [qPow_mul_qPow]; norm_num
      field_simp; rw [← hq3]; ring
    have h2N_ne : (2 : LSQ) * lP12 p12_N10 ≠ 0 := mul_ne_zero (lsq_nat_ne 2 (by decide)) hN10_ne
    apply mul_left_cancel₀ h2N_ne
    have hq0 : qPow (-3) * qPow 3 = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
    have hLHS : 2 * lP12 p12_N10 * (4 * qPow (-3) * lJ 10 ^ 2 * lJ 20 * lsDissect3 1 lG_phi) =
        -(4 * lJ 10 ^ 2 * lJ 20 * lv2t_4 * lB10 * (qPow 6 * lB10 + lb4 * lA10)) := by
      calc 2 * lP12 p12_N10 * (4 * qPow (-3) * lJ 10 ^ 2 * lJ 20 * lsDissect3 1 lG_phi)
          = 4 * qPow (-3) * lJ 10 ^ 2 * lJ 20 * (2 * lP12 p12_N10 * lsDissect3 1 lG_phi) := by ring
        _ = -((qPow (-3) * qPow 3) * (4 * lJ 10 ^ 2 * lJ 20 * lv2t_4 * lB10 *
              (qPow 6 * lB10 + lb4 * lA10))) := by rw [hG1]; ring
        _ = _ := by rw [hq0, one_mul]
    rw [hLHS, hψ30, lFE_phi]
    have hpref_m : lJ 10 ^ 2 * lJ 20 * lv2t_4 =
        jTheta (-1) 1 10 (by omega) * lE12 * jTheta 1 2 5 (by omega) *
          (lP12 p12_N10_base_E12 / qPow 5 * lu * ((lv4 / ls4) / (1 + lv4))) := by
      rw [← hpref.2]; field_simp
    have hq5 := qPow_ne_zero 5
    rw [show 4 * lJ 10 ^ 2 * lJ 20 * lv2t_4 * lB10 * (qPow 6 * lB10 + lb4 * lA10) =
      4 * (lJ 10 ^ 2 * lJ 20 * lv2t_4) * lB10 * (qPow 6 * lB10 + lb4 * lA10) by ring,
      hpref_m]
    field_simp; ring

/-- Catalog ID: LN_p009_mt10_01 -/
theorem LN_p009_mt10_01 (R : Type*) [CommRing R] : LN_p009_mt10_01_statement R := by
  refine LN_p009_mt10_01_of_lsDissect3 R ?_
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hm010_ne := jTheta_ne_zero hm1 0 (Q := 10) (by omega) (by omega)
  have hm25_ne := jTheta_ne_zero hm1 2 (Q := 5) (by omega) (by omega)
  have h112_ne := jTheta_ne_zero h1 1 (Q := 2) (by omega) (by omega)
  have hT : jTheta (-1) 0 10 (by omega) * jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * lT_psi =
      jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) *
        jTheta 1 2 5 (by omega) * jTheta 1 1 10 (by omega) := by rw [lT_psi]; field_simp
  have hG : jTheta (-1) 0 10 (by omega) * lG_psi = jTheta 1 4 20 (by omega) := by
    rw [lG_psi]; field_simp
  have hdis := lsDissect3_psi10_eq_theta lT_psi lG_psi hT hG
  rw [show toLSQ (eulerProdPow ℤ 10) = lJ 10 from rfl,
    show toLSQ (eulerProdPow ℤ 20) = lJ 20 from rfl] at hdis
  rw [lsDissect3_lT_both.1, lsDissect3_lG_both.1] at hdis
  have hne : jTheta (-1) 3 10 (by omega) * jTheta (-1) 0 30 (by omega) ≠ 0 :=
    mul_ne_zero (jTheta_ne_zero hm1 3 (Q := 10) (by omega) (by omega))
      (jTheta_ne_zero hm1 0 (Q := 30) (by omega) (by omega))
  have hpsi1 : lsDissect3 1 (toLSQ (psi10 ℤ)) = lE12 * jTheta 1 1 5 (by omega) := by
    apply mul_left_cancel₀ hne
    rw [hdis]
    calc jTheta (-1) 3 10 (by omega) * jTheta (-1) 0 30 (by omega) * (lE12 * jTheta 1 1 5 (by omega) * lFA_psi) -
          -(jTheta (-1) 3 10 (by omega) * jTheta (-1) 0 30 (by omega) * (lE12 * jTheta 1 1 5 (by omega) * lFE_psi))
        = jTheta (-1) 3 10 (by omega) * jTheta (-1) 0 30 (by omega) * (lE12 * jTheta 1 1 5 (by omega)) *
            (lFA_psi + lFE_psi) := by ring
      _ = _ := by rw [master_FA_FE_psi_and_phi.1, mul_one]
  rw [hpsi1]
  calc jTheta 1 1 2 (by omega) * toLSQ (eulerProdPow ℤ 1) * (lE12 * jTheta 1 1 5 (by omega))
      = (jTheta 1 1 2 (by omega) * lJ 1 * lE12) * jTheta 1 1 5 (by omega) := by dsimp only [lJ]; ring
    _ = jTheta 1 3 6 (by omega) * lJ 2 * jTheta 1 1 5 (by omega) := by rw [lE12_mul_j112_J1]

/-- Catalog ID: LN_p009_mt10_02 -/
theorem LN_p009_mt10_02 (R : Type*) [CommRing R] : LN_p009_mt10_02_statement R := by
  refine LN_p009_mt10_02_of_lsDissect3 R ?_
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hm010_ne := jTheta_ne_zero hm1 0 (Q := 10) (by omega) (by omega)
  have hm15_ne := jTheta_ne_zero hm1 1 (Q := 5) (by omega) (by omega)
  have h112_ne := jTheta_ne_zero h1 1 (Q := 2) (by omega) (by omega)
  have hT : jTheta (-1) 0 10 (by omega) * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * lT_phi =
      qPow (-1) * jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) *
        jTheta 1 1 5 (by omega) * jTheta 1 3 10 (by omega) := by rw [lT_phi]; field_simp
  have hG : jTheta (-1) 0 10 (by omega) * lG_phi = jTheta 1 8 20 (by omega) := by
    rw [lG_phi]; field_simp
  have hdis := lsDissect3_phi10_eq_theta lT_phi lG_phi hT hG
  rw [show toLSQ (eulerProdPow ℤ 10) = lJ 10 from rfl,
    show toLSQ (eulerProdPow ℤ 20) = lJ 20 from rfl] at hdis
  rw [lsDissect3_lT_both.2, lsDissect3_lG_both.2] at hdis
  have hne : jTheta (-1) 1 10 (by omega) * jTheta (-1) 0 30 (by omega) ≠ 0 :=
    mul_ne_zero (jTheta_ne_zero hm1 1 (Q := 10) (by omega) (by omega))
      (jTheta_ne_zero hm1 0 (Q := 30) (by omega) (by omega))
  have hphi0 : lsDissect3 0 (toLSQ (phi10 ℤ)) = lE12 * jTheta 1 2 5 (by omega) := by
    apply mul_left_cancel₀ hne
    rw [hdis]
    calc jTheta (-1) 1 10 (by omega) * jTheta (-1) 0 30 (by omega) * (lE12 * jTheta 1 2 5 (by omega) * lFA_phi) -
          -(jTheta (-1) 1 10 (by omega) * jTheta (-1) 0 30 (by omega) * (lE12 * jTheta 1 2 5 (by omega) * lFE_phi))
        = jTheta (-1) 1 10 (by omega) * jTheta (-1) 0 30 (by omega) * (lE12 * jTheta 1 2 5 (by omega)) *
            (lFA_phi + lFE_phi) := by ring
      _ = _ := by rw [master_FA_FE_psi_and_phi.2, mul_one]
  rw [hphi0]
  calc jTheta 1 1 2 (by omega) * toLSQ (eulerProdPow ℤ 1) * (lE12 * jTheta 1 2 5 (by omega))
      = (jTheta 1 1 2 (by omega) * lJ 1 * lE12) * jTheta 1 2 5 (by omega) := by dsimp only [lJ]; ring
    _ = jTheta 1 3 6 (by omega) * lJ 2 * jTheta 1 2 5 (by omega) := by rw [lE12_mul_j112_J1]

end LostNotebook.MockTheta.TenthOrder
