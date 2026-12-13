/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Theta56

/-!
# Tenth-Order Mock Theta Identities (5) and (6) (Lost Notebook p. 9)

Proves the two mixed-modulus 10th-order mock theta identities of Ramanujan's Lost Notebook (p. 9)
over any commutative ring `R`:
* `LN_p009_mt10_05`:
  `q² φ₁₀(q) - q ψ₁₀(-q⁴) + χ₁₀(q⁸) = q² φ(q) f(q², -q⁸) / f(-q², -q⁶)`
* `LN_p009_mt10_06`:
  `ψ₁₀(q) + q φ₁₀(-q⁴) + X₁₀(q⁸) = φ(q) f(-q⁴, q⁶) / f(-q², -q⁶)`
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG
open LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.MockTheta.TenthOrder

private lemma appellM_neg_inv_40 (ax az : ℤ) :
    appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) (-ax) 40 (by norm_num : (1 : ℤ) ^ 2 = 1) az (by omega) =
      -qPow ax *
        appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) ax 40 (by norm_num : (1 : ℤ) ^ 2 = 1) (40 - az) (by omega) := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h40 : (0 : ℤ) < 40 := by omega
  have hs := appellM_shift_z hm1 (-ax) h1 (az - 40) h40
  rw [show az - 40 + 40 = az by ring, zC_one, neg_mul, one_mul] at hs
  have hi := appellM_inv hm1 ax h1 (40 - az) h40
  rw [show -(40 - az) = az - 40 by ring] at hi
  norm_num [zC_neg, zC_one] at hi
  rw [hs, hi]
  have hq : qPow (-(az - 40)) * qPow (ax - (40 - az)) = qPow ax := by
    rw [qPow_mul_qPow]; congr 1; ring
  calc -qPow (-(az - 40)) * (qPow (ax - (40 - az)) * appellM hm1 ax 40 h1 (40 - az) h40)
      = -(qPow (-(az - 40)) * qPow (ax - (40 - az))) * appellM hm1 ax 40 h1 (40 - az) h40 := by ring
    _ = _ := by rw [hq]

private lemma LN_p009_mt10_05_int :
    fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 6) *
        (X ^ 2 * phi10 ℤ - X * (negSubst ℤ (psi10 ℤ)).expand 4 (by decide) +
          (chi10 ℤ).expand 8 (by decide)) =
      X ^ 2 * (ramanujanPhi ℤ * fTheta ((X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 8)) := by
  refine toLSQ_injective ?_
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h10 : (0 : ℤ) < 10 := by omega
  have h20 : (0 : ℤ) < 20 := by omega
  have h40 : (0 : ℤ) < 40 := by omega
  -- 1. Appell–Lerch representations of φ₁₀(q), ψ₁₀(-q⁴), χ₁₀(q⁸)
  have hphi := phi10_eq_appellM_28
  have hpsi4 : jTheta 1 16 40 h40 * toLSQ ((negSubst ℤ (psi10 ℤ)).expand 4 (by decide)) =
      -(appellM hm1 12 40 h1 16 h40 + appellM hm1 12 40 h1 24 h40) := by
    have h := congrArg (SixthOrder.lsExpand 4 (by decide)) (congrArg lsNeg psi10_eq_appellM_46)
    rw [map_mul, lsNeg_jTheta h1 4 10 h10 ⟨5, rfl⟩, lsNeg_toLSQ, map_neg, map_add,
      lsNeg_appellM h1 3 10 h1 4 h10 ⟨5, rfl⟩, lsNeg_appellM h1 3 10 h1 6 h10 ⟨5, rfl⟩] at h
    simp only [show Even (4 : ℤ) by decide, show Even (6 : ℤ) by decide,
      show ¬ Even (3 : ℤ) by decide, ↓reduceIte, map_mul, map_neg, map_add,
      SixthOrder.lsExpand_jTheta, SixthOrder.lsExpand_toLSQ, SixthOrder.lsExpand_appellM] at h
    norm_num at h
    linear_combination h
  have hchi8 : jTheta 1 16 40 h40 * toLSQ ((chi10 ℤ).expand 8 (by decide)) =
      appellM hm1 8 40 h1 16 h40 + appellM hm1 8 40 h1 24 h40 := by
    have h := congrArg (SixthOrder.lsExpand 8 (by decide)) chi10_eq_appellM_23
    simp only [map_mul, map_add, SixthOrder.lsExpand_jTheta, SixthOrder.lsExpand_toLSQ,
      SixthOrder.lsExpand_appellM] at h
    norm_num at h
    exact h
  -- 2. Two change-of-z calls for (q², q⁴) and (q⁸, q⁶)
  have hcz1 : jTheta 1 5 10 h10 * (jTheta 1 4 10 h10 * appellM h1 1 10 h1 2 h10 -
      jTheta 1 2 10 h10 * appellM h1 1 10 h1 4 h10) =
      -qPow 2 * (toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 2 10 h10 := by
    have h := appellM_change_z h1 1 h1 h1 2 4 h10 (by omega) (by omega) (by omega)
    norm_num at h
    rw [jTheta_sub_eq h1 7 3 10 h10 (by omega), jTheta_neg h1 2 h10] at h
    norm_num [zC_one] at h
    have hq : qPow 4 * (-qPow (-2)) = -qPow 2 := by rw [mul_neg, qPow_mul_qPow]; congr 2
    apply mul_left_cancel₀ (jTheta_ne_zero h1 3 h10 (by omega))
    linear_combination h + (toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 2 10 h10 *
      jTheta 1 3 10 h10 * hq
  have hcz2 : jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      (jTheta 1 4 10 h10 * appellM h1 1 10 h1 8 h10 -
        jTheta 1 2 10 h10 * appellM h1 1 10 h1 6 h10) =
      -qPow 1 * (toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 2 10 h10 * jTheta 1 5 10 h10 := by
    have h := appellM_change_z h1 1 h1 h1 8 6 h10 (by omega) (by omega) (by omega)
    norm_num at h
    rw [jTheta_sub_eq h1 9 1 10 h10 (by omega), jTheta_sub_eq h1 7 3 10 h10 (by omega),
      jTheta_sub_eq h1 6 4 10 h10 (by omega), jTheta_sub_eq h1 8 2 10 h10 (by omega)] at h
    have hj15 : jTheta 1 15 10 h10 = -qPow (-5) * jTheta 1 5 10 h10 := by
      have hs := jTheta_shift h1 5 h10; norm_num [zC_one] at hs; linear_combination hs
    rw [hj15] at h
    have hq : qPow 6 * (-qPow (-5)) = -qPow 1 := by rw [mul_neg, qPow_mul_qPow]; congr 2
    linear_combination h + (toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 2 10 h10 *
      jTheta 1 5 10 h10 * hq
  -- 3. Two dissect2 calls for (1, 1, 10, 1, 4) and (1, 1, 10, 1, 6)
  have hsp8 : (toLSQ (eulerProdPow ℤ 40)) ^ 2 * jTheta (-1) 8 20 h20 =
      toLSQ (eulerProdPow ℤ 20) * jTheta (-1) 8 40 h40 * jTheta (-1) 28 40 h40 := by
    have h := jTheta_split2 hm1 8 h20; norm_num at h; linear_combination h
  have hsp4 : (toLSQ (eulerProdPow ℤ 40)) ^ 2 * jTheta (-1) 4 20 h20 =
      toLSQ (eulerProdPow ℤ 20) * jTheta (-1) 4 40 h40 * jTheta (-1) 24 40 h40 := by
    have h := jTheta_split2 hm1 4 h20; norm_num at h; linear_combination h
  have hinv16 : appellM hm1 (-8) 40 h1 16 h40 = -qPow 8 * appellM hm1 8 40 h1 24 h40 := by
    simpa using appellM_neg_inv_40 8 16
  have hinv24 : appellM hm1 (-8) 40 h1 24 h40 = -qPow 8 * appellM hm1 8 40 h1 16 h40 := by
    simpa using appellM_neg_inv_40 8 24
  have hd4 : jTheta 1 5 10 h10 * jTheta (-1) 8 20 h20 *
      (jTheta 1 16 40 h40 * appellM h1 1 10 h1 4 h10 -
        jTheta 1 4 10 h10 * (appellM hm1 12 40 h1 16 h40 + qPow (-1) * appellM hm1 8 40 h1 24 h40)) =
      -qPow 4 * toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
        jTheta (-1) 3 10 h10 * jTheta (-1) 1 10 h10 * jTheta 1 4 10 h10 := by
    have h := appellM_dissect2 h1 1 h10 h1 4 (by omega) (by omega)
    norm_num [zC_one, zC_neg] at h
    have hj13 : jTheta (-1) 13 10 h10 = qPow (-3) * jTheta (-1) 3 10 h10 := by
      have hs := jTheta_shift hm1 3 h10; norm_num [zC_neg, zC_one] at hs; exact hs
    rw [hj13, jTheta_sub_eq hm1 9 1 10 h10 (by omega), hinv16] at h
    have hq1 : qPow (-9) * qPow 8 = qPow (-1) := by rw [qPow_mul_qPow]; congr 1
    have hq2 : qPow 7 * qPow (-3) = qPow 4 := by rw [qPow_mul_qPow]; congr 1
    apply mul_left_cancel₀ (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 40 (by decide)))
    have hmul : (toLSQ (eulerProdPow ℤ 40)) ^ 2 * (jTheta 1 5 10 h10 * jTheta (-1) 8 20 h20 *
        (jTheta 1 16 40 h40 * appellM h1 1 10 h1 4 h10 -
          jTheta 1 4 10 h10 * (appellM hm1 12 40 h1 16 h40 + qPow (-1) * appellM hm1 8 40 h1 24 h40))) =
        toLSQ (eulerProdPow ℤ 20) * (jTheta 1 5 10 h10 * jTheta (-1) 28 40 h40 * jTheta (-1) 8 40 h40 *
          (jTheta 1 16 40 h40 * appellM h1 1 10 h1 4 h10 -
            jTheta 1 4 10 h10 * (appellM hm1 12 40 h1 16 h40 -
              qPow (-9) * (-qPow 8 * appellM hm1 8 40 h1 24 h40)))) := by
      rw [← hq1]; linear_combination
        jTheta 1 5 10 h10 * (jTheta 1 16 40 h40 * appellM h1 1 10 h1 4 h10 -
          jTheta 1 4 10 h10 * (appellM hm1 12 40 h1 16 h40 + qPow (-9) * qPow 8 * appellM hm1 8 40 h1 24 h40)) * hsp8
    rw [hmul, h]
    linear_combination -toLSQ (eulerProdPow ℤ 20) * (toLSQ (eulerProdPow ℤ 40)) ^ 3 *
      jTheta (-1) 3 10 h10 * jTheta (-1) 1 10 h10 * jTheta 1 4 10 h10 * hq2
  have hd6 : jTheta 1 3 10 h10 * jTheta (-1) 4 20 h20 *
      (jTheta 1 16 40 h40 * appellM h1 1 10 h1 6 h10 -
        jTheta 1 4 10 h10 * (appellM hm1 12 40 h1 24 h40 + qPow (-1) * appellM hm1 8 40 h1 16 h40)) =
      -qPow 3 * toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
        jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 * jTheta 1 4 10 h10 := by
    have h := appellM_dissect2 h1 1 h10 h1 6 (by omega) (by omega)
    norm_num [zC_one, zC_neg] at h
    have hj19 : jTheta (-1) 19 10 h10 = qPow (-9) * jTheta (-1) 1 10 h10 := by
      have hs := jTheta_shift hm1 9 h10; norm_num [zC_neg, zC_one] at hs
      rw [jTheta_sub_eq hm1 9 1 10 h10 (by omega)] at hs; exact hs
    have hj13 : jTheta (-1) 13 10 h10 = qPow (-3) * jTheta (-1) 3 10 h10 := by
      have hs := jTheta_shift hm1 3 h10; norm_num [zC_neg, zC_one] at hs; exact hs
    rw [hj19, hj13, jTheta_sub_eq h1 7 3 10 h10 (by omega), jTheta_sub_eq h1 6 4 10 h10 (by omega),
      jTheta_sub_eq h1 24 16 40 h40 (by omega), jTheta_sub_eq hm1 36 4 40 h40 (by omega),
      jTheta_sub_eq hm1 16 24 40 h40 (by omega), hinv24] at h
    have hq1 : qPow (-9) * qPow 8 = qPow (-1) := by rw [qPow_mul_qPow]; congr 1
    have hq2 : qPow 15 * qPow (-9) * qPow (-3) = qPow 3 := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1
    apply mul_left_cancel₀ (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 40 (by decide)))
    have hmul : (toLSQ (eulerProdPow ℤ 40)) ^ 2 * (jTheta 1 3 10 h10 * jTheta (-1) 4 20 h20 *
        (jTheta 1 16 40 h40 * appellM h1 1 10 h1 6 h10 -
          jTheta 1 4 10 h10 * (appellM hm1 12 40 h1 24 h40 + qPow (-1) * appellM hm1 8 40 h1 16 h40))) =
        toLSQ (eulerProdPow ℤ 20) * (jTheta 1 3 10 h10 * jTheta (-1) 4 40 h40 * jTheta (-1) 24 40 h40 *
          (jTheta 1 16 40 h40 * appellM h1 1 10 h1 6 h10 -
            jTheta 1 4 10 h10 * (appellM hm1 12 40 h1 24 h40 -
              qPow (-9) * (-qPow 8 * appellM hm1 8 40 h1 16 h40)))) := by
      rw [← hq1]; linear_combination
        jTheta 1 3 10 h10 * (jTheta 1 16 40 h40 * appellM h1 1 10 h1 6 h10 -
          jTheta 1 4 10 h10 * (appellM hm1 12 40 h1 24 h40 + qPow (-9) * qPow 8 * appellM hm1 8 40 h1 16 h40)) * hsp4
    rw [hmul, h]
    linear_combination -toLSQ (eulerProdPow ℤ 20) * (toLSQ (eulerProdPow ℤ 40)) ^ 3 *
      jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 * jTheta 1 4 10 h10 * hq2
  -- 4. Combine and cancel nonzero theta factors
  have hmir5 : jTheta 1 4 10 h10 * toLSQ (fTheta ((X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 8)) =
      toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
        (toLSQ ((ramanujanPsi ℤ).expand 4 (by decide)) +
          qPow 2 * toLSQ ((ramanujanPsi ℤ).expand 20 (by decide))) := by
    have hj := jTheta_one_eq_toLSQ_fTheta (a := 4) (Q := 10) (by decide) (by decide)
    have hm := congrArg toLSQ miracle5_int
    simp only [map_mul, map_add, toLSQ_X_pow] at hm
    simpa [show jTheta 1 4 10 h10 = toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ 4) (-(X : ℤ⟦X⟧) ^ 6)) by simpa using hj] using hm
  have hj28 : toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 6)) = jTheta 1 2 8 (by omega) := by
    have hj := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 8) (by decide) (by decide)
    simpa using hj.symm
  simp only [map_mul, map_add, map_sub, toLSQ_X, toLSQ_X_pow, hj28]
  have hne : jTheta 1 2 10 h10 * jTheta 1 4 10 h10 * jTheta 1 16 40 h40 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact jTheta_ne_zero h1 2 h10 (by omega)
    · exact jTheta_ne_zero h1 4 h10 (by omega)
    · exact jTheta_ne_zero h1 16 h40 (by omega)
    · exact jTheta_ne_zero h1 5 h10 (by omega)
    · exact jTheta_ne_zero h1 1 h10 (by omega)
    · exact jTheta_ne_zero h1 3 h10 (by omega)
    · exact jTheta_ne_zero hm1 8 h20 (by omega)
    · exact jTheta_ne_zero hm1 4 h20 (by omega)
  have hq2m1 : qPow 2 * qPow (-1) = qPow 1 := by rw [qPow_mul_qPow]; congr 1
  have hq1_2 : qPow 1 * qPow 2 = qPow 3 := by rw [qPow_mul_qPow]; congr 1
  have hq2_1 : qPow 2 * qPow 1 = qPow 3 := by rw [qPow_mul_qPow]; congr 1
  have hq1_1 : qPow 1 * qPow 1 = qPow 2 := by rw [qPow_mul_qPow]; congr 1
  have hq1_4 : qPow 1 * qPow 4 = qPow 5 := by rw [qPow_mul_qPow]; congr 1
  have hq4_1 : qPow 4 * qPow 1 = qPow 5 := by rw [qPow_mul_qPow]; congr 1
  have hq1_3 : qPow 1 * qPow 3 = qPow 4 := by rw [qPow_mul_qPow]; congr 1
  have hq2_2 : qPow 2 * qPow 2 = qPow 4 := by rw [qPow_mul_qPow]; congr 1
  have hq1_m1 : qPow 1 * qPow (-1) = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
  apply mul_left_cancel₀ hne
  linear_combination
    qPow 2 * jTheta 1 2 8 (by omega) * jTheta 1 4 10 h10 * jTheta 1 16 40 h40 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hphi -
    qPow 1 * jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 4 10 h10 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hpsi4 +
    jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 4 10 h10 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hchi8 -
    qPow 1 * jTheta 1 2 8 (by omega) * jTheta 1 16 40 h40 *
      jTheta 1 1 10 h10 * jTheta 1 3 10 h10 * jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hcz1 -
    qPow 1 * jTheta 1 2 8 (by omega) * jTheta 1 16 40 h40 *
      jTheta 1 5 10 h10 * jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hcz2 -
    qPow 1 * jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 *
      jTheta 1 1 10 h10 * jTheta 1 3 10 h10 * jTheta (-1) 4 20 h20 * hd4 -
    qPow 1 * jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta (-1) 8 20 h20 * hd6 +
    qPow 2 * jTheta 1 2 10 h10 * jTheta 1 16 40 h40 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * piece5A_lsq +
    qPow 4 * jTheta 1 2 10 h10 * jTheta 1 1 10 h10 * piece5B_lsq -
    qPow 2 * toLSQ (ramanujanPhi ℤ) * jTheta 1 2 10 h10 * jTheta 1 16 40 h40 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hmir5 -
    jTheta 1 2 8 (by omega) * jTheta 1 4 10 h10 * jTheta 1 16 40 h40 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 *
      (appellM h1 1 10 h1 2 h10 + appellM h1 1 10 h1 8 h10) * hq2m1 -
    jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 4 10 h10 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 *
      (appellM hm1 8 40 h1 24 h40 + appellM hm1 8 40 h1 16 h40) * hq1_m1 +
    jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 16 40 h40 *
      (toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * (hq1_2 - hq2_1) +
    jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 16 40 h40 *
      (toLSQ (eulerProdPow ℤ 10)) ^ 3 * (jTheta 1 5 10 h10) ^ 2 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hq1_1 +
    jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 4 10 h10 *
      toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
      jTheta (-1) 3 10 h10 * jTheta (-1) 1 10 h10 *
      jTheta 1 1 10 h10 * jTheta 1 3 10 h10 * jTheta (-1) 4 20 h20 * (hq1_4 - hq4_1) +
    jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 4 10 h10 *
      toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
      jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta (-1) 8 20 h20 * hq1_3 -
    toLSQ (ramanujanPhi ℤ) * toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
      toLSQ ((ramanujanPsi ℤ).expand 20 (by decide)) * jTheta 1 2 10 h10 * jTheta 1 16 40 h40 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hq2_2

/-- Catalog ID: LN_p009_mt10_05

**Tenth-Order Mock Theta Identity (5)** (Lost Notebook p. 9, over any commutative ring `R`,
under `q ↦ q²` and cleared by `q²`):
`q² φ₁₀(q) - q ψ₁₀(-q⁴) + χ₁₀(q⁸) = q² φ(q) f(q², -q⁸) / f(-q², -q⁶)`. -/
theorem LN_p009_mt10_05 (R : Type*) [CommRing R] : LN_p009_mt10_05_statement R := by
  unfold LN_p009_mt10_05_statement
  change X ^ 2 * phi10 R - X * (negSubst R (psi10 R)).expand 4 (by decide) +
      (chi10 R).expand 8 (by decide) =
    X ^ 2 * (ramanujanPhi R * fTheta ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 8) *
      PowerSeries.invOfUnit (fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6)) 1)
  have hcl : fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6) *
      (X ^ 2 * phi10 R - X * (negSubst R (psi10 R)).expand 4 (by decide) +
        (chi10 R).expand 8 (by decide)) =
      X ^ 2 * (ramanujanPhi R * fTheta ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 8)) := by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) LN_p009_mt10_05_int
    simpa only [map_mul, map_add, map_sub, map_neg, map_pow, PowerSeries.map_X, map_fTheta,
      map_phi10, map_psi10, map_chi10, map_ramanujanPhi, map_expand, map_negSubst] using h
  have hcc : (fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6)).constantCoeff = 1 :=
    constantCoeff_fTheta_eq_one R (by simp) (by simp)
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  calc fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6) *
          (X ^ 2 * phi10 R - X * (negSubst R (psi10 R)).expand 4 (by decide) +
            (chi10 R).expand 8 (by decide))
      = X ^ 2 * (ramanujanPhi R * fTheta ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 8)) := hcl
    _ = X ^ 2 * (ramanujanPhi R * fTheta ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 8)) *
          (fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6) *
            PowerSeries.invOfUnit (fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6)) 1) := by
          rw [mul_invOfUnit_of_eq_one hcc, mul_one]
    _ = _ := by ring

private lemma LN_p009_mt10_06_int :
    fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 6) *
        (psi10 ℤ + X * (negSubst ℤ (phi10 ℤ)).expand 4 (by decide) +
          (X10 ℤ).expand 8 (by decide)) =
      ramanujanPhi ℤ * fTheta (-(X : ℤ⟦X⟧) ^ 4) ((X : ℤ⟦X⟧) ^ 6) := by
  refine toLSQ_injective ?_
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h10 : (0 : ℤ) < 10 := by omega
  have h20 : (0 : ℤ) < 20 := by omega
  have h40 : (0 : ℤ) < 40 := by omega
  -- 1. Appell–Lerch representations of ψ₁₀(q), φ₁₀(-q⁴), X₁₀(q⁸)
  have hpsi := psi10_eq_appellM_46
  have hphi4 : jTheta 1 8 40 h40 * toLSQ ((negSubst ℤ (phi10 ℤ)).expand 4 (by decide)) =
      qPow (-4) * (appellM hm1 4 40 h1 8 h40 + appellM hm1 4 40 h1 32 h40) := by
    have h := congrArg (SixthOrder.lsExpand 4 (by decide)) (congrArg lsNeg phi10_eq_appellM_28)
    rw [map_mul, lsNeg_jTheta h1 2 10 h10 ⟨5, rfl⟩, lsNeg_toLSQ, map_mul, map_mul, map_neg, lsNeg_qPow,
      map_add, lsNeg_appellM h1 1 10 h1 2 h10 ⟨5, rfl⟩, lsNeg_appellM h1 1 10 h1 8 h10 ⟨5, rfl⟩] at h
    have hsp : zSignPow (-1 : ℤ) (-1) = -1 := by
      rw [zSignPow_neg, zSignPow_one, zC_neg, zC_one]
    simp only [hsp, show Even (2 : ℤ) by decide, show Even (8 : ℤ) by decide,
      show ¬ Even (1 : ℤ) by decide, ↓reduceIte, neg_mul, one_mul, neg_neg,
      map_mul, map_add, SixthOrder.lsExpand_jTheta, SixthOrder.lsExpand_toLSQ,
      SixthOrder.lsExpand_qPow, SixthOrder.lsExpand_appellM] at h
    norm_num at h
    exact h
  have hX8 : jTheta 1 8 40 h40 * toLSQ ((X10 ℤ).expand 8 (by decide)) =
      appellM hm1 16 40 h1 8 h40 + appellM hm1 16 40 h1 32 h40 := by
    have h := congrArg (SixthOrder.lsExpand 8 (by decide)) X10_eq_appellM_14
    simp only [map_mul, map_add, SixthOrder.lsExpand_jTheta, SixthOrder.lsExpand_toLSQ,
      SixthOrder.lsExpand_appellM] at h
    norm_num at h
    exact h
  -- 2. Two change-of-z calls for (q², q⁶) and (q⁸, q⁴) at x = q³
  have hcz1 : jTheta 1 5 10 h10 *
      (jTheta 1 4 10 h10 * appellM h1 3 10 h1 2 h10 -
        jTheta 1 2 10 h10 * appellM h1 3 10 h1 6 h10) =
      qPow 1 * (toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 4 10 h10 := by
    have h := appellM_change_z h1 3 h1 h1 2 6 h10 (by omega) (by omega) (by omega)
    norm_num at h
    rw [jTheta_sub_eq h1 9 1 10 h10 (by omega), jTheta_sub_eq h1 6 4 10 h10 (by omega),
      jTheta_neg h1 4 h10] at h
    have hj11 : jTheta 1 11 10 h10 = -qPow (-1) * jTheta 1 1 10 h10 := by
      have hs := jTheta_shift h1 1 h10; norm_num [zC_one] at hs; linear_combination hs
    rw [hj11] at h
    norm_num [zC_one] at h
    have hq : qPow 6 * qPow (-4) * qPow (-1) = qPow 1 := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1
    apply mul_left_cancel₀ (jTheta_ne_zero h1 1 h10 (by omega))
    linear_combination h + (toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 4 10 h10 *
      jTheta 1 1 10 h10 * hq
  have hcz2 : jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      (jTheta 1 4 10 h10 * appellM h1 3 10 h1 8 h10 -
        jTheta 1 2 10 h10 * appellM h1 3 10 h1 4 h10) =
      (toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 4 10 h10 * jTheta 1 5 10 h10 := by
    have h := appellM_change_z h1 3 h1 h1 8 4 h10 (by omega) (by omega) (by omega)
    norm_num at h
    rw [jTheta_sub_eq h1 7 3 10 h10 (by omega), jTheta_sub_eq h1 8 2 10 h10 (by omega)] at h
    have hj11 : jTheta 1 11 10 h10 = -qPow (-1) * jTheta 1 1 10 h10 := by
      have hs := jTheta_shift h1 1 h10; norm_num [zC_one] at hs; linear_combination hs
    have hj15 : jTheta 1 15 10 h10 = -qPow (-5) * jTheta 1 5 10 h10 := by
      have hs := jTheta_shift h1 5 h10; norm_num [zC_one] at hs; linear_combination hs
    rw [hj11, hj15] at h
    have hq : qPow 1 * (qPow 4 * (-qPow (-5))) = -1 := by
      rw [mul_neg, mul_neg, qPow_mul_qPow, qPow_mul_qPow]; simp [qPow_zero]
    have hq' : qPow 1 * (-qPow (-1)) = -1 := by
      rw [mul_neg, qPow_mul_qPow]; simp [qPow_zero]
    have hmul := congrArg (qPow 1 * ·) h
    linear_combination -hmul +
      jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
        (jTheta 1 4 10 h10 * appellM h1 3 10 h1 8 h10 -
          jTheta 1 2 10 h10 * appellM h1 3 10 h1 4 h10) * hq' -
      (toLSQ (eulerProdPow ℤ 10)) ^ 3 * jTheta 1 4 10 h10 * jTheta 1 5 10 h10 * hq
  -- 3. Two dissect2 calls for (1, 3, 10, 1, 2) and (1, 3, 10, 1, 8)
  have hsp8 : (toLSQ (eulerProdPow ℤ 40)) ^ 2 * jTheta (-1) 8 20 h20 =
      toLSQ (eulerProdPow ℤ 20) * jTheta (-1) 8 40 h40 * jTheta (-1) 28 40 h40 := by
    have h := jTheta_split2 hm1 8 h20; norm_num at h; linear_combination h
  have hsp4 : (toLSQ (eulerProdPow ℤ 40)) ^ 2 * jTheta (-1) 4 20 h20 =
      toLSQ (eulerProdPow ℤ 20) * jTheta (-1) 4 40 h40 * jTheta (-1) 24 40 h40 := by
    have h := jTheta_split2 hm1 4 h20; norm_num at h; linear_combination h
  have hinv8 : appellM hm1 (-4) 40 h1 8 h40 = -qPow 4 * appellM hm1 4 40 h1 32 h40 := by
    simpa using appellM_neg_inv_40 4 8
  have hinv32 : appellM hm1 (-4) 40 h1 32 h40 = -qPow 4 * appellM hm1 4 40 h1 8 h40 := by
    simpa using appellM_neg_inv_40 4 32
  have he2 : jTheta 1 5 10 h10 * jTheta (-1) 4 20 h20 *
      (jTheta 1 8 40 h40 * appellM h1 3 10 h1 2 h10 -
        jTheta 1 2 10 h10 * (appellM hm1 16 40 h1 8 h40 + qPow (-3) * appellM hm1 4 40 h1 32 h40)) =
      -qPow 1 * toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
        jTheta (-1) 1 10 h10 * jTheta (-1) 3 10 h10 * jTheta 1 2 10 h10 := by
    have h := appellM_dissect2 h1 3 h10 h1 2 (by omega) (by omega)
    norm_num [zC_one, zC_neg] at h
    rw [jTheta_sub_eq hm1 9 1 10 h10 (by omega), jTheta_sub_eq hm1 7 3 10 h10 (by omega),
      hinv8] at h
    have hq1 : qPow (-7) * qPow 4 = qPow (-3) := by rw [qPow_mul_qPow]; congr 1
    apply mul_left_cancel₀ (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 40 (by decide)))
    have hmul : (toLSQ (eulerProdPow ℤ 40)) ^ 2 * (jTheta 1 5 10 h10 * jTheta (-1) 4 20 h20 *
        (jTheta 1 8 40 h40 * appellM h1 3 10 h1 2 h10 -
          jTheta 1 2 10 h10 * (appellM hm1 16 40 h1 8 h40 + qPow (-3) * appellM hm1 4 40 h1 32 h40))) =
        toLSQ (eulerProdPow ℤ 20) * (jTheta 1 5 10 h10 * jTheta (-1) 24 40 h40 * jTheta (-1) 4 40 h40 *
          (jTheta 1 8 40 h40 * appellM h1 3 10 h1 2 h10 -
            jTheta 1 2 10 h10 * (appellM hm1 16 40 h1 8 h40 -
              qPow (-7) * (-qPow 4 * appellM hm1 4 40 h1 32 h40)))) := by
      rw [← hq1]; linear_combination
        jTheta 1 5 10 h10 * (jTheta 1 8 40 h40 * appellM h1 3 10 h1 2 h10 -
          jTheta 1 2 10 h10 * (appellM hm1 16 40 h1 8 h40 + qPow (-7) * qPow 4 * appellM hm1 4 40 h1 32 h40)) * hsp4
    rw [hmul, h]; ring
  have he8 : jTheta 1 1 10 h10 * jTheta (-1) 8 20 h20 *
      (jTheta 1 8 40 h40 * appellM h1 3 10 h1 8 h10 -
        jTheta 1 2 10 h10 * (appellM hm1 16 40 h1 32 h40 + qPow (-3) * appellM hm1 4 40 h1 8 h40)) =
      qPow 1 * toLSQ (eulerProdPow ℤ 40) * toLSQ (eulerProdPow ℤ 20) *
        jTheta (-1) 3 10 h10 * jTheta (-1) 1 10 h10 * jTheta 1 2 10 h10 := by
    have h := appellM_dissect2 h1 3 h10 h1 8 (by omega) (by omega)
    norm_num [zC_one, zC_neg] at h
    have hj11 : jTheta 1 11 10 h10 = -qPow (-1) * jTheta 1 1 10 h10 := by
      have hs := jTheta_shift h1 1 h10; norm_num [zC_one] at hs; linear_combination hs
    have hj48 : jTheta (-1) 48 40 h40 = qPow (-8) * jTheta (-1) 8 40 h40 := by
      have hs := jTheta_shift hm1 8 h40; norm_num [zC_neg, zC_one] at hs; exact hs
    have hj19 : jTheta (-1) 19 10 h10 = qPow (-9) * jTheta (-1) 1 10 h10 := by
      have hs := jTheta_shift hm1 9 h10; norm_num [zC_neg, zC_one] at hs
      rw [jTheta_sub_eq hm1 9 1 10 h10 (by omega)] at hs; exact hs
    have hj27 : jTheta (-1) 27 10 h10 = qPow (-24) * jTheta (-1) 3 10 h10 := by
      have hs1 := jTheta_shift hm1 17 h10; norm_num [zC_neg, zC_one] at hs1
      have hs2 := jTheta_shift hm1 7 h10; norm_num [zC_neg, zC_one] at hs2
      rw [hs1, hs2, jTheta_sub_eq hm1 7 3 10 h10 (by omega), ← mul_assoc, qPow_mul_qPow]
      congr 2
    rw [hj11, hj48, hj19, hj27, jTheta_sub_eq h1 8 2 10 h10 (by omega),
      jTheta_sub_eq h1 32 8 40 h40 (by omega), hinv32] at h
    have hq1 : qPow (-7) * qPow 4 = qPow (-3) := by rw [qPow_mul_qPow]; congr 1
    have hqL : qPow 9 * (-qPow (-1)) * qPow (-8) = -1 := by
      rw [mul_neg, neg_mul, qPow_mul_qPow, qPow_mul_qPow]; simp [qPow_zero]
    have hqR : qPow 9 * (-qPow 25) * qPow (-24) * qPow (-9) = -qPow 1 := by
      rw [mul_neg, neg_mul, neg_mul, qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; congr 2
    apply mul_left_cancel₀ (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 40 (by decide)))
    have hmul : (toLSQ (eulerProdPow ℤ 40)) ^ 2 * (jTheta 1 1 10 h10 * jTheta (-1) 8 20 h20 *
        (jTheta 1 8 40 h40 * appellM h1 3 10 h1 8 h10 -
          jTheta 1 2 10 h10 * (appellM hm1 16 40 h1 32 h40 + qPow (-3) * appellM hm1 4 40 h1 8 h40))) =
        -toLSQ (eulerProdPow ℤ 20) * (qPow 9 *
          ((-qPow (-1) * jTheta 1 1 10 h10) * (qPow (-8) * jTheta (-1) 8 40 h40) *
            jTheta (-1) 28 40 h40 *
            (jTheta 1 8 40 h40 * appellM h1 3 10 h1 8 h10 -
              jTheta 1 2 10 h10 * (appellM hm1 16 40 h1 32 h40 -
                qPow (-7) * (-qPow 4 * appellM hm1 4 40 h1 8 h40))))) := by
      rw [← hq1]
      linear_combination
        jTheta 1 1 10 h10 * (jTheta 1 8 40 h40 * appellM h1 3 10 h1 8 h10 -
          jTheta 1 2 10 h10 * (appellM hm1 16 40 h1 32 h40 + qPow (-7) * qPow 4 * appellM hm1 4 40 h1 8 h40)) * hsp8 +
        toLSQ (eulerProdPow ℤ 20) * jTheta 1 1 10 h10 * jTheta (-1) 8 40 h40 * jTheta (-1) 28 40 h40 *
          (jTheta 1 8 40 h40 * appellM h1 3 10 h1 8 h10 -
            jTheta 1 2 10 h10 * (appellM hm1 16 40 h1 32 h40 + qPow (-7) * qPow 4 * appellM hm1 4 40 h1 8 h40)) * hqL
    rw [hmul, h]
    linear_combination -toLSQ (eulerProdPow ℤ 20) * (toLSQ (eulerProdPow ℤ 40)) ^ 3 *
      jTheta (-1) 3 10 h10 * jTheta (-1) 1 10 h10 * jTheta 1 2 10 h10 * hqR
  -- 4. Combine and cancel nonzero theta factors
  have hmir6 : jTheta 1 2 10 h10 * toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ 4) ((X : ℤ⟦X⟧) ^ 6)) =
      toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
        (toLSQ ((ramanujanPsi ℤ).expand 4 (by decide)) -
          qPow 2 * toLSQ ((ramanujanPsi ℤ).expand 20 (by decide))) := by
    have hj := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 10) (by decide) (by decide)
    have hm := congrArg toLSQ miracle6_int
    simp only [map_mul, map_sub, toLSQ_X_pow] at hm
    simpa [show jTheta 1 2 10 h10 = toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 8)) by simpa using hj] using hm
  have hj28 : toLSQ (fTheta (-(X : ℤ⟦X⟧) ^ 2) (-(X : ℤ⟦X⟧) ^ 6)) = jTheta 1 2 8 (by omega) := by
    have hj := jTheta_one_eq_toLSQ_fTheta (a := 2) (Q := 8) (by decide) (by decide)
    simpa using hj.symm
  simp only [map_mul, map_add, toLSQ_X, hj28]
  have hne : jTheta 1 2 10 h10 * jTheta 1 4 10 h10 * jTheta 1 8 40 h40 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact jTheta_ne_zero h1 2 h10 (by omega)
    · exact jTheta_ne_zero h1 4 h10 (by omega)
    · exact jTheta_ne_zero h1 8 h40 (by omega)
    · exact jTheta_ne_zero h1 5 h10 (by omega)
    · exact jTheta_ne_zero h1 1 h10 (by omega)
    · exact jTheta_ne_zero h1 3 h10 (by omega)
    · exact jTheta_ne_zero hm1 8 h20 (by omega)
    · exact jTheta_ne_zero hm1 4 h20 (by omega)
  have hq1m4 : qPow 1 * qPow (-4) = qPow (-3) := by rw [qPow_mul_qPow]; congr 1
  have hq1_1 : qPow 1 * qPow 1 = qPow 2 := by rw [qPow_mul_qPow]; congr 1
  apply mul_left_cancel₀ hne
  linear_combination
    jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 8 40 h40 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hpsi +
    qPow 1 * jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 4 10 h10 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hphi4 +
    jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 4 10 h10 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hX8 +
    jTheta 1 2 8 (by omega) * jTheta 1 8 40 h40 *
      jTheta 1 1 10 h10 * jTheta 1 3 10 h10 * jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hcz1 +
    jTheta 1 2 8 (by omega) * jTheta 1 8 40 h40 *
      jTheta 1 5 10 h10 * jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hcz2 -
    jTheta 1 2 8 (by omega) * jTheta 1 4 10 h10 *
      jTheta 1 1 10 h10 * jTheta 1 3 10 h10 * jTheta (-1) 8 20 h20 * he2 -
    jTheta 1 2 8 (by omega) * jTheta 1 4 10 h10 *
      jTheta 1 5 10 h10 * jTheta 1 3 10 h10 * jTheta (-1) 4 20 h20 * he8 +
    jTheta 1 4 10 h10 * jTheta 1 8 40 h40 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * piece5A_lsq -
    qPow 1 * jTheta 1 4 10 h10 * jTheta 1 3 10 h10 * piece6B_lsq -
    toLSQ (ramanujanPhi ℤ) * jTheta 1 4 10 h10 * jTheta 1 8 40 h40 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hmir6 +
    jTheta 1 2 8 (by omega) * jTheta 1 2 10 h10 * jTheta 1 4 10 h10 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 *
      (appellM hm1 4 40 h1 8 h40 + appellM hm1 4 40 h1 32 h40) * hq1m4 -
    toLSQ (ramanujanPhi ℤ) * toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide)) *
      toLSQ ((ramanujanPsi ℤ).expand 20 (by decide)) * jTheta 1 4 10 h10 * jTheta 1 8 40 h40 *
      jTheta 1 5 10 h10 * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
      jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20 * hq1_1

/-- Catalog ID: LN_p009_mt10_06

**Tenth-Order Mock Theta Identity (6)** (Lost Notebook p. 9, over any commutative ring `R`,
under `q ↦ q²`):
`ψ₁₀(q) + q φ₁₀(-q⁴) + X₁₀(q⁸) = φ(q) f(-q⁴, q⁶) / f(-q², -q⁶)`. -/
theorem LN_p009_mt10_06 (R : Type*) [CommRing R] : LN_p009_mt10_06_statement R := by
  unfold LN_p009_mt10_06_statement
  change psi10 R + X * (negSubst R (phi10 R)).expand 4 (by decide) + (X10 R).expand 8 (by decide) =
    ramanujanPhi R * fTheta (-(X : R⟦X⟧) ^ 4) ((X : R⟦X⟧) ^ 6) *
      PowerSeries.invOfUnit (fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6)) 1
  have hcl : fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6) *
      (psi10 R + X * (negSubst R (phi10 R)).expand 4 (by decide) +
        (X10 R).expand 8 (by decide)) =
      ramanujanPhi R * fTheta (-(X : R⟦X⟧) ^ 4) ((X : R⟦X⟧) ^ 6) := by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) LN_p009_mt10_06_int
    simpa only [map_mul, map_add, map_neg, map_pow, PowerSeries.map_X, map_fTheta,
      map_phi10, map_psi10, map_X10, map_ramanujanPhi, map_expand, map_negSubst] using h
  have hcc : (fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6)).constantCoeff = 1 :=
    constantCoeff_fTheta_eq_one R (by simp) (by simp)
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  calc fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6) *
          (psi10 R + X * (negSubst R (phi10 R)).expand 4 (by decide) +
            (X10 R).expand 8 (by decide))
      = ramanujanPhi R * fTheta (-(X : R⟦X⟧) ^ 4) ((X : R⟦X⟧) ^ 6) := hcl
    _ = ramanujanPhi R * fTheta (-(X : R⟦X⟧) ^ 4) ((X : R⟦X⟧) ^ 6) *
          (fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6) *
            PowerSeries.invOfUnit (fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6)) 1) := by
          rw [mul_invOfUnit_of_eq_one hcc, mul_one]
    _ = _ := by ring

end LostNotebook.MockTheta.TenthOrder
