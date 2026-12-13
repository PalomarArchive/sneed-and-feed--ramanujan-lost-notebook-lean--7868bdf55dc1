/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Dissect3Core

/-!
# Universal `n = 3` Dissection of `appellM` at `z = -1` and Pure-Theta Reductions

1. **Section 1**: Base-5 `z = -1` Appell–Lerch forms for `X₁₀` and `χ₁₀`.
2. **Section 2**: **Universal `n = 3` Dissection of `appellM` at `z = -1`**:
   $$j(-s_x q^{3a_x}; 3Q)\Bigl(j(-1; 9Q)\,M(s_x q^{a_x}, Q, -1)
     - j(-1; Q)\bigl(M_0 - s_x q^{a_x - Q} M_1 + q^{2 a_x - 3Q} M_2\bigr)\Bigr)
     = 2 s_x q^{a_x - Q} J_{3Q}^2 J_{6Q}\, j(q^{Q - 2 a_x}; 2Q).$$
3. **Section 3**: The four ultra-clean pure-theta 3-dissection reductions
   (`lsDissect3_X10_eq_theta`, `lsDissect3_chi10_eq_theta`,
    `lsDissect3_psi10_eq_theta`, `lsDissect3_phi10_eq_theta`).
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG
open LostNotebook.MockTheta.SixthOrder

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Base-5 `z = -1` Appell Forms for `X₁₀` and `χ₁₀` -/

/-- **Base-5 `z = -1` Appell–Lerch form of `X₁₀(q)`**:
`j(-1; q⁵) j(q⁴; q¹⁰)² X₁₀(q) = 2 j(q⁴; q¹⁰)² M(-q², 5, -1) - q j(-1; q⁵) J₅ J₁₀ j(q²; q¹⁰)`. -/
theorem X10_appellM_neg_one_base5 :
    jTheta (-1) 0 5 (by omega) * jTheta 1 4 10 (by omega) ^ 2 * toLSQ (X10 ℤ) =
      2 * jTheta 1 4 10 (by omega) ^ 2 *
        appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 2 5 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) -
      qPow 1 * jTheta (-1) 0 5 (by omega) * toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) *
        jTheta 1 2 10 (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h5 : (0 : ℤ) < 5 := by omega
  have h10 : (0 : ℤ) < 10 := by omega
  have hc1 := appellM_change_z hm1 2 h1 hm1 1 0 h5 (by omega) (by omega) (by omega)
  have hc4 := appellM_change_z hm1 2 h1 hm1 4 0 h5 (by omega) (by omega) (by omega)
  norm_num at hc1 hc4
  have hj4 : jTheta 1 4 5 h5 = jTheta 1 1 5 h5 := jTheta_sub_eq h1 4 1 5 h5 (by omega)
  have hjm4 : jTheta (-1) 4 5 h5 = jTheta (-1) 1 5 h5 := jTheta_sub_eq hm1 4 1 5 h5 (by omega)
  have hjm3 : jTheta (-1) 3 5 h5 = jTheta (-1) 2 5 h5 := jTheta_sub_eq hm1 3 2 5 h5 (by omega)
  have hj6 : jTheta 1 6 5 h5 = -qPow (-1) * jTheta 1 1 5 h5 := by
    have hs := jTheta_shift h1 1 h5; rw [zC_one, neg_mul, one_mul] at hs; exact hs
  have hjm6 : jTheta (-1) 6 5 h5 = qPow (-1) * jTheta (-1) 1 5 h5 := by
    have hs := jTheta_shift hm1 1 h5; rw [zC_neg, zC_one, neg_neg, one_mul] at hs; exact hs
  rw [hjm3] at hc1
  rw [hj4, hjm4, hj6, hjm6] at hc4
  have hsub := jTheta_sign_sub h1 h1 1 2 h5
  norm_num at hsub
  have hj3_5 : jTheta 1 3 5 h5 = jTheta 1 2 5 h5 := jTheta_sub_eq h1 3 2 5 h5 (by omega)
  have hj8_10 : jTheta 1 8 10 h10 = jTheta 1 2 10 h10 := jTheta_sub_eq h1 8 2 10 h10 (by omega)
  rw [hj8_10] at hsub
  have hneg2 : toLSQ (eulerProdPow ℤ 10) * jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 =
      toLSQ (eulerProdPow ℤ 5) ^ 2 * jTheta 1 4 10 h10 := by
    simpa [show (2 : ℤ) * 2 = 4 by norm_num, show (2 : ℤ) * 5 = 10 by norm_num] using
      jTheta_neg_mul h1 2 h5
  have hsp1 : toLSQ (eulerProdPow ℤ 10) ^ 2 * jTheta 1 1 5 h5 =
      toLSQ (eulerProdPow ℤ 5) * jTheta 1 1 10 h10 * jTheta 1 6 10 h10 :=
    jTheta_split2 h1 1 h5
  have hj6_10 : jTheta 1 6 10 h10 = jTheta 1 4 10 h10 := jTheta_sub_eq h1 6 4 10 h10 (by omega)
  rw [hj6_10] at hsp1
  have hje := jTheta_neg_one_zero_mul_euler 5 (by decide)
  norm_num at hje
  have hX := X10_eq_appellM_14
  have hne : toLSQ (eulerProdPow ℤ 5) ^ 4 * jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 *
      jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 4 (toLSQ_eulerProdPow_ne_zero 5 (by decide)))
      (jTheta_ne_zero h1 1 h5 (by omega)))
      (jTheta_ne_zero hm1 1 h5 (by omega)))
      (jTheta_ne_zero h1 2 h5 (by omega)))
      (jTheta_ne_zero hm1 2 h5 (by omega))
  have hne10 : toLSQ (eulerProdPow ℤ 10) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 10 (by decide))
  have hcomb2 : jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 2 5 h5 *
      (jTheta (-1) 0 5 h5 * (jTheta 1 1 5 h5 * toLSQ (X10 ℤ)) -
        2 * jTheta 1 1 5 h5 * appellM hm1 2 5 hm1 0 h5) =
      -(toLSQ (eulerProdPow ℤ 5) ^ 3 * jTheta (-1) 1 5 h5 *
        (jTheta (-1) 1 5 h5 * jTheta 1 2 5 h5 - jTheta 1 1 5 h5 * jTheta (-1) 2 5 h5)) := by
    have hc4' : jTheta (-1) 1 5 h5 * jTheta 1 2 5 h5 *
        (jTheta (-1) 0 5 h5 * appellM hm1 2 5 h1 4 h5 -
          jTheta 1 1 5 h5 * appellM hm1 2 5 hm1 0 h5) =
        toLSQ (eulerProdPow ℤ 5) ^ 3 * jTheta (-1) 1 5 h5 * jTheta 1 1 5 h5 := by
      have hm := congrArg (fun x ↦ qPow 1 * x) hc4
      have hq1 : qPow 1 * qPow (-1) = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
      linear_combination hm -
        jTheta (-1) 1 5 h5 * jTheta 1 2 5 h5 *
          (jTheta (-1) 0 5 h5 * appellM hm1 2 5 h1 4 h5 -
            jTheta 1 1 5 h5 * appellM hm1 2 5 hm1 0 h5) * hq1 +
        toLSQ (eulerProdPow ℤ 5) ^ 3 * jTheta (-1) 1 5 h5 * jTheta 1 1 5 h5 * hq1
    rw [hX]; rw [hj3_5] at hc1
    linear_combination jTheta (-1) 1 5 h5 * hc1 + jTheta (-1) 2 5 h5 * hc4'
  rw [hsub] at hcomb2
  apply mul_left_cancel₀ hne
  apply mul_left_cancel₀ hne10
  calc toLSQ (eulerProdPow ℤ 10) ^ 2 *
        (toLSQ (eulerProdPow ℤ 5) ^ 4 * jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 *
          jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 *
          (jTheta (-1) 0 5 h5 * jTheta 1 4 10 h10 ^ 2 * toLSQ (X10 ℤ)))
      = (toLSQ (eulerProdPow ℤ 5) ^ 2 * jTheta 1 4 10 h10) ^ 2 * toLSQ (eulerProdPow ℤ 10) ^ 2 *
          (jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 2 5 h5 *
            (jTheta (-1) 0 5 h5 * (jTheta 1 1 5 h5 * toLSQ (X10 ℤ)))) := by ring
    _ = (toLSQ (eulerProdPow ℤ 5) ^ 2 * jTheta 1 4 10 h10) ^ 2 * toLSQ (eulerProdPow ℤ 10) ^ 2 *
          (jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 2 5 h5 *
            (2 * jTheta 1 1 5 h5 * appellM hm1 2 5 hm1 0 h5) -
            toLSQ (eulerProdPow ℤ 5) ^ 3 * jTheta (-1) 1 5 h5 *
              (2 * qPow 1 * jTheta 1 1 10 h10 * jTheta 1 2 10 h10)) := by
          congr 1; linear_combination hcomb2
    _ = toLSQ (eulerProdPow ℤ 10) ^ 2 *
          (toLSQ (eulerProdPow ℤ 5) ^ 4 * jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 *
            jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 *
            (2 * jTheta 1 4 10 h10 ^ 2 * appellM hm1 2 5 hm1 0 h5)) -
          qPow 1 * (2 * toLSQ (eulerProdPow ℤ 10) ^ 2) * toLSQ (eulerProdPow ℤ 5) ^ 4 *
            jTheta (-1) 1 5 h5 * jTheta 1 2 10 h10 *
            (toLSQ (eulerProdPow ℤ 5) ^ 2 * jTheta 1 4 10 h10) *
            (toLSQ (eulerProdPow ℤ 5) * jTheta 1 1 10 h10 * jTheta 1 4 10 h10) := by ring
    _ = toLSQ (eulerProdPow ℤ 10) ^ 2 *
          (toLSQ (eulerProdPow ℤ 5) ^ 4 * jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 *
            jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 *
            (2 * jTheta 1 4 10 h10 ^ 2 * appellM hm1 2 5 hm1 0 h5)) -
          qPow 1 * (jTheta (-1) 0 5 h5 * toLSQ (eulerProdPow ℤ 5)) * toLSQ (eulerProdPow ℤ 5) ^ 4 *
            jTheta (-1) 1 5 h5 * jTheta 1 2 10 h10 *
            (toLSQ (eulerProdPow ℤ 10) * jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5) *
            (toLSQ (eulerProdPow ℤ 10) ^ 2 * jTheta 1 1 5 h5) := by
          rw [← hje, ← hneg2, ← hsp1]
    _ = _ := by ring

/-- **Base-5 `z = -1` Appell–Lerch form of `χ₁₀(q)`**:
`j(-1; q⁵) j(q²; q¹⁰)² χ₁₀(q) = 2 j(q²; q¹⁰)² M(-q, 5, -1) - j(-1; q⁵) J₅ J₁₀ j(q⁴; q¹⁰)`. -/
theorem chi10_appellM_neg_one_base5 :
    jTheta (-1) 0 5 (by omega) * jTheta 1 2 10 (by omega) ^ 2 * toLSQ (chi10 ℤ) =
      2 * jTheta 1 2 10 (by omega) ^ 2 *
        appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 1 5 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) -
      jTheta (-1) 0 5 (by omega) * toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) *
        jTheta 1 4 10 (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h5 : (0 : ℤ) < 5 := by omega
  have h10 : (0 : ℤ) < 10 := by omega
  have hc2 := appellM_change_z hm1 1 h1 hm1 2 0 h5 (by omega) (by omega) (by omega)
  have hc3 := appellM_change_z hm1 1 h1 hm1 3 0 h5 (by omega) (by omega) (by omega)
  norm_num at hc2 hc3
  have hj3 : jTheta 1 3 5 h5 = jTheta 1 2 5 h5 := jTheta_sub_eq h1 3 2 5 h5 (by omega)
  have hjm3 : jTheta (-1) 3 5 h5 = jTheta (-1) 2 5 h5 := jTheta_sub_eq hm1 3 2 5 h5 (by omega)
  have hj4 : jTheta 1 4 5 h5 = jTheta 1 1 5 h5 := jTheta_sub_eq h1 4 1 5 h5 (by omega)
  have hjm4 : jTheta (-1) 4 5 h5 = jTheta (-1) 1 5 h5 := jTheta_sub_eq hm1 4 1 5 h5 (by omega)
  rw [hj3, hjm3] at hc2
  rw [hj3, hjm3, hj4, hjm4] at hc3
  have hadd := jTheta_sign_add h1 h1 1 2 h5
  norm_num at hadd
  have hj6_10 : jTheta 1 6 10 h10 = jTheta 1 4 10 h10 := jTheta_sub_eq h1 6 4 10 h10 (by omega)
  rw [hj6_10] at hadd
  have hneg1 : toLSQ (eulerProdPow ℤ 10) * jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 =
      toLSQ (eulerProdPow ℤ 5) ^ 2 * jTheta 1 2 10 h10 := by
    simpa [show (2 : ℤ) * 1 = 2 by norm_num, show (2 : ℤ) * 5 = 10 by norm_num] using
      jTheta_neg_mul h1 1 h5
  have hsp2 : toLSQ (eulerProdPow ℤ 10) ^ 2 * jTheta 1 2 5 h5 =
      toLSQ (eulerProdPow ℤ 5) * jTheta 1 2 10 h10 * jTheta 1 7 10 h10 :=
    jTheta_split2 h1 2 h5
  have hj7_10 : jTheta 1 7 10 h10 = jTheta 1 3 10 h10 := jTheta_sub_eq h1 7 3 10 h10 (by omega)
  rw [hj7_10] at hsp2
  have hje := jTheta_neg_one_zero_mul_euler 5 (by decide)
  norm_num at hje
  have hC := chi10_eq_appellM_23
  have hcomb : jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 1 5 h5 *
      (jTheta (-1) 0 5 h5 * (jTheta 1 2 5 h5 * toLSQ (chi10 ℤ)) -
        2 * jTheta 1 2 5 h5 * appellM hm1 1 5 hm1 0 h5) =
      -(toLSQ (eulerProdPow ℤ 5) ^ 3 * jTheta (-1) 2 5 h5 *
        (2 * jTheta 1 3 10 h10 * jTheta 1 4 10 h10)) := by
    rw [hC, ← hadd]
    linear_combination jTheta (-1) 1 5 h5 * hc2 + jTheta (-1) 2 5 h5 * hc3
  have hne : toLSQ (eulerProdPow ℤ 5) ^ 4 * jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 *
      jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 4 (toLSQ_eulerProdPow_ne_zero 5 (by decide)))
      (jTheta_ne_zero h1 2 h5 (by omega)))
      (jTheta_ne_zero hm1 2 h5 (by omega)))
      (jTheta_ne_zero h1 1 h5 (by omega)))
      (jTheta_ne_zero hm1 1 h5 (by omega))
  have hne10 : toLSQ (eulerProdPow ℤ 10) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 10 (by decide))
  apply mul_left_cancel₀ hne
  apply mul_left_cancel₀ hne10
  calc toLSQ (eulerProdPow ℤ 10) ^ 2 *
        (toLSQ (eulerProdPow ℤ 5) ^ 4 * jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 *
          jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 *
          (jTheta (-1) 0 5 h5 * jTheta 1 2 10 h10 ^ 2 * toLSQ (chi10 ℤ)))
      = (toLSQ (eulerProdPow ℤ 5) ^ 2 * jTheta 1 2 10 h10) ^ 2 * toLSQ (eulerProdPow ℤ 10) ^ 2 *
          (jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 1 5 h5 *
            (jTheta (-1) 0 5 h5 * (jTheta 1 2 5 h5 * toLSQ (chi10 ℤ)))) := by ring
    _ = (toLSQ (eulerProdPow ℤ 5) ^ 2 * jTheta 1 2 10 h10) ^ 2 * toLSQ (eulerProdPow ℤ 10) ^ 2 *
          (jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 1 5 h5 *
            (2 * jTheta 1 2 5 h5 * appellM hm1 1 5 hm1 0 h5) -
            toLSQ (eulerProdPow ℤ 5) ^ 3 * jTheta (-1) 2 5 h5 *
              (2 * jTheta 1 3 10 h10 * jTheta 1 4 10 h10)) := by
          congr 1; linear_combination hcomb
    _ = toLSQ (eulerProdPow ℤ 10) ^ 2 *
          (toLSQ (eulerProdPow ℤ 5) ^ 4 * jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 *
            jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 *
            (2 * jTheta 1 2 10 h10 ^ 2 * appellM hm1 1 5 hm1 0 h5)) -
          (2 * toLSQ (eulerProdPow ℤ 10) ^ 2) * toLSQ (eulerProdPow ℤ 5) ^ 4 *
            jTheta (-1) 2 5 h5 * jTheta 1 4 10 h10 *
            (toLSQ (eulerProdPow ℤ 5) ^ 2 * jTheta 1 2 10 h10) *
            (toLSQ (eulerProdPow ℤ 5) * jTheta 1 2 10 h10 * jTheta 1 3 10 h10) := by ring
    _ = toLSQ (eulerProdPow ℤ 10) ^ 2 *
          (toLSQ (eulerProdPow ℤ 5) ^ 4 * jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 *
            jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 *
            (2 * jTheta 1 2 10 h10 ^ 2 * appellM hm1 1 5 hm1 0 h5)) -
          (jTheta (-1) 0 5 h5 * toLSQ (eulerProdPow ℤ 5)) * toLSQ (eulerProdPow ℤ 5) ^ 4 *
            jTheta (-1) 2 5 h5 * jTheta 1 4 10 h10 *
            (toLSQ (eulerProdPow ℤ 10) * jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5) *
            (toLSQ (eulerProdPow ℤ 10) ^ 2 * jTheta 1 2 5 h5) := by
          rw [← hje, ← hneg1, ← hsp2]
    _ = _ := by ring

/-! ### Section 2: Universal `n = 3` Dissection of `M(s_x q^{a_x}, Q, -1)` -/

private lemma appellM_neg_one_dissect3_S6 {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    let h2Q : 0 < 2 * Q := by omega
    let h9Q : 0 < 9 * Q := by omega
    let A0 := 3 * ax
    let A1 := 3 * ax + 3 * Q
    let A2 := 3 * ax + 6 * Q
    let J6Q := toLSQ (eulerProdPow ℤ (6 * Q).toNat)
    (jTheta sx A0 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q -
      jTheta sx A2 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q) +
      zC sx * qPow (ax - Q) * (jTheta sx A2 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q +
        jTheta sx A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q) -
      zC sx * qPow (-ax) * (jTheta sx A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q +
        jTheta sx A1 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q) =
      2 * zC sx * qPow (ax - Q) * J6Q * jTheta 1 (Q - 2 * ax) (2 * Q) h2Q := by
  intro h2Q h9Q A0 A1 A2 J6Q
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h18Q : 0 < 18 * Q := by omega
  have hj_6Q18 : jTheta 1 (6 * Q) (18 * Q) h18Q = J6Q := by
    obtain ⟨QN, hQN0, hQN⟩ : ∃ QN : ℕ, 0 < QN ∧ Q = (QN : ℤ) :=
      ⟨Q.toNat, by omega, (Int.toNat_of_nonneg (by omega)).symm⟩
    subst hQN
    have h6 : (6 * (QN : ℤ)).toNat = 6 * QN := by omega
    rw [show J6Q = toLSQ (eulerProdPow ℤ (6 * QN)) by simp [J6Q, h6], ← jTheta_euler (by omega : 0 < 6 * QN)]
    congr 1; push_cast; ring
  have hPair1 : jTheta sx A0 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q -
      jTheta sx A2 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q =
      -(2 * zC sx * qPow (3 * ax) * J6Q * jTheta 1 (3 * Q - 6 * ax) (18 * Q) h18Q) := by
    have hs := jTheta_sign_sub hsx hsx A2 A0 h9Q
    simp only [show sx * sx = 1 by rw [← sq, hsx], show 2 * (9 * Q) = 18 * Q by ring,
      show A0 - A2 = -(6 * Q) by dsimp only [A0, A2]; ring,
      show 9 * Q + A2 + A0 = 15 * Q + 6 * ax by dsimp only [A0, A2]; ring] at hs
    have hjn : jTheta 1 (-(6 * Q)) (18 * Q) h18Q = -qPow (-6 * Q) * J6Q := by
      have hn := jTheta_neg h1 (6 * Q) h18Q
      rw [show -(6 * Q) = -6 * Q by ring] at hn ⊢
      rw [zC_one, hj_6Q18] at hn
      linear_combination hn
    have hjs : jTheta 1 (15 * Q + 6 * ax) (18 * Q) h18Q = jTheta 1 (3 * Q - 6 * ax) (18 * Q) h18Q :=
      jTheta_sub_eq h1 (15 * Q + 6 * ax) (3 * Q - 6 * ax) (18 * Q) h18Q (by ring)
    have hq : qPow A2 * qPow (-6 * Q) = qPow (3 * ax) := by
      rw [qPow_mul_qPow]; congr 1; dsimp only [A2]; ring
    rw [hjn, hjs] at hs
    linear_combination hs - 2 * zC sx * J6Q * jTheta 1 (3 * Q - 6 * ax) (18 * Q) h18Q * hq
  have hPair2 : jTheta sx A2 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q +
      jTheta sx A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q =
      2 * J6Q * jTheta 1 (9 * Q - 6 * ax) (18 * Q) h18Q := by
    have hs := jTheta_sign_add hsx hsx A1 A2 h9Q
    simp only [show sx * sx = 1 by rw [← sq, hsx], show 2 * (9 * Q) = 18 * Q by ring,
      show A1 + A2 = 9 * Q + 6 * ax by dsimp only [A1, A2]; ring,
      show 9 * Q + A2 - A1 = 12 * Q by dsimp only [A1, A2]; ring] at hs
    have hj12 : jTheta 1 (12 * Q) (18 * Q) h18Q = J6Q := by
      rw [← hj_6Q18]; exact jTheta_sub_eq h1 (12 * Q) (6 * Q) (18 * Q) h18Q (by ring)
    have hjs : jTheta 1 (9 * Q + 6 * ax) (18 * Q) h18Q = jTheta 1 (9 * Q - 6 * ax) (18 * Q) h18Q :=
      jTheta_sub_eq h1 (9 * Q + 6 * ax) (9 * Q - 6 * ax) (18 * Q) h18Q (by ring)
    rw [hj12, hjs] at hs
    linear_combination hs
  have hPair3 : jTheta sx A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q +
      jTheta sx A1 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q =
      2 * J6Q * jTheta 1 (15 * Q - 6 * ax) (18 * Q) h18Q := by
    have hs := jTheta_sign_add hsx hsx A1 A0 h9Q
    simp only [show sx * sx = 1 by rw [← sq, hsx], show 2 * (9 * Q) = 18 * Q by ring,
      show A1 + A0 = 3 * Q + 6 * ax by dsimp only [A0, A1]; ring,
      show 9 * Q + A0 - A1 = 6 * Q by dsimp only [A0, A1]; ring, hj_6Q18] at hs
    have hjs : jTheta 1 (3 * Q + 6 * ax) (18 * Q) h18Q = jTheta 1 (15 * Q - 6 * ax) (18 * Q) h18Q :=
      jTheta_sub_eq h1 (3 * Q + 6 * ax) (15 * Q - 6 * ax) (18 * Q) h18Q (by ring)
    rw [hjs] at hs
    linear_combination hs
  rw [hPair1, hPair2, hPair3]
  have hd := jTheta_dissect3 h1 (Q - 2 * ax) h2Q
  simp only [zC_one, one_mul,
    show 9 * (2 * Q) = 18 * Q by ring,
    show 3 * (2 * Q) + 3 * (Q - 2 * ax) = 9 * Q - 6 * ax by ring,
    show 6 * (2 * Q) + 3 * (Q - 2 * ax) = 15 * Q - 6 * ax by ring,
    show 18 * Q + 3 * (Q - 2 * ax) = (3 * Q - 6 * ax) + 18 * Q by ring,
    show 2 * Q + 2 * (Q - 2 * ax) = 4 * Q - 4 * ax by ring] at hd
  have hsh18 := jTheta_shift h1 (3 * Q - 6 * ax) h18Q
  rw [zC_one, neg_mul, one_mul] at hsh18
  rw [hsh18] at hd
  have hq1 : qPow (ax - Q) * qPow (Q - 2 * ax) = qPow (-ax) := by rw [qPow_mul_qPow]; congr 1; ring
  have hq2 : qPow (ax - Q) * (qPow (4 * Q - 4 * ax) * qPow (-(3 * Q - 6 * ax))) = qPow (3 * ax) := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
  linear_combination -(2 * zC sx * qPow (ax - Q) * J6Q) * hd +
    2 * zC sx * J6Q * jTheta 1 (15 * Q - 6 * ax) (18 * Q) h18Q * hq1 +
    2 * zC sx * J6Q * jTheta 1 (3 * Q - 6 * ax) (18 * Q) h18Q * hq2

private lemma appellM_neg_one_dissect3_comb_alg {R : Type*} [CommRing R]
    {j0 j1 j2 jp0 jp1 jp2 z3 z6 z9 jz9 jzQ s J93 J3 M0 M1 M2 Araw
      m00 m01 m02 m10 m11 m12 m20 m21 m22
      q_axmQ q_2axm2Q q_ax q_2ax q_Q q_axp2Q q_2axp3Q q_m3Q q_m6Q q_2axm3Q q_m3ax q_m3Qm3ax q_max : R}
    (hraw : Araw =
      m00 + s * -1 * q_axmQ * m01 + q_2axm2Q * m02 +
      (m10 + s * -1 * q_ax * m11 + q_2ax * m12) +
      (q_Q * m20 + s * -1 * q_axp2Q * m21 + q_2axp3Q * m22))
    (hjzQ : jzQ = z3 + z6 + q_Q * z9)
    (hc00 : j2 * j1 * (jz9 * m00 - z3 * M0) = -(J93 * J3 * jp2))
    (hc01 : j2 * j0 * (jz9 * m01 - z6 * M1) = -(J93 * J3 * jp2))
    (h02 : jz9 * m02 = z9 * M2)
    (hc10' : j0 * j1 * (jz9 * m10 - z6 * M0) = J93 * J3 * jp0)
    (h11 : jz9 * m11 = z9 * M1)
    (hc12'' : j0 * j2 * (jz9 * m12 - q_m3Q * z3 * M2) = -(s * q_m3ax * J93 * J3 * jp0))
    (h20 : jz9 * m20 = z9 * M0)
    (hc21' : j1 * j0 * (jz9 * m21 - q_m3Q * z3 * M1) = -(q_m3Q * J93 * J3 * jp1))
    (hc22'' : j1 * j2 * (jz9 * m22 - q_m6Q * z6 * M2) = -(s * q_m3Qm3ax * J93 * J3 * jp1))
    (hq_m1 : q_axp2Q * q_m3Q = q_axmQ)
    (hq_ax : q_axmQ * q_Q = q_ax)
    (hq_m2b : q_2ax * q_m3Q = q_2axm3Q)
    (hq_m2c : q_2axp3Q * q_m6Q = q_2axm3Q)
    (hq_m2d : q_2axm3Q * q_Q = q_2axm2Q)
    (hq_c12 : q_2ax * q_m3ax = q_max)
    (hq_c22 : q_2axp3Q * q_m3Qm3ax = q_max) :
    j0 * j1 * j2 * (jz9 * Araw - jzQ * (M0 - s * q_axmQ * M1 + q_2axm3Q * M2)) =
      J93 * J3 * ((jp0 * j2 - jp2 * j0) + s * q_axmQ * (jp2 * j1 + jp1 * j2) -
        s * q_max * (jp0 * j1 + jp1 * j0)) := by
  rw [hraw, hjzQ]
  linear_combination
    j0 * hc00 - s * q_axmQ * j1 * hc01 + q_2axm2Q * j0 * j1 * j2 * h02 +
    j2 * hc10' - s * q_ax * j0 * j1 * j2 * h11 + q_2ax * j1 * hc12'' +
    q_Q * j0 * j1 * j2 * h20 - s * q_axp2Q * j2 * hc21' + q_2axp3Q * j0 * hc22'' -
    s * j0 * j1 * j2 * z3 * M1 * hq_m1 + s * j0 * j1 * j2 * z9 * M1 * hq_ax +
    j0 * j1 * j2 * z3 * M2 * hq_m2b + j0 * j1 * j2 * z6 * M2 * hq_m2c -
    j0 * j1 * j2 * z9 * M2 * hq_m2d - s * J93 * J3 * jp0 * j1 * hq_c12 -
    s * J93 * J3 * jp1 * j0 * hq_c22 + s * J93 * J3 * jp1 * j2 * hq_m1

private lemma appellM_neg_one_dissect3_hc {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd : ¬ (Q ∣ ax)) :
    let h9Q : 0 < 9 * Q := by omega
    let hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
    let A0 := 3 * ax
    let A1 := 3 * ax + 3 * Q
    let A2 := 3 * ax + 6 * Q
    let M0 := appellM hsx A1 (9 * Q) hm1 0 h9Q
    let M1 := appellM hsx A0 (9 * Q) hm1 0 h9Q
    let M2 := appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 0 h9Q
    let jz9 := jTheta (-1) 0 (9 * Q) h9Q
    let J3Q := toLSQ (eulerProdPow ℤ (3 * Q).toNat)
    let J9Q := toLSQ (eulerProdPow ℤ (9 * Q).toNat)
    jTheta (-sx) A2 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q *
        (jz9 * appellM hsx A1 (9 * Q) hm1 (3 * Q) h9Q - jTheta (-1) (3 * Q) (9 * Q) h9Q * M0) =
      -(J9Q ^ 3 * J3Q * jTheta sx A2 (9 * Q) h9Q) ∧
    jTheta (-sx) A2 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q *
        (jz9 * appellM hsx A0 (9 * Q) hm1 (6 * Q) h9Q - jTheta (-1) (6 * Q) (9 * Q) h9Q * M1) =
      -(J9Q ^ 3 * J3Q * jTheta sx A2 (9 * Q) h9Q) ∧
    jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (9 * Q) h9Q = jTheta (-1) (9 * Q) (9 * Q) h9Q * M2 ∧
    jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q *
        (jz9 * appellM hsx A1 (9 * Q) hm1 (6 * Q) h9Q - jTheta (-1) (6 * Q) (9 * Q) h9Q * M0) =
      J9Q ^ 3 * J3Q * jTheta sx A0 (9 * Q) h9Q ∧
    jz9 * appellM hsx A0 (9 * Q) hm1 (9 * Q) h9Q = jTheta (-1) (9 * Q) (9 * Q) h9Q * M1 ∧
    jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q *
        (jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (12 * Q) h9Q -
          qPow (-3 * Q) * jTheta (-1) (3 * Q) (9 * Q) h9Q * M2) =
      -(zC sx * qPow (-3 * ax) * J9Q ^ 3 * J3Q * jTheta sx A0 (9 * Q) h9Q) ∧
    jz9 * appellM hsx A1 (9 * Q) hm1 (9 * Q) h9Q = jTheta (-1) (9 * Q) (9 * Q) h9Q * M0 ∧
    jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q *
        (jz9 * appellM hsx A0 (9 * Q) hm1 (12 * Q) h9Q -
          qPow (-3 * Q) * jTheta (-1) (3 * Q) (9 * Q) h9Q * M1) =
      -(qPow (-3 * Q) * J9Q ^ 3 * J3Q * jTheta sx A1 (9 * Q) h9Q) ∧
    jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q *
        (jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (15 * Q) h9Q -
          qPow (-6 * Q) * jTheta (-1) (6 * Q) (9 * Q) h9Q * M2) =
      -(zC sx * qPow (-3 * Q - 3 * ax) * J9Q ^ 3 * J3Q * jTheta sx A1 (9 * Q) h9Q) := by
  intro h9Q hm1 A0 A1 A2 M0 M1 M2 jz9 J3Q J9Q
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hnsx : (-sx) ^ 2 = 1 := by rw [neg_sq]; exact hsx
  have hsx2 : zC sx * zC sx = 1 := by rw [← zC_mul, ← sq, hsx, zC_one]
  have hnd_9 : ∀ m : ℤ, ¬ (9 * Q ∣ (3 * ax + 3 * Q * m)) := by
    intro m ⟨k, hk⟩; exact hnd ⟨3 * k - m, by linarith⟩
  have hnd_a0 : ¬ (9 * Q ∣ A0) := by simpa [A0] using hnd_9 0
  have hnd_a1 : ¬ (9 * Q ∣ A1) := by simpa [A1] using hnd_9 1
  have hnd_a2m : ¬ (9 * Q ∣ (3 * ax - 3 * Q)) := by simpa [sub_eq_add_neg] using hnd_9 (-1)
  have hnd_z : ∀ m : ℤ, ¬ (sx * -1 = 1 ∧ 9 * Q ∣ (3 * ax + 3 * Q * m)) :=
    fun m ⟨_, hd⟩ ↦ hnd_9 m hd
  have hj9Q_zero : jTheta 1 (9 * Q) (9 * Q) h9Q = 0 := by
    have hs := jTheta_shift h1 0 h9Q; rw [zero_add, jTheta_zero_one h9Q, mul_zero] at hs; exact hs
  have hc00 := appellM_change_z hsx A1 hm1 hm1 (3 * Q) 0 h9Q hnd_a1
    (by simpa [A1, show 3 * ax + 3 * Q + 3 * Q = 3 * ax + 3 * Q * 2 by ring] using hnd_z 2)
    (by simpa [A1, show 3 * ax + 3 * Q + 0 = 3 * ax + 3 * Q * 1 by ring] using hnd_z 1)
  have hc01 := appellM_change_z hsx A0 hm1 hm1 (6 * Q) 0 h9Q hnd_a0
    (by simpa [A0, show 3 * ax + 6 * Q = 3 * ax + 3 * Q * 2 by ring] using hnd_z 2)
    (by simpa [A0] using hnd_z 0)
  have hc02 := appellM_change_z hsx (3 * ax - 3 * Q) hm1 hm1 (9 * Q) 0 h9Q hnd_a2m
    (by simpa [show 3 * ax - 3 * Q + 9 * Q = 3 * ax + 3 * Q * 2 by ring] using hnd_z 2)
    (by simpa [show 3 * ax - 3 * Q + 0 = 3 * ax + 3 * Q * (-1) by ring] using hnd_z (-1))
  have hc10 := appellM_change_z hsx A1 hm1 hm1 (6 * Q) 0 h9Q hnd_a1
    (by simpa [A1, show 3 * ax + 3 * Q + 6 * Q = 3 * ax + 3 * Q * 3 by ring] using hnd_z 3)
    (by simpa [A1, show 3 * ax + 3 * Q + 0 = 3 * ax + 3 * Q * 1 by ring] using hnd_z 1)
  have hc11 := appellM_change_z hsx A0 hm1 hm1 (9 * Q) 0 h9Q hnd_a0
    (by simpa [A0, show 3 * ax + 9 * Q = 3 * ax + 3 * Q * 3 by ring] using hnd_z 3)
    (by simpa [A0] using hnd_z 0)
  have hc12 := appellM_change_z hsx (3 * ax - 3 * Q) hm1 hm1 (12 * Q) 0 h9Q hnd_a2m
    (by simpa [show 3 * ax - 3 * Q + 12 * Q = 3 * ax + 3 * Q * 3 by ring] using hnd_z 3)
    (by simpa [show 3 * ax - 3 * Q + 0 = 3 * ax + 3 * Q * (-1) by ring] using hnd_z (-1))
  have hc20 := appellM_change_z hsx A1 hm1 hm1 (9 * Q) 0 h9Q hnd_a1
    (by simpa [A1, show 3 * ax + 3 * Q + 9 * Q = 3 * ax + 3 * Q * 4 by ring] using hnd_z 4)
    (by simpa [A1, show 3 * ax + 3 * Q + 0 = 3 * ax + 3 * Q * 1 by ring] using hnd_z 1)
  have hc21 := appellM_change_z hsx A0 hm1 hm1 (12 * Q) 0 h9Q hnd_a0
    (by simpa [A0, show 3 * ax + 12 * Q = 3 * ax + 3 * Q * 4 by ring] using hnd_z 4)
    (by simpa [A0] using hnd_z 0)
  have hc22 := appellM_change_z hsx (3 * ax - 3 * Q) hm1 hm1 (15 * Q) 0 h9Q hnd_a2m
    (by simpa [show 3 * ax - 3 * Q + 15 * Q = 3 * ax + 3 * Q * 4 by ring] using hnd_z 4)
    (by simpa [show 3 * ax - 3 * Q + 0 = 3 * ax + 3 * Q * (-1) by ring] using hnd_z (-1))
  simp only [mul_neg, mul_one, neg_neg, sub_zero, add_zero, zC_neg, zC_one, qPow_zero,
    neg_mul, one_mul, hj9Q_zero, mul_zero, zero_mul] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  have hne_j : ∀ m : ℤ, jTheta (-sx) (3 * ax + 3 * Q * m) (9 * Q) h9Q ≠ 0 :=
    fun m ↦ jTheta_ne_zero hnsx _ h9Q (fun ⟨_, hd⟩ ↦ hnd_9 m hd)
  have h02 : jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (9 * Q) h9Q =
      jTheta (-1) (9 * Q) (9 * Q) h9Q * M2 := by
    have hne1 : jTheta (-sx) (3 * ax - 3 * Q + 9 * Q) (9 * Q) h9Q ≠ 0 := by
      simpa [show 3 * ax - 3 * Q + 9 * Q = 3 * ax + 3 * Q * 2 by ring] using hne_j 2
    have hne2 : jTheta (-sx) (3 * ax - 3 * Q) (9 * Q) h9Q ≠ 0 := by
      simpa [sub_eq_add_neg] using hne_j (-1)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc02).resolve_left (mul_ne_zero hne1 hne2))
  have h11 : jz9 * appellM hsx A0 (9 * Q) hm1 (9 * Q) h9Q =
      jTheta (-1) (9 * Q) (9 * Q) h9Q * M1 := by
    have hne1 : jTheta (-sx) (A0 + 9 * Q) (9 * Q) h9Q ≠ 0 := by
      simpa [A0, show 3 * ax + 9 * Q = 3 * ax + 3 * Q * 3 by ring] using hne_j 3
    have hne2 : jTheta (-sx) A0 (9 * Q) h9Q ≠ 0 := by simpa [A0] using hne_j 0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc11).resolve_left (mul_ne_zero hne1 hne2))
  have h20 : jz9 * appellM hsx A1 (9 * Q) hm1 (9 * Q) h9Q =
      jTheta (-1) (9 * Q) (9 * Q) h9Q * M0 := by
    have hne1 : jTheta (-sx) (A1 + 9 * Q) (9 * Q) h9Q ≠ 0 := by
      simpa [A1, show 3 * ax + 3 * Q + 9 * Q = 3 * ax + 3 * Q * 4 by ring] using hne_j 4
    have hne2 : jTheta (-sx) A1 (9 * Q) h9Q ≠ 0 := by
      simpa [A1, show 3 * ax + 3 * Q = 3 * ax + 3 * Q * 1 by ring] using hne_j 1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc20).resolve_left (mul_ne_zero hne1 hne2))
  have hjz_12 : jTheta (-1) (12 * Q) (9 * Q) h9Q = qPow (-3 * Q) * jTheta (-1) (3 * Q) (9 * Q) h9Q := by
    have hs := jTheta_shift hm1 (3 * Q) h9Q
    rw [show 3 * Q + 9 * Q = 12 * Q by ring, show -(3 * Q) = -3 * Q by ring,
      zC_neg, zC_one, neg_neg, one_mul] at hs; exact hs
  have hjz_15 : jTheta (-1) (15 * Q) (9 * Q) h9Q = qPow (-6 * Q) * jTheta (-1) (6 * Q) (9 * Q) h9Q := by
    have hs := jTheta_shift hm1 (6 * Q) h9Q
    rw [show 6 * Q + 9 * Q = 15 * Q by ring, show -(6 * Q) = -6 * Q by ring,
      zC_neg, zC_one, neg_neg, one_mul] at hs; exact hs
  have hj_3Q : jTheta 1 (3 * Q) (9 * Q) h9Q = J3Q := by
    obtain ⟨QN, hQN0, hQN⟩ : ∃ QN : ℕ, 0 < QN ∧ Q = (QN : ℤ) :=
      ⟨Q.toNat, by omega, (Int.toNat_of_nonneg (by omega)).symm⟩
    subst hQN
    have h3 : (3 * (QN : ℤ)).toNat = 3 * QN := by omega
    rw [show J3Q = toLSQ (eulerProdPow ℤ (3 * QN)) by simp [J3Q, h3], ← jTheta_euler (by omega : 0 < 3 * QN)]
    congr 1; push_cast; ring
  have hj_6Q : jTheta 1 (6 * Q) (9 * Q) h9Q = J3Q := by
    rw [← hj_3Q]; exact jTheta_sub_eq h1 (6 * Q) (3 * Q) (9 * Q) h9Q (by ring)
  have hj_12Q : jTheta 1 (12 * Q) (9 * Q) h9Q = -qPow (-3 * Q) * J3Q := by
    have hs := jTheta_shift h1 (3 * Q) h9Q
    rw [show 3 * Q + 9 * Q = 12 * Q by ring, show -(3 * Q) = -3 * Q by ring,
      zC_one, neg_mul, one_mul, hj_3Q] at hs; exact hs
  have hj_15Q : jTheta 1 (15 * Q) (9 * Q) h9Q = -qPow (-6 * Q) * J3Q := by
    have hs := jTheta_shift h1 (6 * Q) h9Q
    rw [show 6 * Q + 9 * Q = 15 * Q by ring, show -(6 * Q) = -6 * Q by ring,
      zC_one, neg_mul, one_mul, hj_6Q] at hs; exact hs
  have hsh_p0 : jTheta sx (A0 + 9 * Q) (9 * Q) h9Q = -zC sx * qPow (-A0) * jTheta sx A0 (9 * Q) h9Q :=
    jTheta_shift hsx A0 h9Q
  have hsh_m0 : jTheta (-sx) (A0 + 9 * Q) (9 * Q) h9Q = zC sx * qPow (-A0) * jTheta (-sx) A0 (9 * Q) h9Q := by
    have hs := jTheta_shift hnsx A0 h9Q; rw [zC_neg, neg_neg] at hs; exact hs
  have hsh_p1 : jTheta sx (A1 + 9 * Q) (9 * Q) h9Q = -zC sx * qPow (-A1) * jTheta sx A1 (9 * Q) h9Q :=
    jTheta_shift hsx A1 h9Q
  have hsh_m1 : jTheta (-sx) (A1 + 9 * Q) (9 * Q) h9Q = zC sx * qPow (-A1) * jTheta (-sx) A1 (9 * Q) h9Q := by
    have hs := jTheta_shift hnsx A1 h9Q; rw [zC_neg, neg_neg] at hs; exact hs
  have hsh_m2 : jTheta (-sx) A2 (9 * Q) h9Q = zC sx * qPow (3 * Q - 3 * ax) * jTheta (-sx) (3 * ax - 3 * Q) (9 * Q) h9Q := by
    have hs := jTheta_shift hnsx (3 * ax - 3 * Q) h9Q
    rw [show 3 * ax - 3 * Q + 9 * Q = A2 by dsimp only [A2]; ring,
      show -(3 * ax - 3 * Q) = 3 * Q - 3 * ax by ring, zC_neg, neg_neg] at hs
    exact hs
  rw [show A1 + 3 * Q = A2 by dsimp only [A1, A2]; ring, hj_3Q] at hc00
  rw [hj_6Q] at hc01
  rw [show A1 + 6 * Q = A0 + 9 * Q by dsimp only [A0, A1]; ring, hj_6Q, hsh_p0, hsh_m0] at hc10
  rw [show 3 * ax - 3 * Q + 12 * Q = A0 + 9 * Q by dsimp only [A0]; ring, hj_12Q, hsh_p0, hsh_m0] at hc12
  rw [show A0 + 12 * Q = A1 + 9 * Q by dsimp only [A0, A1]; ring, hj_12Q, hsh_p1, hsh_m1] at hc21
  rw [show 3 * ax - 3 * Q + 15 * Q = A1 + 9 * Q by dsimp only [A1]; ring, hj_15Q, hsh_p1, hsh_m1] at hc22
  have hne_s : zC sx ≠ 0 := by
    intro hc; have h0 := congrArg (· * zC sx) hc; rw [zero_mul, hsx2] at h0; exact one_ne_zero h0
  have hne_s0 : zC sx * qPow (-A0) ≠ 0 := mul_ne_zero hne_s (qPow_ne_zero _)
  have hne_s1 : zC sx * qPow (-A1) ≠ 0 := mul_ne_zero hne_s (qPow_ne_zero _)
  have hc10' : jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q *
      (jz9 * appellM hsx A1 (9 * Q) hm1 (6 * Q) h9Q - jTheta (-1) (6 * Q) (9 * Q) h9Q * M0) =
      J9Q ^ 3 * J3Q * jTheta sx A0 (9 * Q) h9Q := by
    apply mul_left_cancel₀ hne_s0; linear_combination hc10
  have hc12' : jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) (3 * ax - 3 * Q) (9 * Q) h9Q *
      (jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (12 * Q) h9Q - jTheta (-1) (12 * Q) (9 * Q) h9Q * M2) =
      -(qPow (-3 * Q) * J9Q ^ 3 * J3Q * jTheta sx A0 (9 * Q) h9Q) := by
    apply mul_left_cancel₀ hne_s0; linear_combination hc12
  have hc21' : jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q *
      (jz9 * appellM hsx A0 (9 * Q) hm1 (12 * Q) h9Q - qPow (-3 * Q) * jTheta (-1) (3 * Q) (9 * Q) h9Q * M1) =
      -(qPow (-3 * Q) * J9Q ^ 3 * J3Q * jTheta sx A1 (9 * Q) h9Q) := by
    rw [← hjz_12]; apply mul_left_cancel₀ hne_s1; linear_combination hc21
  have hc22' : jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) (3 * ax - 3 * Q) (9 * Q) h9Q *
      (jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (15 * Q) h9Q - jTheta (-1) (15 * Q) (9 * Q) h9Q * M2) =
      -(qPow (-6 * Q) * J9Q ^ 3 * J3Q * jTheta sx A1 (9 * Q) h9Q) := by
    apply mul_left_cancel₀ hne_s1; linear_combination hc22
  have hc12'' : jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q *
      (jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (12 * Q) h9Q -
        qPow (-3 * Q) * jTheta (-1) (3 * Q) (9 * Q) h9Q * M2) =
      -(zC sx * qPow (-3 * ax) * J9Q ^ 3 * J3Q * jTheta sx A0 (9 * Q) h9Q) := by
    have hq : qPow (3 * Q - 3 * ax) * qPow (-3 * Q) = qPow (-3 * ax) := by
      rw [qPow_mul_qPow]; congr 1; ring
    rw [← hjz_12, hsh_m2]
    linear_combination zC sx * qPow (3 * Q - 3 * ax) * hc12' -
      zC sx * J9Q ^ 3 * J3Q * jTheta sx A0 (9 * Q) h9Q * hq
  have hc22'' : jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q *
      (jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (15 * Q) h9Q -
        qPow (-6 * Q) * jTheta (-1) (6 * Q) (9 * Q) h9Q * M2) =
      -(zC sx * qPow (-3 * Q - 3 * ax) * J9Q ^ 3 * J3Q * jTheta sx A1 (9 * Q) h9Q) := by
    have hq : qPow (3 * Q - 3 * ax) * qPow (-6 * Q) = qPow (-3 * Q - 3 * ax) := by
      rw [qPow_mul_qPow]; congr 1; ring
    rw [← hjz_15, hsh_m2]
    linear_combination zC sx * qPow (3 * Q - 3 * ax) * hc22' -
      zC sx * J9Q ^ 3 * J3Q * jTheta sx A1 (9 * Q) h9Q * hq
  exact ⟨hc00, hc01, h02, hc10', h11, hc12'', h20, hc21', hc22''⟩

/-- **Universal `n = 3` Dissection of `appellM` at `z = -1`**:
For every `sx² = 1`, `ax : ℤ`, `Q > 0` with `¬ (Q ∣ ax)`:
$$j(-s_x q^{3a_x}; 3Q)\Bigl(j(-1; 9Q)\,M(s_x q^{a_x}, Q, -1)
  - j(-1; Q)\bigl(M(s_x q^{3Q + 3a_x}, 9Q, -1)
      - s_x q^{a_x - Q} M(s_x q^{3a_x}, 9Q, -1)
      + q^{2a_x - 3Q} M(s_x q^{3a_x - 3Q}, 9Q, -1)\bigr)\Bigr)$$
$$= 2 s_x q^{a_x - Q}\, J_{3Q}^2 J_{6Q}\, j(q^{Q - 2a_x}; 2Q).$$ -/
theorem appellM_neg_one_dissect3 {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd : ¬ (Q ∣ ax)) :
    jTheta (-sx) (3 * ax) (3 * Q) (by omega) *
      (jTheta (-1) 0 (9 * Q) (by omega) * appellM hsx ax Q (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 hQ -
        jTheta (-1) 0 Q hQ *
          (appellM hsx (3 * Q + 3 * ax) (9 * Q) (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) -
           zC sx * qPow (ax - Q) *
             appellM hsx (3 * ax) (9 * Q) (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) +
           qPow (2 * ax - 3 * Q) *
             appellM hsx (3 * ax - 3 * Q) (9 * Q) (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega))) =
    2 * zC sx * qPow (ax - Q) *
      (toLSQ (eulerProdPow ℤ (3 * Q).toNat)) ^ 2 *
      toLSQ (eulerProdPow ℤ (6 * Q).toNat) *
      jTheta 1 (Q - 2 * ax) (2 * Q) (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hnsx : (-sx) ^ 2 = 1 := by ring_nf; exact hsx
  have h2Q : 0 < 2 * Q := by omega
  have h3Q : 0 < 3 * Q := by omega
  have h9Q : 0 < 9 * Q := by omega
  have hsx2 : zC sx * zC sx = 1 := by rw [← zC_mul, ← sq, hsx, zC_one]
  have hraw := appellM_raw_dissect (n := 3) (by decide) hsx ax hQ hm1 0 (fun h _ ↦ by norm_num at h)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hraw
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hraw
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hraw
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hraw
  have hsx3 : -((-sx) ^ 3) = sx := by calc -((-sx) ^ 3) = sx ^ 2 * sx := by ring
    _ = sx := by rw [hsx, one_mul]
  have hzm2 : zSignPow (sx * -1) 2 = 1 := by simpa using zSignPow_two_mul (sx * -1) 1
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero, add_zero, zero_add,
    mul_one, sub_zero, sub_self, Int.zero_ediv, zSignPow_zero, zSignPow_one, qPow_zero, one_mul,
    neg_neg, hzm2, zC_neg, zC_one, zC_mul,
    show zSignPow 1 2 = 1 from by simpa using zSignPow_two_mul 1 1,
    show (3 : ℤ) * (3 - 1) / 2 = 3 by decide,
    show (2 : ℤ) * (2 - 1) / 2 = 1 by decide,
    show (3 : ℤ) * 3 * Q = 9 * Q by ring,
    show Q * 3 = 3 * Q by ring,
    show 3 * Q + 3 * ax - 3 * Q = 3 * ax by ring,
    show 3 * Q + 3 * ax - 3 * Q * 2 = 3 * ax - 3 * Q by ring,
    show 3 * Q + 3 * Q * 2 = 9 * Q by ring,
    show 3 * Q + 3 * Q * (1 + 1) = 9 * Q by ring,
    show 3 * Q + 3 * Q * (1 + 2) = 12 * Q by ring,
    show 3 * Q + 3 * Q * (2 + 1) = 12 * Q by ring,
    show 3 * Q + 3 * Q * (2 + 2) = 15 * Q by ring,
    show ax + Q * (0 - 1) = ax - Q by ring,
    show ax * 2 = 2 * ax by ring,
    show Q + (ax + Q * (2 - 1)) = ax + 2 * Q by ring,
    show Q + (ax + Q * (2 - 1)) * 2 = 2 * ax + 3 * Q by ring,
    hsx3] at hraw
  set A0 := 3 * ax
  set A1 := 3 * ax + 3 * Q
  set A2 := 3 * ax + 6 * Q
  have hA1_comm : 3 * Q + 3 * ax = A1 := by dsimp only [A1]; ring
  rw [hA1_comm]
  set M0 := appellM hsx A1 (9 * Q) hm1 0 h9Q
  set M1 := appellM hsx A0 (9 * Q) hm1 0 h9Q
  set M2 := appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 0 h9Q
  set jz9 := jTheta (-1) 0 (9 * Q) h9Q
  set jzQ := jTheta (-1) 0 Q hQ
  set J3Q := toLSQ (eulerProdPow ℤ (3 * Q).toNat)
  set J6Q := toLSQ (eulerProdPow ℤ (6 * Q).toNat)
  set J9Q := toLSQ (eulerProdPow ℤ (9 * Q).toNat)
  obtain ⟨hc00, hc01, h02, hc10', h11, hc12'', h20, hc21', hc22''⟩ :=
    appellM_neg_one_dissect3_hc hsx ax hQ hnd
  have hjzQ_dis : jzQ = jTheta (-1) (3 * Q) (9 * Q) h9Q + jTheta (-1) (6 * Q) (9 * Q) h9Q +
      qPow Q * jTheta (-1) (9 * Q) (9 * Q) h9Q := by
    have hd := jTheta_dissect3 hm1 0 hQ
    simp only [mul_zero, add_zero, zC_neg, zC_one, qPow_zero, neg_mul, one_mul, sub_neg_eq_add] at hd
    exact hd
  have hsp3 : J9Q ^ 3 * jTheta (-sx) (3 * ax) (3 * Q) h3Q =
      J3Q * jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q := by
    have h := jTheta_split3 hnsx (3 * ax) h3Q
    simpa only [show (3 : ℤ) * (3 * Q) = 9 * Q by ring, A0, A1, A2, J9Q, J3Q,
      show 3 * ax + 2 * (3 * Q) = 3 * ax + 6 * Q by ring] using h
  have hS6 := appellM_neg_one_dissect3_S6 hsx ax hQ
  have hJ9ne : J9Q ^ 3 ≠ 0 := pow_ne_zero 3 (toLSQ_eulerProdPow_ne_zero (9 * Q).toNat (by omega))
  apply mul_left_cancel₀ hJ9ne
  rw [← mul_assoc, hsp3]
  have hq_m1 : qPow (ax + 2 * Q) * qPow (-3 * Q) = qPow (ax - Q) := by rw [qPow_mul_qPow]; congr 1; ring
  have hq_ax : qPow (ax - Q) * qPow Q = qPow ax := by rw [qPow_mul_qPow]; congr 1; ring
  have hq_m2b : qPow (2 * ax) * qPow (-3 * Q) = qPow (2 * ax - 3 * Q) := by rw [qPow_mul_qPow]; congr 1; ring
  have hq_m2c : qPow (2 * ax + 3 * Q) * qPow (-6 * Q) = qPow (2 * ax - 3 * Q) := by rw [qPow_mul_qPow]; congr 1; ring
  have hq_m2d : qPow (2 * ax - 3 * Q) * qPow Q = qPow (2 * ax - 2 * Q) := by rw [qPow_mul_qPow]; congr 1; ring
  have hq_c12 : qPow (2 * ax) * qPow (-3 * ax) = qPow (-ax) := by rw [qPow_mul_qPow]; congr 1; ring
  have hq_c22 : qPow (2 * ax + 3 * Q) * qPow (-3 * Q - 3 * ax) = qPow (-ax) := by rw [qPow_mul_qPow]; congr 1; ring
  have hcomb_9 :
      jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q *
        (jz9 * appellM hsx ax Q hm1 0 hQ -
          jzQ * (M0 - zC sx * qPow (ax - Q) * M1 + qPow (2 * ax - 3 * Q) * M2)) =
      J9Q ^ 3 * J3Q *
        ((jTheta sx A0 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q -
          jTheta sx A2 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q) +
          zC sx * qPow (ax - Q) * (jTheta sx A2 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q +
            jTheta sx A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q) -
          zC sx * qPow (-ax) * (jTheta sx A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q +
            jTheta sx A1 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q)) := by
    have hq_2ax2Q : (ax - Q) * 2 = 2 * ax - 2 * Q := by ring
    have hq_6Q : 3 * Q + 3 * Q = 6 * Q := by ring
    have hq_3QA0 : 3 * Q + A0 = A1 := by dsimp only [A0, A1]; ring
    rw [hq_2ax2Q, hq_6Q, hq_3QA0] at hraw
    exact appellM_neg_one_dissect3_comb_alg hraw hjzQ_dis hc00 hc01 h02 hc10' h11 hc12''
      h20 hc21' hc22'' hq_m1 hq_ax hq_m2b hq_m2c hq_m2d hq_c12 hq_c22
  calc J3Q * jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q *
        (jz9 * appellM hsx ax Q hm1 0 hQ -
          jzQ * (M0 - zC sx * qPow (ax - Q) * M1 + qPow (2 * ax - 3 * Q) * M2))
      = J3Q * (jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q *
          (jz9 * appellM hsx ax Q hm1 0 hQ -
            jzQ * (M0 - zC sx * qPow (ax - Q) * M1 + qPow (2 * ax - 3 * Q) * M2))) := by ring
    _ = J3Q * (J9Q ^ 3 * J3Q *
          (2 * zC sx * qPow (ax - Q) * J6Q * jTheta 1 (Q - 2 * ax) (2 * Q) h2Q)) := by
          rw [hcomb_9, hS6]
    _ = _ := by ring

/-! ### Section 3: The Four Ultra-Clean Pure-Theta 3-Dissection Reductions -/

private lemma appellM_lsExpand3 {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    appellM hsx (3 * ax) (3 * Q) hsz (3 * az) (by omega) =
      lsExpand 3 (by decide) (appellM hsx ax Q hsz az hQ) := by
  simpa using (lsExpand_appellM 3 (by decide) hsx ax Q hsz az hQ).symm

/-- Generic extraction of the missing residue class `r` of `M(sx q^{ax}, Q, -1) / j(-1; Q)`:
if `r % 3 ∉ {0, (ax - Q) % 3, (2 * ax - 3 * Q) % 3}`, then `lsDissect3 r` kills all three
base-`9Q` Appell–Lerch sums identically! -/
lemma lsDissect3_appellM_neg_one_missing {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd : ¬ (Q ∣ ax)) (r : ℤ)
    (hr0 : ¬ (3 : ℤ) ∣ r)
    (hr1 : ¬ (3 : ℤ) ∣ (r - (ax - Q)))
    (hr2 : ¬ (3 : ℤ) ∣ (r - (2 * ax - 3 * Q)))
    (F : LSQ) (hF : jTheta (-1) 0 Q hQ * F = appellM hsx ax Q (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 hQ)
    (G : LSQ) (hG : jTheta (-1) 0 Q hQ * G = jTheta 1 (Q - 2 * ax) (2 * Q) (by omega)) :
    jTheta (-sx) ax Q hQ * jTheta (-1) 0 (3 * Q) (by omega) * lsDissect3 r F =
      2 * zC sx * toLSQ (eulerProdPow ℤ Q.toNat) ^ 2 * toLSQ (eulerProdPow ℤ (2 * Q).toNat) *
        lsDissect3 (r - (ax - Q)) G := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h3Q : 0 < 3 * Q := by omega
  have h9Q : 0 < 9 * Q := by omega
  have hdis := appellM_neg_one_dissect3 hsx ax hQ hnd
  rw [← hF, ← hG] at hdis
  have hje_ne : jTheta (-1) 0 Q hQ ≠ 0 := jTheta_ne_zero hm1 0 hQ (by omega)
  have hdiv : jTheta (-sx) (3 * ax) (3 * Q) h3Q *
      (jTheta (-1) 0 (9 * Q) h9Q * F -
        (appellM hsx (3 * Q + 3 * ax) (9 * Q) hm1 0 h9Q -
         zC sx * qPow (ax - Q) * appellM hsx (3 * ax) (9 * Q) hm1 0 h9Q +
         qPow (2 * ax - 3 * Q) * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 0 h9Q)) =
      2 * zC sx * qPow (ax - Q) * toLSQ (eulerProdPow ℤ (3 * Q).toNat) ^ 2 *
        toLSQ (eulerProdPow ℤ (6 * Q).toNat) * G := by
    apply mul_left_cancel₀ hje_ne
    linear_combination hdis
  have he_jx : jTheta (-sx) (3 * ax) (3 * Q) h3Q = lsExpand 3 (by decide) (jTheta (-sx) ax Q hQ) := by
    simpa using (lsExpand_jTheta 3 (by decide) (-sx) ax Q hQ).symm
  have he_jz : jTheta (-1) 0 (9 * Q) h9Q = lsExpand 3 (by decide) (jTheta (-1) 0 (3 * Q) h3Q) := by
    have h := (lsExpand_jTheta 3 (by decide) (-1) 0 (3 * Q) h3Q).symm
    simp only [Nat.cast_ofNat, mul_zero, show (3 : ℤ) * (3 * Q) = 9 * Q by ring] at h
    exact h
  obtain ⟨QN, hQN0, hQN⟩ : ∃ QN : ℕ, 0 < QN ∧ Q = (QN : ℤ) :=
    ⟨Q.toNat, by omega, (Int.toNat_of_nonneg (by omega)).symm⟩
  have he_J3 : toLSQ (eulerProdPow ℤ (3 * Q).toNat) = lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ Q.toNat)) := by
    subst hQN
    have h1' : (3 * (QN : ℤ)).toNat = 3 * QN := by omega
    have h2' : ((QN : ℤ)).toNat = QN := by omega
    rw [h1', h2', lsExpand_toLSQ]
    congr 1; unfold eulerProdPow
    rw [expand_qPochhammerInf (by decide) (by simp [zero_pow (by omega : QN ≠ 0)]),
      map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm]
  have he_J6 : toLSQ (eulerProdPow ℤ (6 * Q).toNat) = lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ (2 * Q).toNat)) := by
    subst hQN
    have h1' : (6 * (QN : ℤ)).toNat = 3 * (2 * QN) := by omega
    have h2' : (2 * (QN : ℤ)).toNat = 2 * QN := by omega
    rw [h1', h2', lsExpand_toLSQ]
    congr 1; unfold eulerProdPow
    rw [expand_qPochhammerInf (by decide) (by simp [zero_pow (by omega : 2 * QN ≠ 0)]),
      map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm]
  have he_M0 : appellM hsx (3 * Q + 3 * ax) (9 * Q) hm1 0 h9Q =
      lsExpand 3 (by decide) (appellM hsx (Q + ax) (3 * Q) hm1 0 h3Q) := by
    simpa [show (3 : ℤ) * (Q + ax) = 3 * Q + 3 * ax by ring,
      show (3 : ℤ) * (3 * Q) = 9 * Q by ring] using appellM_lsExpand3 hsx (Q + ax) hm1 0 h3Q
  have he_M1 : appellM hsx (3 * ax) (9 * Q) hm1 0 h9Q =
      lsExpand 3 (by decide) (appellM hsx ax (3 * Q) hm1 0 h3Q) := by
    simpa [show (3 : ℤ) * (3 * Q) = 9 * Q by ring] using appellM_lsExpand3 hsx ax hm1 0 h3Q
  have he_M2 : appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 0 h9Q =
      lsExpand 3 (by decide) (appellM hsx (ax - Q) (3 * Q) hm1 0 h3Q) := by
    simpa [show (3 : ℤ) * (ax - Q) = 3 * ax - 3 * Q by ring,
      show (3 : ℤ) * (3 * Q) = 9 * Q by ring] using appellM_lsExpand3 hsx (ax - Q) hm1 0 h3Q
  have hzC_eq : zC sx = HahnSeries.C (sx : ℚ) := (HahnSeries.C_apply (sx : ℚ)).symm
  have hL : lsDissect3 r (jTheta (-sx) (3 * ax) (3 * Q) h3Q *
      (jTheta (-1) 0 (9 * Q) h9Q * F -
        (appellM hsx (3 * Q + 3 * ax) (9 * Q) hm1 0 h9Q -
         zC sx * qPow (ax - Q) * appellM hsx (3 * ax) (9 * Q) hm1 0 h9Q +
         qPow (2 * ax - 3 * Q) * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 0 h9Q))) =
      jTheta (-sx) ax Q hQ * jTheta (-1) 0 (3 * Q) h3Q * lsDissect3 r F := by
    have hmul_s : zC sx * qPow (ax - Q) * lsExpand 3 (by decide) (appellM hsx ax (3 * Q) hm1 0 h3Q) =
        HahnSeries.C (sx : ℚ) * (qPow (ax - Q) * lsExpand 3 (by decide) (appellM hsx ax (3 * Q) hm1 0 h3Q)) := by
      rw [hzC_eq, mul_assoc]
    rw [he_jx, he_jz, he_M0, he_M1, he_M2, lsDissect3_expand3_mul,
      lsDissect3_sub, lsDissect3_expand3_mul, lsDissect3_add, lsDissect3_sub,
      lsDissect3_expand3_eq_zero hr0, hmul_s,
      lsDissect3_smul_rat, lsDissect3_qPow_mul, lsDissect3_expand3_eq_zero hr1,
      lsDissect3_qPow_mul, lsDissect3_expand3_eq_zero hr2]
    ring
  have hR : lsDissect3 r (2 * zC sx * qPow (ax - Q) * toLSQ (eulerProdPow ℤ (3 * Q).toNat) ^ 2 *
        toLSQ (eulerProdPow ℤ (6 * Q).toNat) * G) =
      2 * zC sx * toLSQ (eulerProdPow ℤ Q.toNat) ^ 2 * toLSQ (eulerProdPow ℤ (2 * Q).toNat) *
        lsDissect3 (r - (ax - Q)) G := by
    rw [he_J3, he_J6]
    have hC2s : HahnSeries.C (2 * sx : ℚ) = (2 : LSQ) * zC sx := by
      rw [map_mul, show (HahnSeries.C (2 : ℚ) : LSQ) = 2 by simp, hzC_eq]
    have hrew : 2 * zC sx * qPow (ax - Q) * (lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ Q.toNat))) ^ 2 *
          lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ (2 * Q).toNat)) * G =
        HahnSeries.C (2 * sx : ℚ) *
          (lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ Q.toNat) ^ 2 * toLSQ (eulerProdPow ℤ (2 * Q).toNat)) *
            (qPow (ax - Q) * G)) := by
      rw [hC2s, map_mul, map_pow]; ring
    rw [hrew, lsDissect3_smul_rat, lsDissect3_expand3_mul, lsDissect3_qPow_mul, hC2s]; ring
  have hd := congrArg (lsDissect3 r) hdiv
  rw [hL, hR] at hd
  exact hd

private lemma two_mul_C_half : (2 : LSQ) * HahnSeries.C (1 / 2 : ℚ) = 1 := by
  have h2 : (2 : LSQ) = HahnSeries.C (2 : ℚ) := by simp
  rw [h2, ← map_mul]
  norm_num

/-- **Pure-theta 3-dissection reduction for `X₁₀`** (`LN_p009_mt10_04`). -/
theorem lsDissect3_X10_eq_theta (A_X G_X : LSQ)
    (hA : jTheta 1 4 10 (by omega) ^ 2 * A_X =
      -(qPow 1 * toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) * jTheta 1 2 10 (by omega)))
    (hG : jTheta (-1) 0 5 (by omega) * G_X = jTheta 1 1 10 (by omega)) :
    jTheta 1 2 5 (by omega) * jTheta (-1) 0 15 (by omega) * lsDissect3 2 (toLSQ (X10 ℤ)) =
      jTheta 1 2 5 (by omega) * jTheta (-1) 0 15 (by omega) * lsDissect3 2 A_X -
        4 * qPow (-1) * toLSQ (eulerProdPow ℤ 5) ^ 2 * toLSQ (eulerProdPow ℤ 10) *
          lsDissect3 2 G_X := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hX := X10_appellM_neg_one_base5
  have hF : jTheta (-1) 0 5 (by omega) * ((toLSQ (X10 ℤ) - A_X) * HahnSeries.C (1 / 2 : ℚ)) =
      appellM hm1 2 5 hm1 0 (by omega) := by
    have hne : jTheta 1 4 10 (by omega) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (jTheta_ne_zero (by norm_num) 4 (by omega) (by omega))
    apply mul_left_cancel₀ hne
    have hsub : jTheta (-1) 0 5 (by omega) * jTheta 1 4 10 (by omega) ^ 2 * (toLSQ (X10 ℤ) - A_X) =
        2 * jTheta 1 4 10 (by omega) ^ 2 * appellM hm1 2 5 hm1 0 (by omega) := by
      linear_combination hX - jTheta (-1) 0 5 (by omega) * hA
    calc jTheta 1 4 10 (by omega) ^ 2 *
          (jTheta (-1) 0 5 (by omega) * ((toLSQ (X10 ℤ) - A_X) * HahnSeries.C (1 / 2 : ℚ)))
        = (jTheta (-1) 0 5 (by omega) * jTheta 1 4 10 (by omega) ^ 2 * (toLSQ (X10 ℤ) - A_X)) *
            HahnSeries.C (1 / 2 : ℚ) := by ring
      _ = jTheta 1 4 10 (by omega) ^ 2 * appellM hm1 2 5 hm1 0 (by omega) *
            (2 * HahnSeries.C (1 / 2 : ℚ)) := by rw [hsub]; ring
      _ = _ := by rw [two_mul_C_half]; ring
  have hm := lsDissect3_appellM_neg_one_missing hm1 2 (Q := 5) (by omega) (by omega) 2
    (by omega) (by omega) (by omega) _ hF G_X (by simpa using hG)
  have hG5 : lsDissect3 (2 - (2 - 5)) G_X = qPow (-1) * lsDissect3 2 G_X := by
    rw [show (2 : ℤ) - (2 - 5) = 2 + 3 * 1 by norm_num, lsDissect3_shift]
  have hLHS_s : lsDissect3 2 ((toLSQ (X10 ℤ) - A_X) * HahnSeries.C (1 / 2 : ℚ)) =
      HahnSeries.C (1 / 2 : ℚ) * (lsDissect3 2 (toLSQ (X10 ℤ)) - lsDissect3 2 A_X) := by
    rw [mul_comm, lsDissect3_smul_rat, lsDissect3_sub]
  simp only [neg_neg, show (3 : ℤ) * 5 = 15 by norm_num, show (5 : ℤ).toNat = 5 by decide,
    show (2 * (5 : ℤ)).toNat = 10 by decide, zC_neg, zC_one] at hm
  rw [hG5, hLHS_s] at hm
  linear_combination 2 * hm -
    jTheta 1 2 5 (by omega) * jTheta (-1) 0 15 (by omega) * (lsDissect3 2 (toLSQ (X10 ℤ)) - lsDissect3 2 A_X) * two_mul_C_half

/-- **Pure-theta 3-dissection reduction for `χ₁₀`** (`LN_p009_mt10_03_corrected`). -/
theorem lsDissect3_chi10_eq_theta (A_chi G_chi : LSQ)
    (hA : jTheta 1 2 10 (by omega) ^ 2 * A_chi =
      -(toLSQ (eulerProdPow ℤ 5) * toLSQ (eulerProdPow ℤ 10) * jTheta 1 4 10 (by omega)))
    (hG : jTheta (-1) 0 5 (by omega) * G_chi = jTheta 1 3 10 (by omega)) :
    jTheta 1 1 5 (by omega) * jTheta (-1) 0 15 (by omega) * lsDissect3 1 (toLSQ (chi10 ℤ)) =
      jTheta 1 1 5 (by omega) * jTheta (-1) 0 15 (by omega) * lsDissect3 1 A_chi -
        4 * qPow (-1) * toLSQ (eulerProdPow ℤ 5) ^ 2 * toLSQ (eulerProdPow ℤ 10) *
          lsDissect3 2 G_chi := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hC := chi10_appellM_neg_one_base5
  have hF : jTheta (-1) 0 5 (by omega) * ((toLSQ (chi10 ℤ) - A_chi) * HahnSeries.C (1 / 2 : ℚ)) =
      appellM hm1 1 5 hm1 0 (by omega) := by
    have hne : jTheta 1 2 10 (by omega) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (jTheta_ne_zero (by norm_num) 2 (by omega) (by omega))
    apply mul_left_cancel₀ hne
    have hsub : jTheta (-1) 0 5 (by omega) * jTheta 1 2 10 (by omega) ^ 2 * (toLSQ (chi10 ℤ) - A_chi) =
        2 * jTheta 1 2 10 (by omega) ^ 2 * appellM hm1 1 5 hm1 0 (by omega) := by
      linear_combination hC - jTheta (-1) 0 5 (by omega) * hA
    calc jTheta 1 2 10 (by omega) ^ 2 *
          (jTheta (-1) 0 5 (by omega) * ((toLSQ (chi10 ℤ) - A_chi) * HahnSeries.C (1 / 2 : ℚ)))
        = (jTheta (-1) 0 5 (by omega) * jTheta 1 2 10 (by omega) ^ 2 * (toLSQ (chi10 ℤ) - A_chi)) *
            HahnSeries.C (1 / 2 : ℚ) := by ring
      _ = jTheta 1 2 10 (by omega) ^ 2 * appellM hm1 1 5 hm1 0 (by omega) *
            (2 * HahnSeries.C (1 / 2 : ℚ)) := by rw [hsub]; ring
      _ = _ := by rw [two_mul_C_half]; ring
  have hm := lsDissect3_appellM_neg_one_missing hm1 1 (Q := 5) (by omega) (by omega) 1
    (by omega) (by omega) (by omega) _ hF G_chi (by simpa using hG)
  have hG5 : lsDissect3 (1 - (1 - 5)) G_chi = qPow (-1) * lsDissect3 2 G_chi := by
    rw [show (1 : ℤ) - (1 - 5) = 2 + 3 * 1 by norm_num, lsDissect3_shift]
  have hLHS_s : lsDissect3 1 ((toLSQ (chi10 ℤ) - A_chi) * HahnSeries.C (1 / 2 : ℚ)) =
      HahnSeries.C (1 / 2 : ℚ) * (lsDissect3 1 (toLSQ (chi10 ℤ)) - lsDissect3 1 A_chi) := by
    rw [mul_comm, lsDissect3_smul_rat, lsDissect3_sub]
  simp only [neg_neg, show (3 : ℤ) * 5 = 15 by norm_num, show (5 : ℤ).toNat = 5 by decide,
    show (2 * (5 : ℤ)).toNat = 10 by decide, zC_neg, zC_one] at hm
  rw [hG5, hLHS_s] at hm
  linear_combination 2 * hm -
    jTheta 1 1 5 (by omega) * jTheta (-1) 0 15 (by omega) * (lsDissect3 1 (toLSQ (chi10 ℤ)) - lsDissect3 1 A_chi) * two_mul_C_half

/-- **Pure-theta 3-dissection reduction for `ψ₁₀`** (`LN_p009_mt10_01`). -/
theorem lsDissect3_psi10_eq_theta (T_psi G_psi : LSQ)
    (hT : jTheta (-1) 0 10 (by omega) * jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * T_psi =
      jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) *
        jTheta 1 2 5 (by omega) * jTheta 1 1 10 (by omega))
    (hG : jTheta (-1) 0 10 (by omega) * G_psi = jTheta 1 4 20 (by omega)) :
    jTheta (-1) 3 10 (by omega) * jTheta (-1) 0 30 (by omega) * lsDissect3 1 (toLSQ (psi10 ℤ)) =
      jTheta (-1) 3 10 (by omega) * jTheta (-1) 0 30 (by omega) * lsDissect3 1 T_psi -
        4 * qPow (-2) * toLSQ (eulerProdPow ℤ 10) ^ 2 * toLSQ (eulerProdPow ℤ 20) *
          lsDissect3 2 G_psi := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hP := psi10_appellM_neg_one
  have hF : jTheta (-1) 0 10 (by omega) * ((T_psi - toLSQ (psi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ)) =
      appellM h1 3 10 hm1 0 (by omega) := by
    have hne : jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) ≠ 0 :=
      mul_ne_zero (jTheta_ne_zero hm1 2 (by omega) (by omega))
        (jTheta_ne_zero h1 1 (by omega) (by omega))
    apply mul_left_cancel₀ hne
    have hsub : jTheta (-1) 0 10 (by omega) * (jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega)) *
        (T_psi - toLSQ (psi10 ℤ)) =
        2 * (jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega)) * appellM h1 3 10 hm1 0 (by omega) := by
      linear_combination hT - hP
    calc (jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega)) *
          (jTheta (-1) 0 10 (by omega) * ((T_psi - toLSQ (psi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ)))
        = (jTheta (-1) 0 10 (by omega) * (jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega)) *
            (T_psi - toLSQ (psi10 ℤ))) * HahnSeries.C (1 / 2 : ℚ) := by ring
      _ = (jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega)) * appellM h1 3 10 hm1 0 (by omega) *
            (2 * HahnSeries.C (1 / 2 : ℚ)) := by rw [hsub]; ring
      _ = _ := by rw [two_mul_C_half]; ring
  have hm := lsDissect3_appellM_neg_one_missing h1 3 (Q := 10) (by omega) (by omega) 1
    (by omega) (by omega) (by omega) _ hF G_psi (by simpa using hG)
  have hG8 : lsDissect3 (1 - (3 - 10)) G_psi = qPow (-2) * lsDissect3 2 G_psi := by
    rw [show (1 : ℤ) - (3 - 10) = 2 + 3 * 2 by norm_num, lsDissect3_shift]
  have hLHS_s : lsDissect3 1 ((T_psi - toLSQ (psi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ)) =
      HahnSeries.C (1 / 2 : ℚ) * (lsDissect3 1 T_psi - lsDissect3 1 (toLSQ (psi10 ℤ))) := by
    rw [mul_comm, lsDissect3_smul_rat, lsDissect3_sub]
  simp only [show (3 : ℤ) * 10 = 30 by norm_num, show (10 : ℤ).toNat = 10 by decide,
    show (2 * (10 : ℤ)).toNat = 20 by decide, zC_one] at hm
  rw [hG8, hLHS_s] at hm
  linear_combination -2 * hm +
    jTheta (-1) 3 10 (by omega) * jTheta (-1) 0 30 (by omega) * (lsDissect3 1 T_psi - lsDissect3 1 (toLSQ (psi10 ℤ))) * two_mul_C_half

/-- **Pure-theta 3-dissection reduction for `φ₁₀`** (`LN_p009_mt10_02`). -/
theorem lsDissect3_phi10_eq_theta (T_phi G_phi : LSQ)
    (hT : jTheta (-1) 0 10 (by omega) * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * T_phi =
      qPow (-1) * jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) *
        jTheta 1 1 5 (by omega) * jTheta 1 3 10 (by omega))
    (hG : jTheta (-1) 0 10 (by omega) * G_phi = jTheta 1 8 20 (by omega)) :
    jTheta (-1) 1 10 (by omega) * jTheta (-1) 0 30 (by omega) * lsDissect3 0 (toLSQ (phi10 ℤ)) =
      jTheta (-1) 1 10 (by omega) * jTheta (-1) 0 30 (by omega) * lsDissect3 0 T_phi -
        4 * qPow (-3) * toLSQ (eulerProdPow ℤ 10) ^ 2 * toLSQ (eulerProdPow ℤ 20) *
          lsDissect3 1 G_phi := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hP := phi10_appellM_neg_one
  have hF : jTheta (-1) 0 10 (by omega) * (qPow 1 * (T_phi - toLSQ (phi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ)) =
      appellM h1 1 10 hm1 0 (by omega) := by
    have hne : jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) ≠ 0 :=
      mul_ne_zero (jTheta_ne_zero hm1 1 (by omega) (by omega))
        (jTheta_ne_zero h1 1 (by omega) (by omega))
    apply mul_left_cancel₀ hne
    have hq1 : qPow 1 * qPow (-1) = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
    have hsub : jTheta (-1) 0 10 (by omega) * (jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega)) *
        (qPow 1 * (T_phi - toLSQ (phi10 ℤ))) =
        2 * (jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega)) * appellM h1 1 10 hm1 0 (by omega) := by
      linear_combination qPow 1 * (hT - hP) +
        2 * (jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega)) * appellM h1 1 10 hm1 0 (by omega) * hq1
    calc (jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega)) *
          (jTheta (-1) 0 10 (by omega) * (qPow 1 * (T_phi - toLSQ (phi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ)))
        = (jTheta (-1) 0 10 (by omega) * (jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega)) *
            (qPow 1 * (T_phi - toLSQ (phi10 ℤ)))) * HahnSeries.C (1 / 2 : ℚ) := by ring
      _ = (jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega)) * appellM h1 1 10 hm1 0 (by omega) *
            (2 * HahnSeries.C (1 / 2 : ℚ)) := by rw [hsub]; ring
      _ = _ := by rw [two_mul_C_half]; ring
  have hm := lsDissect3_appellM_neg_one_missing h1 1 (Q := 10) (by omega) (by omega) 1
    (by omega) (by omega) (by omega) _ hF G_phi (by simpa using hG)
  have hG10 : lsDissect3 (1 - (1 - 10)) G_phi = qPow (-3) * lsDissect3 1 G_phi := by
    rw [show (1 : ℤ) - (1 - 10) = 1 + 3 * 3 by norm_num, lsDissect3_shift]
  have hLHS_s : lsDissect3 1 (qPow 1 * (T_phi - toLSQ (phi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ)) =
      HahnSeries.C (1 / 2 : ℚ) * (lsDissect3 0 T_phi - lsDissect3 0 (toLSQ (phi10 ℤ))) := by
    rw [show qPow 1 * (T_phi - toLSQ (phi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ) =
        HahnSeries.C (1 / 2 : ℚ) * (qPow 1 * (T_phi - toLSQ (phi10 ℤ))) by ring,
      lsDissect3_smul_rat, lsDissect3_qPow_mul, show (1 : ℤ) - 1 = 0 by norm_num, lsDissect3_sub]
  simp only [show (3 : ℤ) * 10 = 30 by norm_num, show (10 : ℤ).toNat = 10 by decide,
    show (2 * (10 : ℤ)).toNat = 20 by decide, zC_one] at hm
  rw [hG10, hLHS_s] at hm
  linear_combination -2 * hm +
    jTheta (-1) 1 10 (by omega) * jTheta (-1) 0 30 (by omega) * (lsDissect3 0 T_phi - lsDissect3 0 (toLSQ (phi10 ℤ))) * two_mul_C_half

end LostNotebook.MockTheta.TenthOrder
