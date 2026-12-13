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
  rw [jTheta_sub_eq hm1 3 2 5 h5 (by omega), jTheta_sub_eq h1 3 2 5 h5 (by omega)] at hc1
  rw [jTheta_sub_eq h1 4 1 5 h5 (by omega), jTheta_sub_eq hm1 4 1 5 h5 (by omega),
    show jTheta 1 6 5 h5 = -qPow (-1) * jTheta 1 1 5 h5 by simpa [zC_one] using jTheta_shift h1 1 h5,
    show jTheta (-1) 6 5 h5 = qPow (-1) * jTheta (-1) 1 5 h5 by simpa [zC_neg, zC_one] using jTheta_shift hm1 1 h5] at hc4
  have hsub := jTheta_sign_sub h1 h1 1 2 h5; norm_num at hsub
  rw [jTheta_sub_eq h1 8 2 10 h10 (by omega)] at hsub
  have hneg2 : toLSQ (eulerProdPow ℤ 10) * jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 =
      toLSQ (eulerProdPow ℤ 5) ^ 2 * jTheta 1 4 10 h10 := by
    simpa [show (2 : ℤ) * 2 = 4 by norm_num, show (2 : ℤ) * 5 = 10 by norm_num] using jTheta_neg_mul h1 2 h5
  have hsp1 := jTheta_split2 h1 1 h5; norm_num at hsp1
  rw [jTheta_sub_eq h1 6 4 10 h10 (by omega)] at hsp1
  have hje := jTheta_neg_one_zero_mul_euler 5 (by decide); norm_num at hje
  have hq1 : qPow 1 * qPow (-1) = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
  have hc4' : jTheta (-1) 1 5 h5 * jTheta 1 2 5 h5 *
      (jTheta (-1) 0 5 h5 * appellM hm1 2 5 h1 4 h5 - jTheta 1 1 5 h5 * appellM hm1 2 5 hm1 0 h5) =
      toLSQ (eulerProdPow ℤ 5) ^ 3 * jTheta (-1) 1 5 h5 * jTheta 1 1 5 h5 := by
    linear_combination qPow 1 * hc4 -
      jTheta (-1) 1 5 h5 * jTheta 1 2 5 h5 *
        (jTheta (-1) 0 5 h5 * appellM hm1 2 5 h1 4 h5 - jTheta 1 1 5 h5 * appellM hm1 2 5 hm1 0 h5) * hq1 +
      toLSQ (eulerProdPow ℤ 5) ^ 3 * jTheta (-1) 1 5 h5 * jTheta 1 1 5 h5 * hq1
  have hcomb2 : jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 2 5 h5 *
      (jTheta (-1) 0 5 h5 * (jTheta 1 1 5 h5 * toLSQ (X10 ℤ)) - 2 * jTheta 1 1 5 h5 * appellM hm1 2 5 hm1 0 h5) =
      -(toLSQ (eulerProdPow ℤ 5) ^ 3 * jTheta (-1) 1 5 h5 * (2 * qPow 1 * jTheta 1 1 10 h10 * jTheta 1 2 10 h10)) := by
    rw [X10_eq_appellM_14, ← hsub]
    linear_combination jTheta (-1) 1 5 h5 * hc1 + jTheta (-1) 2 5 h5 * hc4'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 4 (toLSQ_eulerProdPow_ne_zero 5 (by decide)))
    (jTheta_ne_zero h1 1 h5 (by omega))) (jTheta_ne_zero hm1 1 h5 (by omega)))
    (jTheta_ne_zero h1 2 h5 (by omega))) (jTheta_ne_zero hm1 2 h5 (by omega)))
  apply mul_left_cancel₀ (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 10 (by decide)))
  set J5 := toLSQ (eulerProdPow ℤ 5); set J10 := toLSQ (eulerProdPow ℤ 10)
  calc _ = (J5 ^ 2 * jTheta 1 4 10 h10) ^ 2 * J10 ^ 2 *
          (jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 2 5 h5 *
            (jTheta (-1) 0 5 h5 * (jTheta 1 1 5 h5 * toLSQ (X10 ℤ)))) := by ring
    _ = (J5 ^ 2 * jTheta 1 4 10 h10) ^ 2 * J10 ^ 2 *
          (jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 2 5 h5 *
            (2 * jTheta 1 1 5 h5 * appellM hm1 2 5 hm1 0 h5) -
            J5 ^ 3 * jTheta (-1) 1 5 h5 * (2 * qPow 1 * jTheta 1 1 10 h10 * jTheta 1 2 10 h10)) := by
          congr 1; linear_combination hcomb2
    _ = J10 ^ 2 * (J5 ^ 4 * jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 * jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 *
            (2 * jTheta 1 4 10 h10 ^ 2 * appellM hm1 2 5 hm1 0 h5)) -
          qPow 1 * (2 * J10 ^ 2) * J5 ^ 4 * jTheta (-1) 1 5 h5 * jTheta 1 2 10 h10 *
            (J5 ^ 2 * jTheta 1 4 10 h10) * (J5 * jTheta 1 1 10 h10 * jTheta 1 4 10 h10) := by ring
    _ = _ := by rw [← hje, ← hneg2, ← hsp1]; ring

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
  rw [jTheta_sub_eq h1 3 2 5 h5 (by omega), jTheta_sub_eq hm1 3 2 5 h5 (by omega)] at hc2 hc3
  rw [jTheta_sub_eq h1 4 1 5 h5 (by omega), jTheta_sub_eq hm1 4 1 5 h5 (by omega)] at hc3
  have hadd := jTheta_sign_add h1 h1 1 2 h5; norm_num at hadd
  rw [jTheta_sub_eq h1 6 4 10 h10 (by omega)] at hadd
  have hneg1 : toLSQ (eulerProdPow ℤ 10) * jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 =
      toLSQ (eulerProdPow ℤ 5) ^ 2 * jTheta 1 2 10 h10 := by
    simpa [show (2 : ℤ) * 1 = 2 by norm_num, show (2 : ℤ) * 5 = 10 by norm_num] using jTheta_neg_mul h1 1 h5
  have hsp2 := jTheta_split2 h1 2 h5; norm_num at hsp2
  rw [jTheta_sub_eq h1 7 3 10 h10 (by omega)] at hsp2
  have hje := jTheta_neg_one_zero_mul_euler 5 (by decide); norm_num at hje
  have hcomb : jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 1 5 h5 *
      (jTheta (-1) 0 5 h5 * (jTheta 1 2 5 h5 * toLSQ (chi10 ℤ)) - 2 * jTheta 1 2 5 h5 * appellM hm1 1 5 hm1 0 h5) =
      -(toLSQ (eulerProdPow ℤ 5) ^ 3 * jTheta (-1) 2 5 h5 * (2 * jTheta 1 3 10 h10 * jTheta 1 4 10 h10)) := by
    rw [chi10_eq_appellM_23, ← hadd]
    linear_combination jTheta (-1) 1 5 h5 * hc2 + jTheta (-1) 2 5 h5 * hc3
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 4 (toLSQ_eulerProdPow_ne_zero 5 (by decide)))
    (jTheta_ne_zero h1 2 h5 (by omega))) (jTheta_ne_zero hm1 2 h5 (by omega)))
    (jTheta_ne_zero h1 1 h5 (by omega))) (jTheta_ne_zero hm1 1 h5 (by omega)))
  apply mul_left_cancel₀ (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 10 (by decide)))
  set J5 := toLSQ (eulerProdPow ℤ 5); set J10 := toLSQ (eulerProdPow ℤ 10)
  calc _ = (J5 ^ 2 * jTheta 1 2 10 h10) ^ 2 * J10 ^ 2 *
          (jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 1 5 h5 *
            (jTheta (-1) 0 5 h5 * (jTheta 1 2 5 h5 * toLSQ (chi10 ℤ)))) := by ring
    _ = (J5 ^ 2 * jTheta 1 2 10 h10) ^ 2 * J10 ^ 2 *
          (jTheta (-1) 1 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 1 5 h5 *
            (2 * jTheta 1 2 5 h5 * appellM hm1 1 5 hm1 0 h5) -
            J5 ^ 3 * jTheta (-1) 2 5 h5 * (2 * jTheta 1 3 10 h10 * jTheta 1 4 10 h10)) := by
          congr 1; linear_combination hcomb
    _ = J10 ^ 2 * (J5 ^ 4 * jTheta 1 2 5 h5 * jTheta (-1) 2 5 h5 * jTheta 1 1 5 h5 * jTheta (-1) 1 5 h5 *
            (2 * jTheta 1 2 10 h10 ^ 2 * appellM hm1 1 5 hm1 0 h5)) -
          (2 * J10 ^ 2) * J5 ^ 4 * jTheta (-1) 2 5 h5 * jTheta 1 4 10 h10 *
            (J5 ^ 2 * jTheta 1 2 10 h10) * (J5 * jTheta 1 2 10 h10 * jTheta 1 3 10 h10) := by ring
    _ = _ := by rw [← hje, ← hneg1, ← hsp2]; ring

/-! ### Section 2: Universal `n = 3` Dissection of `M(s_x q^{a_x}, Q, -1)` -/

private lemma jTheta_euler_mul {k Q : ℤ} (hk : 0 < k) (hQ : 0 < Q) :
    jTheta 1 (k * Q) (3 * k * Q) (by nlinarith) = toLSQ (eulerProdPow ℤ (k * Q).toNat) := by
  have hkQ : 0 < k * Q := mul_pos hk hQ
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧ k * Q = (m : ℤ) :=
    ⟨(k * Q).toNat, by omega, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hQ3 : 3 * k * Q = 3 * (m : ℤ) := by rw [mul_assoc, hm]
  simp only [hm, hQ3, Int.toNat_natCast]
  exact jTheta_euler hm0

private lemma appellM_neg_one_dissect3_S6 {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    let h2Q : 0 < 2 * Q := by omega
    let h9Q : 0 < 9 * Q := by omega
    let A0 := 3 * ax; let A1 := 3 * ax + 3 * Q; let A2 := 3 * ax + 6 * Q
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
    simpa [show (3 : ℤ) * 6 * Q = 18 * Q by ring] using jTheta_euler_mul (k := 6) (by decide) hQ
  have hPair1 : jTheta sx A0 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q -
      jTheta sx A2 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q =
      -(2 * zC sx * qPow (3 * ax) * J6Q * jTheta 1 (3 * Q - 6 * ax) (18 * Q) h18Q) := by
    have hs := jTheta_sign_sub hsx hsx A2 A0 h9Q
    simp only [show sx * sx = 1 by rw [← sq, hsx], show 2 * (9 * Q) = 18 * Q by ring,
      show A0 - A2 = -(6 * Q) by dsimp only [A0, A2]; ring,
      show 9 * Q + A2 + A0 = 15 * Q + 6 * ax by dsimp only [A0, A2]; ring] at hs
    have hjn : jTheta 1 (-(6 * Q)) (18 * Q) h18Q = -qPow (-6 * Q) * J6Q := by
      have hn := jTheta_neg h1 (6 * Q) h18Q; rw [show -(6 * Q) = -6 * Q by ring] at hn ⊢
      rw [zC_one, hj_6Q18] at hn; linear_combination hn
    rw [hjn, jTheta_sub_eq h1 (15 * Q + 6 * ax) (3 * Q - 6 * ax) (18 * Q) h18Q (by ring)] at hs
    have hq : qPow A2 * qPow (-6 * Q) = qPow (3 * ax) := by rw [qPow_mul_qPow]; congr 1; dsimp only [A2]; ring
    linear_combination hs - 2 * zC sx * J6Q * jTheta 1 (3 * Q - 6 * ax) (18 * Q) h18Q * hq
  have hPair2 : jTheta sx A2 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q +
      jTheta sx A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q =
      2 * J6Q * jTheta 1 (9 * Q - 6 * ax) (18 * Q) h18Q := by
    have hs := jTheta_sign_add hsx hsx A1 A2 h9Q
    simp only [show sx * sx = 1 by rw [← sq, hsx], show 2 * (9 * Q) = 18 * Q by ring,
      show A1 + A2 = 9 * Q + 6 * ax by dsimp only [A1, A2]; ring,
      show 9 * Q + A2 - A1 = 12 * Q by dsimp only [A1, A2]; ring] at hs
    rw [jTheta_sub_eq h1 (12 * Q) (6 * Q) (18 * Q) h18Q (by ring), hj_6Q18,
      jTheta_sub_eq h1 (9 * Q + 6 * ax) (9 * Q - 6 * ax) (18 * Q) h18Q (by ring)] at hs
    linear_combination hs
  have hPair3 : jTheta sx A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q +
      jTheta sx A1 (9 * Q) h9Q * jTheta (-sx) A0 (9 * Q) h9Q =
      2 * J6Q * jTheta 1 (15 * Q - 6 * ax) (18 * Q) h18Q := by
    have hs := jTheta_sign_add hsx hsx A1 A0 h9Q
    simp only [show sx * sx = 1 by rw [← sq, hsx], show 2 * (9 * Q) = 18 * Q by ring,
      show A1 + A0 = 3 * Q + 6 * ax by dsimp only [A0, A1]; ring,
      show 9 * Q + A0 - A1 = 6 * Q by dsimp only [A0, A1]; ring, hj_6Q18] at hs
    rw [jTheta_sub_eq h1 (3 * Q + 6 * ax) (15 * Q - 6 * ax) (18 * Q) h18Q (by ring)] at hs
    linear_combination hs
  rw [hPair1, hPair2, hPair3]
  have hd := jTheta_dissect3 h1 (Q - 2 * ax) h2Q
  simp only [zC_one, one_mul, show 9 * (2 * Q) = 18 * Q by ring,
    show 3 * (2 * Q) + 3 * (Q - 2 * ax) = 9 * Q - 6 * ax by ring,
    show 6 * (2 * Q) + 3 * (Q - 2 * ax) = 15 * Q - 6 * ax by ring,
    show 18 * Q + 3 * (Q - 2 * ax) = (3 * Q - 6 * ax) + 18 * Q by ring,
    show 2 * Q + 2 * (Q - 2 * ax) = 4 * Q - 4 * ax by ring] at hd
  rw [show jTheta 1 ((3 * Q - 6 * ax) + 18 * Q) (18 * Q) h18Q = -qPow (-(3 * Q - 6 * ax)) * jTheta 1 (3 * Q - 6 * ax) (18 * Q) h18Q by
    simpa [zC_one] using jTheta_shift h1 (3 * Q - 6 * ax) h18Q] at hd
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
    (hq_m1 : q_axp2Q * q_m3Q = q_axmQ) (hq_ax : q_axmQ * q_Q = q_ax)
    (hq_m2b : q_2ax * q_m3Q = q_2axm3Q) (hq_m2c : q_2axp3Q * q_m6Q = q_2axm3Q)
    (hq_m2d : q_2axm3Q * q_Q = q_2axm2Q) (hq_c12 : q_2ax * q_m3ax = q_max)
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
    let A0 := 3 * ax; let A1 := 3 * ax + 3 * Q; let A2 := 3 * ax + 6 * Q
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
  have hnd_9 : ∀ m : ℤ, ¬ (9 * Q ∣ (3 * ax + 3 * Q * m)) := fun m ⟨k, hk⟩ ↦ hnd ⟨3 * k - m, by linarith⟩
  have hcz : ∀ (m k : ℤ),
      jTheta (-sx) (3 * ax + 3 * Q * (m + k)) (9 * Q) h9Q * jTheta (-sx) (3 * ax + 3 * Q * m) (9 * Q) h9Q *
        (jz9 * appellM hsx (3 * ax + 3 * Q * m) (9 * Q) hm1 (3 * Q * k) h9Q -
          jTheta (-1) (3 * Q * k) (9 * Q) h9Q * appellM hsx (3 * ax + 3 * Q * m) (9 * Q) hm1 0 h9Q) =
      -(J9Q ^ 3 * jTheta 1 (3 * Q * k) (9 * Q) h9Q * jTheta sx (3 * ax + 3 * Q * (m + k)) (9 * Q) h9Q) := by
    intro m k
    have h := appellM_change_z hsx (3 * ax + 3 * Q * m) hm1 hm1 (3 * Q * k) 0 h9Q (hnd_9 m)
      (fun ⟨_, hd⟩ ↦ hnd_9 (m + k) (by simpa [show 3 * ax + 3 * Q * (m + k) = 3 * ax + 3 * Q * m + 3 * Q * k by ring] using hd))
      (fun ⟨_, hd⟩ ↦ hnd_9 m (by simpa using hd))
    simp only [mul_neg, mul_one, neg_neg, sub_zero, add_zero, zC_neg, zC_one, qPow_zero, neg_mul, one_mul,
      show 3 * ax + 3 * Q * m + 3 * Q * k = 3 * ax + 3 * Q * (m + k) by ring] at h
    exact h
  have hcz9 : ∀ m : ℤ, jz9 * appellM hsx (3 * ax + 3 * Q * m) (9 * Q) hm1 (9 * Q) h9Q =
      jTheta (-1) (9 * Q) (9 * Q) h9Q * appellM hsx (3 * ax + 3 * Q * m) (9 * Q) hm1 0 h9Q := by
    intro m
    have h := hcz m 3
    rw [show 3 * Q * 3 = 9 * Q by ring, show jTheta 1 (9 * Q) (9 * Q) h9Q = 0 by
      simpa [jTheta_zero_one] using jTheta_shift h1 0 h9Q, mul_zero, zero_mul, neg_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero
      (jTheta_ne_zero hnsx _ h9Q (fun ⟨_, hd⟩ ↦ hnd_9 (m + 3) hd))
      (jTheta_ne_zero hnsx _ h9Q (fun ⟨_, hd⟩ ↦ hnd_9 m hd))))
  have hj_3Q : jTheta 1 (3 * Q) (9 * Q) h9Q = J3Q := by
    simpa [show (3 : ℤ) * 3 * Q = 9 * Q by ring] using jTheta_euler_mul (k := 3) (by decide) hQ
  have hj_6Q : jTheta 1 (6 * Q) (9 * Q) h9Q = J3Q := by
    rw [← hj_3Q]; exact jTheta_sub_eq h1 (6 * Q) (3 * Q) (9 * Q) h9Q (by ring)
  have hj_12Q : jTheta 1 (12 * Q) (9 * Q) h9Q = -qPow (-3 * Q) * J3Q := by
    have h := jTheta_shift h1 (3 * Q) h9Q
    rw [show 3 * Q + 9 * Q = 12 * Q by ring, ← neg_mul, zC_one, hj_3Q] at h; linear_combination h
  have hj_15Q : jTheta 1 (15 * Q) (9 * Q) h9Q = -qPow (-6 * Q) * J3Q := by
    have h := jTheta_shift h1 (6 * Q) h9Q
    rw [show 6 * Q + 9 * Q = 15 * Q by ring, ← neg_mul, zC_one, hj_6Q] at h; linear_combination h
  have hjz_12 : jTheta (-1) (12 * Q) (9 * Q) h9Q = qPow (-3 * Q) * jTheta (-1) (3 * Q) (9 * Q) h9Q := by
    have h := jTheta_shift hm1 (3 * Q) h9Q
    rw [show 3 * Q + 9 * Q = 12 * Q by ring, ← neg_mul, zC_neg, zC_one] at h; linear_combination h
  have hjz_15 : jTheta (-1) (15 * Q) (9 * Q) h9Q = qPow (-6 * Q) * jTheta (-1) (6 * Q) (9 * Q) h9Q := by
    have h := jTheta_shift hm1 (6 * Q) h9Q
    rw [show 6 * Q + 9 * Q = 15 * Q by ring, ← neg_mul, zC_neg, zC_one] at h; linear_combination h
  have hsh_p0 := jTheta_shift hsx A0 h9Q
  have hsh_m0 : jTheta (-sx) (A0 + 9 * Q) (9 * Q) h9Q = zC sx * qPow (-A0) * jTheta (-sx) A0 (9 * Q) h9Q := by
    simpa [zC_neg] using jTheta_shift hnsx A0 h9Q
  have hsh_p1 := jTheta_shift hsx A1 h9Q
  have hsh_m1 : jTheta (-sx) (A1 + 9 * Q) (9 * Q) h9Q = zC sx * qPow (-A1) * jTheta (-sx) A1 (9 * Q) h9Q := by
    simpa [zC_neg] using jTheta_shift hnsx A1 h9Q
  have hsh_m2 : jTheta (-sx) A2 (9 * Q) h9Q = zC sx * qPow (3 * Q - 3 * ax) * jTheta (-sx) (3 * ax - 3 * Q) (9 * Q) h9Q := by
    simpa [show 3 * ax - 3 * Q + 9 * Q = A2 by dsimp only [A2]; ring,
      show -(3 * ax - 3 * Q) = 3 * Q - 3 * ax by ring, zC_neg] using jTheta_shift hnsx (3 * ax - 3 * Q) h9Q
  have hne_s : zC sx ≠ 0 := zC_ne_zero fun h ↦ by rw [h] at hsx; norm_num at hsx
  have hc00 := hcz 1 1; have hc01 := hcz 0 2; have hc10 := hcz 1 2
  have hc12 := hcz (-1) 4; have hc21 := hcz 0 4; have hc22 := hcz (-1) 5
  have h02 : jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (9 * Q) h9Q = jTheta (-1) (9 * Q) (9 * Q) h9Q * M2 := by
    have h := hcz9 (-1); rw [show 3 * ax + 3 * Q * (-1) = 3 * ax - 3 * Q by ring] at h; exact h
  have h11 : jz9 * appellM hsx A0 (9 * Q) hm1 (9 * Q) h9Q = jTheta (-1) (9 * Q) (9 * Q) h9Q * M1 := by
    simpa [A0] using hcz9 0
  have h20 : jz9 * appellM hsx A1 (9 * Q) hm1 (9 * Q) h9Q = jTheta (-1) (9 * Q) (9 * Q) h9Q * M0 := by
    simpa [A1] using hcz9 1
  simp only [show 3 * ax + 3 * Q * (1 + 1) = A2 by dsimp only [A2]; ring,
    show 3 * Q * 1 = 3 * Q by ring, hj_3Q] at hc00
  simp only [show 3 * ax + 3 * Q * (0 + 2) = A2 by dsimp only [A2]; ring,
    show 3 * ax + 3 * Q * 0 = A0 by dsimp only [A0]; ring, show 3 * Q * 2 = 6 * Q by ring, hj_6Q] at hc01
  simp only [show 3 * ax + 3 * Q * (1 + 2) = A0 + 9 * Q by dsimp only [A0]; ring,
    show 3 * ax + 3 * Q * 1 = A1 by dsimp only [A1]; ring, show 3 * Q * 2 = 6 * Q by ring,
    hj_6Q, hsh_p0, hsh_m0] at hc10
  simp only [show 3 * ax + 3 * Q * (-1 + 4) = A0 + 9 * Q by dsimp only [A0]; ring,
    show 3 * ax + 3 * Q * (-1) = 3 * ax - 3 * Q by ring, show 3 * Q * 4 = 12 * Q by ring,
    hj_12Q, hsh_p0, hsh_m0] at hc12
  simp only [show 3 * ax + 3 * Q * (0 + 4) = A1 + 9 * Q by dsimp only [A1]; ring,
    show 3 * ax + 3 * Q * 0 = A0 by dsimp only [A0]; ring, show 3 * Q * 4 = 12 * Q by ring,
    hj_12Q, hsh_p1, hsh_m1] at hc21
  simp only [show 3 * ax + 3 * Q * (-1 + 5) = A1 + 9 * Q by dsimp only [A1]; ring,
    show 3 * ax + 3 * Q * (-1) = 3 * ax - 3 * Q by ring, show 3 * Q * 5 = 15 * Q by ring,
    hj_15Q, hsh_p1, hsh_m1] at hc22
  refine ⟨hc00, hc01, h02, ?_, h11, ?_, h20, ?_, ?_⟩
  · exact mul_left_cancel₀ (mul_ne_zero hne_s (qPow_ne_zero (-A0))) (by linear_combination hc10)
  · have hc12' : jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) (3 * ax - 3 * Q) (9 * Q) h9Q *
        (jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (12 * Q) h9Q - jTheta (-1) (12 * Q) (9 * Q) h9Q * M2) =
        -(qPow (-3 * Q) * J9Q ^ 3 * J3Q * jTheta sx A0 (9 * Q) h9Q) :=
      mul_left_cancel₀ (mul_ne_zero hne_s (qPow_ne_zero (-A0))) (by linear_combination hc12)
    have hq : qPow (3 * Q - 3 * ax) * qPow (-3 * Q) = qPow (-3 * ax) := by rw [qPow_mul_qPow]; congr 1; ring
    rw [← hjz_12, hsh_m2]
    linear_combination zC sx * qPow (3 * Q - 3 * ax) * hc12' - zC sx * J9Q ^ 3 * J3Q * jTheta sx A0 (9 * Q) h9Q * hq
  · rw [← hjz_12]
    exact mul_left_cancel₀ (mul_ne_zero hne_s (qPow_ne_zero (-A1))) (by linear_combination hc21)
  · have hc22' : jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) (3 * ax - 3 * Q) (9 * Q) h9Q *
        (jz9 * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 (15 * Q) h9Q - jTheta (-1) (15 * Q) (9 * Q) h9Q * M2) =
        -(qPow (-6 * Q) * J9Q ^ 3 * J3Q * jTheta sx A1 (9 * Q) h9Q) :=
      mul_left_cancel₀ (mul_ne_zero hne_s (qPow_ne_zero (-A1))) (by linear_combination hc22)
    have hq : qPow (3 * Q - 3 * ax) * qPow (-6 * Q) = qPow (-3 * Q - 3 * ax) := by rw [qPow_mul_qPow]; congr 1; ring
    rw [← hjz_15, hsh_m2]
    linear_combination zC sx * qPow (3 * Q - 3 * ax) * hc22' - zC sx * J9Q ^ 3 * J3Q * jTheta sx A1 (9 * Q) h9Q * hq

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
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hnsx : (-sx) ^ 2 = 1 := by linear_combination hsx
  have h2Q : 0 < 2 * Q := by omega
  have h3Q : 0 < 3 * Q := by omega
  have h9Q : 0 < 9 * Q := by omega
  have hraw := appellM_raw_dissect (n := 3) (by decide) hsx ax hQ hm1 0 (fun h _ ↦ by norm_num at h)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hraw
  have hsx3 : -((-sx) ^ 3) = sx := by linear_combination sx * hsx
  have hzm2 : zSignPow (sx * -1) 2 = 1 := by simpa using zSignPow_two_mul (sx * -1) 1
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero, add_zero, zero_add,
    mul_one, sub_zero, sub_self, Int.zero_ediv, zSignPow_zero, zSignPow_one, qPow_zero, one_mul,
    neg_neg, hzm2, zC_neg, zC_one, zC_mul, hsx3,
    show zSignPow 1 2 = 1 from by simpa using zSignPow_two_mul 1 1,
    show (3 : ℤ) * (3 - 1) / 2 = 3 by decide, show (2 : ℤ) * (2 - 1) / 2 = 1 by decide,
    show (3 : ℤ) * 3 * Q = 9 * Q by ring, show Q * 3 = 3 * Q by ring,
    show 3 * Q + 3 * ax - 3 * Q = 3 * ax by ring, show 3 * Q + 3 * ax - 3 * Q * 2 = 3 * ax - 3 * Q by ring,
    show 3 * Q + 3 * Q * 2 = 9 * Q by ring, show 3 * Q + 3 * Q * (1 + 1) = 9 * Q by ring,
    show 3 * Q + 3 * Q * (1 + 2) = 12 * Q by ring, show 3 * Q + 3 * Q * (2 + 1) = 12 * Q by ring,
    show 3 * Q + 3 * Q * (2 + 2) = 15 * Q by ring, show ax + Q * (0 - 1) = ax - Q by ring,
    show ax * 2 = 2 * ax by ring, show Q + (ax + Q * (2 - 1)) = ax + 2 * Q by ring,
    show Q + (ax + Q * (2 - 1)) * 2 = 2 * ax + 3 * Q by ring,
    show (ax - Q) * 2 = 2 * ax - 2 * Q by ring, show 3 * Q + 3 * Q = 6 * Q by ring] at hraw
  set A0 := 3 * ax; set A1 := 3 * ax + 3 * Q; set A2 := 3 * ax + 6 * Q
  rw [show 3 * Q + 3 * ax = A1 by dsimp only [A1]; ring] at hraw ⊢
  set J3Q := toLSQ (eulerProdPow ℤ (3 * Q).toNat)
  set J9Q := toLSQ (eulerProdPow ℤ (9 * Q).toNat)
  obtain ⟨hc00, hc01, h02, hc10', h11, hc12'', h20, hc21', hc22''⟩ := appellM_neg_one_dissect3_hc hsx ax hQ hnd
  have hjzQ_dis : jTheta (-1) 0 Q hQ = jTheta (-1) (3 * Q) (9 * Q) h9Q + jTheta (-1) (6 * Q) (9 * Q) h9Q +
      qPow Q * jTheta (-1) (9 * Q) (9 * Q) h9Q := by
    simpa [zC_neg, zC_one, qPow_zero] using jTheta_dissect3 hm1 0 hQ
  have hsp3 : J9Q ^ 3 * jTheta (-sx) (3 * ax) (3 * Q) h3Q =
      J3Q * jTheta (-sx) A0 (9 * Q) h9Q * jTheta (-sx) A1 (9 * Q) h9Q * jTheta (-sx) A2 (9 * Q) h9Q := by
    simpa only [show (3 : ℤ) * (3 * Q) = 9 * Q by ring, A0, A1, A2, J9Q, J3Q,
      show 3 * ax + 2 * (3 * Q) = 3 * ax + 6 * Q by ring] using jTheta_split3 hnsx (3 * ax) h3Q
  apply mul_left_cancel₀ (pow_ne_zero 3 (toLSQ_eulerProdPow_ne_zero (9 * Q).toNat (by omega)))
  rw [← mul_assoc, hsp3]
  have hcomb_9 := appellM_neg_one_dissect3_comb_alg
    (q_2axm3Q := qPow (2 * ax - 3 * Q)) (q_max := qPow (-ax))
    hraw hjzQ_dis hc00 hc01 h02 hc10' h11 hc12'' h20 hc21' hc22''
    (by rw [qPow_mul_qPow]; congr 1; ring) (by rw [qPow_mul_qPow]; congr 1; ring)
    (by rw [qPow_mul_qPow]; congr 1; ring) (by rw [qPow_mul_qPow]; congr 1; ring)
    (by rw [qPow_mul_qPow]; congr 1; ring) (by rw [qPow_mul_qPow]; congr 1; ring)
    (by rw [qPow_mul_qPow]; congr 1; ring)
  have hS6 := appellM_neg_one_dissect3_S6 hsx ax hQ
  dsimp only [A0, A1, A2, J3Q, J9Q] at hcomb_9 hS6 ⊢
  linear_combination J3Q * hcomb_9 + J3Q ^ 2 * J9Q ^ 3 * hS6

/-! ### Section 3: The Four Ultra-Clean Pure-Theta 3-Dissection Reductions -/

private lemma appellM_lsExpand3 {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    appellM hsx (3 * ax) (3 * Q) hsz (3 * az) (by omega) =
      lsExpand 3 (by decide) (appellM hsx ax Q hsz az hQ) := by
  simpa using (lsExpand_appellM 3 (by decide) hsx ax Q hsz az hQ).symm

private lemma eulerProdPow_lsExpand3 (k : ℕ) (hk : 0 < k) :
    toLSQ (eulerProdPow ℤ (3 * k)) = lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ k)) := by
  rw [lsExpand_toLSQ]; congr 1; unfold eulerProdPow
  rw [expand_qPochhammerInf (by decide) (by simp [zero_pow (by omega : k ≠ 0)]),
    map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm]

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
  have hdiv : jTheta (-sx) (3 * ax) (3 * Q) h3Q *
      (jTheta (-1) 0 (9 * Q) h9Q * F -
        (appellM hsx (3 * Q + 3 * ax) (9 * Q) hm1 0 h9Q -
         zC sx * qPow (ax - Q) * appellM hsx (3 * ax) (9 * Q) hm1 0 h9Q +
         qPow (2 * ax - 3 * Q) * appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 0 h9Q)) =
      2 * zC sx * qPow (ax - Q) * toLSQ (eulerProdPow ℤ (3 * Q).toNat) ^ 2 *
        toLSQ (eulerProdPow ℤ (6 * Q).toNat) * G :=
    mul_left_cancel₀ (jTheta_ne_zero hm1 0 hQ (by omega)) (by linear_combination hdis)
  have he_jx : jTheta (-sx) (3 * ax) (3 * Q) h3Q = lsExpand 3 (by decide) (jTheta (-sx) ax Q hQ) := by
    simpa using (lsExpand_jTheta 3 (by decide) (-sx) ax Q hQ).symm
  have he_jz : jTheta (-1) 0 (9 * Q) h9Q = lsExpand 3 (by decide) (jTheta (-1) 0 (3 * Q) h3Q) := by
    simpa [show (3 : ℤ) * (3 * Q) = 9 * Q by ring] using (lsExpand_jTheta 3 (by decide) (-1) 0 (3 * Q) h3Q).symm
  have he_J3 : toLSQ (eulerProdPow ℤ (3 * Q).toNat) = lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ Q.toNat)) := by
    rw [show (3 * Q).toNat = 3 * Q.toNat by omega]; exact eulerProdPow_lsExpand3 Q.toNat (by omega)
  have he_J6 : toLSQ (eulerProdPow ℤ (6 * Q).toNat) = lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ (2 * Q).toNat)) := by
    rw [show (6 * Q).toNat = 3 * (2 * Q).toNat by omega]; exact eulerProdPow_lsExpand3 (2 * Q).toNat (by omega)
  have he_M0 : appellM hsx (3 * Q + 3 * ax) (9 * Q) hm1 0 h9Q =
      lsExpand 3 (by decide) (appellM hsx (Q + ax) (3 * Q) hm1 0 h3Q) := by
    simpa [show (3 : ℤ) * (Q + ax) = 3 * Q + 3 * ax by ring, show (3 : ℤ) * (3 * Q) = 9 * Q by ring] using
      appellM_lsExpand3 hsx (Q + ax) hm1 0 h3Q
  have he_M1 : appellM hsx (3 * ax) (9 * Q) hm1 0 h9Q =
      lsExpand 3 (by decide) (appellM hsx ax (3 * Q) hm1 0 h3Q) := by
    simpa [show (3 : ℤ) * (3 * Q) = 9 * Q by ring] using appellM_lsExpand3 hsx ax hm1 0 h3Q
  have he_M2 : appellM hsx (3 * ax - 3 * Q) (9 * Q) hm1 0 h9Q =
      lsExpand 3 (by decide) (appellM hsx (ax - Q) (3 * Q) hm1 0 h3Q) := by
    simpa [show (3 : ℤ) * (ax - Q) = 3 * ax - 3 * Q by ring, show (3 : ℤ) * (3 * Q) = 9 * Q by ring] using
      appellM_lsExpand3 hsx (ax - Q) hm1 0 h3Q
  have hzC_eq : zC sx = HahnSeries.C (sx : ℚ) := (HahnSeries.C_apply (sx : ℚ)).symm
  have hC2s : HahnSeries.C (2 * sx : ℚ) = (2 : LSQ) * zC sx := by
    rw [map_mul, show (HahnSeries.C (2 : ℚ) : LSQ) = 2 by simp, hzC_eq]
  have hd := congrArg (lsDissect3 r) hdiv
  rw [he_jx, he_jz, he_M0, he_M1, he_M2, lsDissect3_expand3_mul, lsDissect3_sub, lsDissect3_expand3_mul,
    lsDissect3_add, lsDissect3_sub, lsDissect3_expand3_eq_zero hr0,
    show zC sx * qPow (ax - Q) * lsExpand 3 (by decide) (appellM hsx ax (3 * Q) hm1 0 h3Q) =
      HahnSeries.C (sx : ℚ) * (qPow (ax - Q) * lsExpand 3 (by decide) (appellM hsx ax (3 * Q) hm1 0 h3Q)) by rw [hzC_eq, mul_assoc],
    lsDissect3_smul_rat, lsDissect3_qPow_mul, lsDissect3_expand3_eq_zero hr1,
    lsDissect3_qPow_mul, lsDissect3_expand3_eq_zero hr2, he_J3, he_J6,
    show 2 * zC sx * qPow (ax - Q) * (lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ Q.toNat))) ^ 2 *
        lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ (2 * Q).toNat)) * G =
      HahnSeries.C (2 * sx : ℚ) *
        (lsExpand 3 (by decide) (toLSQ (eulerProdPow ℤ Q.toNat) ^ 2 * toLSQ (eulerProdPow ℤ (2 * Q).toNat)) *
          (qPow (ax - Q) * G)) by rw [hC2s, map_mul, map_pow]; ring,
    lsDissect3_smul_rat, lsDissect3_expand3_mul, lsDissect3_qPow_mul, hC2s] at hd
  linear_combination hd

private lemma two_mul_C_half : (2 : LSQ) * HahnSeries.C (1 / 2 : ℚ) = 1 := by
  rw [show (2 : LSQ) = HahnSeries.C (2 : ℚ) by simp, ← map_mul]; norm_num

private lemma mul_half_of_two_mul {d a x y : LSQ} (hd : d ≠ 0) (h : a * d * x = 2 * d * y) :
    a * (x * HahnSeries.C (1 / 2 : ℚ)) = y := by
  apply mul_left_cancel₀ hd
  linear_combination HahnSeries.C (1 / 2 : ℚ) * h + d * y * two_mul_C_half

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
  have hF : jTheta (-1) 0 5 (by omega) * ((toLSQ (X10 ℤ) - A_X) * HahnSeries.C (1 / 2 : ℚ)) =
      appellM hm1 2 5 hm1 0 (by omega) :=
    mul_half_of_two_mul (pow_ne_zero 2 (jTheta_ne_zero (s := 1) (Q := 10) (by norm_num) 4 (by omega) (by omega)))
      (by linear_combination X10_appellM_neg_one_base5 - jTheta (-1) 0 5 (by omega) * hA)
  have hm := lsDissect3_appellM_neg_one_missing hm1 2 (Q := 5) (by omega) (by omega) 2
    (by omega) (by omega) (by omega) _ hF G_X (by simpa using hG)
  simp only [neg_neg, show (3 : ℤ) * 5 = 15 by norm_num, show (5 : ℤ).toNat = 5 by decide,
    show (2 * (5 : ℤ)).toNat = 10 by decide, zC_neg, zC_one,
    show lsDissect3 (2 - (2 - 5)) G_X = qPow (-1) * lsDissect3 2 G_X by
      rw [show (2 : ℤ) - (2 - 5) = 2 + 3 * 1 by norm_num, lsDissect3_shift],
    show lsDissect3 2 ((toLSQ (X10 ℤ) - A_X) * HahnSeries.C (1 / 2 : ℚ)) =
      HahnSeries.C (1 / 2 : ℚ) * (lsDissect3 2 (toLSQ (X10 ℤ)) - lsDissect3 2 A_X) by
      rw [mul_comm, lsDissect3_smul_rat, lsDissect3_sub]] at hm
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
  have hF : jTheta (-1) 0 5 (by omega) * ((toLSQ (chi10 ℤ) - A_chi) * HahnSeries.C (1 / 2 : ℚ)) =
      appellM hm1 1 5 hm1 0 (by omega) :=
    mul_half_of_two_mul (pow_ne_zero 2 (jTheta_ne_zero (s := 1) (Q := 10) (by norm_num) 2 (by omega) (by omega)))
      (by linear_combination chi10_appellM_neg_one_base5 - jTheta (-1) 0 5 (by omega) * hA)
  have hm := lsDissect3_appellM_neg_one_missing hm1 1 (Q := 5) (by omega) (by omega) 1
    (by omega) (by omega) (by omega) _ hF G_chi (by simpa using hG)
  simp only [neg_neg, show (3 : ℤ) * 5 = 15 by norm_num, show (5 : ℤ).toNat = 5 by decide,
    show (2 * (5 : ℤ)).toNat = 10 by decide, zC_neg, zC_one,
    show lsDissect3 (1 - (1 - 5)) G_chi = qPow (-1) * lsDissect3 2 G_chi by
      rw [show (1 : ℤ) - (1 - 5) = 2 + 3 * 1 by norm_num, lsDissect3_shift],
    show lsDissect3 1 ((toLSQ (chi10 ℤ) - A_chi) * HahnSeries.C (1 / 2 : ℚ)) =
      HahnSeries.C (1 / 2 : ℚ) * (lsDissect3 1 (toLSQ (chi10 ℤ)) - lsDissect3 1 A_chi) by
      rw [mul_comm, lsDissect3_smul_rat, lsDissect3_sub]] at hm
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
  have hF : jTheta (-1) 0 10 (by omega) * ((T_psi - toLSQ (psi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ)) =
      appellM h1 3 10 hm1 0 (by omega) :=
    mul_half_of_two_mul (mul_ne_zero (jTheta_ne_zero (Q := 5) hm1 2 (by omega) (by omega))
      (jTheta_ne_zero (Q := 2) h1 1 (by omega) (by omega))) (by linear_combination hT - psi10_appellM_neg_one)
  have hm := lsDissect3_appellM_neg_one_missing h1 3 (Q := 10) (by omega) (by omega) 1
    (by omega) (by omega) (by omega) _ hF G_psi (by simpa using hG)
  simp only [show (3 : ℤ) * 10 = 30 by norm_num, show (10 : ℤ).toNat = 10 by decide,
    show (2 * (10 : ℤ)).toNat = 20 by decide, zC_one,
    show lsDissect3 (1 - (3 - 10)) G_psi = qPow (-2) * lsDissect3 2 G_psi by
      rw [show (1 : ℤ) - (3 - 10) = 2 + 3 * 2 by norm_num, lsDissect3_shift],
    show lsDissect3 1 ((T_psi - toLSQ (psi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ)) =
      HahnSeries.C (1 / 2 : ℚ) * (lsDissect3 1 T_psi - lsDissect3 1 (toLSQ (psi10 ℤ))) by
      rw [mul_comm, lsDissect3_smul_rat, lsDissect3_sub]] at hm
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
  have hq1 : qPow 1 * qPow (-1) = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
  have hF : jTheta (-1) 0 10 (by omega) * (qPow 1 * (T_phi - toLSQ (phi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ)) =
      appellM h1 1 10 hm1 0 (by omega) :=
    mul_half_of_two_mul (mul_ne_zero (jTheta_ne_zero (Q := 5) hm1 1 (by omega) (by omega))
      (jTheta_ne_zero (Q := 2) h1 1 (by omega) (by omega)))
      (by linear_combination qPow 1 * (hT - phi10_appellM_neg_one) +
        2 * (jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega)) * appellM h1 1 10 hm1 0 (by omega) * hq1)
  have hm := lsDissect3_appellM_neg_one_missing h1 1 (Q := 10) (by omega) (by omega) 1
    (by omega) (by omega) (by omega) _ hF G_phi (by simpa using hG)
  simp only [show (3 : ℤ) * 10 = 30 by norm_num, show (10 : ℤ).toNat = 10 by decide,
    show (2 * (10 : ℤ)).toNat = 20 by decide, zC_one,
    show lsDissect3 (1 - (1 - 10)) G_phi = qPow (-3) * lsDissect3 1 G_phi by
      rw [show (1 : ℤ) - (1 - 10) = 1 + 3 * 3 by norm_num, lsDissect3_shift],
    show lsDissect3 1 (qPow 1 * (T_phi - toLSQ (phi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ)) =
      HahnSeries.C (1 / 2 : ℚ) * (lsDissect3 0 T_phi - lsDissect3 0 (toLSQ (phi10 ℤ))) by
      rw [show qPow 1 * (T_phi - toLSQ (phi10 ℤ)) * HahnSeries.C (1 / 2 : ℚ) =
        HahnSeries.C (1 / 2 : ℚ) * (qPow 1 * (T_phi - toLSQ (phi10 ℤ))) by ring,
        lsDissect3_smul_rat, lsDissect3_qPow_mul, show (1 : ℤ) - 1 = 0 by norm_num, lsDissect3_sub]] at hm
  linear_combination -2 * hm +
    jTheta (-1) 1 10 (by omega) * jTheta (-1) 0 30 (by omega) * (lsDissect3 0 T_phi - lsDissect3 0 (toLSQ (phi10 ℤ))) * two_mul_C_half

end LostNotebook.MockTheta.TenthOrder
