/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Core
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Sturm30
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Sturm60

/-!
# `LSQ` Bridge & Algebraic Reduction to `FA + FE = 1` for `ψ₁₀` and `φ₁₀` (`Theta12Bridge`)

Assembles all 21 Level-30 Sturm identities (`Theta12Sturm30`) and 5 Level-60 Sturm identities
(`Theta12Sturm60`) in `LSQ` to prove:
1. `psi10_cubic_norm`: `lA10 ^ 3 + qPow 10 * lB10 ^ 3 = lP12 p12_N10`.
2. Zero-denominator formulas for `b₁ ± q a₁`, `5 q (s₁⁻¹ + s₁)`, `5 q sm₁`, `sp₁`, and their
   `q²`- and `q⁴`-expansions.
3. `2 q u⁻¹ = E_up2 + E_um` and `2 q u = E_up2 - E_um` for `u = q c₁ c₄`.
4. `lr_psi = lr0 + lr1`, `lr_phi = -lr0 + lr1`, and all 6 components `g_psi[0..2]`, `g_phi[0..2]`.
5. `master_FA_FE_psi` (`lFA_psi + lFE_psi = 1`) and `master_FA_FE_phi` (`lFA_phi + lFE_phi = 1`).
-/

@[expose] public section

open PowerSeries
open LostNotebook LostNotebook.Core.BilateralTheta LostNotebook.Core.HickersonG
open LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular
open LostNotebook.Wave3.Level5Dissections
open LostNotebook.MockTheta.SixthOrder (lsExpand lsExpand_toLSQ lsExpand_qPow)

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Level-60 `LSQ` Bridge Helpers & `Poly8 → Poly12` Lift -/

lemma toLSQ_E30_ne_zero (a1 a2 a3 a5 a6 a10 a15 a30 : ℤ) :
    toLSQ (E30 a1 a2 a3 a5 a6 a10 a15 a30) ≠ 0 := by
  rw [toLSQ_E30_eq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (zpow_ne_zero _ (lJ_ne 1 (by decide))) (zpow_ne_zero _ (lJ_ne 2 (by decide))))
    (zpow_ne_zero _ (lJ_ne 3 (by decide)))) (zpow_ne_zero _ (lJ_ne 5 (by decide))))
    (zpow_ne_zero _ (lJ_ne 6 (by decide)))) (zpow_ne_zero _ (lJ_ne 10 (by decide))))
    (zpow_ne_zero _ (lJ_ne 15 (by decide)))) (zpow_ne_zero _ (lJ_ne 30 (by decide)))

lemma toLSQ_E60_eq (a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 : ℤ) :
    toLSQ (E60 a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60) =
      lJ 1 ^ a1 * lJ 2 ^ a2 * lJ 3 ^ a3 * lJ 4 ^ a4 * lJ 5 ^ a5 * lJ 6 ^ a6 *
      lJ 10 ^ a10 * lJ 12 ^ a12 * lJ 15 ^ a15 * lJ 20 ^ a20 * lJ 30 ^ a30 * lJ 60 ^ a60 := by
  have hsplit : ∀ z : ℤ, z + ((-z).toNat : ℤ) = (z.toNat : ℤ) := fun z ↦ by omega
  have hnn : ∀ (n1 n2 n3 n4 n5 n6 n10 n12 n15 n20 n30 n60 : ℕ),
      toLSQ (E60 n1 n2 n3 n4 n5 n6 n10 n12 n15 n20 n30 n60) =
        lJ 1 ^ (n1 : ℤ) * lJ 2 ^ (n2 : ℤ) * lJ 3 ^ (n3 : ℤ) * lJ 4 ^ (n4 : ℤ) *
        lJ 5 ^ (n5 : ℤ) * lJ 6 ^ (n6 : ℤ) * lJ 10 ^ (n10 : ℤ) * lJ 12 ^ (n12 : ℤ) *
        lJ 15 ^ (n15 : ℤ) * lJ 20 ^ (n20 : ℤ) * lJ 30 ^ (n30 : ℤ) * lJ 60 ^ (n60 : ℤ) := by
    intro n1 n2 n3 n4 n5 n6 n10 n12 n15 n20 n30 n60
    rw [E60_eq_eulerProdPow_nonneg]
    simp only [map_mul, map_pow, zpow_natCast, lJ]
  have hmul : E60 a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 *
      E60 ((-a1).toNat : ℤ) ((-a2).toNat : ℤ) ((-a3).toNat : ℤ) ((-a4).toNat : ℤ)
          ((-a5).toNat : ℤ) ((-a6).toNat : ℤ) ((-a10).toNat : ℤ) ((-a12).toNat : ℤ)
          ((-a15).toNat : ℤ) ((-a20).toNat : ℤ) ((-a30).toNat : ℤ) ((-a60).toNat : ℤ) =
      E60 (a1.toNat : ℤ) (a2.toNat : ℤ) (a3.toNat : ℤ) (a4.toNat : ℤ)
          (a5.toNat : ℤ) (a6.toNat : ℤ) (a10.toNat : ℤ) (a12.toNat : ℤ)
          (a15.toNat : ℤ) (a20.toNat : ℤ) (a30.toNat : ℤ) (a60.toNat : ℤ) := by
    rw [E60_mul, hsplit a1, hsplit a2, hsplit a3, hsplit a4, hsplit a5, hsplit a6,
      hsplit a10, hsplit a12, hsplit a15, hsplit a20, hsplit a30, hsplit a60]
  have hm := congrArg toLSQ hmul
  rw [map_mul, hnn, hnn] at hm
  have hpow : ∀ (d : ℕ) (hd : d ≠ 0) (z : ℤ),
      lJ d ^ z * lJ d ^ ((-z).toNat : ℤ) = lJ d ^ (z.toNat : ℤ) := fun d hd z ↦ by
    rw [← zpow_add₀ (lJ_ne d hd), hsplit z]
  have hden_ne :
      lJ 1 ^ ((-a1).toNat : ℤ) * lJ 2 ^ ((-a2).toNat : ℤ) * lJ 3 ^ ((-a3).toNat : ℤ) *
      lJ 4 ^ ((-a4).toNat : ℤ) * lJ 5 ^ ((-a5).toNat : ℤ) * lJ 6 ^ ((-a6).toNat : ℤ) *
      lJ 10 ^ ((-a10).toNat : ℤ) * lJ 12 ^ ((-a12).toNat : ℤ) * lJ 15 ^ ((-a15).toNat : ℤ) *
      lJ 20 ^ ((-a20).toNat : ℤ) * lJ 30 ^ ((-a30).toNat : ℤ) * lJ 60 ^ ((-a60).toNat : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (zpow_ne_zero _ (lJ_ne 1 (by decide))) (zpow_ne_zero _ (lJ_ne 2 (by decide))))
        (zpow_ne_zero _ (lJ_ne 3 (by decide)))) (zpow_ne_zero _ (lJ_ne 4 (by decide))))
        (zpow_ne_zero _ (lJ_ne 5 (by decide)))) (zpow_ne_zero _ (lJ_ne 6 (by decide))))
        (zpow_ne_zero _ (lJ_ne 10 (by decide)))) (zpow_ne_zero _ (lJ_ne 12 (by decide))))
        (zpow_ne_zero _ (lJ_ne 15 (by decide)))) (zpow_ne_zero _ (lJ_ne 20 (by decide))))
        (zpow_ne_zero _ (lJ_ne 30 (by decide)))) (zpow_ne_zero _ (lJ_ne 60 (by decide)))
  apply mul_right_cancel₀ hden_ne
  rw [hm, ← hpow 1 (by decide) a1, ← hpow 2 (by decide) a2, ← hpow 3 (by decide) a3,
    ← hpow 4 (by decide) a4, ← hpow 5 (by decide) a5, ← hpow 6 (by decide) a6,
    ← hpow 10 (by decide) a10, ← hpow 12 (by decide) a12, ← hpow 15 (by decide) a15,
    ← hpow 20 (by decide) a20, ← hpow 30 (by decide) a30, ← hpow 60 (by decide) a60]
  ring

lemma toLSQ_E60_ne_zero (a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 : ℤ) :
    toLSQ (E60 a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60) ≠ 0 := by
  rw [toLSQ_E60_eq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (zpow_ne_zero _ (lJ_ne 1 (by decide))) (zpow_ne_zero _ (lJ_ne 2 (by decide))))
      (zpow_ne_zero _ (lJ_ne 3 (by decide)))) (zpow_ne_zero _ (lJ_ne 4 (by decide))))
      (zpow_ne_zero _ (lJ_ne 5 (by decide)))) (zpow_ne_zero _ (lJ_ne 6 (by decide))))
      (zpow_ne_zero _ (lJ_ne 10 (by decide)))) (zpow_ne_zero _ (lJ_ne 12 (by decide))))
      (zpow_ne_zero _ (lJ_ne 15 (by decide)))) (zpow_ne_zero _ (lJ_ne 20 (by decide))))
      (zpow_ne_zero _ (lJ_ne 30 (by decide)))) (zpow_ne_zero _ (lJ_ne 60 (by decide)))

noncomputable def lP12 (p : Poly12) : LSQ := toLSQ (evalPoly12 p)

lemma toLSQ_evalPoly12_cons (t : Term12) (ts : Poly12) :
    toLSQ (evalPoly12 (t :: ts)) =
      (t.coeff : LSQ) * (qPow (t.shift : ℤ) *
        toLSQ (E60 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a4 t.exp.a5 t.exp.a6
                   t.exp.a10 t.exp.a12 t.exp.a15 t.exp.a20 t.exp.a30 t.exp.a60)) +
      toLSQ (evalPoly12 ts) := by
  simp only [evalPoly12, evalTerm12, List.map_cons, List.sum_cons, map_add, map_mul,
    toLSQ_of_intCast, toLSQ_X_pow]

lemma toLSQ_evalPoly12_nil : toLSQ (evalPoly12 []) = 0 := by simp [evalPoly12]

lemma lP_singleton_ne (p : Poly8) {c : ℤ} {e : E8} {sh : ℕ}
    (hp : p = [⟨c, e, sh⟩]) (hc : c ≠ 0) : lP p ≠ 0 := by
  rw [hp, lP, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero]
  have hcLSQ : (c : LSQ) ≠ 0 := by
    intro h
    have hZ : (c : ℤ⟦X⟧) = 0 := toLSQ_injective (by simpa [toLSQ_of_intCast] using h)
    have := congrArg PowerSeries.constantCoeff hZ
    simp at this; exact hc this
  exact mul_ne_zero hcLSQ (mul_ne_zero (qPow_ne_zero _) (toLSQ_E30_ne_zero _ _ _ _ _ _ _ _))

lemma lP12_singleton_ne (p : Poly12) {c : ℤ} {e : E12} {sh : ℕ}
    (hp : p = [⟨c, e, sh⟩]) (hc : c ≠ 0) : lP12 p ≠ 0 := by
  rw [hp, lP12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero]
  have hcLSQ : (c : LSQ) ≠ 0 := by
    intro h
    have hZ : (c : ℤ⟦X⟧) = 0 := toLSQ_injective (by simpa [toLSQ_of_intCast] using h)
    have := congrArg PowerSeries.constantCoeff hZ
    simp at this; exact hc this
  exact mul_ne_zero hcLSQ (mul_ne_zero (qPow_ne_zero _) (toLSQ_E60_ne_zero _ _ _ _ _ _ _ _ _ _ _ _))

def liftE8 (e : E8) : E12 :=
  ⟨e.a1, e.a2, e.a3, 0, e.a5, e.a6, e.a10, 0, e.a15, 0, e.a30, 0⟩

def liftPoly8 (p : Poly8) : Poly12 :=
  p.map fun t ↦ ⟨t.coeff, liftE8 t.exp, t.shift⟩

lemma evalPoly12_liftPoly8 (p : Poly8) : evalPoly12 (liftPoly8 p) = evalPoly8 p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [liftPoly8, List.map_cons, evalPoly12, evalPoly8, List.sum_cons,
      evalTerm12, evalTerm8, liftE8]
    rw [← E30_eq_E60]
    exact congrArg _ ih

lemma evalPoly12_append (p q : Poly12) : evalPoly12 (p ++ q) = evalPoly12 p + evalPoly12 q := by
  simp [evalPoly12]

private lemma lP_X_eq : lP p8_X = qPow 1 := by
  simp [lP, p8_X, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, toLSQ_E30_eq]

private lemma lP_X2_eq : lP p8_X2 = qPow 2 := by
  simp [lP, p8_X2, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, toLSQ_E30_eq]

private lemma lP_X4_eq : lP p8_X4 = qPow 4 := by
  simp [lP, p8_X4, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, toLSQ_E30_eq]

private lemma lP12_X_eq : lP12 p12_X = qPow 1 := by
  simp [lP12, p12_X, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, toLSQ_E60_eq]

private lemma lP12_X2_eq : lP12 p12_X2 = qPow 2 := by
  simp [lP12, p12_X2, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, toLSQ_E60_eq]

private lemma lP12_X6_eq : lP12 p12_X6 = qPow 6 := by
  simp [lP12, p12_X6, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, toLSQ_E60_eq]

private lemma toLSQ_e8_cancel {c : P8Leaf} {e : P8Expr} {coeff : ℤ} {ex : E8} {sh : ℕ}
    (hp : c.poly = [⟨coeff, ex, sh⟩]) (hc : coeff ≠ 0)
    (h : (e8Mul (.leaf c) e).eval = 0) : toLSQ e.eval = 0 := by
  have h1 := congrArg toLSQ h
  simp only [e8Mul, P8Expr.eval, map_mul, map_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (lP_singleton_ne c.poly hp hc)

private lemma toLSQ_e12_cancel {c : P12Leaf} {e : P12Expr} {coeff : ℤ} {ex : E12} {sh : ℕ}
    (hp : c.poly = [⟨coeff, ex, sh⟩]) (hc : coeff ≠ 0)
    (h : (e12Mul (.leaf c) e).eval = 0) : toLSQ e.eval = 0 := by
  have h1 := congrArg toLSQ h
  simp only [e12Mul, P12Expr.eval, map_mul, map_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (lP12_singleton_ne c.poly hp hc)

private lemma toLSQ_eulerProdPow_eq_lJ (d : ℕ) : toLSQ (eulerProdPow ℤ d) = lJ d := rfl

lemma toLSQ_expand_euler (m d : ℕ) (hm : 0 < m) (hd : d ≠ 0) :
    lsExpand m hm (lJ d) = lJ (m * d) := by
  rw [lJ, lJ, lsExpand_toLSQ, expand_eulerProdPow ℤ hd (Nat.ne_of_gt hm), mul_comm]

/-! ### Section 2: Level-15 / Level-30 Building Blocks (`A₁₀, B₁₀`, `sum_ab`, `S₁₅₊`, `sm₁, sp₁`) -/

noncomputable def lA10 : LSQ := lJ 20 * lJ 30 ^ 2 / (lJ 10 * lJ 60)
noncomputable def lB10 : LSQ := lJ 60 ^ 2 / lJ 30

lemma psi_cubic_norm :
    (lJ 2 * lJ 3 ^ 2 / (lJ 1 * lJ 6)) ^ 3 + qPow 1 * (lJ 6 ^ 2 / lJ 3) ^ 3 =
      lJ 2 ^ 8 * lJ 3 / (lJ 1 ^ 4 * lJ 6 ^ 2) := by
  have h0 : toLSQ (e8Sub (e8Add (e8Mul (.leaf lf12_A_psi) (e8Mul (.leaf lf12_A_psi) (.leaf lf12_A_psi)))
      (e8Sh1 (e8Mul (.leaf lf12_B_psi) (e8Mul (.leaf lf12_B_psi) (.leaf lf12_B_psi)))))
      (.leaf lf12_N_psi)).eval = 0 :=
    toLSQ_e8_cancel rfl one_ne_zero sturm_psi_cubic
  simp only [e8Sub, e8Add, e8Mul, e8Sh1, P8Expr.sub, P8Expr.eval, lf_X, lf12_A_psi, lf12_B_psi,
    lf12_N_psi, map_add, map_mul, toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq] at h0
  have hA : toLSQ (evalPoly8 p8t_A_psi) = lJ 2 * lJ 3 ^ 2 / (lJ 1 * lJ 6) := by
    simp only [p8t_A_psi, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      toLSQ_eulerProdPow_eq_lJ, qPow_nat0, Int.cast_one, one_mul, zpow_neg, zpow_ofNat, pow_zero,
      pow_one, mul_one]
    have h1 := lJ_ne 1 (by decide); have h6 := lJ_ne 6 (by decide); field_simp
  have hB : toLSQ (evalPoly8 p8t_B_psi) = lJ 6 ^ 2 / lJ 3 := by
    simp only [p8t_B_psi, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      toLSQ_eulerProdPow_eq_lJ, qPow_nat0, Int.cast_one, one_mul, zpow_neg, zpow_ofNat, pow_zero,
      pow_one, mul_one]
    have h3 := lJ_ne 3 (by decide); field_simp
  have hN : toLSQ (evalPoly8 p8t_N_psi) = lJ 2 ^ 8 * lJ 3 / (lJ 1 ^ 4 * lJ 6 ^ 2) := by
    simp only [p8t_N_psi, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero, toLSQ_E30_eq,
      toLSQ_eulerProdPow_eq_lJ, qPow_nat0, Int.cast_one, one_mul, zpow_neg, zpow_ofNat, pow_zero,
      pow_one, mul_one]
    have h1 := lJ_ne 1 (by decide); have h6 := lJ_ne 6 (by decide); field_simp
  rw [hA, hB, hN] at h0; push_cast at h0; linear_combination h0

lemma psi10_cubic_norm : lA10 ^ 3 + qPow 10 * lB10 ^ 3 = lP12 p12_N10 := by
  have h := congrArg (lsExpand 10 (by decide)) psi_cubic_norm
  simp only [map_add, map_mul, map_div₀, map_pow, lsExpand_qPow,
    toLSQ_expand_euler 10 1 (by decide) (by decide),
    toLSQ_expand_euler 10 2 (by decide) (by decide),
    toLSQ_expand_euler 10 3 (by decide) (by decide),
    toLSQ_expand_euler 10 6 (by decide) (by decide),
    Nat.cast_ofNat, show (10 : ℤ) * 1 = 10 by norm_num] at h
  have hN : lP12 p12_N10 = lJ 20 ^ 8 * lJ 30 / (lJ 10 ^ 4 * lJ 60 ^ 2) := by
    simp only [lP12, p12_N10, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero,
      toLSQ_E60_eq, qPow_nat0, Int.cast_one, one_mul, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one]
    have h10 := lJ_ne 10 (by decide); have h60 := lJ_ne 60 (by decide); field_simp
  rw [hN]; exact h

lemma lb1_sub_qa1_eq : lb1 - qPow 1 * la1 = lP p8t_diff_ab := by
  have hp : lP p8t_diff_ab = lJ 1 ^ 2 / (lJ 3 * lJ 15) := by
    simp only [lP, p8t_diff_ab, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      toLSQ_E30_eq, toLSQ_eulerProdPow_eq_lJ, qPow_nat0, Int.cast_one, one_mul, zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one]
    have h3 := lJ_ne 3 (by decide); have h15 := lJ_ne 15 (by decide); field_simp
  rw [hp, lb1, la1, ← lu0_mul_lv2t, ← lu0_lv0_sub_q_lu1_lv2t]
  have hu := lu0_ne; have hv := lv2t_ne; field_simp

lemma lb1_add_qa1_eq : lb1 + qPow 1 * la1 = lP p8t_sum_ab := by
  have h0 : toLSQ (e8Sub (e8Mul (.leaf lf12_sum_ab) (.leaf lf_xi1_s))
      (e8Sc 5 (e8Sh1 (e8Mul (.leaf lf12_diff_ab) (.leaf lf_Qs1))))).eval = 0 :=
    toLSQ_e8_cancel rfl one_ne_zero sturm_sum_ab
  simp only [e8Sub, e8Mul, e8Sc, e8Sh1, P8Expr.sub, P8Expr.eval, lf12_sum_ab, lf_xi1_s, lf_X,
    lf12_diff_ab, lf_Qs1, map_add, map_mul, toLSQ_of_intCast,
    show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq, ← lxi1_eq_p8] at h0
  push_cast at h0
  have hR : (lb1 + qPow 1 * la1) * lxi1 = lP p8t_diff_ab * lP p8_Qs1 := by
    have hp : lP p8t_diff_ab = lJ 1 ^ 2 / (lJ 3 * lJ 15) := by
      rw [← lb1_sub_qa1_eq, lb1, la1, ← lu0_mul_lv2t, ← lu0_lv0_sub_q_lu1_lv2t]
      have hu := lu0_ne; have hv := lv2t_ne; field_simp
    rw [hp, lb1, la1, ← lu0_mul_lv2t]
    have hu := lu0_ne; have hv := lv2t_ne; field_simp
    dsimp only [lP]; linear_combination lR0_mul_lxi1
  have hne : (5 : LSQ) * qPow 1 * lxi1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (lsq_nat_ne 5 (by decide)) (qPow_ne_zero 1)) lxi1_ne
  apply mul_right_cancel₀ hne
  dsimp only [lP] at hR ⊢
  linear_combination 5 * qPow 1 * hR - h0

lemma lqb_sub_q2_lal_eq : lqb - qPow 2 * lal = lP p8t_diff_ab2 := by
  have h := congrArg (lsExpand 2 (by decide)) lb1_sub_qa1_eq
  have he : lsExpand 2 (by decide) (lP p8t_diff_ab) = lP p8t_diff_ab2 := by
    simp only [lP, p8t_diff_ab, p8t_diff_ab2, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil,
      add_zero, qPow_nat0, Int.cast_one, one_mul, lsExpand2_E30_15]
  simp only [map_sub, map_mul, map_div₀, lsExpand_qPow, lb1, la1, lu0, lu1, lv0, lv2t,
    lsExpand_toLSQ, he, Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] at h
  exact h

lemma lqb_add_q2_lal_eq : lqb + qPow 2 * lal = lP p8t_sum_ab2 := by
  have h := congrArg (lsExpand 2 (by decide)) lb1_add_qa1_eq
  have he : lsExpand 2 (by decide) (lP p8t_sum_ab) = lP p8t_sum_ab2 := by
    simp only [lP, p8t_sum_ab, p8t_sum_ab2, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil,
      add_zero, map_add, map_mul, lsExpand_qPow, qPow_nat0, Int.cast_one, one_mul,
      lsExpand2_E30_15]
    norm_num
  simp only [map_add, map_mul, map_div₀, lsExpand_qPow, lb1, la1, lu0, lu1, lv0, lv2t,
    lsExpand_toLSQ, he, Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] at h
  exact h

noncomputable def lu0_4 : LSQ := toLSQ (u0_15.expand 4 (by decide))
noncomputable def lu1_4 : LSQ := toLSQ (u1_15.expand 4 (by decide))
noncomputable def lv0_4 : LSQ := toLSQ (v0_15.expand 4 (by decide))
noncomputable def lv2t_4 : LSQ := toLSQ (v2_15.expand 4 (by decide))
noncomputable def la4 : LSQ := lu1_4 / lu0_4
noncomputable def lb4 : LSQ := lv0_4 / lv2t_4

lemma f3_as_and_d_eq :
    lP12 p12_f3_as = 2 * qPow 6 * lB10 + (lb4 + qPow 4 * la4) * lA10 ∧
    lP12 p12_f3_d = (lb4 - qPow 4 * la4) * lA10 := by
  have h4s := congrArg (lsExpand 4 (by decide)) lb1_add_qa1_eq
  have h4d := congrArg (lsExpand 4 (by decide)) lb1_sub_qa1_eq
  have h1 : lsExpand 4 (by decide) (lP p8t_sum_ab) =
      lJ 20 ^ 4 / (lJ 12 ^ 2 * lJ 60 ^ 2) + qPow 8 * (lJ 4 * lJ 60 ^ 3 / (lJ 12 ^ 3 * lJ 20)) := by
    simp only [lP, p8t_sum_ab, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      toLSQ_E30_eq, toLSQ_eulerProdPow_eq_lJ, qPow_nat0, Int.cast_one, one_mul, zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one, map_add, map_mul, map_inv₀, map_pow, lsExpand_qPow,
      toLSQ_expand_euler 4 1 (by decide) (by decide),
      toLSQ_expand_euler 4 3 (by decide) (by decide),
      toLSQ_expand_euler 4 5 (by decide) (by decide),
      toLSQ_expand_euler 4 15 (by decide) (by decide), Nat.cast_ofNat]
    have h12 := lJ_ne 12 (by decide); have h20 := lJ_ne 20 (by decide); have h60 := lJ_ne 60 (by decide)
    norm_num; field_simp
  have h2 : lsExpand 4 (by decide) (lP p8t_diff_ab) = lJ 4 ^ 2 / (lJ 12 * lJ 60) := by
    simp only [lP, p8t_diff_ab, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
      toLSQ_E30_eq, toLSQ_eulerProdPow_eq_lJ, qPow_nat0, Int.cast_one, one_mul, zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one, map_mul, map_inv₀, map_pow,
      toLSQ_expand_euler 4 1 (by decide) (by decide),
      toLSQ_expand_euler 4 3 (by decide) (by decide),
      toLSQ_expand_euler 4 15 (by decide) (by decide)]
    have h12 := lJ_ne 12 (by decide); have h60 := lJ_ne 60 (by decide); field_simp
  simp only [map_add, map_sub, map_mul, map_div₀, lsExpand_qPow, lb1, la1, lu0, lu1, lv0, lv2t,
    lsExpand_toLSQ, h1, h2, Nat.cast_ofNat, show (4 : ℤ) * 1 = 4 by norm_num] at h4s h4d
  change lb4 + qPow 4 * la4 = _ at h4s
  change lb4 - qPow 4 * la4 = _ at h4d
  constructor
  · rw [h4s, lA10, lB10]
    simp only [lP12, p12_f3_as, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero,
      toLSQ_E60_eq, qPow_nat0, Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, one_mul, zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one]
    have h10 := lJ_ne 10 (by decide); have h12 := lJ_ne 12 (by decide)
    have h20 := lJ_ne 20 (by decide); have h30 := lJ_ne 30 (by decide); have h60 := lJ_ne 60 (by decide)
    field_simp; ring
  · rw [h4d, lA10]
    simp only [lP12, p12_f3_d, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero,
      toLSQ_E60_eq, qPow_nat0, Int.cast_one, one_mul, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one]
    have h10 := lJ_ne 10 (by decide); have h12 := lJ_ne 12 (by decide); have h60 := lJ_ne 60 (by decide)
    field_simp

lemma q_S15_plus_eq : 5 * qPow 1 * (ls1⁻¹ + ls1) = lP p8t_S15_p5 := by
  have h0 : toLSQ (e8Sub (e8Mul (.leaf lf12_S15_p5) (.leaf lf12_S15_p5))
      (e8Sc 25 (e8Add (e8Mul (.leaf lf_S15_s) (.leaf lf_S15_s)) (e8Sc 4 (.leaf lf_X2))))).eval = 0 :=
    toLSQ_e8_cancel rfl one_ne_zero sturm_S15_p5
  simp only [e8Sub, e8Mul, e8Sc, e8Add, P8Expr.sub, P8Expr.eval, lf12_S15_p5, lf_S15_s, lf_X2,
    map_add, map_mul, toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
    ← q_S15_eq] at h0
  push_cast at h0
  have hs0 : ls1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 1) (pow_ne_zero 2 lc1_ne)) lc3_ne
  have hsq : (5 * qPow 1 * (ls1⁻¹ + ls1)) ^ 2 = lP p8t_S15_p5 ^ 2 := by
    have hq2 : qPow 1 ^ 2 = qPow 2 := qPow1_sq
    have hid : (ls1⁻¹ + ls1) ^ 2 = (ls1⁻¹ - ls1) ^ 2 + 4 := by field_simp; ring
    have h1 : (5 * qPow 1 * (ls1⁻¹ + ls1)) ^ 2 = 25 * ((qPow 1 * (ls1⁻¹ - ls1)) ^ 2 + 4 * qPow 2) := by
      rw [← hq2]; linear_combination 25 * qPow 1 ^ 2 * hid
    rw [h1]; dsimp only [lP]; linear_combination -h0
  -- Compare constant coefficients after multiplying by `J₁ J₃ J₅² J₁₅² c₁² c₃` (constantCoeff = 1)!
  set D : ℤ⟦X⟧ := eulerProdPow ℤ 1 * eulerProdPow ℤ 3 * eulerProdPow ℤ 5 ^ 2 *
      eulerProdPow ℤ 15 ^ 2 * rogersCF ℤ ^ 2 * (rogersCF ℤ).expand 3 (by decide)
  have hD_cc : D.constantCoeff = 1 := by
    have he : ∀ d : ℕ, 0 < d → (eulerProdPow ℤ d).constantCoeff = 1 := fun d hd ↦ by
      unfold eulerProdPow
      exact constantCoeff_qPochhammerInf_eq_one (by simp [zero_pow (Nat.ne_of_gt hd)])
    simp only [D, map_mul, map_pow, PowerSeries.constantCoeff_expand, cc_rogersCF,
      he 1 (by decide), he 3 (by decide), he 5 (by decide), he 15 (by decide), one_pow, mul_one]
  set A : ℤ⟦X⟧ := 5 * (1 + X ^ 2 * rogersCF ℤ ^ 4 * ((rogersCF ℤ).expand 3 (by decide)) ^ 2) *
      (eulerProdPow ℤ 1 * eulerProdPow ℤ 3 * eulerProdPow ℤ 5 ^ 2 * eulerProdPow ℤ 15 ^ 2)
  set B : ℤ⟦X⟧ := (6 * eulerProdPow ℤ 3 ^ 5 * eulerProdPow ℤ 5 -
      eulerProdPow ℤ 1 ^ 5 * eulerProdPow ℤ 15) * (rogersCF ℤ ^ 2 * (rogersCF ℤ).expand 3 (by decide))
  have hDA : toLSQ D * (5 * qPow 1 * (ls1⁻¹ + ls1)) = toLSQ A := by
    simp only [D, A, map_mul, map_add, map_one, map_pow, toLSQ_X, qPow1_sq,
      show toLSQ (5 : ℤ⟦X⟧) = 5 from map_ofNat toLSQ 5]
    change lJ 1 * lJ 3 * lJ 5 ^ 2 * lJ 15 ^ 2 * lc1 ^ 2 * lc3 * (5 * qPow 1 * (ls1⁻¹ + ls1)) =
      5 * (1 + qPow 2 * lc1 ^ 4 * lc3 ^ 2) * (lJ 1 * lJ 3 * lJ 5 ^ 2 * lJ 15 ^ 2)
    rw [ls1, ← qPow1_sq]; have hq1 := qPow_ne_zero 1; have hc1 := lc1_ne; have hc3 := lc3_ne
    field_simp
  have hDB : toLSQ D * lP p8t_S15_p5 = toLSQ B := by
    have hp : lP p8t_S15_p5 =
        (6 * lJ 3 ^ 5 * lJ 5 - lJ 1 ^ 5 * lJ 15) / (lJ 1 * lJ 3 * lJ 5 ^ 2 * lJ 15 ^ 2) := by
      simp only [lP, p8t_S15_p5, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
        toLSQ_E30_eq, toLSQ_eulerProdPow_eq_lJ, qPow_nat0, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        one_mul, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one]
      have h1 := lJ_ne 1 (by decide); have h3 := lJ_ne 3 (by decide)
      have h5 := lJ_ne 5 (by decide); have h15 := lJ_ne 15 (by decide); field_simp; ring
    rw [hp]
    simp only [D, B, map_mul, map_sub, map_pow, show toLSQ (6 : ℤ⟦X⟧) = 6 from map_ofNat toLSQ 6]
    change lJ 1 * lJ 3 * lJ 5 ^ 2 * lJ 15 ^ 2 * lc1 ^ 2 * lc3 *
      ((6 * lJ 3 ^ 5 * lJ 5 - lJ 1 ^ 5 * lJ 15) / (lJ 1 * lJ 3 * lJ 5 ^ 2 * lJ 15 ^ 2)) =
      (6 * lJ 3 ^ 5 * lJ 5 - lJ 1 ^ 5 * lJ 15) * (lc1 ^ 2 * lc3)
    have h1 := lJ_ne 1 (by decide); have h3 := lJ_ne 3 (by decide)
    have h5 := lJ_ne 5 (by decide); have h15 := lJ_ne 15 (by decide); field_simp
  have hAB_sq : A ^ 2 = B ^ 2 := toLSQ_injective (by
    simp only [map_pow, ← hDA, ← hDB, mul_pow, hsq])
  have he : ∀ d : ℕ, 0 < d → (eulerProdPow ℤ d).constantCoeff = 1 := fun d hd ↦ by
    unfold eulerProdPow
    exact constantCoeff_qPochhammerInf_eq_one (by simp [zero_pow (Nat.ne_of_gt hd)])
  have hA0 : A.coeff 0 = 5 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [A, map_mul, map_add, map_one, map_pow, PowerSeries.constantCoeff_X,
      map_ofNat, he 1 (by decide), he 3 (by decide), he 5 (by decide), he 15 (by decide)]
    norm_num
  have hB0 : B.coeff 0 = 5 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [B, map_mul, map_sub, map_pow, PowerSeries.constantCoeff_expand, cc_rogersCF,
      map_ofNat, he 1 (by decide), he 3 (by decide), he 5 (by decide), he 15 (by decide)]
    norm_num
  have hAB : A = B := eq_of_sq_eq_of_coeff_ne_neg hAB_sq (n := 0) (by rw [hA0, hB0]; decide)
  apply mul_left_cancel₀ (toLSQ_ne_zero_of_cc_one hD_cc)
  rw [hDA, hDB, hAB]

lemma q2_S30_plus_eq : 5 * qPow 2 * (ls2⁻¹ + ls2) = lP p8t_S30_p5 := by
  have h := congrArg (lsExpand 2 (by decide)) q_S15_plus_eq
  have hp : lsExpand 2 (by decide) (lP p8t_S15_p5) = lP p8t_S30_p5 := by
    simp only [lP, p8t_S15_p5, p8t_S30_p5, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil,
      add_zero, map_add, map_mul, map_neg, map_one, map_ofNat, qPow_nat0, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, one_mul, lsExpand2_E30_15]
  simp only [map_mul, map_add, map_inv₀, map_ofNat, lsExpand_qPow, lsq_expand2_s1, hp,
    Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] at h
  exact h

lemma sm1_and_sp1_eq :
    5 * qPow 1 * ((ls1 + lv1 / ls1) / (1 + lv1)) = lP p8t_sm1_5 ∧
    (ls1 - lv1 / ls1) / (1 + lv1) = -3 * lP p8_invE15 := by
  have hs0 : ls1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 1) (pow_ne_zero 2 lc1_ne)) lc3_ne
  have hv1 := one_add_lv1_ne
  have hsm_alg : 2 * ((ls1 + lv1 / ls1) / (1 + lv1)) = (ls1⁻¹ + ls1) - (ls1⁻¹ - ls1) * lxi1 := by
    rw [lxi1]; field_simp; ring
  have hsp_alg : 2 * ((ls1 - lv1 / ls1) / (1 + lv1)) = -(ls1⁻¹ - ls1) + (ls1⁻¹ + ls1) * lxi1 := by
    rw [lxi1]; field_simp; ring
  constructor
  · have h0 : toLSQ (e8Sub (e8Sc 2 (e8Sh1 (.leaf lf12_sm1_5)))
        (e8Sub (e8Sh1 (.leaf lf12_S15_p5)) (e8Mul (.leaf lf_S15_s) (.leaf lf_xi1_s)))).eval = 0 :=
      toLSQ_e8_cancel rfl one_ne_zero sturm_sm1
    simp only [e8Sub, e8Sc, e8Sh1, e8Mul, P8Expr.sub, P8Expr.eval, lf12_sm1_5, lf12_S15_p5,
      lf_S15_s, lf_xi1_s, lf_X, map_add, map_mul, toLSQ_of_intCast,
      show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq, ← q_S15_eq, ← lxi1_eq_p8] at h0
    have hS15p : toLSQ (evalPoly8 p8t_S15_p5) = 5 * qPow 1 * (ls1⁻¹ + ls1) := q_S15_plus_eq.symm
    rw [hS15p] at h0; push_cast at h0
    apply mul_left_cancel₀ (mul_ne_zero (lsq_nat_ne 2 (by decide)) (qPow_ne_zero 1))
    dsimp only [lP]; linear_combination 5 * qPow 1 ^ 2 * hsm_alg - h0
  · have h0 : toLSQ (e8Add (e8Sc 150 (e8Sh2 (.leaf lf_invE15)))
        (e8Add (e8Sc (-25) (e8Sh1 (.leaf lf_S15_s))) (e8Mul (.leaf lf12_S15_p5) (.leaf lf_xi1_s)))).eval = 0 :=
      toLSQ_e8_cancel rfl one_ne_zero sturm_sp1
    simp only [e8Add, e8Sc, e8Sh2, e8Sh1, e8Mul, P8Expr.eval, lf_invE15, lf_S15_s, lf12_S15_p5,
      lf_xi1_s, lf_X, lf_X2, map_add, map_mul, toLSQ_of_intCast,
      show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      ← q_S15_eq, ← lxi1_eq_p8] at h0
    have hS15p : toLSQ (evalPoly8 p8t_S15_p5) = 5 * qPow 1 * (ls1⁻¹ + ls1) := q_S15_plus_eq.symm
    rw [hS15p] at h0; push_cast at h0
    apply mul_left_cancel₀ (mul_ne_zero (lsq_nat_ne 50 (by decide)) (qPow_ne_zero 2))
    rw [← qPow1_sq] at h0 ⊢
    dsimp only [lP]; linear_combination 25 * qPow 1 ^ 2 * hsp_alg + h0

noncomputable def lc4 : LSQ := toLSQ ((rogersCF ℤ).expand 4 (by decide))
noncomputable def lc12 : LSQ := toLSQ ((rogersCF ℤ).expand 12 (by decide))
noncomputable def lv4 : LSQ := qPow 8 * lc4 * lc12 ^ 3
noncomputable def ls4 : LSQ := qPow 4 * lc4 ^ 2 * lc12

lemma lc4_ne : lc4 ≠ 0 := toLSQ_ne_zero_of_cc_one (by rw [PowerSeries.constantCoeff_expand, cc_rogersCF])
lemma lc12_ne : lc12 ≠ 0 := toLSQ_ne_zero_of_cc_one (by rw [PowerSeries.constantCoeff_expand, cc_rogersCF])

lemma one_add_lv4_ne : (1 : LSQ) + lv4 ≠ 0 := by
  have hcc : (1 + (X : ℤ⟦X⟧) ^ 8 * (rogersCF ℤ).expand 4 (by decide) *
      ((rogersCF ℤ).expand 12 (by decide)) ^ 3).constantCoeff = 1 := by simp
  have h := toLSQ_ne_zero_of_cc_one hcc
  rw [map_add, map_one, map_mul, map_mul, toLSQ_X_pow, map_pow] at h
  exact h

lemma sm4_and_sp4_eq :
    10 * qPow 4 * (ls4 / (1 + lv4)) = lP12 p12_sm4_5 + lP12 p12_sp4_5 ∧
    10 * qPow 4 * ((lv4 / ls4) / (1 + lv4)) = lP12 p12_sm4_5 - lP12 p12_sp4_5 := by
  have h12 : ((rogersCF ℤ).expand 3 (by decide)).expand 4 (by decide) = (rogersCF ℤ).expand 12 (by decide) :=
    expand_expand_ls 3 4 (by decide) (by decide) (rogersCF ℤ)
  have hex_s1 : lsExpand 4 (by decide) ls1 = ls4 := by
    simp only [ls1, ls4, lc1, lc3, lc4, lc12, map_mul, map_pow, lsExpand_qPow, lsExpand_toLSQ, h12]
    norm_num
  have hex_v1 : lsExpand 4 (by decide) lv1 = lv4 := by
    simp only [lv1, lv4, lc1, lc3, lc4, lc12, map_mul, map_pow, lsExpand_qPow, lsExpand_toLSQ, h12]
    norm_num
  have hsm4 : 5 * qPow 4 * ((ls4 + lv4 / ls4) / (1 + lv4)) = lP12 p12_sm4_5 := by
    have h := congrArg (lsExpand 4 (by decide)) sm1_and_sp1_eq.1
    have hp : lsExpand 4 (by decide) (lP p8t_sm1_5) = lP12 p12_sm4_5 := by
      simp only [lP, lP12, p8t_sm1_5, p12_sm4_5, mkT, mkT12, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil,
        toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero, toLSQ_E30_eq, toLSQ_E60_eq,
        toLSQ_eulerProdPow_eq_lJ, qPow_nat0, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        Nat.cast_one, Nat.cast_ofNat, one_mul, zpow_zero, mul_one, map_add, map_mul, map_neg,
        map_one, map_ofNat, map_zpow₀, lsExpand_qPow,
        toLSQ_expand_euler 4 1 (by decide) (by decide),
        toLSQ_expand_euler 4 3 (by decide) (by decide),
        toLSQ_expand_euler 4 5 (by decide) (by decide),
        toLSQ_expand_euler 4 15 (by decide) (by decide)]
    simp only [map_mul, map_div₀, map_add, map_one, map_ofNat, lsExpand_qPow, hex_s1, hex_v1, hp,
      Nat.cast_ofNat, show (4 : ℤ) * 1 = 4 by norm_num] at h
    exact h
  have hsp4 : 5 * qPow 4 * ((ls4 - lv4 / ls4) / (1 + lv4)) = lP12 p12_sp4_5 := by
    have h := congrArg (lsExpand 4 (by decide)) sm1_and_sp1_eq.2
    have hp : lsExpand 4 (by decide) (lP p8_invE15) =
        qPow 8 * (lJ 4 ^ (1 : ℤ) * lJ 12 ^ (-1 : ℤ) * lJ 20 ^ (-5 : ℤ) * lJ 60 ^ (5 : ℤ)) := by
      simp only [lP, p8_invE15, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil, add_zero,
        toLSQ_E30_eq, toLSQ_eulerProdPow_eq_lJ, Int.cast_one, Nat.cast_ofNat, one_mul, zpow_zero,
        mul_one, map_mul, map_zpow₀, lsExpand_qPow,
        toLSQ_expand_euler 4 1 (by decide) (by decide),
        toLSQ_expand_euler 4 3 (by decide) (by decide),
        toLSQ_expand_euler 4 5 (by decide) (by decide),
        toLSQ_expand_euler 4 15 (by decide) (by decide)]
      norm_num
    simp only [map_div₀, map_sub, map_add, map_one, map_mul, map_neg, map_ofNat, hex_s1, hex_v1, hp] at h
    have hRHS : lP12 p12_sp4_5 =
        5 * qPow 4 * (-3 * (qPow 8 * (lJ 4 ^ (1 : ℤ) * lJ 12 ^ (-1 : ℤ) * lJ 20 ^ (-5 : ℤ) * lJ 60 ^ (5 : ℤ)))) := by
      simp only [lP12, p12_sp4_5, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero,
        toLSQ_E60_eq, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, zpow_zero, one_mul, mul_one]
      have hq12 : qPow 4 * qPow 8 = qPow 12 := by rw [qPow_mul_qPow]; norm_num
      rw [← hq12]; ring
    rw [hRHS, h]
  constructor
  · linear_combination hsm4 + hsp4
  · linear_combination hsm4 - hsp4

/-! ### Section 3: Level-60 Identities for `u = q c₁ c₄` (`sturm60_u_triv`, `sturm60_u_chi5`) -/

noncomputable def lk2 : LSQ := qPow 2 * lc2 * lc4 ^ 2
noncomputable def lu : LSQ := qPow 1 * lc1 * lc4

lemma lk1_ne : lk1 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 1) lc1_ne) (pow_ne_zero 2 lc2_ne)
lemma lk2_ne : lk2 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 2) lc2_ne) (pow_ne_zero 2 lc4_ne)
lemma lu_ne : lu ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 1) lc1_ne) lc4_ne

lemma one_sub_lk2_ne : (1 : LSQ) - lk2 ≠ 0 := by
  have hcc : (1 - (X : ℤ⟦X⟧) ^ 2 * (rogersCF ℤ).expand 2 (by decide) *
      ((rogersCF ℤ).expand 4 (by decide)) ^ 2).constantCoeff = 1 := by simp
  have h := toLSQ_ne_zero_of_cc_one hcc
  rw [map_sub, map_one, map_mul, map_mul, toLSQ_X_pow, map_pow] at h
  exact h

lemma one_add_lk2_ne : (1 : LSQ) + lk2 ≠ 0 := by
  have hcc : (1 + (X : ℤ⟦X⟧) ^ 2 * (rogersCF ℤ).expand 2 (by decide) *
      ((rogersCF ℤ).expand 4 (by decide)) ^ 2).constantCoeff = 1 := by simp
  have h := toLSQ_ne_zero_of_cc_one hcc
  rw [map_add, map_one, map_mul, map_mul, toLSQ_X_pow, map_pow] at h
  exact h

lemma lu_eq_lk1_mul_ratio : lu = lk1 * ((1 + lk2) / (1 - lk2)) := by
  have h := congrArg (lsExpand 2 (by decide)) lc1_sq_div_lc2
  have h4 : ((rogersCF ℤ).expand 2 (by decide)).expand 2 (by decide) = (rogersCF ℤ).expand 4 (by decide) :=
    expand_expand_ls 2 2 (by decide) (by decide) (rogersCF ℤ)
  have hex_k1 : lsExpand 2 (by decide) lk1 = lk2 := by
    simp only [lk1, lk2, lc1, lc2, lc4, map_mul, map_pow, lsExpand_qPow, lsExpand_toLSQ, h4]
    norm_num
  simp only [map_div₀, map_pow, map_sub, map_add, map_one, lc1, lc2, lsExpand_toLSQ, h4, hex_k1] at h
  change lc2 ^ 2 / lc4 = (1 - lk2) / (1 + lk2) at h
  rw [lu, lk1]
  have hc2 := lc2_ne; have hc4 := lc4_ne; have hkm := one_sub_lk2_ne; have hkp := one_add_lk2_ne
  field_simp at h ⊢
  linear_combination -qPow 1 * lc1 * h

lemma two_q_lu_both :
    2 * qPow 1 * lu⁻¹ = lP12 p12_E_up2 + lP12 p12_E_um ∧
    2 * qPow 1 * lu = lP12 p12_E_up2 - lP12 p12_E_um := by
  have h4 : ((rogersCF ℤ).expand 2 (by decide)).expand 2 (by decide) = (rogersCF ℤ).expand 4 (by decide) :=
    expand_expand_ls 2 2 (by decide) (by decide) (rogersCF ℤ)
  have hex_k1 : lsExpand 2 (by decide) lk1 = lk2 := by
    simp only [lk1, lk2, lc1, lc2, lc4, map_mul, map_pow, lsExpand_qPow, lsExpand_toLSQ, h4]
    norm_num
  have hW1 : qPow 1 * (lk1⁻¹ + lk1) = lP12 p12_W_s := by
    have hlift : p12_W_s = liftPoly8 p8_W_s := rfl
    rw [lP12, hlift, evalPoly12_liftPoly8]; exact q_W_eq
  have hEk1 : qPow 1 * (lk1⁻¹ - lk1) = lP12 p12_Ek1m := by
    have hlift : p12_Ek1m = liftPoly8 p8t_Ek1m := rfl
    rw [lP12, hlift, evalPoly12_liftPoly8]
    simpa [p8t_Ek1m, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil] using q_Ek1m_LSQ
  have hW2 : qPow 2 * (lk2⁻¹ + lk2) = lP12 p12_W_2q := by
    have h := congrArg (lsExpand 2 (by decide)) q_W_eq
    have hp : lsExpand 2 (by decide) (toLSQ (evalPoly8 p8_W_s)) = lP12 p12_W_2q := by
      simp only [lP12, p8_W_s, p12_W_2q, mkT, mkT12, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil,
        toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero, toLSQ_E30_eq, toLSQ_E60_eq,
        toLSQ_eulerProdPow_eq_lJ, qPow_nat0, Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, one_mul,
        zpow_zero, mul_one, map_add, map_mul, map_ofNat, map_zpow₀, lsExpand_qPow,
        toLSQ_expand_euler 2 1 (by decide) (by decide),
        toLSQ_expand_euler 2 2 (by decide) (by decide),
        toLSQ_expand_euler 2 3 (by decide) (by decide),
        toLSQ_expand_euler 2 5 (by decide) (by decide),
        toLSQ_expand_euler 2 6 (by decide) (by decide),
        toLSQ_expand_euler 2 10 (by decide) (by decide),
        toLSQ_expand_euler 2 15 (by decide) (by decide),
        toLSQ_expand_euler 2 30 (by decide) (by decide)]
      norm_num
    simp only [lW, map_mul, map_add, map_inv₀, lsExpand_qPow, hex_k1, hp,
      Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] at h
    exact h
  have hEk2 : qPow 2 * (lk2⁻¹ - lk2) = lP12 p12_Ek2m := by
    have h := congrArg (lsExpand 2 (by decide)) q_Ek1m_LSQ
    have hp : lsExpand 2 (by decide) (toLSQ (E30 (-1) 1 0 5 0 (-5) 0 0)) = lP12 p12_Ek2m := by
      simp only [lP12, p12_Ek2m, mkT12, toLSQ_evalPoly12_cons, toLSQ_evalPoly12_nil, add_zero,
        toLSQ_E30_eq, toLSQ_E60_eq, toLSQ_eulerProdPow_eq_lJ, qPow_nat0, Int.cast_one, one_mul,
        zpow_zero, mul_one, map_mul, map_zpow₀,
        toLSQ_expand_euler 2 1 (by decide) (by decide),
        toLSQ_expand_euler 2 2 (by decide) (by decide),
        toLSQ_expand_euler 2 5 (by decide) (by decide),
        toLSQ_expand_euler 2 10 (by decide) (by decide)]
    simp only [map_mul, map_sub, map_inv₀, lsExpand_qPow, hex_k1, hp,
      Nat.cast_ofNat, show (2 : ℤ) * 1 = 2 by norm_num] at h
    exact h
  have htriv : lP12 p12_W_s * lP12 p12_W_2q - 2 * qPow 2 * lP12 p12_Ek1m =
      lP12 p12_Ek2m * lP12 p12_E_up2 := by
    have h0 := toLSQ_e12_cancel rfl one_ne_zero sturm60_u_triv
    simp only [e12Sub, e12Mul, e12Sc, e12Sh2, P12Expr.sub, P12Expr.eval, lf60_W_s, lf60_W_2q,
      lf60_Ek1m, lf60_Ek2m, lf60_E_up2, lf60_X2, map_add, map_mul, toLSQ_of_intCast,
      show toLSQ (evalPoly12 p12_X2) = qPow 2 from lP12_X2_eq] at h0
    push_cast at h0; dsimp only [lP12]; linear_combination h0
  have hchi5 : lP12 p12_Ek1m * lP12 p12_W_2q - 2 * qPow 2 * lP12 p12_W_s =
      lP12 p12_Ek2m * lP12 p12_E_um := by
    have h0 := toLSQ_e12_cancel rfl one_ne_zero sturm60_u_chi5
    simp only [e12Add, e12Sub, e12Mul, e12Sc, e12Sh2, P12Expr.sub, P12Expr.eval, lf60_W_s, lf60_W_2q,
      lf60_Ek1m, lf60_Ek2m, lf60_E_um, lf60_X2, map_add, map_mul, toLSQ_of_intCast,
      show toLSQ (evalPoly12 p12_X2) = qPow 2 from lP12_X2_eq] at h0
    push_cast at h0; dsimp only [lP12]; linear_combination -h0
  have hEk2_ne : lP12 p12_Ek2m ≠ 0 := lP12_singleton_ne p12_Ek2m rfl one_ne_zero
  have hsum : qPow 1 * (lu⁻¹ + lu) = lP12 p12_E_up2 := by
    apply mul_left_cancel₀ hEk2_ne
    rw [← htriv, ← hW1, ← hW2, ← hEk1, ← hEk2, lu_eq_lk1_mul_ratio]
    have hk1 := lk1_ne; have hk2 := lk2_ne; have hkm := one_sub_lk2_ne; have hkp := one_add_lk2_ne
    field_simp; ring
  have hdiff : qPow 1 * (lu⁻¹ - lu) = lP12 p12_E_um := by
    apply mul_left_cancel₀ hEk2_ne
    rw [← hchi5, ← hW1, ← hW2, ← hEk1, ← hEk2, lu_eq_lk1_mul_ratio]
    have hk1 := lk1_ne; have hk2 := lk2_ne; have hkm := one_sub_lk2_ne; have hkp := one_add_lk2_ne
    field_simp; ring
  exact ⟨by linear_combination hsum + hdiff, by linear_combination hsum - hdiff⟩

/-! ### Section 4: `r_psi`, `r_phi`, `g_psi[0..2]`, `g_phi[0..2]`, and Master `FA + FE = 1` -/

noncomputable def lr_psi : LSQ := ls2 * (1 - lk1) * (1 + lxi1) / (2 * qPow 1 * lk1 * (1 + lk1))
noncomputable def lr_phi : LSQ := lk1 * (1 + lk1) * (1 - lxi1) / (2 * qPow 1 * ls2 * (1 - lk1))
noncomputable def lr0 : LSQ := lP p8t_r0_num / (12 * qPow 1 * lP p8t_M_r0)
noncomputable def lr1 : LSQ := lP p8t_r1_num / (10 * qPow 2 * lP p8t_M_r1)

lemma lr_psi_and_phi_eq : lr_psi = lr0 + lr1 ∧ lr_phi = -lr0 + lr1 := by
  have hEk1 : qPow 1 * (lk1⁻¹ - lk1) = lP p8t_Ek1m := by
    simpa [lP, p8t_Ek1m, mkT, toLSQ_evalPoly8_cons, toLSQ_evalPoly8_nil] using q_Ek1m_LSQ
  have hEk1_ne : lP p8t_Ek1m ≠ 0 := lP_singleton_ne p8t_Ek1m rfl one_ne_zero
  have hMr0_ne : lP p8t_M_r0 ≠ 0 := lP_singleton_ne p8t_M_r0 rfl one_ne_zero
  have hMr1_ne : lP p8t_M_r1 ≠ 0 := lP_singleton_ne p8t_M_r1 rfl one_ne_zero
  have hr0p : 12 * lP p8t_M_r0 * toLSQ e8_R_psi.1.eval =
      200 * qPow 4 * lP p8t_Ek1m * lP p8t_r0_num := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_r0_psi
    simp only [e8Sub, e8Sc, e8Mul, e8Sh4, P8Expr.sub, P8Expr.eval, lf12_M_r0, lf12_Ek1m,
      lf12_r0_num, lf_X4, map_add, map_mul, toLSQ_of_intCast,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; dsimp only [lP]; linear_combination h0
  have hr1p : 10 * lP p8t_M_r1 * toLSQ e8_R_psi.2.eval =
      200 * qPow 3 * lP p8t_Ek1m * lP p8t_r1_num := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_r1_psi
    simp only [e8Sub, e8Sc, e8Mul, e8Sh3, P8Expr.sub, P8Expr.eval, lf12_M_r1, lf12_Ek1m,
      lf12_r1_num, lf_X2, lf_X, map_add, map_mul, toLSQ_of_intCast,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq] at h0
    have hq3 : qPow 2 * qPow 1 = qPow 3 := by rw [qPow_mul_qPow]; norm_num
    rw [← mul_assoc (qPow 2), hq3] at h0; push_cast at h0; dsimp only [lP]; linear_combination h0
  have hr0f : 12 * lP p8t_M_r0 * toLSQ e8_R_phi.1.eval =
      -200 * qPow 4 * lP p8t_Ek1m * lP p8t_r0_num := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_r0_phi
    simp only [e8Add, e8Sc, e8Mul, e8Sh4, P8Expr.eval, lf12_M_r0, lf12_Ek1m, lf12_r0_num, lf_X4,
      map_add, map_mul, toLSQ_of_intCast,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; dsimp only [lP]; linear_combination h0
  have hr1f : 10 * lP p8t_M_r1 * toLSQ e8_R_phi.2.eval =
      200 * qPow 3 * lP p8t_Ek1m * lP p8t_r1_num := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_r1_phi
    simp only [e8Sub, e8Sc, e8Mul, e8Sh3, P8Expr.sub, P8Expr.eval, lf12_M_r1, lf12_Ek1m,
      lf12_r1_num, lf_X2, lf_X, map_add, map_mul, toLSQ_of_intCast,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq] at h0
    have hq3 : qPow 2 * qPow 1 = qPow 3 := by rw [qPow_mul_qPow]; norm_num
    rw [← mul_assoc (qPow 2), hq3] at h0; push_cast at h0; dsimp only [lP]; linear_combination h0
  have hRpsi_sum : toLSQ e8_R_psi.1.eval + toLSQ e8_R_psi.2.eval =
      200 * qPow 5 * lP p8t_Ek1m * lr_psi := by
    have hsum : toLSQ e8_R_psi.1.eval + toLSQ e8_R_psi.2.eval =
        (lP p8t_S30_p5 - 5 * lP p8_S30_s) *
          ((lP p8_W_s + lP p8t_Ek1m) * (lP p8_W_s - 2 * qPow 1)) * (5 * qPow 1 + lP p8_xi1_s) := by
      simp only [e8_R_psi, e8_F2_0, e8_F2_1, e8PairMul, e8Add, e8Sub, e8Mul, e8Sc, e8Sh1,
        P8Expr.sub, P8Expr.eval, lf_S30_s, lf12_S30_p5, lf_W_s, lf12_Ek1m, lf_X, lf_xi1_s,
        map_add, map_mul, toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq]
      push_cast; dsimp only [lP]; ring
    rw [hsum, ← q2_S30_plus_eq, lP, ← q2_S30_eq, lP, ← q_W_eq, ← hEk1, lP, ← lxi1_eq_p8,
      lW, lr_psi]
    have hq5 : qPow 1 * qPow 1 * qPow 1 * qPow 2 = qPow 5 := by
      rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; norm_num
    have hq1 := qPow_ne_zero 1; have hk1 := lk1_ne; have hkp := one_add_lk1_ne
    have h2 : (2 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 2 (by decide)
    have hs2 : ls2 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 2) (pow_ne_zero 2 lc2_ne)) lc6_ne
    rw [← hq5]; field_simp; ring
  have hRphi_sum : toLSQ e8_R_phi.1.eval + toLSQ e8_R_phi.2.eval =
      200 * qPow 5 * lP p8t_Ek1m * lr_phi := by
    have hsum : toLSQ e8_R_phi.1.eval + toLSQ e8_R_phi.2.eval =
        (lP p8t_S30_p5 + 5 * lP p8_S30_s) *
          ((lP p8_W_s - lP p8t_Ek1m) * (lP p8_W_s + 2 * qPow 1)) * (5 * qPow 1 - lP p8_xi1_s) := by
      simp only [e8_R_phi, e8_F2_0, e8_F2_1, e8PairMul, e8Add, e8Sub, e8Mul, e8Sc, e8Sh1,
        P8Expr.sub, P8Expr.eval, lf_S30_s, lf12_S30_p5, lf_W_s, lf12_Ek1m, lf_X, lf_xi1_s,
        map_add, map_mul, toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq]
      push_cast; dsimp only [lP]; ring
    rw [hsum, ← q2_S30_plus_eq, lP, ← q2_S30_eq, lP, ← q_W_eq, ← hEk1, lP, ← lxi1_eq_p8,
      lW, lr_phi]
    have hq5 : qPow 1 * qPow 1 * qPow 1 * qPow 2 = qPow 5 := by
      rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; norm_num
    have hq1 := qPow_ne_zero 1; have hk1 := lk1_ne; have hkm := one_sub_lk1_ne
    have h2 : (2 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 2 (by decide)
    have hs2 : ls2 ≠ 0 := mul_ne_zero (mul_ne_zero (qPow_ne_zero 2) (pow_ne_zero 2 lc2_ne)) lc6_ne
    rw [← hq5]; field_simp; ring
  have hne : (200 : LSQ) * qPow 5 * lP p8t_Ek1m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (lsq_nat_ne 200 (by decide)) (qPow_ne_zero 5)) hEk1_ne
  have hq41 : qPow 4 * qPow 1 = qPow 5 := by rw [qPow_mul_qPow]; norm_num
  have hq32 : qPow 3 * qPow 2 = qPow 5 := by rw [qPow_mul_qPow]; norm_num
  have h12 : (12 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 12 (by decide)
  have h10 : (10 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 10 (by decide)
  have hq1 := qPow_ne_zero 1; have hq2 := qPow_ne_zero 2
  have h1 : toLSQ e8_R_psi.1.eval = 200 * qPow 5 * lP p8t_Ek1m * lr0 := by
    rw [lr0]; field_simp; rw [← hq41]; linear_combination qPow 1 * hr0p
  have h2 : toLSQ e8_R_psi.2.eval = 200 * qPow 5 * lP p8t_Ek1m * lr1 := by
    rw [lr1]; field_simp; rw [← hq32]; linear_combination qPow 2 * hr1p
  have h3 : toLSQ e8_R_phi.1.eval = -(200 * qPow 5 * lP p8t_Ek1m * lr0) := by
    rw [lr0]; field_simp; rw [← hq41]; linear_combination qPow 1 * hr0f
  have h4 : toLSQ e8_R_phi.2.eval = 200 * qPow 5 * lP p8t_Ek1m * lr1 := by
    rw [lr1]; field_simp; rw [← hq32]; linear_combination qPow 2 * hr1f
  constructor
  · apply mul_left_cancel₀ hne; linear_combination -hRpsi_sum + h1 + h2
  · apply mul_left_cancel₀ hne; linear_combination -hRphi_sum + h3 + h4

/-- 3-dissection triple multiplication in `LSQ`. -/
noncomputable def lD3Mul (x y : LSQ × LSQ × LSQ) : LSQ × LSQ × LSQ :=
  (x.1 * y.1 + qPow 1 * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + qPow 1 * (x.2.2 * y.2.2),
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

noncomputable def lF_psi_d3 : LSQ × LSQ × LSQ :=
  lD3Mul (lD3Mul (1, 0, -lal) (1, la1, la1 ^ 2)) (lqb ^ 2, qPow 1 * lqb, qPow 2)

noncomputable def lF_phi_d3 : LSQ × LSQ × LSQ :=
  lD3Mul (lD3Mul (lqb, -qPow 1, 0) (lb1 ^ 2, qPow 1, lb1)) (1, qPow 1 * lal ^ 2, lal)

noncomputable def lPg0 : LSQ := lP p8t_Pg0_num / (60 * lP p8t_M_Pg0)
noncomputable def lPg1 : LSQ := lP p8t_Pg1_num / (960 * qPow 2 * lP p8t_M_Pg1)
noncomputable def lPg2 : LSQ := lP p8t_Pg2_num / (1200 * lP p8t_M_Pg2)
noncomputable def lQg0 : LSQ := lP p8t_Qg0_num / (20 * qPow 2 * lP p8t_M_Qg0)
noncomputable def lQg1 : LSQ := lP p8t_Qg1_num / (240 * lP p8t_M_Qg1)
noncomputable def lQg2 : LSQ := lP p8t_Qg2_num / (4 * lP p8t_M_Qg2)

private lemma e8D3Mul_sum (x y : (P8Expr × P8Expr) × (P8Expr × P8Expr) × (P8Expr × P8Expr)) :
    let ex := (toLSQ x.1.1.eval + toLSQ x.1.2.eval, toLSQ x.2.1.1.eval + toLSQ x.2.1.2.eval,
               toLSQ x.2.2.1.eval + toLSQ x.2.2.2.eval)
    let ey := (toLSQ y.1.1.eval + toLSQ y.1.2.eval, toLSQ y.2.1.1.eval + toLSQ y.2.1.2.eval,
               toLSQ y.2.2.1.eval + toLSQ y.2.2.2.eval)
    let ez := e8D3Mul x y
    (toLSQ ez.1.1.eval + toLSQ ez.1.2.eval, toLSQ ez.2.1.1.eval + toLSQ ez.2.1.2.eval,
     toLSQ ez.2.2.1.eval + toLSQ ez.2.2.2.eval) = lD3Mul ex ey := by
  dsimp only [e8D3Mul, e8PairAdd, e8PairSh1, e8PairMul, e8Add, e8Mul, e8Sh1, lD3Mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
  · simp only [P8Expr.eval, lf_X, map_add, map_mul, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq]
    ring

private lemma lF_psi_32_eq :
    (toLSQ e8_F_psi_32.1.1.eval + toLSQ e8_F_psi_32.1.2.eval,
     toLSQ e8_F_psi_32.2.1.1.eval + toLSQ e8_F_psi_32.2.1.2.eval,
     toLSQ e8_F_psi_32.2.2.1.eval + toLSQ e8_F_psi_32.2.2.2.eval) =
    (32 * qPow 4 * lF_psi_d3.1, 32 * qPow 4 * lF_psi_d3.2.1, 32 * qPow 4 * lF_psi_d3.2.2) := by
  rw [e8_F_psi_32, e8D3Mul_sum, e8D3Mul_sum]
  have hs1 := lb1_add_qa1_eq; have hd1 := lb1_sub_qa1_eq
  have hs2 := lqb_add_q2_lal_eq; have hd2 := lqb_sub_q2_lal_eq
  have h2qa1 : lP p8t_sum_ab - lP p8t_diff_ab = 2 * qPow 1 * la1 := by linear_combination -hs1 + hd1
  have h2q2a2 : lP p8t_sum_ab2 - lP p8t_diff_ab2 = 2 * qPow 2 * lal := by linear_combination -hs2 + hd2
  have h2b2 : lP p8t_sum_ab2 + lP p8t_diff_ab2 = 2 * lqb := by linear_combination -hs2 - hd2
  simp only [e8_s1sq_d1sq, e8_2s1d1, e8_s2sq_d2sq, e8_2s2d2, e8Add, e8Mul, e8Sc, e8Sh1, P8Expr.eval,
    lf_X, lf_X2, lf12_sum_ab, lf12_diff_ab, lf12_sum_ab2, lf12_diff_ab2, map_zero, map_add, map_mul,
    toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
    show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq]
  push_cast
  have hA1 : (-1 : LSQ) * lP p8t_sum_ab2 + lP p8t_diff_ab2 = -(2 * qPow 2 * lal) := by
    linear_combination -h2q2a2
  have hA2 : (2 : LSQ) * (qPow 1 * lP p8t_sum_ab) + (-2) * (qPow 1 * lP p8t_diff_ab) =
      4 * qPow 2 * la1 := by
    rw [← qPow1_sq]; linear_combination 2 * qPow 1 * h2qa1
  have hA3 : lP p8t_sum_ab * lP p8t_sum_ab + lP p8t_diff_ab * lP p8t_diff_ab +
      (-1) * (2 * (lP p8t_sum_ab * lP p8t_diff_ab)) = 4 * qPow 2 * la1 ^ 2 := by
    rw [← qPow1_sq]; linear_combination (lP p8t_sum_ab - lP p8t_diff_ab + 2 * qPow 1 * la1) * h2qa1
  have hA4 : lP p8t_sum_ab2 * lP p8t_sum_ab2 + lP p8t_diff_ab2 * lP p8t_diff_ab2 +
      2 * (lP p8t_sum_ab2 * lP p8t_diff_ab2) = 4 * lqb ^ 2 := by
    linear_combination (lP p8t_sum_ab2 + lP p8t_diff_ab2 + 2 * lqb) * h2b2
  have hA5 : (2 : LSQ) * (qPow 1 * lP p8t_sum_ab2) + 2 * (qPow 1 * lP p8t_diff_ab2) =
      4 * qPow 1 * lqb := by linear_combination 2 * qPow 1 * h2b2
  dsimp only [lP] at hA1 hA2 hA3 hA4 hA5
  rw [hA1, hA2, hA3, hA4, hA5]
  dsimp only [lF_psi_d3, lD3Mul]
  have hq4 : qPow 2 * qPow 2 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
  rw [← hq4]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma lF_phi_32_eq :
    (toLSQ e8_F_phi_32.1.1.eval + toLSQ e8_F_phi_32.1.2.eval,
     toLSQ e8_F_phi_32.2.1.1.eval + toLSQ e8_F_phi_32.2.1.2.eval,
     toLSQ e8_F_phi_32.2.2.1.eval + toLSQ e8_F_phi_32.2.2.2.eval) =
    (32 * qPow 4 * lF_phi_d3.1, 32 * qPow 4 * lF_phi_d3.2.1, 32 * qPow 4 * lF_phi_d3.2.2) := by
  rw [e8_F_phi_32, e8D3Mul_sum, e8D3Mul_sum]
  have hs1 := lb1_add_qa1_eq; have hd1 := lb1_sub_qa1_eq
  have hs2 := lqb_add_q2_lal_eq; have hd2 := lqb_sub_q2_lal_eq
  have h2b1 : lP p8t_sum_ab + lP p8t_diff_ab = 2 * lb1 := by linear_combination -hs1 - hd1
  have h2q2a2 : lP p8t_sum_ab2 - lP p8t_diff_ab2 = 2 * qPow 2 * lal := by linear_combination -hs2 + hd2
  have h2b2 : lP p8t_sum_ab2 + lP p8t_diff_ab2 = 2 * lqb := by linear_combination -hs2 - hd2
  simp only [e8_s1sq_d1sq, e8_2s1d1, e8_s2sq_d2sq, e8_2s2d2, e8Add, e8Mul, e8Sc, e8Sh1, e8Sh2,
    P8Expr.eval, lf_X, lf_X2, lf_X4, lf12_sum_ab, lf12_diff_ab, lf12_sum_ab2, lf12_diff_ab2,
    map_zero, map_add, map_mul, toLSQ_of_intCast,
    show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
    show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
    show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq]
  push_cast
  have hB1 : lP p8t_sum_ab2 + lP p8t_diff_ab2 = 2 * lqb := h2b2
  have hB2 : lP p8t_sum_ab * lP p8t_sum_ab + lP p8t_diff_ab * lP p8t_diff_ab +
      2 * (lP p8t_sum_ab * lP p8t_diff_ab) = 4 * lb1 ^ 2 := by
    linear_combination (lP p8t_sum_ab + lP p8t_diff_ab + 2 * lb1) * h2b1
  have hB3 : (2 : LSQ) * lP p8t_sum_ab + 2 * lP p8t_diff_ab = 4 * lb1 := by
    linear_combination 2 * h2b1
  have hB4 : qPow 1 * (lP p8t_sum_ab2 * lP p8t_sum_ab2 + lP p8t_diff_ab2 * lP p8t_diff_ab2) +
      (-1) * (qPow 1 * (2 * (lP p8t_sum_ab2 * lP p8t_diff_ab2))) = 4 * qPow 4 * (qPow 1 * lal ^ 2) := by
    have hq4 : qPow 2 * qPow 2 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
    rw [← hq4]
    linear_combination qPow 1 * (lP p8t_sum_ab2 - lP p8t_diff_ab2 + 2 * qPow 2 * lal) * h2q2a2
  have hB5 : (2 : LSQ) * (qPow 2 * lP p8t_sum_ab2) + (-2) * (qPow 2 * lP p8t_diff_ab2) =
      4 * qPow 4 * lal := by
    have hq4 : qPow 2 * qPow 2 = qPow 4 := by rw [qPow_mul_qPow]; norm_num
    rw [← hq4]; linear_combination 2 * qPow 2 * h2q2a2
  dsimp only [lP] at hB1 hB2 hB3 hB4 hB5
  rw [hB1, hB2, hB3, hB4, hB5]
  dsimp only [lF_phi_d3, lD3Mul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma combine_g_pair {r0 r1 A0 A1 F P Q : LSQ}
    (hF : A0 + A1 = 32 * qPow 4 * F)
    (hP : r0 * A0 + r1 * A1 = 32 * qPow 4 * P)
    (hQ : r0 * A1 + r1 * A0 = 32 * qPow 4 * Q) :
    (r0 + r1) * F = P + Q := by
  have hne : (32 : LSQ) * qPow 4 ≠ 0 := mul_ne_zero (lsq_nat_ne 32 (by decide)) (qPow_ne_zero 4)
  apply mul_left_cancel₀ hne
  linear_combination -(r0 + r1) * hF + hP + hQ

private lemma combine_g_pair_phi {r0 r1 B0 B1 F P Q : LSQ}
    (hF : B0 + B1 = 32 * qPow 4 * F)
    (hP : -r0 * B0 + r1 * B1 = 32 * qPow 4 * P)
    (hQ : -r0 * B1 + r1 * B0 = -(32 * qPow 4 * Q)) :
    (-r0 + r1) * F = P - Q := by
  have hne : (32 : LSQ) * qPow 4 ≠ 0 := mul_ne_zero (lsq_nat_ne 32 (by decide)) (qPow_ne_zero 4)
  apply mul_left_cancel₀ hne
  linear_combination -(-r0 + r1) * hF + hP + hQ

lemma g_psi_and_phi_eq :
    (lr_psi * lF_psi_d3.1 = lPg0 + lQg0 ∧
     lr_psi * lF_psi_d3.2.1 = lPg1 + lQg1 ∧
     lr_psi * lF_psi_d3.2.2 = lPg2 + lQg2) ∧
    (lr_phi * lF_phi_d3.1 = lPg0 - lQg0 ∧
     lr_phi * lF_phi_d3.2.1 = lPg1 - lQg1 ∧
     lr_phi * lF_phi_d3.2.2 = lPg2 - lQg2) := by
  have hMr0_ne : lP p8t_M_r0 ≠ 0 := lP_singleton_ne p8t_M_r0 rfl one_ne_zero
  have hMr1_ne : lP p8t_M_r1 ≠ 0 := lP_singleton_ne p8t_M_r1 rfl one_ne_zero
  have hMP0_ne : lP p8t_M_Pg0 ≠ 0 := lP_singleton_ne p8t_M_Pg0 rfl one_ne_zero
  have hMP1_ne : lP p8t_M_Pg1 ≠ 0 := lP_singleton_ne p8t_M_Pg1 rfl one_ne_zero
  have hMP2_ne : lP p8t_M_Pg2 ≠ 0 := lP_singleton_ne p8t_M_Pg2 rfl one_ne_zero
  have hMQ0_ne : lP p8t_M_Qg0 ≠ 0 := lP_singleton_ne p8t_M_Qg0 rfl one_ne_zero
  have hMQ1_ne : lP p8t_M_Qg1 ≠ 0 := lP_singleton_ne p8t_M_Qg1 rfl one_ne_zero
  have hMQ2_ne : lP p8t_M_Qg2 ≠ 0 := lP_singleton_ne p8t_M_Qg2 rfl one_ne_zero
  have hq1_2 : qPow 2 = qPow 1 ^ 2 := qPow1_sq.symm
  have hq1_4 : qPow 4 = qPow 1 ^ 4 := by
    calc qPow 4 = qPow 2 * qPow 2 := by rw [qPow_mul_qPow]; norm_num
      _ = qPow 1 ^ 4 := by rw [hq1_2]; ring
  have hq1 := qPow_ne_zero 1; have hq2 := qPow_ne_zero 2
  have h4 : (4 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 4 (by decide)
  have h10 : (10 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 10 (by decide)
  have h12 : (12 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 12 (by decide)
  have h20 : (20 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 20 (by decide)
  have h60 : (60 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 60 (by decide)
  have h240 : (240 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 240 (by decide)
  have h960 : (960 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 960 (by decide)
  have h1200 : (1200 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 1200 (by decide)
  have hFpsi := lF_psi_32_eq
  have hFphi := lF_phi_32_eq
  have hr := lr_psi_and_phi_eq
  -- Unpack all 12 Sturm equations into `r0 * X + r1 * Y = ±32 q^4 * P/Q`!
  have hg0pP : lr0 * toLSQ e8_F_psi_32.1.1.eval + lr1 * toLSQ e8_F_psi_32.1.2.eval = 32 * qPow 4 * lPg0 := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_g_psi_0_P
    simp only [e8Sub, e8Add, e8Sh1, e8Sh6, e8Sc, e8Mul, P8Expr.sub, P8Expr.eval, lf_X, lf_X2, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Pg0, lf12_r0_num, lf12_r1_num, lf12_Pg0_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lPg0]; field_simp
    dsimp only [lP] at h0 ⊢; rw [hq1_2, hq1_4] at h0 ⊢; linear_combination 120 * qPow 1 * h0
  have hg0pQ : lr0 * toLSQ e8_F_psi_32.1.2.eval + lr1 * toLSQ e8_F_psi_32.1.1.eval = 32 * qPow 4 * lQg0 := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_g_psi_0_Q
    simp only [e8Sub, e8Add, e8Sh1, e8Sh4, e8Sc, e8Mul, P8Expr.sub, P8Expr.eval, lf_X, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Qg0, lf12_r0_num, lf12_r1_num, lf12_Qg0_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lQg0]; field_simp
    dsimp only [lP] at h0 ⊢; simp only [hq1_2, hq1_4] at h0 ⊢; linear_combination 40 * qPow 1 * h0
  have hg0fP : -lr0 * toLSQ e8_F_phi_32.1.1.eval + lr1 * toLSQ e8_F_phi_32.1.2.eval = 32 * qPow 4 * lPg0 := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_g_phi_0_P
    simp only [e8Sub, e8Add, e8Sh1, e8Sh6, e8Sc, e8Mul, P8Expr.sub, P8Expr.eval, lf_X, lf_X2, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Pg0, lf12_r0_num, lf12_r1_num, lf12_Pg0_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lPg0]; field_simp
    dsimp only [lP] at h0 ⊢; rw [hq1_2, hq1_4] at h0 ⊢; linear_combination 120 * qPow 1 * h0
  have hg0fQ : -lr0 * toLSQ e8_F_phi_32.1.2.eval + lr1 * toLSQ e8_F_phi_32.1.1.eval = -(32 * qPow 4 * lQg0) := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_g_phi_0_Q
    simp only [e8Add, e8Sh1, e8Sh4, e8Sc, e8Mul, P8Expr.eval, lf_X, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Qg0, lf12_r0_num, lf12_r1_num, lf12_Qg0_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lQg0]; field_simp
    dsimp only [lP] at h0 ⊢; simp only [hq1_2, hq1_4] at h0 ⊢; linear_combination 40 * qPow 1 * h0
  have hg1pP : lr0 * toLSQ e8_F_psi_32.2.1.1.eval + lr1 * toLSQ e8_F_psi_32.2.1.2.eval = 32 * qPow 4 * lPg1 := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_g_psi_1_P
    simp only [e8Sub, e8Add, e8Sh1, e8Sh4, e8Sc, e8Mul, P8Expr.sub, P8Expr.eval, lf_X, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Pg1, lf12_r0_num, lf12_r1_num, lf12_Pg1_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lPg1]; field_simp
    dsimp only [lP] at h0 ⊢; simp only [hq1_2, hq1_4] at h0 ⊢; linear_combination 1920 * qPow 1 * h0
  have hg1pQ : lr0 * toLSQ e8_F_psi_32.2.1.2.eval + lr1 * toLSQ e8_F_psi_32.2.1.1.eval = 32 * qPow 4 * lQg1 := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_g_psi_1_Q
    simp only [e8Sub, e8Add, e8Sh1, e8Sh6, e8Sc, e8Mul, P8Expr.sub, P8Expr.eval, lf_X, lf_X2, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Qg1, lf12_r0_num, lf12_r1_num, lf12_Qg1_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lQg1]; field_simp
    dsimp only [lP] at h0 ⊢; rw [hq1_2, hq1_4] at h0 ⊢; linear_combination 480 * qPow 1 * h0
  have hg1fP : -lr0 * toLSQ e8_F_phi_32.2.1.1.eval + lr1 * toLSQ e8_F_phi_32.2.1.2.eval = 32 * qPow 4 * lPg1 := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_g_phi_1_P
    simp only [e8Sub, e8Add, e8Sh1, e8Sh4, e8Sc, e8Mul, P8Expr.sub, P8Expr.eval, lf_X, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Pg1, lf12_r0_num, lf12_r1_num, lf12_Pg1_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lPg1]; field_simp
    dsimp only [lP] at h0 ⊢; simp only [hq1_2, hq1_4] at h0 ⊢; linear_combination 1920 * qPow 1 * h0
  have hg1fQ : -lr0 * toLSQ e8_F_phi_32.2.1.2.eval + lr1 * toLSQ e8_F_phi_32.2.1.1.eval = -(32 * qPow 4 * lQg1) := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_g_phi_1_Q
    simp only [e8Add, e8Sh1, e8Sh6, e8Sc, e8Mul, P8Expr.eval, lf_X, lf_X2, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Qg1, lf12_r0_num, lf12_r1_num, lf12_Qg1_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lQg1]; field_simp
    dsimp only [lP] at h0 ⊢; rw [hq1_2, hq1_4] at h0 ⊢; linear_combination 480 * qPow 1 * h0
  have hg2pP : lr0 * toLSQ e8_F_psi_32.2.2.1.eval + lr1 * toLSQ e8_F_psi_32.2.2.2.eval = 32 * qPow 4 * lPg2 := by
    have h0' := toLSQ_e8_cancel rfl one_ne_zero sturm_g_psi_2_P
    have h0 : toLSQ (e8Sub (e8Add (e8Sh1 (e8Sc 25 (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Pg2)) (e8Mul (.leaf lf12_r0_num) e8_F_psi_32.2.2.1)))) (e8Sc 30 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Pg2)) (e8Mul (.leaf lf12_r1_num) e8_F_psi_32.2.2.2)))) (e8Sc 8 (e8Sh6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Pg2_num))))).eval = 0 := by
      simp only [e8Mul, P8Expr.eval, map_mul] at h0'
      exact (mul_eq_zero.mp h0').resolve_left (lP_singleton_ne p8t_C_g_psi_2_P rfl one_ne_zero)
    simp only [e8Sub, e8Add, e8Sh1, e8Sh6, e8Sc, e8Mul, P8Expr.sub, P8Expr.eval, lf_X, lf_X2, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Pg2, lf12_r0_num, lf12_r1_num, lf12_Pg2_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lPg2]; field_simp
    dsimp only [lP] at h0 ⊢; rw [hq1_2, hq1_4] at h0 ⊢; linear_combination 480 * qPow 1 * h0
  have hg2pQ : lr0 * toLSQ e8_F_psi_32.2.2.2.eval + lr1 * toLSQ e8_F_psi_32.2.2.1.eval = 32 * qPow 4 * lQg2 := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_g_psi_2_Q
    simp only [e8Sub, e8Add, e8Sh1, e8Sh6, e8Sc, e8Mul, P8Expr.sub, P8Expr.eval, lf_X, lf_X2, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Qg2, lf12_r0_num, lf12_r1_num, lf12_Qg2_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lQg2]; field_simp
    dsimp only [lP] at h0 ⊢; rw [hq1_2, hq1_4] at h0 ⊢; linear_combination 8 * qPow 1 * h0
  have hg2fP : -lr0 * toLSQ e8_F_phi_32.2.2.1.eval + lr1 * toLSQ e8_F_phi_32.2.2.2.eval = 32 * qPow 4 * lPg2 := by
    have h0' := toLSQ_e8_cancel rfl one_ne_zero sturm_g_phi_2_P
    have h0 : toLSQ (e8Sub (e8Add (e8Sh1 (e8Sc (-25) (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Pg2)) (e8Mul (.leaf lf12_r0_num) e8_F_phi_32.2.2.1)))) (e8Sc 30 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Pg2)) (e8Mul (.leaf lf12_r1_num) e8_F_phi_32.2.2.2)))) (e8Sc 8 (e8Sh6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Pg2_num))))).eval = 0 := by
      simp only [e8Mul, P8Expr.eval, map_mul] at h0'
      exact (mul_eq_zero.mp h0').resolve_left (lP_singleton_ne p8t_C_g_phi_2_P rfl one_ne_zero)
    simp only [e8Sub, e8Add, e8Sh1, e8Sh6, e8Sc, e8Mul, P8Expr.sub, P8Expr.eval, lf_X, lf_X2, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Pg2, lf12_r0_num, lf12_r1_num, lf12_Pg2_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lPg2]; field_simp
    dsimp only [lP] at h0 ⊢; rw [hq1_2, hq1_4] at h0 ⊢; linear_combination 480 * qPow 1 * h0
  have hg2fQ : -lr0 * toLSQ e8_F_phi_32.2.2.2.eval + lr1 * toLSQ e8_F_phi_32.2.2.1.eval = -(32 * qPow 4 * lQg2) := by
    have h0 := toLSQ_e8_cancel rfl one_ne_zero sturm_g_phi_2_Q
    simp only [e8Add, e8Sh1, e8Sh6, e8Sc, e8Mul, P8Expr.eval, lf_X, lf_X2, lf_X4,
      lf12_M_r0, lf12_M_r1, lf12_M_Qg2, lf12_r0_num, lf12_r1_num, lf12_Qg2_num, map_add, map_mul,
      toLSQ_of_intCast, show toLSQ (evalPoly8 p8_X) = qPow 1 from lP_X_eq,
      show toLSQ (evalPoly8 p8_X2) = qPow 2 from lP_X2_eq,
      show toLSQ (evalPoly8 p8_X4) = qPow 4 from lP_X4_eq] at h0
    push_cast at h0; rw [lr0, lr1, lQg2]; field_simp
    dsimp only [lP] at h0 ⊢; rw [hq1_2, hq1_4] at h0 ⊢; linear_combination 8 * qPow 1 * h0
  rw [hr.1, hr.2]
  exact ⟨⟨combine_g_pair (congrArg Prod.fst hFpsi) hg0pP hg0pQ,
          combine_g_pair (congrArg (fun p ↦ p.2.1) hFpsi) hg1pP hg1pQ,
          combine_g_pair (congrArg (fun p ↦ p.2.2) hFpsi) hg2pP hg2pQ⟩,
         ⟨combine_g_pair_phi (congrArg Prod.fst hFphi) hg0fP hg0fQ,
          combine_g_pair_phi (congrArg (fun p ↦ p.2.1) hFphi) hg1fP hg1fQ,
          combine_g_pair_phi (congrArg (fun p ↦ p.2.2) hFphi) hg2fP hg2fQ⟩⟩

/-- Final normalized components `FA_psi, FE_psi, FA_phi, FE_phi` (each normalized by `E₁₂`). -/
noncomputable def lFA_psi : LSQ :=
  (lP12 p12_etaFA_E12 / lP12 p12_N10) *
    (lP12 p12_C0 * (lPg1 + lQg1) + lP12 p12_C1 * (lPg0 + lQg0) + qPow 1 * lP12 p12_C2 * (lPg2 + lQg2))

noncomputable def lFA_phi : LSQ :=
  (lP12 p12_etaFA_E12 / lP12 p12_N10) *
    (lP12 p12_C0 * (lPg1 - lQg1) + lP12 p12_C1 * (lPg0 - lQg0) + qPow 1 * lP12 p12_C2 * (lPg2 - lQg2))

noncomputable def lFE_psi : LSQ :=
  -(lP12 p12_N10_base_E12 / (qPow 5 * lP12 p12_N10)) * lu⁻¹ * (ls4 / (1 + lv4)) *
    (qPow 6 * lB10 + qPow 4 * la4 * lA10)

noncomputable def lFE_phi : LSQ :=
  (lP12 p12_N10_base_E12 / (qPow 5 * lP12 p12_N10)) * lu * ((lv4 / ls4) / (1 + lv4)) *
    (qPow 6 * lB10 + lb4 * lA10)

theorem master_FA_FE_psi_and_phi : lFA_psi + lFE_psi = 1 ∧ lFA_phi + lFE_phi = 1 := by
  -- Bridge all 12 Level-30 Pg/Qg leaves to Level-60 via `evalPoly12_liftPoly8`!
  have hPg0 : toLSQ e12_Pg0_num.eval = lP p8t_Pg0_num := by
    have h : p12_Pg0_num_a ++ p12_Pg0_num_b = liftPoly8 p8t_Pg0_num := rfl
    simp only [e12_Pg0_num, e12Add, P12Expr.eval, lf60_Pg0_num_a, lf60_Pg0_num_b,
      ← evalPoly12_append, h, evalPoly12_liftPoly8]; rfl
  have hMPg0 : lP12 p12_M_Pg0 = lP p8t_M_Pg0 := by
    have h : p12_M_Pg0 = liftPoly8 p8t_M_Pg0 := rfl
    rw [lP12, h, evalPoly12_liftPoly8]; rfl
  have hPg1 : toLSQ e12_Pg1_num.eval = lP p8t_Pg1_num := by
    have h : p12_Pg1_num_a1 ++ p12_Pg1_num_a2 ++ p12_Pg1_num_b ++ p12_Pg1_num_c =
        liftPoly8 p8t_Pg1_num := rfl
    simp only [e12_Pg1_num, e12Add, P12Expr.eval, lf60_Pg1_num_a1, lf60_Pg1_num_a2, lf60_Pg1_num_b,
      lf60_Pg1_num_c, ← evalPoly12_append, h, evalPoly12_liftPoly8]; rfl
  have hMPg1 : lP12 p12_M_Pg1 = lP p8t_M_Pg1 := by
    have h : p12_M_Pg1 = liftPoly8 p8t_M_Pg1 := rfl
    rw [lP12, h, evalPoly12_liftPoly8]; rfl
  have hPg2 : toLSQ e12_Pg2_num.eval = lP p8t_Pg2_num := by
    have h : p12_Pg2_num_a ++ p12_Pg2_num_b = liftPoly8 p8t_Pg2_num := rfl
    simp only [e12_Pg2_num, e12Add, P12Expr.eval, lf60_Pg2_num_a, lf60_Pg2_num_b,
      ← evalPoly12_append, h, evalPoly12_liftPoly8]; rfl
  have hMPg2 : lP12 p12_M_Pg2 = lP p8t_M_Pg2 := by
    have h : p12_M_Pg2 = liftPoly8 p8t_M_Pg2 := rfl
    rw [lP12, h, evalPoly12_liftPoly8]; rfl
  have hQg0 : lP12 p12_Qg0_num = lP p8t_Qg0_num := by
    have h : p12_Qg0_num = liftPoly8 p8t_Qg0_num := rfl
    rw [lP12, h, evalPoly12_liftPoly8]; rfl
  have hMQg0 : lP12 p12_M_Qg0 = lP p8t_M_Qg0 := by
    have h : p12_M_Qg0 = liftPoly8 p8t_M_Qg0 := rfl
    rw [lP12, h, evalPoly12_liftPoly8]; rfl
  have hQg1 : toLSQ e12_Qg1_num.eval = lP p8t_Qg1_num := by
    have h : p12_Qg1_num_a ++ p12_Qg1_num_b = liftPoly8 p8t_Qg1_num := rfl
    simp only [e12_Qg1_num, e12Add, P12Expr.eval, lf60_Qg1_num_a, lf60_Qg1_num_b,
      ← evalPoly12_append, h, evalPoly12_liftPoly8]; rfl
  have hMQg1 : lP12 p12_M_Qg1 = lP p8t_M_Qg1 := by
    have h : p12_M_Qg1 = liftPoly8 p8t_M_Qg1 := rfl
    rw [lP12, h, evalPoly12_liftPoly8]; rfl
  have hQg2 : lP12 p12_Qg2_num = lP p8t_Qg2_num := by
    have h : p12_Qg2_num = liftPoly8 p8t_Qg2_num := rfl
    rw [lP12, h, evalPoly12_liftPoly8]; rfl
  have hMQg2 : lP12 p12_M_Qg2 = lP p8t_M_Qg2 := by
    have h : p12_M_Qg2 = liftPoly8 p8t_M_Qg2 := rfl
    rw [lP12, h, evalPoly12_liftPoly8]; rfl
  -- Express `e12_P_FE_40` and `e12_Q_FE_40` directly in terms of `lFE_psi` and `lFE_phi`!
  have hPFE_40 : toLSQ e12_P_FE_40.eval = 20 * qPow 10 * lP12 p12_N10 * (lFE_psi + lFE_phi) := by
    have hu := two_q_lu_both; have hsm := sm4_and_sp4_eq; have hf3 := f3_as_and_d_eq
    have hN10_ne : lP12 p12_N10 ≠ 0 := lP12_singleton_ne p12_N10 rfl one_ne_zero
    have hq5_ne : qPow 5 ≠ 0 := qPow_ne_zero 5
    have hq10 : qPow 1 * qPow 4 * qPow 5 = qPow 10 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
    simp only [e12_P_FE_40, e12_X_diff, e12_X_sum, e12Sub, e12Mul, P12Expr.sub, P12Expr.eval,
      lf60_N10_base_E12, lf60_E_up2, lf60_E_um, lf60_sm4_5, lf60_sp4_5, lf60_f3_as, lf60_f3_d,
      map_add, map_mul, toLSQ_of_intCast]
    push_cast; simp only [neg_one_mul, ← sub_eq_add_neg]; rw [lFE_psi, lFE_phi]
    change lP12 p12_N10_base_E12 *
      (lP12 p12_E_up2 * (lP12 p12_sm4_5 * lP12 p12_f3_d - lP12 p12_sp4_5 * lP12 p12_f3_as) -
       lP12 p12_E_um * (lP12 p12_sm4_5 * lP12 p12_f3_as - lP12 p12_sp4_5 * lP12 p12_f3_d)) = _
    have h2 : (2 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 2 (by decide)
    have hEup : lP12 p12_E_up2 = qPow 1 * (lu⁻¹ + lu) := by
      apply mul_left_cancel₀ h2; linear_combination -(hu.1 + hu.2)
    have hEum : lP12 p12_E_um = qPow 1 * (lu⁻¹ - lu) := by
      apply mul_left_cancel₀ h2; linear_combination -(hu.1 - hu.2)
    have hsm_e : lP12 p12_sm4_5 = 5 * qPow 4 * (ls4 / (1 + lv4) + (lv4 / ls4) / (1 + lv4)) := by
      apply mul_left_cancel₀ h2; linear_combination -(hsm.1 + hsm.2)
    have hsp_e : lP12 p12_sp4_5 = 5 * qPow 4 * (ls4 / (1 + lv4) - (lv4 / ls4) / (1 + lv4)) := by
      apply mul_left_cancel₀ h2; linear_combination -(hsm.1 - hsm.2)
    rw [hEup, hEum, hsm_e, hsp_e, hf3.1, hf3.2, ← hq10]
    field_simp; ring
  have hQFE_40 : toLSQ e12_Q_FE_40.eval = 20 * qPow 10 * lP12 p12_N10 * (lFE_psi - lFE_phi) := by
    have hu := two_q_lu_both; have hsm := sm4_and_sp4_eq; have hf3 := f3_as_and_d_eq
    have hN10_ne : lP12 p12_N10 ≠ 0 := lP12_singleton_ne p12_N10 rfl one_ne_zero
    have hq5_ne : qPow 5 ≠ 0 := qPow_ne_zero 5
    have hq10 : qPow 1 * qPow 4 * qPow 5 = qPow 10 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
    simp only [e12_Q_FE_40, e12_X_diff, e12_X_sum, e12Add, e12Sub, e12Mul, e12Sc, P12Expr.sub,
      P12Expr.eval, lf60_N10_base_E12, lf60_E_up2, lf60_E_um, lf60_sm4_5, lf60_sp4_5, lf60_f3_as,
      lf60_f3_d, map_add, map_mul, toLSQ_of_intCast]
    push_cast; simp only [neg_one_mul, ← sub_eq_add_neg]; rw [lFE_psi, lFE_phi]
    change lP12 p12_N10_base_E12 *
      (-(lP12 p12_E_up2 * (lP12 p12_sm4_5 * lP12 p12_f3_as - lP12 p12_sp4_5 * lP12 p12_f3_d)) +
       lP12 p12_E_um * (lP12 p12_sm4_5 * lP12 p12_f3_d - lP12 p12_sp4_5 * lP12 p12_f3_as)) = _
    have h2 : (2 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 2 (by decide)
    have hEup : lP12 p12_E_up2 = qPow 1 * (lu⁻¹ + lu) := by
      apply mul_left_cancel₀ h2; linear_combination -(hu.1 + hu.2)
    have hEum : lP12 p12_E_um = qPow 1 * (lu⁻¹ - lu) := by
      apply mul_left_cancel₀ h2; linear_combination -(hu.1 - hu.2)
    have hsm_e : lP12 p12_sm4_5 = 5 * qPow 4 * (ls4 / (1 + lv4) + (lv4 / ls4) / (1 + lv4)) := by
      apply mul_left_cancel₀ h2; linear_combination -(hsm.1 + hsm.2)
    have hsp_e : lP12 p12_sp4_5 = 5 * qPow 4 * (ls4 / (1 + lv4) - (lv4 / ls4) / (1 + lv4)) := by
      apply mul_left_cancel₀ h2; linear_combination -(hsm.1 - hsm.2)
    rw [hEup, hEum, hsm_e, hsp_e, hf3.1, hf3.2, ← hq10]
    field_simp; ring
  have hN10_ne : lP12 p12_N10 ≠ 0 := lP12_singleton_ne p12_N10 rfl one_ne_zero
  have hMP0_ne : lP p8t_M_Pg0 ≠ 0 := lP_singleton_ne p8t_M_Pg0 rfl one_ne_zero
  have hMP1_ne : lP p8t_M_Pg1 ≠ 0 := lP_singleton_ne p8t_M_Pg1 rfl one_ne_zero
  have hMP2_ne : lP p8t_M_Pg2 ≠ 0 := lP_singleton_ne p8t_M_Pg2 rfl one_ne_zero
  have hMQ0_ne : lP p8t_M_Qg0 ≠ 0 := lP_singleton_ne p8t_M_Qg0 rfl one_ne_zero
  have hMQ1_ne : lP p8t_M_Qg1 ≠ 0 := lP_singleton_ne p8t_M_Qg1 rfl one_ne_zero
  have hMQ2_ne : lP p8t_M_Qg2 ≠ 0 := lP_singleton_ne p8t_M_Qg2 rfl one_ne_zero
  have hq8_2 : qPow 6 * qPow 2 * qPow 2 = qPow 10 := by rw [qPow_mul_qPow, qPow_mul_qPow]; norm_num
  have hq2 := qPow_ne_zero 2; have hq10_ne := qPow_ne_zero 10
  have h2 : (2 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 2 (by decide)
  have h4 : (4 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 4 (by decide)
  have h20 : (20 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 20 (by decide)
  have h60 : (60 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 60 (by decide)
  have h240 : (240 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 240 (by decide)
  have h960 : (960 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 960 (by decide)
  have h1200 : (1200 : LSQ) ≠ 0 := by simpa using lsq_nat_ne 1200 (by decide)
  have hP12 : (lFA_psi + lFA_phi) + (lFE_psi + lFE_phi) = 2 := by
    have h0 := toLSQ_e12_cancel rfl one_ne_zero sturm60_P12
    simp only [e12Sub, e12Add, e12Mul, e12Sc, e12Sh8, e12Sh10, e12Sh11, e12_M_Pg_all,
      P12Expr.sub, P12Expr.eval, lf60_etaFA_E12, lf60_M_Pg0, lf60_M_Pg1, lf60_M_Pg2,
      lf60_C0, lf60_C1, lf60_C2, lf60_N10, lf60_X, lf60_X2, lf60_X6,
      map_add, map_mul, toLSQ_of_intCast, hPFE_40, hPg0, hPg1, hPg2,
      show toLSQ (evalPoly12 p12_X) = qPow 1 from lP12_X_eq,
      show toLSQ (evalPoly12 p12_X2) = qPow 2 from lP12_X2_eq,
      show toLSQ (evalPoly12 p12_X6) = qPow 6 from lP12_X6_eq] at h0
    push_cast at h0
    change lP12 p12_etaFA_E12 *
      (qPow 6 * (qPow 2 * (5 * (lP12 p12_M_Pg0 * lP12 p12_M_Pg2 * (lP12 p12_C0 * lP p8t_Pg1_num)))) +
       qPow 6 * (qPow 2 * (qPow 2 * (80 * (lP12 p12_M_Pg1 * lP12 p12_M_Pg2 * (lP12 p12_C1 * lP p8t_Pg0_num))))) +
       qPow 1 * (qPow 6 * (qPow 2 * (qPow 2 * (4 * (lP12 p12_M_Pg0 * lP12 p12_M_Pg1 * (lP12 p12_C2 * lP p8t_Pg2_num))))))) +
      120 * (lP12 p12_M_Pg0 * (lP12 p12_M_Pg1 * lP12 p12_M_Pg2) * (20 * qPow 10 * lP12 p12_N10 * (lFE_psi + lFE_phi))) +
      (-1) * (qPow 6 * (qPow 2 * (qPow 2 * (4800 * (lP12 p12_M_Pg0 * (lP12 p12_M_Pg1 * lP12 p12_M_Pg2) * lP12 p12_N10))))) = 0 at h0
    have hP0 : lP p8t_Pg0_num = 60 * lP p8t_M_Pg0 * lPg0 := by rw [lPg0]; field_simp
    have hP1 : lP p8t_Pg1_num = 960 * qPow 2 * lP p8t_M_Pg1 * lPg1 := by rw [lPg1]; field_simp
    have hP2 : lP p8t_Pg2_num = 1200 * lP p8t_M_Pg2 * lPg2 := by rw [lPg2]; field_simp
    rw [hMPg0, hMPg1, hMPg2, hP0, hP1, hP2, ← hq8_2] at h0
    have hne : 2400 * qPow 10 * lP12 p12_N10 * lP p8t_M_Pg0 * lP p8t_M_Pg1 * lP p8t_M_Pg2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (lsq_nat_ne 2400 (by decide)) hq10_ne) hN10_ne) hMP0_ne) hMP1_ne) hMP2_ne
    apply mul_left_cancel₀ hne
    rw [lFA_psi, lFA_phi, ← hq8_2]
    clear hq2 hMP0_ne hMP1_ne hMP2_ne
    field_simp
    linear_combination h0
  have hQ12 : (lFA_psi - lFA_phi) + (lFE_psi - lFE_phi) = 0 := by
    have h0 := toLSQ_e12_cancel rfl one_ne_zero sturm60_Q12
    simp only [e12Add, e12Mul, e12Sc, e12Sh8, e12Sh10, e12Sh11, e12_M_Qg_all,
      P12Expr.eval, lf60_etaFA_E12, lf60_M_Qg0, lf60_M_Qg1, lf60_M_Qg2,
      lf60_C0, lf60_C1, lf60_C2, lf60_Qg0_num, lf60_Qg2_num, lf60_X, lf60_X2, lf60_X6,
      map_add, map_mul, toLSQ_of_intCast, hQFE_40, hQg1,
      show toLSQ (evalPoly12 p12_X) = qPow 1 from lP12_X_eq,
      show toLSQ (evalPoly12 p12_X2) = qPow 2 from lP12_X2_eq,
      show toLSQ (evalPoly12 p12_X6) = qPow 6 from lP12_X6_eq] at h0
    push_cast at h0
    change lP12 p12_etaFA_E12 *
      (qPow 6 * (qPow 2 * (qPow 2 * (1 * (lP12 p12_M_Qg0 * lP12 p12_M_Qg2 * (lP12 p12_C0 * lP p8t_Qg1_num))))) +
       qPow 6 * (qPow 2 * (12 * (lP12 p12_M_Qg1 * lP12 p12_M_Qg2 * (lP12 p12_C1 * lP12 p12_Qg0_num)))) +
       qPow 1 * (qPow 6 * (qPow 2 * (qPow 2 * (60 * (lP12 p12_M_Qg0 * lP12 p12_M_Qg1 * (lP12 p12_C2 * lP12 p12_Qg2_num))))))) +
      6 * (lP12 p12_M_Qg0 * (lP12 p12_M_Qg1 * lP12 p12_M_Qg2) * (20 * qPow 10 * lP12 p12_N10 * (lFE_psi - lFE_phi))) = 0 at h0
    have hQ0 : lP p8t_Qg0_num = 20 * qPow 2 * lP p8t_M_Qg0 * lQg0 := by rw [lQg0]; field_simp
    have hQ1 : lP p8t_Qg1_num = 240 * lP p8t_M_Qg1 * lQg1 := by rw [lQg1]; field_simp
    have hQ2 : lP p8t_Qg2_num = 4 * lP p8t_M_Qg2 * lQg2 := by rw [lQg2]; field_simp
    rw [hQg0, hQg2, hMQg0, hMQg1, hMQg2, hQ0, hQ1, hQ2, ← hq8_2] at h0
    have hne : 120 * qPow 10 * lP12 p12_N10 * lP p8t_M_Qg0 * lP p8t_M_Qg1 * lP p8t_M_Qg2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (lsq_nat_ne 120 (by decide)) hq10_ne) hN10_ne) hMQ0_ne) hMQ1_ne) hMQ2_ne
    apply mul_left_cancel₀ hne
    rw [lFA_psi, lFA_phi, ← hq8_2]
    clear hq2 hMQ0_ne hMQ1_ne hMQ2_ne
    field_simp
    linear_combination h0
  exact ⟨by apply mul_left_cancel₀ h2; linear_combination hP12 + hQ12,
         by apply mul_left_cancel₀ h2; linear_combination hP12 - hQ12⟩

end LostNotebook.MockTheta.TenthOrder
