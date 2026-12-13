/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Theta34Certs

/-!
# Factored `Γ₀(30)` Sturm Certificates for `X₁₀` and `χ₁₀` (`LN_p009_mt10_04`, `_03_corrected`)

Proves all 11 modular `η`-quotient identities underlying the 3-dissection proofs of
`LN_p009_mt10_04` and `LN_p009_mt10_03_corrected` using cached `P8Leaf` (`MatchesUpTo 60`)
certificates from `Theta34Certs` and the factored `P8Expr` Sturm engine.
-/

@[expose] public section

open PowerSeries
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Cached-Leaf `P8Expr` AST & Master Zero Theorem -/

/-- Factored algebraic expression tree over cached `B = 60` `P8Leaf` nodes. -/
inductive P8Expr where
  | zero
  | leaf (x : P8Leaf)
  | raw (l : Poly8)
  | add (a b : P8Expr)
  | scale (c : ℤ) (a : P8Expr)
  | mul (a b : P8Expr)

/-- Subtracts two `P8Expr` trees. -/
def P8Expr.sub (a b : P8Expr) : P8Expr := .add a (.scale (-1) b)

/-- Expands a `P8Expr` to a collected `Poly8` list (for `Term8.validB`). -/
def P8Expr.toPoly8 : P8Expr → Poly8
  | .zero => []
  | .leaf x => x.poly
  | .raw l => l
  | .add a b => p8Collect (p8Add a.toPoly8 b.toPoly8)
  | .scale c a => p8Scale c a.toPoly8
  | .mul a b => p8Collect (p8Mul a.toPoly8 b.toPoly8)

/-- Evaluates a `P8Expr` to `ℤ⟦X⟧` preserving its factored structure. -/
noncomputable def P8Expr.eval : P8Expr → ℤ⟦X⟧
  | .zero => 0
  | .leaf x => evalPoly8 x.poly
  | .raw l => evalPoly8 l
  | .add a b => a.eval + b.eval
  | .scale c a => (c : ℤ⟦X⟧) * a.eval
  | .mul a b => a.eval * b.eval

/-- Fast `O(1)`-leaf factored evaluator for `P8Expr` up to degree `B ≤ 60`. -/
def P8Expr.toP (B : ℕ) : P8Expr → List ℤ
  | .zero => []
  | .leaf x => x.lit.take (B + 1)
  | .raw l => pEvalPoly8 B l
  | .add a b => pAdd (a.toP B) (b.toP B)
  | .scale c a => pSmul c (a.toP B)
  | .mul a b => pMul B (a.toP B) (b.toP B)

lemma P8Expr.evalPoly8_toPoly8 (e : P8Expr) : evalPoly8 e.toPoly8 = e.eval := by
  induction e with
  | zero => rfl
  | leaf _ => rfl
  | raw _ => rfl
  | add a b iha ihb => simp only [toPoly8, eval, evalPoly8_p8Collect, evalPoly8_p8Add, iha, ihb]
  | scale c a iha => simp only [toPoly8, eval, evalPoly8_p8Scale, iha]
  | mul a b iha ihb => simp only [toPoly8, eval, evalPoly8_p8Collect, evalPoly8_p8Mul, iha, ihb]

lemma P8Expr.matchesUpTo_toP {B : ℕ} (hB : B ≤ 60) (e : P8Expr) :
    MatchesUpTo B e.eval (e.toP B) := by
  induction e with
  | zero => intro i _; simp [eval, toP, ztCoeff]
  | leaf x =>
    intro i hi
    simp only [eval, toP]
    rw [ztCoeff_take_of_le x.lit (by omega)]
    exact x.ok i (by omega)
  | raw l => exact matchesUpTo_pEvalPoly8 hB l
  | add a b iha ihb => exact matchesUpTo_pAdd iha ihb
  | scale c a iha => exact matchesUpTo_pSmul c iha
  | mul a b iha ihb => exact matchesUpTo_pMul iha ihb

/-- **Cached-Leaf `P8Expr` Master Sturm Theorem**: proves `e.eval = 0` from `Term8.validB k`
on `p8Collect e.toPoly8` and `pAllZero (6 * k)` on the cached factored tree `e.toP`. -/
theorem P8Expr.eval_eq_zero (k : ℕ) (hk : Even k) (hkB : 6 * k ≤ 60) (e : P8Expr)
    (hval : (p8Collect e.toPoly8).all (Term8.validB k) = true)
    (hz : pAllZero (6 * k) (e.toP (6 * k)) = true) :
    e.eval = 0 := by
  rw [← e.evalPoly8_toPoly8, ← evalPoly8_p8Collect]
  refine poly8_eq_zero_of_pAllZero k hk (p8Collect e.toPoly8) (e.toP (6 * k)) hval ?_ hz
  rw [evalPoly8_p8Collect, e.evalPoly8_toPoly8]
  exact e.matchesUpTo_toP hkB

/-- Pure-algebraic zero check when `p8Collect e.toPoly8 = []`. -/
theorem P8Expr.eval_eq_zero_of_collect_nil (e : P8Expr)
    (hnil : p8Collect e.toPoly8 = []) : e.eval = 0 := by
  rw [← e.evalPoly8_toPoly8, ← evalPoly8_p8Collect, hnil]; rfl

/-- Strips `X^2` from every term of a `Poly8` whose shifts are all `≥ 2`. -/
def p8DropShift2 (l : Poly8) : Poly8 :=
  l.map fun t ↦ ⟨t.coeff, t.exp, t.shift - 2⟩

lemma X_sq_mul_evalPoly8_dropShift2 (l : Poly8)
    (h : l.all (fun t ↦ decide (2 ≤ t.shift)) = true) :
    (X : ℤ⟦X⟧) ^ 2 * evalPoly8 (p8DropShift2 l) = evalPoly8 l := by
  induction l with
  | nil => simp [p8DropShift2, evalPoly8]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [p8DropShift2, evalPoly8, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih h.2]
    congr 1
    simp only [evalTerm8]
    have hs : 2 + (t.shift - 2) = t.shift := by omega
    calc (X : ℤ⟦X⟧) ^ 2 * ((t.coeff : ℤ⟦X⟧) * (X ^ (t.shift - 2) *
          E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30))
        = (t.coeff : ℤ⟦X⟧) * ((X ^ 2 * X ^ (t.shift - 2)) *
          E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5 t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30) := by ring
      _ = _ := by rw [← pow_add, hs]

def mkRaw (c a1 a2 a3 a5 a6 a10 a15 a30 : ℤ) (s : ℕ) : P8Expr :=
  .raw [mkT c a1 a2 a3 a5 a6 a10 a15 a30 s]

/-! ### Section 2: Steps 1–5 Sturm Identities (`N_xi`, `T1`, `P_t`/`Q_t`, `F2`, `FE`) -/

private def e1_Nxi : P8Expr :=
  .mul (.leaf lf_C_Nxi)
    (.sub (.scale 3 (.mul (.leaf lf_M2) (.mul (.leaf lf_xi1_s) (.leaf lf_xi2_s))))
          (.scale 25 (.mul (.leaf lf_X3) (.leaf lf_Nxi))))

theorem sturm_Nxi :
    3 * evalPoly8 p8_M2 * (evalPoly8 p8_xi1_s * evalPoly8 p8_xi2_s) =
      25 * (X : ℤ⟦X⟧) ^ 3 * evalPoly8 p8_Nxi := by
  have h0 : e1_Nxi.eval = 0 :=
    P8Expr.eval_eq_zero 4 (by decide) (by decide) e1_Nxi (by decide +kernel) (by decide +kernel)
  have hu : IsUnit (E30 0 0 0 (-1) 0 (-1) 3 3) := isUnit_E30 _ _ _ _ _ _ _ _
  have h1 : (X : ℤ⟦X⟧) ^ 2 * E30 0 0 0 (-1) 0 (-1) 3 3 *
      (3 * evalPoly8 p8_M2 * (evalPoly8 p8_xi1_s * evalPoly8 p8_xi2_s) -
        25 * X ^ 3 * evalPoly8 p8_Nxi) = 0 := by
    have he : e1_Nxi.eval = (X : ℤ⟦X⟧) ^ 2 * E30 0 0 0 (-1) 0 (-1) 3 3 *
        (3 * evalPoly8 p8_M2 * (evalPoly8 p8_xi1_s * evalPoly8 p8_xi2_s) -
          25 * X ^ 3 * evalPoly8 p8_Nxi) := by
      simp only [e1_Nxi, P8Expr.sub, P8Expr.eval, lf_C_Nxi, lf_M2, lf_xi1_s, lf_xi2_s, lf_X3, lf_Nxi,
        p8_C_Nxi, p8_X3, mkT, evalPoly8, evalTerm8, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, E30_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul,
        mul_one]; ring
    rwa [← he]
  have h2 : (X : ℤ⟦X⟧) ^ 2 * (3 * evalPoly8 p8_M2 * (evalPoly8 p8_xi1_s * evalPoly8 p8_xi2_s) -
      25 * X ^ 3 * evalPoly8 p8_Nxi) = 0 := by
    apply hu.mul_left_cancel; rw [mul_zero]; linear_combination h1
  have h3 := mul_left_cancel₀ (pow_ne_zero 2 (PowerSeries.X_ne_zero (R := ℤ))) (h2.trans (mul_zero _).symm)
  exact sub_eq_zero.mp h3

private def e2a_T1P : P8Expr :=
  .sub (.sub (.scale 24 (.mul (.leaf lf_C_T1a) (.mul (.leaf lf_MT1) (.leaf lf_Nxi))))
             (.scale 6 (.mul (.leaf lf_C_T1b)
               (.sub (.scale 3 (.mul (.leaf lf_M2) (.mul (.leaf lf_Qs1) (.leaf lf_Qs2)))) (.leaf lf_Nxi)))))
       (.scale 4 (.mul (.leaf lf_C_T1a) (.mul (.leaf lf_NP1) (.leaf lf_Nxi))))

theorem sturm_T1_P :
    4 * X * evalPoly8 p8_NP1 * evalPoly8 p8_Nxi =
      24 * X * evalPoly8 p8_MT1 * evalPoly8 p8_Nxi -
        6 * E30 2 1 (-1) (-1) 0 4 2 (-3) *
          (3 * evalPoly8 p8_M2 * evalPoly8 p8_Qs1 * evalPoly8 p8_Qs2 - evalPoly8 p8_Nxi) := by
  have h0 : e2a_T1P.eval = 0 :=
    P8Expr.eval_eq_zero 6 (by decide) (by decide) e2a_T1P (by decide +kernel) (by decide +kernel)
  have hu : IsUnit (E30 0 0 1 1 1 1 0 0) := isUnit_E30 _ _ _ _ _ _ _ _
  apply hu.mul_left_cancel
  have hmul : E30 0 0 1 1 1 1 0 0 * E30 2 1 (-1) (-1) 0 4 2 (-3) = E30 2 1 0 0 1 5 2 (-3) := by
    rw [E30_mul]; norm_num
  have he : e2a_T1P.eval = E30 0 0 1 1 1 1 0 0 *
      (24 * X * evalPoly8 p8_MT1 * evalPoly8 p8_Nxi -
        6 * E30 2 1 (-1) (-1) 0 4 2 (-3) *
          (3 * evalPoly8 p8_M2 * evalPoly8 p8_Qs1 * evalPoly8 p8_Qs2 - evalPoly8 p8_Nxi) -
        4 * X * evalPoly8 p8_NP1 * evalPoly8 p8_Nxi) := by
    simp only [e2a_T1P, P8Expr.sub, P8Expr.eval, lf_C_T1a, lf_C_T1b, lf_MT1, lf_Nxi, lf_M2, lf_Qs1,
      lf_Qs2, lf_NP1, p8_C_T1a, p8_C_T1b, mkT, evalPoly8, evalTerm8, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, pow_zero, pow_one, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, one_mul]
    rw [← hmul]; ring
  rw [he] at h0
  linear_combination -h0

private def e2b_T1D : P8Expr :=
  .sub (.scale (-6) (.mul (.leaf lf_C_T1b)
          (.sub (.scale 3 (.mul (.leaf lf_M2) (.mul (.leaf lf_Qs1) (.leaf lf_xi2_sq))))
                (.mul (.leaf lf_Qs2) (.leaf lf_Nxi)))))
       (.scale 4 (.mul (.leaf lf_C_T1a) (.mul (.leaf lf_ND1) (.leaf lf_Nxi))))

theorem sturm_T1_D :
    4 * X * evalPoly8 p8_ND1 * evalPoly8 p8_Nxi =
      -6 * E30 2 1 (-1) (-1) 0 4 2 (-3) *
        (3 * evalPoly8 p8_M2 * evalPoly8 p8_Qs1 * evalPoly8 p8_xi2_sq -
          evalPoly8 p8_Qs2 * evalPoly8 p8_Nxi) := by
  have h0 : e2b_T1D.eval = 0 :=
    P8Expr.eval_eq_zero 6 (by decide) (by decide) e2b_T1D (by decide +kernel) (by decide +kernel)
  have hu : IsUnit (E30 0 0 1 1 1 1 0 0) := isUnit_E30 _ _ _ _ _ _ _ _
  apply hu.mul_left_cancel
  have hmul : E30 0 0 1 1 1 1 0 0 * E30 2 1 (-1) (-1) 0 4 2 (-3) = E30 2 1 0 0 1 5 2 (-3) := by
    rw [E30_mul]; norm_num
  have he : e2b_T1D.eval = E30 0 0 1 1 1 1 0 0 *
      (-6 * E30 2 1 (-1) (-1) 0 4 2 (-3) *
        (3 * evalPoly8 p8_M2 * evalPoly8 p8_Qs1 * evalPoly8 p8_xi2_sq -
          evalPoly8 p8_Qs2 * evalPoly8 p8_Nxi) -
        4 * X * evalPoly8 p8_ND1 * evalPoly8 p8_Nxi) := by
    simp only [e2b_T1D, P8Expr.sub, P8Expr.eval, lf_C_T1a, lf_C_T1b, lf_M2, lf_Qs1, lf_xi2_sq,
      lf_Qs2, lf_Nxi, lf_ND1, p8_C_T1a, p8_C_T1b, mkT, evalPoly8, evalTerm8, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, pow_one, Int.cast_one,
      Int.cast_neg, Int.cast_ofNat, one_mul]
    rw [← hmul]; ring
  rw [he] at h0
  linear_combination -h0

def e_1px1 : P8Expr := .add (.leaf lf_one) (.leaf lf_xi1_sq)

def e_2tv1A_s : P8Expr :=
  .add (.sub (.leaf lf_E15_s) (.scale 3 (.mul (.leaf lf_X) (.leaf lf_S15_s))))
       (.scale 9 (.leaf lf_X2))

def e_2tv1B_s : P8Expr :=
  .add (.add (.sub (.scale (-1) (.leaf lf_E15_s)) (.scale (-3) (.mul (.leaf lf_X) (.leaf lf_S15_s))))
             (.scale (-5) (.leaf lf_X2)))
       (.scale 18 (.mul (.leaf lf_X2) (.leaf lf_invE15)))

private def e3a_NPt : P8Expr :=
  .mul (mkRaw 1 3 0 (-1) 3 0 0 (-1) 0 0)
    (.sub (.mul (.leaf lf_M4_15)
            (.mul (mkRaw 1 1 0 (-1) (-5) 0 0 5 0 0)
              (.add (.mul e_2tv1A_s e_1px1) (.scale 2 e_2tv1B_s))))
          (.scale 4 (.mul (.leaf lf_invE15) (.leaf lf_NPt))))

theorem sturm_NPt :
    evalPoly8 p8_M4_15 * (e_2tv1A_s.eval * e_1px1.eval + 2 * e_2tv1B_s.eval) =
      4 * X ^ 2 * evalPoly8 p8_NPt := by
  have h0 : e3a_NPt.eval = 0 :=
    P8Expr.eval_eq_zero_of_collect_nil e3a_NPt (by decide +kernel)
  have hu : IsUnit (E30 3 0 (-1) 3 0 0 (-1) 0 * E30 1 0 (-1) (-5) 0 0 5 0) :=
    (isUnit_E30 _ _ _ _ _ _ _ _).mul (isUnit_E30 _ _ _ _ _ _ _ _)
  apply hu.mul_left_cancel
  have he : e3a_NPt.eval = (E30 3 0 (-1) 3 0 0 (-1) 0 * E30 1 0 (-1) (-5) 0 0 5 0) *
      (evalPoly8 p8_M4_15 * (e_2tv1A_s.eval * e_1px1.eval + 2 * e_2tv1B_s.eval) -
        4 * X ^ 2 * evalPoly8 p8_NPt) := by
    simp only [e3a_NPt, P8Expr.sub, P8Expr.eval, mkRaw, mkT, lf_M4_15, lf_invE15, lf_NPt,
      p8_invE15, evalPoly8, evalTerm8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, pow_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul]; ring
  rw [he] at h0
  linear_combination h0

private def e3b_NQt : P8Expr :=
  .mul (mkRaw 1 3 0 (-1) 3 0 0 (-1) 0 0)
    (.sub (.mul (.leaf lf_M4_15)
            (.mul (mkRaw 1 1 0 (-1) (-5) 0 0 5 0 0)
              (.add (.mul e_2tv1B_s e_1px1) (.scale 2 (.mul e_2tv1A_s (.leaf lf_xi1_sq))))))
          (.scale 4 (.mul (.leaf lf_invE15) (.leaf lf_NQt))))

theorem sturm_NQt :
    evalPoly8 p8_M4_15 * (e_2tv1B_s.eval * e_1px1.eval + 2 * e_2tv1A_s.eval * evalPoly8 p8_xi1_sq) =
      4 * X ^ 2 * evalPoly8 p8_NQt := by
  have h0 : e3b_NQt.eval = 0 :=
    P8Expr.eval_eq_zero 6 (by decide) (by decide) e3b_NQt (by decide +kernel) (by decide +kernel)
  have hu : IsUnit (E30 3 0 (-1) 3 0 0 (-1) 0 * E30 1 0 (-1) (-5) 0 0 5 0) :=
    (isUnit_E30 _ _ _ _ _ _ _ _).mul (isUnit_E30 _ _ _ _ _ _ _ _)
  apply hu.mul_left_cancel
  have he : e3b_NQt.eval = (E30 3 0 (-1) 3 0 0 (-1) 0 * E30 1 0 (-1) (-5) 0 0 5 0) *
      (evalPoly8 p8_M4_15 * (e_2tv1B_s.eval * e_1px1.eval + 2 * e_2tv1A_s.eval * evalPoly8 p8_xi1_sq) -
        4 * X ^ 2 * evalPoly8 p8_NQt) := by
    simp only [e3b_NQt, P8Expr.sub, P8Expr.eval, mkRaw, mkT, lf_M4_15, lf_xi1_sq, lf_invE15, lf_NQt,
      p8_invE15, evalPoly8, evalTerm8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, pow_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul]; ring
  rw [he] at h0
  linear_combination h0

private def e4a_F2a : P8Expr :=
  .sub
    (.add (.scale 10 (.mul (.leaf lf_C_F2_4)
             (.mul (.leaf lf_M4_15) (.mul (.leaf lf_NP2) (.leaf lf_Nxi)))))
          (.mul (.leaf lf_C_F2_2)
             (.mul (.leaf lf_M4_15) (.mul (.leaf lf_M2)
               (.mul (.leaf lf_W_s) (.mul (.leaf lf_xi1_s) (.leaf lf_ND2)))))))
    (.add (.scale (-60) (.mul (.leaf lf_C_F2_4)
             (.mul (.leaf lf_M2) (.mul (.leaf lf_NPt) (.leaf lf_Nxi)))))
          (.scale 18 (.mul (.leaf lf_C_F2_1)
             (.mul (.leaf lf_M2) (.mul (.leaf lf_M2)
               (.mul (.leaf lf_NQt) (.mul (.leaf lf_W_s) (.leaf lf_xi2_s))))))))

theorem sturm_F2_a :
    10 * X ^ 3 * evalPoly8 p8_M4_15 * evalPoly8 p8_NP2 * evalPoly8 p8_Nxi +
      X * evalPoly8 p8_M4_15 * evalPoly8 p8_M2 * evalPoly8 p8_W_s * evalPoly8 p8_xi1_s * evalPoly8 p8_ND2 =
    -60 * X ^ 3 * evalPoly8 p8_M2 * evalPoly8 p8_NPt * evalPoly8 p8_Nxi +
      18 * evalPoly8 p8_M2 ^ 2 * evalPoly8 p8_NQt * evalPoly8 p8_W_s * evalPoly8 p8_xi2_s := by
  have h0 : e4a_F2a.eval = 0 :=
    P8Expr.eval_eq_zero 10 (by decide) (by decide) e4a_F2a (by decide +kernel) (by decide +kernel)
  have hu : IsUnit (E30 0 (-1) 0 0 3 (-1) 0 3) := isUnit_E30 _ _ _ _ _ _ _ _
  have he : e4a_F2a.eval = X * E30 0 (-1) 0 0 3 (-1) 0 3 *
      (10 * X ^ 3 * evalPoly8 p8_M4_15 * evalPoly8 p8_NP2 * evalPoly8 p8_Nxi +
        X * evalPoly8 p8_M4_15 * evalPoly8 p8_M2 * evalPoly8 p8_W_s * evalPoly8 p8_xi1_s * evalPoly8 p8_ND2 -
       (-60 * X ^ 3 * evalPoly8 p8_M2 * evalPoly8 p8_NPt * evalPoly8 p8_Nxi +
        18 * evalPoly8 p8_M2 ^ 2 * evalPoly8 p8_NQt * evalPoly8 p8_W_s * evalPoly8 p8_xi2_s)) := by
    simp only [e4a_F2a, P8Expr.sub, P8Expr.eval, lf_C_F2_4, lf_C_F2_2, lf_C_F2_1, lf_M4_15, lf_NP2,
      lf_Nxi, lf_M2, lf_W_s, lf_xi1_s, lf_ND2, lf_NPt, lf_NQt, lf_xi2_s, p8_C_F2_4, p8_C_F2_2,
      p8_C_F2_1, mkT, evalPoly8, evalTerm8, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, pow_one, Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul]; ring
  rw [he] at h0
  have h1 : X * (10 * X ^ 3 * evalPoly8 p8_M4_15 * evalPoly8 p8_NP2 * evalPoly8 p8_Nxi +
        X * evalPoly8 p8_M4_15 * evalPoly8 p8_M2 * evalPoly8 p8_W_s * evalPoly8 p8_xi1_s * evalPoly8 p8_ND2 -
       (-60 * X ^ 3 * evalPoly8 p8_M2 * evalPoly8 p8_NPt * evalPoly8 p8_Nxi +
        18 * evalPoly8 p8_M2 ^ 2 * evalPoly8 p8_NQt * evalPoly8 p8_W_s * evalPoly8 p8_xi2_s)) = 0 := by
    apply hu.mul_left_cancel; rw [mul_zero]; linear_combination h0
  exact sub_eq_zero.mp (mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ)) (h1.trans (mul_zero _).symm))

private def e4b_F2b : P8Expr :=
  .sub
    (.add (.scale 3 (.mul (.leaf lf_C_F2_1)
             (.mul (.leaf lf_M4_15) (.mul (.leaf lf_W_s)
               (.mul (.leaf lf_xi2_s) (.mul (.leaf lf_NP2) (.leaf lf_Nxi)))))))
          (.scale 10 (.mul (.leaf lf_C_F2_4)
             (.mul (.leaf lf_M4_15) (.mul (.leaf lf_ND2) (.leaf lf_Nxi))))))
    (.add (.scale 18 (.mul (.leaf lf_C_F2_1)
             (.mul (.leaf lf_M2) (.mul (.leaf lf_NPt)
               (.mul (.leaf lf_Nxi) (.mul (.leaf lf_W_s) (.leaf lf_xi2_s)))))))
          (.scale (-540) (.mul (.leaf lf_C_F2_4)
             (.mul (.leaf lf_M2) (.mul (.leaf lf_M2) (.mul (.leaf lf_NQt) (.leaf lf_xi2_sq)))))))

theorem sturm_F2_b :
    3 * evalPoly8 p8_M4_15 * evalPoly8 p8_W_s * evalPoly8 p8_xi2_s * evalPoly8 p8_NP2 * evalPoly8 p8_Nxi +
      10 * X ^ 3 * evalPoly8 p8_M4_15 * evalPoly8 p8_ND2 * evalPoly8 p8_Nxi =
    18 * evalPoly8 p8_M2 * evalPoly8 p8_NPt * evalPoly8 p8_Nxi * evalPoly8 p8_W_s * evalPoly8 p8_xi2_s -
      540 * X ^ 3 * evalPoly8 p8_M2 ^ 2 * evalPoly8 p8_NQt * evalPoly8 p8_xi2_sq := by
  have h0 : e4b_F2b.eval = 0 :=
    P8Expr.eval_eq_zero 10 (by decide) (by decide) e4b_F2b (by decide +kernel) (by decide +kernel)
  have hu : IsUnit (E30 0 (-1) 0 0 3 (-1) 0 3) := isUnit_E30 _ _ _ _ _ _ _ _
  have he : e4b_F2b.eval = X * E30 0 (-1) 0 0 3 (-1) 0 3 *
      (3 * evalPoly8 p8_M4_15 * evalPoly8 p8_W_s * evalPoly8 p8_xi2_s * evalPoly8 p8_NP2 * evalPoly8 p8_Nxi +
        10 * X ^ 3 * evalPoly8 p8_M4_15 * evalPoly8 p8_ND2 * evalPoly8 p8_Nxi -
       (18 * evalPoly8 p8_M2 * evalPoly8 p8_NPt * evalPoly8 p8_Nxi * evalPoly8 p8_W_s * evalPoly8 p8_xi2_s -
        540 * X ^ 3 * evalPoly8 p8_M2 ^ 2 * evalPoly8 p8_NQt * evalPoly8 p8_xi2_sq)) := by
    simp only [e4b_F2b, P8Expr.sub, P8Expr.eval, lf_C_F2_1, lf_C_F2_4, lf_M4_15, lf_W_s, lf_xi2_s,
      lf_NP2, lf_Nxi, lf_ND2, lf_M2, lf_NPt, lf_NQt, lf_xi2_sq, p8_C_F2_1, p8_C_F2_4, mkT,
      evalPoly8, evalTerm8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_one, Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul]; ring
  rw [he] at h0
  have h1 : X * (3 * evalPoly8 p8_M4_15 * evalPoly8 p8_W_s * evalPoly8 p8_xi2_s * evalPoly8 p8_NP2 * evalPoly8 p8_Nxi +
        10 * X ^ 3 * evalPoly8 p8_M4_15 * evalPoly8 p8_ND2 * evalPoly8 p8_Nxi -
       (18 * evalPoly8 p8_M2 * evalPoly8 p8_NPt * evalPoly8 p8_Nxi * evalPoly8 p8_W_s * evalPoly8 p8_xi2_s -
        540 * X ^ 3 * evalPoly8 p8_M2 ^ 2 * evalPoly8 p8_NQt * evalPoly8 p8_xi2_sq)) = 0 := by
    apply hu.mul_left_cancel; rw [mul_zero]; linear_combination h0
  exact sub_eq_zero.mp (mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ)) (h1.trans (mul_zero _).symm))

def e_216A : P8Expr :=
  .add (.scale 3 (.mul (.leaf lf_NP1) (.mul (.leaf lf_NP2) (.leaf lf_xi2_sq))))
       (.mul (.leaf lf_ND1) (.leaf lf_ND2))

def e_216B : P8Expr :=
  .add (.mul (.leaf lf_NP1) (.leaf lf_ND2))
       (.scale 3 (.mul (.leaf lf_ND1) (.leaf lf_NP2)))

def e_150E4M4 : P8Expr :=
  .sub (.scale 150 (.mul (.leaf lf_E4) (.leaf lf_M4))) (.leaf lf_NPA)

private def e5a_FEa : P8Expr :=
  .sub (.scale (-5) (.mul (.mul (.leaf lf_C_FEa) (.leaf lf_xi2_s))
          (.sub e_216B e_216A)))
       (.scale 72 (.mul (.leaf lf_C_FEb)
          (.mul (.leaf lf_MT1) (.mul (.leaf lf_M2) (.mul e_150E4M4 (.leaf lf_xi2_sq))))))

theorem sturm_FE_a :
    -5 * E30 (-3) (-2) 3 8 3 3 (-2) (-2) * evalPoly8 p8_xi2_s * (e_216B.eval - e_216A.eval) =
      72 * X ^ 2 * evalPoly8 p8_MT1 * evalPoly8 p8_M2 *
        (150 * evalPoly8 p8_E4 * evalPoly8 p8_M4 - evalPoly8 p8_NPA) * evalPoly8 p8_xi2_sq := by
  have h0 : e5a_FEa.eval = 0 :=
    P8Expr.eval_eq_zero 10 (by decide) (by decide) e5a_FEa (by decide +kernel) (by decide +kernel)
  have hu : IsUnit (E30 0 1 0 0 1 1 0 1) := isUnit_E30 _ _ _ _ _ _ _ _
  apply hu.mul_left_cancel
  have hmul : E30 0 1 0 0 1 1 0 1 * E30 (-3) (-2) 3 8 3 3 (-2) (-2) =
      E30 (-3) (-1) 3 8 4 4 (-2) (-1) := by rw [E30_mul]; norm_num
  have he : e5a_FEa.eval = E30 0 1 0 0 1 1 0 1 *
      (-5 * E30 (-3) (-2) 3 8 3 3 (-2) (-2) * evalPoly8 p8_xi2_s * (e_216B.eval - e_216A.eval) -
        72 * X ^ 2 * evalPoly8 p8_MT1 * evalPoly8 p8_M2 *
          (150 * evalPoly8 p8_E4 * evalPoly8 p8_M4 - evalPoly8 p8_NPA) * evalPoly8 p8_xi2_sq) := by
    simp only [e5a_FEa, e_150E4M4, P8Expr.sub, P8Expr.eval, lf_C_FEa, lf_C_FEb, lf_xi2_s, lf_MT1,
      lf_M2, lf_E4, lf_M4, lf_NPA, lf_xi2_sq, p8_C_FEa, p8_C_FEb, mkT, evalPoly8, evalTerm8,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, Int.cast_one,
      Int.cast_neg, Int.cast_ofNat, one_mul]
    rw [← hmul]; ring
  rw [he] at h0
  linear_combination h0

private def e5b_FEb : P8Expr :=
  .sub (.scale (-5) (.mul (.mul (.leaf lf_C_FEa) (.leaf lf_xi2_s))
          (.sub e_216A (.mul e_216B (.leaf lf_xi2_sq)))))
       (.scale (-24) (.mul (.leaf lf_C_FEb)
          (.mul (.leaf lf_MT1) (.mul (.leaf lf_M2) (.mul (.leaf lf_NQA) (.leaf lf_xi2_sq))))))

theorem sturm_FE_b :
    -5 * E30 (-3) (-2) 3 8 3 3 (-2) (-2) * evalPoly8 p8_xi2_s *
        (e_216A.eval - e_216B.eval * evalPoly8 p8_xi2_sq) =
      -24 * X ^ 2 * evalPoly8 p8_MT1 * evalPoly8 p8_M2 * evalPoly8 p8_NQA * evalPoly8 p8_xi2_sq := by
  have h0 : e5b_FEb.eval = 0 :=
    P8Expr.eval_eq_zero 10 (by decide) (by decide) e5b_FEb (by decide +kernel) (by decide +kernel)
  have hu : IsUnit (E30 0 1 0 0 1 1 0 1) := isUnit_E30 _ _ _ _ _ _ _ _
  apply hu.mul_left_cancel
  have hmul : E30 0 1 0 0 1 1 0 1 * E30 (-3) (-2) 3 8 3 3 (-2) (-2) =
      E30 (-3) (-1) 3 8 4 4 (-2) (-1) := by rw [E30_mul]; norm_num
  have he : e5b_FEb.eval = E30 0 1 0 0 1 1 0 1 *
      (-5 * E30 (-3) (-2) 3 8 3 3 (-2) (-2) * evalPoly8 p8_xi2_s *
          (e_216A.eval - e_216B.eval * evalPoly8 p8_xi2_sq) -
        -24 * X ^ 2 * evalPoly8 p8_MT1 * evalPoly8 p8_M2 * evalPoly8 p8_NQA * evalPoly8 p8_xi2_sq) := by
    simp only [e5b_FEb, P8Expr.sub, P8Expr.eval, lf_C_FEa, lf_C_FEb, lf_xi2_s, lf_MT1, lf_M2,
      lf_NQA, lf_xi2_sq, p8_C_FEa, p8_C_FEb, mkT, evalPoly8, evalTerm8, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, one_mul]
    rw [← hmul]; ring
  rw [he] at h0
  linear_combination h0

/-! ### Section 3: Step 6 (`FA_QA` & `FA_PA`) via `ℤ/2`-Graded `χ₅`-Split `G4` -/

/-- `ℤ/2`-graded `Q(ξ₂)` element `(a_ev, a_od, b_ev, b_od)` representing
`(a_ev + a_od) + (b_ev + b_od) * ξ₂`. -/
structure G4 where
  a0 : P8Expr
  a1 : P8Expr
  b0 : P8Expr
  b1 : P8Expr

def G4.add (x y : G4) : G4 :=
  ⟨.add x.a0 y.a0, .add x.a1 y.a1, .add x.b0 y.b0, .add x.b1 y.b1⟩

def G4.sub (x y : G4) : G4 :=
  ⟨.sub x.a0 y.a0, .sub x.a1 y.a1, .sub x.b0 y.b0, .sub x.b1 y.b1⟩

def G4.scale (c : ℤ) (x : G4) : G4 :=
  ⟨.scale c x.a0, .scale c x.a1, .scale c x.b0, .scale c x.b1⟩

def G4.mul (x y : G4) : G4 :=
  let ac0 := P8Expr.add (.mul x.a0 y.a0) (.mul x.a1 y.a1)
  let ac1 := P8Expr.add (.mul x.a0 y.a1) (.mul x.a1 y.a0)
  let bd0 := P8Expr.add (.mul x.b0 y.b0) (.mul x.b1 y.b1)
  let bd1 := P8Expr.add (.mul x.b0 y.b1) (.mul x.b1 y.b0)
  let ad0 := P8Expr.add (.mul x.a0 y.b0) (.mul x.a1 y.b1)
  let ad1 := P8Expr.add (.mul x.a0 y.b1) (.mul x.a1 y.b0)
  let bc0 := P8Expr.add (.mul x.b0 y.a0) (.mul x.b1 y.a1)
  let bc1 := P8Expr.add (.mul x.b0 y.a1) (.mul x.b1 y.a0)
  ⟨.add ac0 (.mul bd0 (.leaf lf_xi2_sq)),
   .add ac1 (.mul bd1 (.leaf lf_xi2_sq)),
   .add ad0 bc0, .add ad1 bc1⟩

def g_Pb : G4 := ⟨.zero, .leaf lf_Pb0, .zero, .zero⟩
def g_Qb : G4 := ⟨.zero, .leaf lf_Qb2, .zero, .zero⟩
def g_xi2_sq : G4 := ⟨.leaf lf_xi2_sq, .zero, .zero, .zero⟩

def g_2qb : G4 := ⟨.zero, .mul (.leaf lf_Pb0) (.leaf lf_Qs2), .zero, .leaf lf_Pb0⟩
def g_2qb2 : G4 := G4.add (G4.mul g_Pb g_2qb) (G4.scale 2 (G4.mul g_Qb g_xi2_sq))
def g_2qb3 : G4 :=
  G4.add (G4.mul ⟨.mul (.leaf lf_Pb0) (.leaf lf_Pb0), .zero, .zero, .leaf lf_Qb2⟩ g_2qb)
         (G4.scale 2 ⟨.mul (.mul (.leaf lf_Pb0) (.leaf lf_Qb2)) (.leaf lf_xi2_sq), .zero, .zero, .zero⟩)
def g_2qb4 : G4 :=
  G4.add (G4.mul ⟨.zero, .mul (.leaf lf_Pb0) (.mul (.leaf lf_Pb0) (.leaf lf_Pb0)),
                  .scale 2 (.mul (.leaf lf_Pb0) (.leaf lf_Qb2)), .zero⟩ g_2qb)
         (G4.scale 2 ⟨.zero,
                      .mul (.mul (.leaf lf_Pb0) (.mul (.leaf lf_Pb0) (.leaf lf_Qb2))) (.leaf lf_xi2_sq),
                      .mul (.mul (.leaf lf_Qb2) (.leaf lf_Qb2)) (.leaf lf_xi2_sq), .zero⟩)
def g_2al : G4 := G4.sub g_2qb ⟨.zero, .zero, .zero, .scale 2 (.leaf lf_Pb0)⟩

def g_t1a : G4 :=
  G4.sub ⟨.zero, .zero, .scale 2 (.mul (.leaf lf_X) (.leaf lf_m0J)), .zero⟩
         (G4.mul ⟨.mul (.leaf lf_X) (.leaf lf_m1J), .zero, .zero, .zero⟩ g_2al)
def g_t1b : G4 :=
  G4.add (G4.scale 2 g_2qb3) ⟨.zero, .zero, .scale 2 (.leaf lf_X4), .zero⟩
def g_t2a : G4 :=
  G4.sub ⟨.zero, .zero, .scale 2 (.mul (.leaf lf_X) (.leaf lf_m1J)), .zero⟩
         (G4.mul ⟨.leaf lf_m2J, .zero, .zero, .zero⟩ g_2al)
def g_t2b : G4 :=
  G4.add g_2qb4 (G4.scale 2 (G4.mul ⟨.leaf lf_X4, .zero, .zero, .zero⟩ g_2qb))
def g_t3a : G4 :=
  G4.sub ⟨.zero, .zero, .scale 2 (.mul (.leaf lf_X3) (.leaf lf_m2J)), .zero⟩
         (G4.mul ⟨.leaf lf_m0J, .zero, .zero, .zero⟩ g_2al)
def g_t3b : G4 :=
  G4.scale 3 (G4.mul ⟨.leaf lf_X, .zero, .zero, .zero⟩ g_2qb2)

def g_4ct : G4 :=
  G4.scale (-1) (G4.add (G4.add (G4.mul g_t1a g_t1b) (G4.mul g_t2a g_t2b)) (G4.mul g_t3a g_t3b))

lemma X_sq_mul_g0d : (X : ℤ⟦X⟧) ^ 2 * evalPoly8 p8_g0d = g_4ct.a0.eval := by
  have heq : p8Collect (p8Add (p8DropShift2 g_4ct.a0.toPoly8) (p8Scale (-1) p8_g0d)) = [] := by
    decide +kernel
  have h0 : evalPoly8 (p8DropShift2 g_4ct.a0.toPoly8) - evalPoly8 p8_g0d = 0 := by
    have h := congrArg evalPoly8 heq
    rw [evalPoly8_p8Collect, evalPoly8_p8Add, evalPoly8_p8Scale] at h
    simpa [evalPoly8, sub_eq_add_neg] using h
  rw [← sub_eq_zero.mp h0, X_sq_mul_evalPoly8_dropShift2 _ (by decide +kernel),
    P8Expr.evalPoly8_toPoly8]

lemma g1c_eq : evalPoly8 p8_g1c = g_4ct.a1.eval := by
  have heq : p8Collect (p8Add g_4ct.a1.toPoly8 (p8Scale (-1) p8_g1c)) = [] := by decide +kernel
  have h := congrArg evalPoly8 heq
  rw [evalPoly8_p8Collect, evalPoly8_p8Add, evalPoly8_p8Scale, P8Expr.evalPoly8_toPoly8] at h
  have h0 : g_4ct.a1.eval - evalPoly8 p8_g1c = 0 := by simpa [evalPoly8, sub_eq_add_neg] using h
  exact (sub_eq_zero.mp h0).symm

lemma X_sq_mul_g2d : (X : ℤ⟦X⟧) ^ 2 * evalPoly8 p8_g2d = g_4ct.b0.eval := by
  have heq : p8Collect (p8Add (p8DropShift2 g_4ct.b0.toPoly8) (p8Scale (-1) p8_g2d)) = [] := by
    decide +kernel
  have h0 : evalPoly8 (p8DropShift2 g_4ct.b0.toPoly8) - evalPoly8 p8_g2d = 0 := by
    have h := congrArg evalPoly8 heq
    rw [evalPoly8_p8Collect, evalPoly8_p8Add, evalPoly8_p8Scale] at h
    simpa [evalPoly8, sub_eq_add_neg] using h
  rw [← sub_eq_zero.mp h0, X_sq_mul_evalPoly8_dropShift2 _ (by decide +kernel),
    P8Expr.evalPoly8_toPoly8]

lemma g3c_eq : evalPoly8 p8_g3c = g_4ct.b1.eval := by
  have heq : p8Collect (p8Add g_4ct.b1.toPoly8 (p8Scale (-1) p8_g3c)) = [] := by decide +kernel
  have h := congrArg evalPoly8 heq
  rw [evalPoly8_p8Collect, evalPoly8_p8Add, evalPoly8_p8Scale, P8Expr.evalPoly8_toPoly8] at h
  have h0 : g_4ct.b1.eval - evalPoly8 p8_g3c = 0 := by simpa [evalPoly8, sub_eq_add_neg] using h
  exact (sub_eq_zero.mp h0).symm

def e_2tv2A_s : P8Expr :=
  .add (.sub (.leaf lf_E30_s) (.scale 3 (.mul (.leaf lf_X2) (.leaf lf_S30_s))))
       (.scale 9 (.leaf lf_X4))

def e_2tv2B_s : P8Expr :=
  .add (.add (.sub (.scale (-1) (.leaf lf_E30_s)) (.scale (-3) (.mul (.leaf lf_X2) (.leaf lf_S30_s))))
             (.scale (-5) (.leaf lf_X4)))
       (.scale 18 (.mul (.leaf lf_X4) (.leaf lf_invE30)))

def e_L0_ev : P8Expr :=
  .add (.mul (.mul (.leaf lf_preAM4_0) (.leaf lf_g1c)) e_2tv2B_s)
       (.mul (.mul (.mul (.leaf lf_preAM4_0) (.leaf lf_g3c)) e_2tv2A_s) (.leaf lf_xi2_sq))

def e_L1_od : P8Expr :=
  .add (.mul (.mul (.leaf lf_preAM4_0) (.leaf lf_g0d)) e_2tv2A_s)
       (.mul (.mul (.leaf lf_preAM4_0) (.leaf lf_g2d)) e_2tv2B_s)

def e_L0_od : P8Expr :=
  .add (.mul (.mul (.leaf lf_preAM4_0) (.leaf lf_g0d)) e_2tv2B_s)
       (.mul (.mul (.mul (.leaf lf_preAM4_0) (.leaf lf_g2d)) e_2tv2A_s) (.leaf lf_xi2_sq))

def e_L1_ev : P8Expr :=
  .add (.mul (.mul (.leaf lf_preAM4_0) (.leaf lf_g1c)) e_2tv2A_s)
       (.mul (.mul (.leaf lf_preAM4_0) (.leaf lf_g3c)) e_2tv2B_s)

private def e6a_FAQA : P8Expr :=
  .sub (.add (.scale 225 (.mul (.leaf lf_C_FA0) e_L0_ev))
             (.scale 45 (.mul (.leaf lf_C_FA0) (.mul e_L1_od (.leaf lf_xi2_s)))))
       (.scale 4 (.mul (.leaf lf_C_FA1) (.mul (.leaf lf_NQA) (.leaf lf_xi2_sq))))

theorem sturm_FA_QA :
    225 * X ^ 2 * e_L0_ev.eval + 45 * X ^ 2 * e_L1_od.eval * evalPoly8 p8_xi2_s =
      4 * X ^ 3 * evalPoly8 p8_NQA * evalPoly8 p8_xi2_sq := by
  have h0 : e6a_FAQA.eval = 0 :=
    P8Expr.eval_eq_zero 10 (by decide) (by decide) e6a_FAQA (by decide +kernel) (by decide +kernel)
  have hu : IsUnit (E30 0 3 1 4 0 7 (-1) (-2)) := isUnit_E30 _ _ _ _ _ _ _ _
  have h1 : 225 * e_L0_ev.eval + 45 * e_L1_od.eval * evalPoly8 p8_xi2_s =
      4 * X * evalPoly8 p8_NQA * evalPoly8 p8_xi2_sq := by
    apply hu.mul_left_cancel
    have he : e6a_FAQA.eval = E30 0 3 1 4 0 7 (-1) (-2) *
        (225 * e_L0_ev.eval + 45 * e_L1_od.eval * evalPoly8 p8_xi2_s -
          4 * X * evalPoly8 p8_NQA * evalPoly8 p8_xi2_sq) := by
      simp only [e6a_FAQA, P8Expr.sub, P8Expr.eval, lf_C_FA0, lf_C_FA1, lf_xi2_s, lf_NQA,
        lf_xi2_sq, p8_C_FA0, p8_C_FA1, mkT, evalPoly8, evalTerm8, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, pow_zero, pow_one, Int.cast_one, Int.cast_neg,
        Int.cast_ofNat, one_mul]; ring
    rw [he] at h0
    linear_combination h0
  linear_combination X ^ 2 * h1

private def e6b_FAPA : P8Expr :=
  .sub (.add (.scale 15 (.mul (.leaf lf_C_FA0) (.mul e_L0_od (.leaf lf_xi2_s))))
             (.scale 75 (.mul (.leaf lf_C_FA0) (.mul e_L1_ev (.leaf lf_xi2_sq)))))
       (.scale 4 (.mul (.leaf lf_C_FA1)
                    (.mul (.leaf lf_NPA) (.mul (.leaf lf_xi2_sq) (.leaf lf_xi2_sq)))))

theorem sturm_FA_PA :
    15 * X ^ 2 * e_L0_od.eval * evalPoly8 p8_xi2_s +
      75 * X ^ 2 * e_L1_ev.eval * evalPoly8 p8_xi2_sq =
    4 * X ^ 3 * evalPoly8 p8_NPA * evalPoly8 p8_xi2_sq ^ 2 := by
  have h0 : e6b_FAPA.eval = 0 :=
    P8Expr.eval_eq_zero 10 (by decide) (by decide) e6b_FAPA (by decide +kernel) (by decide +kernel)
  have hu : IsUnit (E30 0 3 1 4 0 7 (-1) (-2)) := isUnit_E30 _ _ _ _ _ _ _ _
  have h1 : 15 * e_L0_od.eval * evalPoly8 p8_xi2_s + 75 * e_L1_ev.eval * evalPoly8 p8_xi2_sq =
      4 * X * evalPoly8 p8_NPA * evalPoly8 p8_xi2_sq ^ 2 := by
    apply hu.mul_left_cancel
    have he : e6b_FAPA.eval = E30 0 3 1 4 0 7 (-1) (-2) *
        (15 * e_L0_od.eval * evalPoly8 p8_xi2_s + 75 * e_L1_ev.eval * evalPoly8 p8_xi2_sq -
          4 * X * evalPoly8 p8_NPA * evalPoly8 p8_xi2_sq ^ 2) := by
      simp only [e6b_FAPA, P8Expr.sub, P8Expr.eval, lf_C_FA0, lf_C_FA1, lf_xi2_s, lf_xi2_sq,
        lf_NPA, p8_C_FA0, p8_C_FA1, mkT, evalPoly8, evalTerm8, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, pow_zero, pow_one, Int.cast_one, Int.cast_neg,
        Int.cast_ofNat, one_mul]; ring
    rw [he] at h0
    linear_combination h0
  linear_combination X ^ 2 * h1

end LostNotebook.MockTheta.TenthOrder
