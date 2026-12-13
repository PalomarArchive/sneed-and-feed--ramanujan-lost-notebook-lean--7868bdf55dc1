/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Theta34Sturm
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Certs30
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Profile

/-!
# Factored `Γ₀(30)` Sturm Certificates for `φ₁₀` and `ψ₁₀` (`Theta12Sturm30`)

Proves all 21 Level-30 modular `η`-quotient identities underlying `LN_p009_mt10_01` and
`LN_p009_mt10_02` via cached `B = 60` `P8Leaf` trees (`P8Expr.eval_eq_zero`).
-/

@[expose] public section

open PowerSeries
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: Factored `P8Expr` Combinators for `r_psi`, `r_phi`, `F_psi_32`, `F_phi_32` -/

def p8_eta15_wt2 : Poly8 := [mkT 1 1 0 1 1 0 0 1 0 1]
def lit_eta15_wt2 : List ℤ := [0, 1, -1, -1, -1, 1, 1, 0, 3, 1, -1, -4, 1, -2, 0, -1, -1, 2, -1, 4, -1, 0, 4, 0, -3, 1, 2, -1, 0, -2, 1, 0, -5, 4, -2, 0, -1, -10, -4, 2, 3, 10, 0, 4, 4, 1, 0, 8, 1, -7, -1, -2, 2, -10, 1, -4, 0, -4, 2, -4, 1]
def lf_eta15_wt2 : P8Leaf := ⟨p8_eta15_wt2, lit_eta15_wt2,
  matchesUpTo_of_clear_pos le_rfl ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ p8_eta15_wt2 lit_eta15_wt2
    (by decide) (by decide) (by decide +kernel)⟩

def e8Add (a b : P8Expr) : P8Expr := .add a b
def e8Sub (a b : P8Expr) : P8Expr := P8Expr.sub a b
def e8Mul (a b : P8Expr) : P8Expr := .mul a b
def e8Sc (c : ℤ) (a : P8Expr) : P8Expr := .scale c a
def e8Sh1 (a : P8Expr) : P8Expr := .mul (.leaf lf_X) a
def e8Sh2 (a : P8Expr) : P8Expr := .mul (.leaf lf_X2) a
def e8Sh3 (a : P8Expr) : P8Expr := .mul (.leaf lf_X2) (.mul (.leaf lf_X) a)
def e8Sh4 (a : P8Expr) : P8Expr := .mul (.leaf lf_X4) a
def e8Sh6 (a : P8Expr) : P8Expr := .mul (.leaf lf_X4) (.mul (.leaf lf_X2) a)

def e8PairMul (a b : P8Expr × P8Expr) : P8Expr × P8Expr :=
  (e8Add (e8Mul a.1 b.1) (e8Mul a.2 b.2), e8Add (e8Mul a.1 b.2) (e8Mul a.2 b.1))

def e8PairAdd (a b : P8Expr × P8Expr) : P8Expr × P8Expr :=
  (e8Add a.1 b.1, e8Add a.2 b.2)

def e8PairSh1 (a : P8Expr × P8Expr) : P8Expr × P8Expr :=
  (e8Sh1 a.1, e8Sh1 a.2)

def e8D3Mul (x y : (P8Expr × P8Expr) × (P8Expr × P8Expr) × (P8Expr × P8Expr)) :
    (P8Expr × P8Expr) × (P8Expr × P8Expr) × (P8Expr × P8Expr) :=
  let z0 := e8PairAdd (e8PairMul x.1 y.1) (e8PairSh1 (e8PairAdd (e8PairMul x.2.1 y.2.2) (e8PairMul x.2.2 y.2.1)))
  let z1 := e8PairAdd (e8PairAdd (e8PairMul x.1 y.2.1) (e8PairMul x.2.1 y.1)) (e8PairSh1 (e8PairMul x.2.2 y.2.2))
  let z2 := e8PairAdd (e8PairAdd (e8PairMul x.1 y.2.2) (e8PairMul x.2.1 y.2.1)) (e8PairMul x.2.2 y.1)
  (z0, z1, z2)

def e8_F2_0 : P8Expr := e8Sub (e8Mul (.leaf lf_W_s) (.leaf lf_W_s)) (e8Sc 2 (e8Sh1 (.leaf lf12_Ek1m)))
def e8_F2_1 : P8Expr := e8Sub (e8Mul (.leaf lf_W_s) (.leaf lf12_Ek1m)) (e8Sc 2 (e8Sh1 (.leaf lf_W_s)))
def e8_R_psi : P8Expr × P8Expr :=
  e8PairMul (e8PairMul (e8Sc (-5) (.leaf lf_S30_s), .leaf lf12_S30_p5) (e8_F2_0, e8_F2_1))
    (e8Sc 5 (.leaf lf_X), .leaf lf_xi1_s)
def e8_R_phi : P8Expr × P8Expr :=
  e8PairMul (e8PairMul (e8Sc 5 (.leaf lf_S30_s), .leaf lf12_S30_p5) (e8_F2_0, e8Sc (-1) e8_F2_1))
    (e8Sc 5 (.leaf lf_X), e8Sc (-1) (.leaf lf_xi1_s))

def e8_s1sq_d1sq : P8Expr := e8Add (e8Mul (.leaf lf12_sum_ab) (.leaf lf12_sum_ab)) (e8Mul (.leaf lf12_diff_ab) (.leaf lf12_diff_ab))
def e8_2s1d1 : P8Expr := e8Sc 2 (e8Mul (.leaf lf12_sum_ab) (.leaf lf12_diff_ab))
def e8_s2sq_d2sq : P8Expr := e8Add (e8Mul (.leaf lf12_sum_ab2) (.leaf lf12_sum_ab2)) (e8Mul (.leaf lf12_diff_ab2) (.leaf lf12_diff_ab2))
def e8_2s2d2 : P8Expr := e8Sc 2 (e8Mul (.leaf lf12_sum_ab2) (.leaf lf12_diff_ab2))

def e8_F_psi_32 : (P8Expr × P8Expr) × (P8Expr × P8Expr) × (P8Expr × P8Expr) :=
  e8D3Mul (e8D3Mul
    ((e8Sc 2 (.leaf lf_X2), .zero), (.zero, .zero), (e8Sc (-1) (.leaf lf12_sum_ab2), .leaf lf12_diff_ab2))
    ((e8Sc 4 (.leaf lf_X2), .zero), (e8Sc 2 (e8Sh1 (.leaf lf12_sum_ab)), e8Sc (-2) (e8Sh1 (.leaf lf12_diff_ab))),
     (e8_s1sq_d1sq, e8Sc (-1) e8_2s1d1)))
    ((e8_s2sq_d2sq, e8_2s2d2), (e8Sc 2 (e8Sh1 (.leaf lf12_sum_ab2)), e8Sc 2 (e8Sh1 (.leaf lf12_diff_ab2))),
     (e8Sc 4 (.leaf lf_X2), .zero))

def e8_F_phi_32 : (P8Expr × P8Expr) × (P8Expr × P8Expr) × (P8Expr × P8Expr) :=
  e8D3Mul (e8D3Mul
    ((.leaf lf12_sum_ab2, .leaf lf12_diff_ab2), (e8Sc (-2) (.leaf lf_X), .zero), (.zero, .zero))
    ((e8_s1sq_d1sq, e8_2s1d1), (e8Sc 4 (.leaf lf_X), .zero), (e8Sc 2 (.leaf lf12_sum_ab), e8Sc 2 (.leaf lf12_diff_ab))))
    ((e8Sc 4 (.leaf lf_X4), .zero), (e8Sh1 e8_s2sq_d2sq, e8Sc (-1) (e8Sh1 e8_2s2d2)),
     (e8Sc 2 (e8Sh2 (.leaf lf12_sum_ab2)), e8Sc (-2) (e8Sh2 (.leaf lf12_diff_ab2))))

/-! ### Section 2: Level-15 / Level-30 Base Identities (1–9) -/

def ex_psi_cubic : P8Expr := e8Mul (.leaf lf12_C_psi_cubic) (e8Sub (e8Add (e8Mul (.leaf lf12_A_psi) (e8Mul (.leaf lf12_A_psi) (.leaf lf12_A_psi))) (e8Sh1 (e8Mul (.leaf lf12_B_psi) (e8Mul (.leaf lf12_B_psi) (.leaf lf12_B_psi))))) (.leaf lf12_N_psi))
theorem sturm_psi_cubic : ex_psi_cubic.eval = 0 := P8Expr.eval_eq_zero_prof 2 (by decide) (by decide) ex_psi_cubic (by decide +kernel) (by decide +kernel)

def ex_sum_ab : P8Expr := e8Mul (.leaf lf12_C_sum_ab) (e8Sub (e8Mul (.leaf lf12_sum_ab) (.leaf lf_xi1_s)) (e8Sc 5 (e8Sh1 (e8Mul (.leaf lf12_diff_ab) (.leaf lf_Qs1)))))
theorem sturm_sum_ab : ex_sum_ab.eval = 0 := P8Expr.eval_eq_zero_prof 2 (by decide) (by decide) ex_sum_ab (by decide +kernel) (by decide +kernel)

def ex_S15_p5 : P8Expr := e8Mul (.leaf lf12_C_S15_p5) (e8Sub (e8Mul (.leaf lf12_S15_p5) (.leaf lf12_S15_p5)) (e8Sc 25 (e8Add (e8Mul (.leaf lf_S15_s) (.leaf lf_S15_s)) (e8Sc 4 (.leaf lf_X2)))))
theorem sturm_S15_p5 : ex_S15_p5.eval = 0 := P8Expr.eval_eq_zero_prof 4 (by decide) (by decide) ex_S15_p5 (by decide +kernel) (by decide +kernel)

def ex_sm1 : P8Expr := e8Mul (.leaf lf12_C_sm1) (e8Sub (e8Sc 2 (e8Sh1 (.leaf lf12_sm1_5))) (e8Sub (e8Sh1 (.leaf lf12_S15_p5)) (e8Mul (.leaf lf_S15_s) (.leaf lf_xi1_s))))
theorem sturm_sm1 : ex_sm1.eval = 0 := P8Expr.eval_eq_zero 2 (by decide) (by decide) ex_sm1 (by decide +kernel) (by decide +kernel)

def ex_sp1 : P8Expr := e8Mul (.leaf lf12_C_sp1) (e8Add (e8Sc 150 (e8Sh2 (.leaf lf_invE15))) (e8Add (e8Sc (-25) (e8Sh1 (.leaf lf_S15_s))) (e8Mul (.leaf lf12_S15_p5) (.leaf lf_xi1_s))))
theorem sturm_sp1 : ex_sp1.eval = 0 := P8Expr.eval_eq_zero_prof 4 (by decide) (by decide) ex_sp1 (by decide +kernel) (by decide +kernel)

def ex_r0_psi : P8Expr := e8Mul (.leaf lf12_C_r0_psi) (e8Sub (e8Sc 12 (e8Mul (.leaf lf12_M_r0) e8_R_psi.1)) (e8Sc 200 (e8Sh4 (e8Mul (.leaf lf12_Ek1m) (.leaf lf12_r0_num)))))
theorem sturm_r0_psi : ex_r0_psi.eval = 0 := P8Expr.eval_eq_zero_prof 6 (by decide) (by decide) ex_r0_psi (by decide +kernel) (by decide +kernel)

def ex_r1_psi : P8Expr := e8Mul (.leaf lf12_C_r1_psi) (e8Sub (e8Sc 10 (e8Mul (.leaf lf12_M_r1) e8_R_psi.2)) (e8Sc 200 (e8Sh3 (e8Mul (.leaf lf12_Ek1m) (.leaf lf12_r1_num)))))
theorem sturm_r1_psi : ex_r1_psi.eval = 0 := P8Expr.eval_eq_zero_prof 6 (by decide) (by decide) ex_r1_psi (by decide +kernel) (by decide +kernel)

def ex_r0_phi : P8Expr := e8Mul (.leaf lf12_C_r0_phi) (e8Add (e8Sc 12 (e8Mul (.leaf lf12_M_r0) e8_R_phi.1)) (e8Sc 200 (e8Sh4 (e8Mul (.leaf lf12_Ek1m) (.leaf lf12_r0_num)))))
theorem sturm_r0_phi : ex_r0_phi.eval = 0 := P8Expr.eval_eq_zero_prof 6 (by decide) (by decide) ex_r0_phi (by decide +kernel) (by decide +kernel)

def ex_r1_phi : P8Expr := e8Mul (.leaf lf12_C_r1_phi) (e8Sub (e8Sc 10 (e8Mul (.leaf lf12_M_r1) e8_R_phi.2)) (e8Sc 200 (e8Sh3 (e8Mul (.leaf lf12_Ek1m) (.leaf lf12_r1_num)))))
theorem sturm_r1_phi : ex_r1_phi.eval = 0 := P8Expr.eval_eq_zero_prof 6 (by decide) (by decide) ex_r1_phi (by decide +kernel) (by decide +kernel)

/-! ### Section 3: All 12 `g_psi[0..2]` / `g_phi[0..2]` Level-30 Identities -/

def ex_g_psi_0_P : P8Expr := e8Mul (.leaf lf12_C_g_psi_0_P) (e8Sub (e8Add (e8Sh1 (e8Sc 5 (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Pg0)) (e8Mul (.leaf lf12_r0_num) e8_F_psi_32.1.1)))) (e8Sc 6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Pg0)) (e8Mul (.leaf lf12_r1_num) e8_F_psi_32.1.2)))) (e8Sc 32 (e8Sh6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Pg0_num)))))
theorem sturm_g_psi_0_P : ex_g_psi_0_P.eval = 0 := P8Expr.eval_eq_zero_prof 8 (by decide) (by decide) ex_g_psi_0_P (by decide +kernel) (by decide +kernel)

def ex_g_psi_0_Q : P8Expr := e8Mul (.leaf lf12_C_g_psi_0_Q) (e8Sub (e8Add (e8Sh1 (e8Sc 5 (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Qg0)) (e8Mul (.leaf lf12_r0_num) e8_F_psi_32.1.2)))) (e8Sc 6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Qg0)) (e8Mul (.leaf lf12_r1_num) e8_F_psi_32.1.1)))) (e8Sc 96 (e8Sh4 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Qg0_num)))))
theorem sturm_g_psi_0_Q : ex_g_psi_0_Q.eval = 0 := P8Expr.eval_eq_zero_prof 8 (by decide) (by decide) ex_g_psi_0_Q (by decide +kernel) (by decide +kernel)

def ex_g_phi_0_P : P8Expr := e8Mul (.leaf lf12_C_g_phi_0_P) (e8Sub (e8Add (e8Sh1 (e8Sc (-5) (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Pg0)) (e8Mul (.leaf lf12_r0_num) e8_F_phi_32.1.1)))) (e8Sc 6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Pg0)) (e8Mul (.leaf lf12_r1_num) e8_F_phi_32.1.2)))) (e8Sc 32 (e8Sh6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Pg0_num)))))
theorem sturm_g_phi_0_P : ex_g_phi_0_P.eval = 0 := P8Expr.eval_eq_zero_prof 8 (by decide) (by decide) ex_g_phi_0_P (by decide +kernel) (by decide +kernel)

def ex_g_phi_0_Q : P8Expr := e8Mul (.leaf lf12_C_g_phi_0_Q) (e8Add (e8Add (e8Sh1 (e8Sc (-5) (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Qg0)) (e8Mul (.leaf lf12_r0_num) e8_F_phi_32.1.2)))) (e8Sc 6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Qg0)) (e8Mul (.leaf lf12_r1_num) e8_F_phi_32.1.1)))) (e8Sc 96 (e8Sh4 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Qg0_num)))))
theorem sturm_g_phi_0_Q : ex_g_phi_0_Q.eval = 0 := P8Expr.eval_eq_zero_prof 8 (by decide) (by decide) ex_g_phi_0_Q (by decide +kernel) (by decide +kernel)

def ex_g_psi_1_P : P8Expr := e8Mul (.leaf lf12_C_g_psi_1_P) (e8Sub (e8Add (e8Sh1 (e8Sc 5 (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Pg1)) (e8Mul (.leaf lf12_r0_num) e8_F_psi_32.2.1.1)))) (e8Sc 6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Pg1)) (e8Mul (.leaf lf12_r1_num) e8_F_psi_32.2.1.2)))) (e8Sc 2 (e8Sh4 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Pg1_num)))))
theorem sturm_g_psi_1_P : ex_g_psi_1_P.eval = 0 := P8Expr.eval_eq_zero_prof 10 (by decide) (by decide) ex_g_psi_1_P (by decide +kernel) (by decide +kernel)

def ex_g_psi_1_Q : P8Expr := e8Mul (.leaf lf12_C_g_psi_1_Q) (e8Sub (e8Add (e8Sh1 (e8Sc 5 (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Qg1)) (e8Mul (.leaf lf12_r0_num) e8_F_psi_32.2.1.2)))) (e8Sc 6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Qg1)) (e8Mul (.leaf lf12_r1_num) e8_F_psi_32.2.1.1)))) (e8Sc 8 (e8Sh6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Qg1_num)))))
theorem sturm_g_psi_1_Q : ex_g_psi_1_Q.eval = 0 := P8Expr.eval_eq_zero_prof 10 (by decide) (by decide) ex_g_psi_1_Q (by decide +kernel) (by decide +kernel)

def ex_g_phi_1_P : P8Expr := e8Mul (.leaf lf12_C_g_phi_1_P) (e8Sub (e8Add (e8Sh1 (e8Sc (-5) (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Pg1)) (e8Mul (.leaf lf12_r0_num) e8_F_phi_32.2.1.1)))) (e8Sc 6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Pg1)) (e8Mul (.leaf lf12_r1_num) e8_F_phi_32.2.1.2)))) (e8Sc 2 (e8Sh4 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Pg1_num)))))
theorem sturm_g_phi_1_P : ex_g_phi_1_P.eval = 0 := P8Expr.eval_eq_zero_prof 10 (by decide) (by decide) ex_g_phi_1_P (by decide +kernel) (by decide +kernel)

def ex_g_phi_1_Q : P8Expr := e8Mul (.leaf lf12_C_g_phi_1_Q) (e8Add (e8Add (e8Sh1 (e8Sc (-5) (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Qg1)) (e8Mul (.leaf lf12_r0_num) e8_F_phi_32.2.1.2)))) (e8Sc 6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Qg1)) (e8Mul (.leaf lf12_r1_num) e8_F_phi_32.2.1.1)))) (e8Sc 8 (e8Sh6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Qg1_num)))))
theorem sturm_g_phi_1_Q : ex_g_phi_1_Q.eval = 0 := P8Expr.eval_eq_zero_prof 10 (by decide) (by decide) ex_g_phi_1_Q (by decide +kernel) (by decide +kernel)

def ex_g_psi_2_P : P8Expr := e8Mul (.leaf lf_eta15_wt2) (e8Mul (.leaf lf12_C_g_psi_2_P) (e8Sub (e8Add (e8Sh1 (e8Sc 25 (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Pg2)) (e8Mul (.leaf lf12_r0_num) e8_F_psi_32.2.2.1)))) (e8Sc 30 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Pg2)) (e8Mul (.leaf lf12_r1_num) e8_F_psi_32.2.2.2)))) (e8Sc 8 (e8Sh6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Pg2_num))))))
theorem sturm_g_psi_2_P : ex_g_psi_2_P.eval = 0 := P8Expr.eval_eq_zero_prof 10 (by decide) (by decide) ex_g_psi_2_P (by decide +kernel) (by decide +kernel)

def ex_g_psi_2_Q : P8Expr := e8Mul (.leaf lf12_C_g_psi_2_Q) (e8Sub (e8Add (e8Sh1 (e8Sc 5 (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Qg2)) (e8Mul (.leaf lf12_r0_num) e8_F_psi_32.2.2.2)))) (e8Sc 6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Qg2)) (e8Mul (.leaf lf12_r1_num) e8_F_psi_32.2.2.1)))) (e8Sc 480 (e8Sh6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Qg2_num)))))
theorem sturm_g_psi_2_Q : ex_g_psi_2_Q.eval = 0 := P8Expr.eval_eq_zero_prof 8 (by decide) (by decide) ex_g_psi_2_Q (by decide +kernel) (by decide +kernel)

def ex_g_phi_2_P : P8Expr := e8Mul (.leaf lf_eta15_wt2) (e8Mul (.leaf lf12_C_g_phi_2_P) (e8Sub (e8Add (e8Sh1 (e8Sc (-25) (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Pg2)) (e8Mul (.leaf lf12_r0_num) e8_F_phi_32.2.2.1)))) (e8Sc 30 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Pg2)) (e8Mul (.leaf lf12_r1_num) e8_F_phi_32.2.2.2)))) (e8Sc 8 (e8Sh6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Pg2_num))))))
theorem sturm_g_phi_2_P : ex_g_phi_2_P.eval = 0 := P8Expr.eval_eq_zero_prof 10 (by decide) (by decide) ex_g_phi_2_P (by decide +kernel) (by decide +kernel)

def ex_g_phi_2_Q : P8Expr := e8Mul (.leaf lf12_C_g_phi_2_Q) (e8Add (e8Add (e8Sh1 (e8Sc (-5) (e8Mul (e8Mul (.leaf lf12_M_r1) (.leaf lf12_M_Qg2)) (e8Mul (.leaf lf12_r0_num) e8_F_phi_32.2.2.2)))) (e8Sc 6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_Qg2)) (e8Mul (.leaf lf12_r1_num) e8_F_phi_32.2.2.1)))) (e8Sc 480 (e8Sh6 (e8Mul (e8Mul (.leaf lf12_M_r0) (.leaf lf12_M_r1)) (.leaf lf12_Qg2_num)))))
theorem sturm_g_phi_2_Q : ex_g_phi_2_Q.eval = 0 := P8Expr.eval_eq_zero_prof 8 (by decide) (by decide) ex_g_phi_2_Q (by decide +kernel) (by decide +kernel)

end LostNotebook.MockTheta.TenthOrder
