/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Profile
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Certs60A
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Certs60B
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Certs60C
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Certs60D
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Certs60E
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Certs60F
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta12Certs60G

/-!
# Factored `Γ₀(60)` Sturm Certificates for `φ₁₀` and `ψ₁₀` (`Theta12Sturm60`)

Proves the 4 Level-60 master identities via O(AST-size) compositional cusp profiles
(`P12Expr.eval_eq_zero_prof`) over the split `Theta12Certs60A..G` leaf certificates.
-/

@[expose] public section

open PowerSeries
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular

namespace LostNotebook.MockTheta.TenthOrder

def e12Add (a b : P12Expr) : P12Expr := .add a b
def e12Sub (a b : P12Expr) : P12Expr := P12Expr.sub a b
def e12Mul (a b : P12Expr) : P12Expr := .mul a b
def e12Sc (c : ℤ) (a : P12Expr) : P12Expr := .scale c a
def e12Sh2 (a : P12Expr) : P12Expr := .mul (.leaf lf60_X2) a
def e12Sh8 (a : P12Expr) : P12Expr := .mul (.leaf lf60_X6) (.mul (.leaf lf60_X2) a)
def e12Sh10 (a : P12Expr) : P12Expr := .mul (.leaf lf60_X6) (.mul (.leaf lf60_X2) (.mul (.leaf lf60_X2) a))
def e12Sh11 (a : P12Expr) : P12Expr := .mul (.leaf lf60_X) (e12Sh10 a)

def e12_Pg0_num : P12Expr := e12Add (.leaf lf60_Pg0_num_a) (.leaf lf60_Pg0_num_b)
def e12_Pg1_num : P12Expr :=
  e12Add (e12Add (e12Add (.leaf lf60_Pg1_num_a1) (.leaf lf60_Pg1_num_a2)) (.leaf lf60_Pg1_num_b))
    (.leaf lf60_Pg1_num_c)
def e12_Qg1_num : P12Expr := e12Add (.leaf lf60_Qg1_num_a) (.leaf lf60_Qg1_num_b)
def e12_Pg2_num : P12Expr := e12Add (.leaf lf60_Pg2_num_a) (.leaf lf60_Pg2_num_b)

def ex60_u_triv : P12Expr :=
  e12Mul (.leaf lf60_C60_u_triv)
    (e12Sub (e12Sub (e12Mul (.leaf lf60_W_s) (.leaf lf60_W_2q)) (e12Sc 2 (e12Sh2 (.leaf lf60_Ek1m))))
      (e12Mul (.leaf lf60_Ek2m) (.leaf lf60_E_up2)))
theorem sturm60_u_triv : ex60_u_triv.eval = 0 :=
  P12Expr.eval_eq_zero_prof 2 (by decide) (by decide) ex60_u_triv (by decide +kernel) (by decide +kernel)

def ex60_u_chi5 : P12Expr :=
  e12Mul (.leaf lf60_C60_u_chi5)
    (e12Add (e12Sub (e12Sc 2 (e12Sh2 (.leaf lf60_W_s))) (e12Mul (.leaf lf60_Ek1m) (.leaf lf60_W_2q)))
      (e12Mul (.leaf lf60_Ek2m) (.leaf lf60_E_um)))
theorem sturm60_u_chi5 : ex60_u_chi5.eval = 0 :=
  P12Expr.eval_eq_zero_prof 2 (by decide) (by decide) ex60_u_chi5 (by decide +kernel) (by decide +kernel)

def e12_X_diff : P12Expr := e12Sub (e12Mul (.leaf lf60_sm4_5) (.leaf lf60_f3_d)) (e12Mul (.leaf lf60_sp4_5) (.leaf lf60_f3_as))
def e12_X_sum  : P12Expr := e12Sub (e12Mul (.leaf lf60_sm4_5) (.leaf lf60_f3_as)) (e12Mul (.leaf lf60_sp4_5) (.leaf lf60_f3_d))
def e12_P_FE_40 : P12Expr := e12Mul (.leaf lf60_N10_base_E12) (e12Sub (e12Mul (.leaf lf60_E_up2) e12_X_diff) (e12Mul (.leaf lf60_E_um) e12_X_sum))
def e12_Q_FE_40 : P12Expr := e12Mul (.leaf lf60_N10_base_E12) (e12Add (e12Sc (-1) (e12Mul (.leaf lf60_E_up2) e12_X_sum)) (e12Mul (.leaf lf60_E_um) e12_X_diff))

def e12_M_Pg_all : P12Expr := e12Mul (.leaf lf60_M_Pg0) (e12Mul (.leaf lf60_M_Pg1) (.leaf lf60_M_Pg2))
def e12_M_Qg_all : P12Expr := e12Mul (.leaf lf60_M_Qg0) (e12Mul (.leaf lf60_M_Qg1) (.leaf lf60_M_Qg2))

def ex60_P12 : P12Expr :=
  e12Mul (.leaf lf60_C60_P12)
    (e12Sub
      (e12Add
        (e12Mul (.leaf lf60_etaFA_E12)
          (e12Add
            (e12Add
              (e12Sh8 (e12Sc 5 (e12Mul (e12Mul (.leaf lf60_M_Pg0) (.leaf lf60_M_Pg2)) (e12Mul (.leaf lf60_C0) e12_Pg1_num))))
              (e12Sh10 (e12Sc 80 (e12Mul (e12Mul (.leaf lf60_M_Pg1) (.leaf lf60_M_Pg2)) (e12Mul (.leaf lf60_C1) e12_Pg0_num)))))
            (e12Sh11 (e12Sc 4 (e12Mul (e12Mul (.leaf lf60_M_Pg0) (.leaf lf60_M_Pg1)) (e12Mul (.leaf lf60_C2) e12_Pg2_num))))))
        (e12Sc 120 (e12Mul e12_M_Pg_all e12_P_FE_40)))
      (e12Sh10 (e12Sc 4800 (e12Mul e12_M_Pg_all (.leaf lf60_N10)))))
theorem sturm60_P12 : ex60_P12.eval = 0 :=
  P12Expr.eval_eq_zero_prof 8 (by decide) (by decide) ex60_P12 (by decide +kernel) (by decide +kernel)

def ex60_Q12 : P12Expr :=
  e12Mul (.leaf lf60_C60_Q12)
    (e12Add
      (e12Mul (.leaf lf60_etaFA_E12)
        (e12Add
          (e12Add
            (e12Sh10 (e12Sc 1 (e12Mul (e12Mul (.leaf lf60_M_Qg0) (.leaf lf60_M_Qg2)) (e12Mul (.leaf lf60_C0) e12_Qg1_num))))
            (e12Sh8 (e12Sc 12 (e12Mul (e12Mul (.leaf lf60_M_Qg1) (.leaf lf60_M_Qg2)) (e12Mul (.leaf lf60_C1) (.leaf lf60_Qg0_num))))))
          (e12Sh11 (e12Sc 60 (e12Mul (e12Mul (.leaf lf60_M_Qg0) (.leaf lf60_M_Qg1)) (e12Mul (.leaf lf60_C2) (.leaf lf60_Qg2_num)))))))
      (e12Sc 6 (e12Mul e12_M_Qg_all e12_Q_FE_40)))
theorem sturm60_Q12 : ex60_Q12.eval = 0 :=
  P12Expr.eval_eq_zero_prof 8 (by decide) (by decide) ex60_Q12 (by decide +kernel) (by decide +kernel)

end LostNotebook.MockTheta.TenthOrder
