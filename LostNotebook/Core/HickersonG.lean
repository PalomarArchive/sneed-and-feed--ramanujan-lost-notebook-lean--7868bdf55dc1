/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG.LaurentSum
public import LostNotebook.Core.HickersonG.ThetaJ
public import LostNotebook.Core.HickersonG.ThetaIdentities
public import LostNotebook.Core.HickersonG.AppellLerchM
public import LostNotebook.Core.HickersonG.AppellFamily
public import LostNotebook.Core.HickersonG.AppellChangeZ
public import LostNotebook.Core.HickersonG.UniversalG
public import LostNotebook.Core.HickersonG.AppellDissect
public import LostNotebook.Core.HickersonG.HickersonDissect

/-!
# Hickerson `g(x, q)` & Appell–Lerch Change-of-`z` / Dissection Core

Thin umbrella re-exporting all modules of `LostNotebook.Core.HickersonG`:
* `LaurentSum`: formal bilateral Laurent series (`LSQ = HahnSeries ℤ ℚ`) and `lsSum`.
* `ThetaJ`: `jTheta`, Schröter's identity, degree-2 theta uniqueness, and Weierstrass 3-term identity.
* `ThetaIdentities`: `jTheta_psi`, `jTheta_dissect` (Hickerson Thm 1.1), `jTheta_sign_sub`/`add`
  (Hickerson Thm 1.2), `jTheta_neg_mul`, `jTheta_split_n`, and `quintuple_product_jTheta` (Thm 1.0).
* `AppellLerchM`: `invOneSub`, `kroneckerSum`, and `kronecker_appell`.
* `AppellFamily`: `appellM`, `cH`, `tailJ`, and shift/inversion functional equations.
* `AppellChangeZ`: `jTheta_mul_appellM_eq_basis` and `appellM_change_z`.
* `UniversalG`: `universalG`, `gBaileyPair`, `toLSQ_eulerProdPow_mul_universalG_dissect3`,
  `toLSQ_Phi5_expand2`, `toLSQ_Psi5_expand2`.
* `AppellDissect`: `appellM_shift_x`, `appellM_raw_dissect` (general `n`), and `appellM_dissect2` (HM Thm 2.5 / Cor 2.7).
* `HickersonDissect`: Hickerson (1988) Theorem 2.2 / HM Prop 3.2 for `universalG` and `Φ₅`/`Ψ₅`.
-/
