/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra
public import LostNotebook.MockTheta.SixthOrder.HeckeSlice
public import LostNotebook.MockTheta.SixthOrder.Phi6Appell
public import LostNotebook.MockTheta.SixthOrder.Psi6Appell
public import LostNotebook.MockTheta.SixthOrder.CubicDissection
public import LostNotebook.MockTheta.SixthOrder.LovejoyEven
public import LostNotebook.MockTheta.SixthOrder.LovejoyOdd
public import LostNotebook.MockTheta.SixthOrder.Gamma6P017
public import LostNotebook.MockTheta.SixthOrder.LambertP006

/-!
# Sixth-Order Mock Theta Functions (Lost Notebook pp. 4, 6/16, 13, 17)

Umbrella module re-exporting the complete formalization of all 10 sixth-order mock theta identities:
* `LostNotebook.MockTheta.SixthOrder.Statements`: `cubicSign`, `omegaDiff`, `fTheta`, exact
  formal statements of all ten 6th-order identities, and `LN_p013_mt6_05_implies_06`.
* `LostNotebook.MockTheta.SixthOrder.Infra`: `eulerProd_mul_gamma6`, Lambert series bridges, and
  Hecke 3-dissections (`LN_p013_mt6_05_iff_hecke_d0`).
* `LostNotebook.MockTheta.SixthOrder.HeckeSlice`: shared bilateral theta and Hecke quadrant-slice
  infrastructure (`fTheta_X_X_sq_eq_bilat`).
* `LostNotebook.MockTheta.SixthOrder.Phi6Appell`: `LN_p004_mt6_01` (`φ₆(q)` Appell–Lerch proof).
* `LostNotebook.MockTheta.SixthOrder.Psi6Appell`: `LN_p004_mt6_03` (`ψ₆(q)` Appell–Lerch proof).
* `LostNotebook.MockTheta.SixthOrder.CubicDissection`: `LN_p013_mt6_05` and `LN_p013_mt6_06`.
* `LostNotebook.MockTheta.SixthOrder.LovejoyEven`: `LN_p013_mt6_02` and `LN_p013_mt6_03`.
* `LostNotebook.MockTheta.SixthOrder.LovejoyOdd`: `LN_p013_mt6_01` and `LN_p013_mt6_04`.
* `LostNotebook.MockTheta.SixthOrder.Gamma6P017`: `LN_p017_mt6_01` (`γ₆(q)` identity).
* `LostNotebook.MockTheta.SixthOrder.LambertP006`: `LN_p006_mt6_01` (Book pp. 6/16 Lambert identity).
-/
