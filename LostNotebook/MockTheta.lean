/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.ThirdOrder
public import LostNotebook.MockTheta.FifthOrder
public import LostNotebook.MockTheta.FifthOrderConjectures
public import LostNotebook.MockTheta.SixthOrder
public import LostNotebook.MockTheta.TenthOrder

/-!
# Mock Theta Functions (Last Letter to Hardy & Lost Notebook)

Umbrella module re-exporting the complete formalization of all 48 formalizable mock theta
function identities across orders 3, 5, 6, and 10:
* `LostNotebook.MockTheta.ThirdOrder`: all 8 algebraic 3rd-order mock theta identities
  (Last Letter p. 130, Lost Notebook pp. 15, 17, 31).
* `LostNotebook.MockTheta.FifthOrder`: all 14 elementary 5th-order mock theta identities
  (Last Letter pp. 130–131, Lost Notebook pp. 21, 22, 25), including formal disproofs and
  corrected proofs of Ramanujan's two Last Letter p. 131 sign slips.
* `LostNotebook.MockTheta.FifthOrderConjectures`: all 10 Mock Theta Conjectures
  (`LN_p019_mtc_01`–`LN_p020_mtc_10`, Lost Notebook pp. 19–20), the Andrews–Garvan equivalence
  reductions, and Hickerson's complete algebraic proof.
* `LostNotebook.MockTheta.SixthOrder`: all 10 sixth-order mock theta identities (Lost Notebook
  pp. 4, 6/16, 13, 17), including Appell–Lerch, Lovejoy, cubic dissection, `γ₆`, and Lambert
  series proofs.
* `LostNotebook.MockTheta.TenthOrder`: all 6 algebraic tenth-order mock theta identities (Lost
  Notebook p. 9), including the formal disproof and corrected proof of Ramanujan's p. 9 identity
  (3) sign slip.
-/
