/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.SlipDisproof
public import LostNotebook.MockTheta.TenthOrder.Dissections
public import LostNotebook.MockTheta.TenthOrder.Dissections3
public import LostNotebook.MockTheta.TenthOrder.Identities

/-!
# Tenth-Order Mock Theta Functions (Lost Notebook p. 9)

Umbrella module re-exporting the complete formalization of all 6 algebraic 10th-order mock theta
identities on Lost Notebook p. 9:
* `LostNotebook.MockTheta.TenthOrder.SlipDisproof`: formal disproof of Ramanujan's p. 9 identity
  (3) sign slip (`LN_p009_mt10_03_slip`) and exact statements of the remaining identities.
* `LostNotebook.MockTheta.TenthOrder.Dissections`: compact Hecke forms and 2- and 4-dissections.
* `LostNotebook.MockTheta.TenthOrder.Dissections3`: 3-dissections of the 10th-order Hecke sums.
* `LostNotebook.MockTheta.TenthOrder.Identities`: complete proofs of `LN_p009_mt10_01`,
  `LN_p009_mt10_02`, `LN_p009_mt10_03_corrected`, `LN_p009_mt10_04`, `LN_p009_mt10_05`, and
  `LN_p009_mt10_06` over any commutative ring `R`.
-/
