/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.FifthOrderConjectures.ThetaLemmas
public import LostNotebook.MockTheta.FifthOrderConjectures.Equivalences
public import LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof

/-!
# Ramanujan's Ten Mock Theta Conjectures (Lost Notebook pp. 19–20)

Umbrella module re-exporting Ramanujan's ten 5th-order Mock Theta Conjectures (`MTC01..MTC10`),
the Andrews–Garvan (1989) equivalence theorems, and the complete Hickerson (1988) proof:
* `LostNotebook.MockTheta.FifthOrderConjectures.ThetaLemmas`: `fTheta`, positive Jacobi Triple
  Product, and six pure product identities.
* `LostNotebook.MockTheta.FifthOrderConjectures.Equivalences`: 2D theta parity bijections,
  Andrews–Garvan theta/RR identities, `MTC01..MTC10`, and `andrews_garvan_group0_equiv` /
  `andrews_garvan_group1_equiv`.
* `LostNotebook.MockTheta.FifthOrderConjectures.HickersonProof`: complete algebraic proofs of all
  ten Mock Theta Conjectures (`LN_p019_mtc_01`–`LN_p020_mtc_10`) over any commutative ring `R`.
-/
