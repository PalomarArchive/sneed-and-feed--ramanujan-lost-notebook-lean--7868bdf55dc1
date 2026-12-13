/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.Core.HeckeReduction
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.LowCoeff
public import LostNotebook.Core.QContinuedFraction
public import LostNotebook.Core.ModularSturm
public import LostNotebook.Core.HickersonG
public import LostNotebook.FortyIdentities
public import LostNotebook.PartitionTau
public import LostNotebook.MockTheta
public import LostNotebook.ContinuedFractions
public import LostNotebook.Wave3

/-!
# Ramanujan's Lost Notebook in Lean 4

Root umbrella module exporting the shared Core engines and the complete formalization of all 282
formalizable cataloged entries from Srinivasa Ramanujan's *The Lost Notebook and Other Unpublished
Papers* (Narosa, 1988):
* `LostNotebook.Core`: `q`-Pochhammer symbols, Euler's pentagonal theorem & Dedekind eta bridges,
  Jacobi Triple Product & cube identity, Rogers–Ramanujan identities, partition & tau generating
  functions, Eisenstein series `P, Q, R`, `qDeriv`, and `dissect` / `uOp` operators.
* `LostNotebook.Core.HeineBailey`: formal `q`-binomial theorem, Heine transformations,
  Rogers–Fine, `q`-Chu–Vandermonde, `q`-Pfaff–Saalschütz, Bailey's transform & Bailey's lemma.
* `LostNotebook.Core.AppellLerch`: bilateral sums, Appell–Lerch sums, Hecke-type double sums,
  and all 31 mock theta function definitions (orders 3, 5, 6, 7, 10).
* `LostNotebook.Core.HeckeReduction`: Bailey inversion, 9 Bailey pairs for 6th/10th-order mock
  theta functions, 8 Hecke double-sum representations, and `hecke121_slice_eq`.
* `LostNotebook.Core.BilateralTheta`: canonical `fTheta`, positive JTP (`0 < r < k`), `theta1D`,
  coset-splitting, involution cancellation, and 2D bilateral parity-bijection engine.
* `LostNotebook.Core.LowCoeff`: exact low-order coefficient calculus (`Low`, `Low2`, `Low3`)
  over any commutative ring `R` for kernel-verified slip disproofs.
* `LostNotebook.Core.QContinuedFraction`: formal `q`-continued fraction convergence engine,
  `rogersCF`, `cubicCF`, `gollitzGordonCF`, and `rogersCF_eq_rogersH_div_rogersG`.
* `LostNotebook.Core.ModularSturm`: congruence-subgroup `Γ₀(N)` Sturm bounds, Dedekind `η`-quotient
  modularity (Newman/Ligozat), and weight-2/4/6/12 Eisenstein–Lambert `q`-expansion bridges.
* `LostNotebook.Core.HickersonG`: formal bilateral Laurent series (`HahnSeries ℤ ℚ`), `jTheta`,
  Appell–Lerch `appellM` change-of-`z` & dissection calculus, and Hickerson's universal `g(x, q)`.
* `LostNotebook.FortyIdentities`: all 42 cataloged entries from Ramanujan's Forty Identities for
  `G(q), H(q)` (Book pp. 236–237).
* `LostNotebook.PartitionTau`: all 61 cataloged entries from Ramanujan's manuscript on `p(n)` and
  `τ(n)` (Book pp. 133–216).
* `LostNotebook.MockTheta`: all 48 formalizable 3rd-, 5th- (including all 10 Mock Theta
  Conjectures), 6th-, and 10th-order mock theta identities (Last Letter & Lost Notebook).
* `LostNotebook.ContinuedFractions`: all 42 formalizable Rogers–Ramanujan, cubic, Göllnitz–Gordon,
  Eisenstein, and generalized `q`-continued fraction identities.
* `LostNotebook.Wave3`: all 89 formalizable partial/false theta, generalized mock theta `f_a(q)`,
  Uchimura & Lambert series, Rogers–Ramanujan–Slater & Eulerian series, Ramanujan's bilateral
  `${}_1\psi_1$`, theta dissections, and Schläfli/level-`N` modular equations (Book pp. 1–90).
-/
