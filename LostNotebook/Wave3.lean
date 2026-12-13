/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Wave3.PartialThetaRF
public import LostNotebook.Wave3.PartialThetaMod3
public import LostNotebook.Wave3.FalseTheta
public import LostNotebook.Wave3.PartialThetaExtra
public import LostNotebook.Wave3.GeneralizedMockP2
public import LostNotebook.Wave3.GeneralizedMockP2Pyth
public import LostNotebook.Wave3.UchimuraLambert
public import LostNotebook.Wave3.SturmLambert
public import LostNotebook.Wave3.SturmLambertLeg1
public import LostNotebook.Wave3.ThetaEulerian
public import LostNotebook.Wave3.SlaterP24
public import LostNotebook.Wave3.SlaterP33
public import LostNotebook.Wave3.Bilateral1Psi1
public import LostNotebook.Wave3.Level5Dissections
public import LostNotebook.Wave3.SchlafliCore
public import LostNotebook.Wave3.SturmModular

/-!
# Partial & False Theta, `q`-Series & Lambert Series, and Modular Equations (Book pp. 1–90)

Umbrella module re-exporting the complete formalization of all 89 formalizable catalog entries
across `catalog/pages/lost_notebook_partial_theta.json` (30/30),
`catalog/pages/lost_notebook_qseries_lambert.json` (29/29), and
`catalog/pages/lost_notebook_modular_eqs.json` (30/30):

* `LostNotebook.Wave3.PartialThetaRF`: 9 Rogers–Fine & false pentagonal partial theta identities
  (Book pp. 28–29, 36–37).
* `LostNotebook.Wave3.PartialThetaMod3`: 6 Book pp. 36–39 mod-3 partial theta identities,
  including formal disproofs and corrected general-`a` proofs of all 3 Book p. 38 slips
  (`LN_p038_pt_dissect_slip`, `LN_p038_pt_mod3_1_slip`, `LN_p038_pt_mod3_2_slip`).
* `LostNotebook.Wave3.FalseTheta`: 4 false theta & Bailey-pair Eulerian identities (Book pp. 6, 41).
* `LostNotebook.Wave3.PartialThetaExtra`: 8 partial/false theta & Rogers false theta identities
  (Book pp. 3, 6, 12, 41).
* `LostNotebook.Wave3.GeneralizedMockP2` & `GeneralizedMockP2Pyth`: Book p. 2 generalized
  3rd-order mock theta family `f_a(q)` (`LN_p002_pt_fa_cubic`, `LN_p002_pt_fa_pyth`,
  `LN_p002_pt_fa_sqrt3`).
* `LostNotebook.Wave3.UchimuraLambert`: Book p. 14 Uchimura divisor-generating partial-product
  identities and Book p. 47 cubic/level-5 Lambert & Legendre–Lambert identities.
* `LostNotebook.Wave3.SturmLambert` & `SturmLambertLeg1`: Book p. 48 level-5/15 Lambert series
  (`LN_p048_qs_01`, `LN_p048_qs_02`) and Book p. 53 level-7 Legendre–Lambert identities
  (`LN_p053_qs_leg1`, `LN_p053_qs_leg2`).
* `LostNotebook.Wave3.ThetaEulerian`: Book p. 34 `φ(±q^k)/φ(-q)` Eulerian series identities.
* `LostNotebook.Wave3.SlaterP24` & `SlaterP33`: Book pp. 24 & 33 Rogers–Ramanujan–Slater & Bailey
  identities.
* `LostNotebook.Wave3.Bilateral1Psi1`: Book pp. 8, 26–27 `q`-series identities, including
  Ramanujan's bilateral `${}_1\psi_1$` summation (`LN_p027_qs_1psi1`).
* `LostNotebook.Wave3.Level5Dissections`: Book p. 54 cubic dissections and Book p. 56 level-5
  theta factorizations.
* `LostNotebook.Wave3.SchlafliCore`: Book p. 55 icosahedral Rogers–Ramanujan identity and 10
  Schläfli level-5 modular equations (`n ∈ {2, 3, 4, 5}`).
* `LostNotebook.Wave3.SturmModular`: Book pp. 48, 51, 53–55 level-3/5/7/30/35 Eisenstein, cubic,
  and degree-7 Schläfli modular equations via congruence-subgroup Sturm bounds.
-/
