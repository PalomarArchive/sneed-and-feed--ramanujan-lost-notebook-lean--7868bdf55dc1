/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm.SturmBound
public import LostNotebook.Core.ModularSturm.EtaQuotients
public import LostNotebook.Core.ModularSturm.LambertModular

/-!
# Congruence-Subgroup Modular Form, Sturm-Bound & Dedekind `η`-Quotient Engine

Thin umbrella module re-exporting the Phase B Track B2 core engine:

* `LostNotebook.Core.ModularSturm.SturmBound`: computable/exact Dedekind `ψ(N)` index formula
  `(CongruenceSubgroup.Gamma0 N).index = dedekindPsi N`, general subgroup & `Γ₀(N)` Sturm bounds
  (`eq_zero_of_subgroup_sturm`, `eq_zero_of_gamma0_sturm`, `eq_zero_of_gamma0_char_sturm`),
  level-raising `scaleLevel` / `scaleLevelSL2`, restriction `restrictGamma0` / `restrictFromSL2`,
  and formal `PowerSeries` transfer wrappers.
* `LostNotebook.Core.ModularSturm.EtaQuotients`: exact `SL(2, ℤ)` character of `η^2`,
  general Dedekind `η`-quotient `etaQuotient N r`, Ligozat cusp holomorphy theorem
  `etaQuotient_cusp_bdd`, Newman modularity theorem `etaQuotient_even_slash_gamma0` /
  `etaQuotientMF` / `etaQuotient_char_of_newman`, and analytic-to-formal `q`-expansion bridge
  `qExpansion_etaQuotient_eq_eulerProd`.
* `LostNotebook.Core.ModularSturm.LambertModular`: weight-2 `Γ₀(d)` Eisenstein–Lambert form
  `eisenstein2SubScale d` (`E₂(τ) - d E₂(d τ)`) and scaled `E₄`, `E₆`, `Δ` on `Γ₀(N)` with
  exact `q`-expansion bridges to `eisensteinP`, `eisensteinQ`, `eisensteinR`, `tauGenFun`.
-/
