/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Wave3.SturmModular.ZTrunc
public import LostNotebook.Wave3.SturmModular.CotangentEngine
public import LostNotebook.Wave3.SturmModular.EisensteinLevel57
public import LostNotebook.Wave3.SturmModular.Level35Schlafli
public import LostNotebook.Wave3.SturmModular.CubicModP48

/-!
# Wave 3 Modular-Sturm Submodule Umbrella

Re-exports all five `Wave3/SturmModular` submodules:
* `ZTrunc` — kernel-computable truncated `ℤ⟦X⟧` evaluation engine
* `CotangentEngine` — symmetric bilateral cotangent & cyclic Lambert square engine
* `EisensteinLevel57` — Book pp. 51, 53, 54 level-5/7/3 Eisenstein & cubic `η`-quotient identities
* `Level35Schlafli` — Book p. 55 level-35 Schläfli modular equations
* `CubicModP48` — Book p. 48 level-30 cubic theta identities (`LN_p048_mod_cub1`, `LN_p048_mod_cub2`)
-/
