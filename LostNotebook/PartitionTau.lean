/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.PartitionTau.Mod5
public import LostNotebook.PartitionTau.Mod7
public import LostNotebook.PartitionTau.Mod11
public import LostNotebook.PartitionTau.EisensteinIdentities
public import LostNotebook.PartitionTau.TauCongruences
public import LostNotebook.PartitionTau.SturmClosure

/-!
# Properties of `p(n)` and `τ(n)` (Book pp. 133–216)

Umbrella module re-exporting the complete formalization of all 61 cataloged entries from
Ramanujan's unpublished manuscript on the partition function `p(n)` and Ramanujan's `τ(n)`:
* `LostNotebook.PartitionTau.Mod5`: `5 ∣ p(5n+4)`, `25 ∣ p(25n+24)`, and Ramanujan's "most
  beautiful identity" `(4.7)` (`∑ p(5n+4) x^n = 5 f(-x^5)^5 / f(-x)^6`).
* `LostNotebook.PartitionTau.Mod7`: `7 ∣ p(7n+5)`, all four mod-49 congruences `(7.8a)`–`(7.8d)`,
  and the generating-function identity `(8.3)`.
* `LostNotebook.PartitionTau.Mod11`: `11 ∣ p(11n+6)`, Ramanujan's ODEs `(9.8a)`–`(9.8c)`
  (corrected), and formal disproof of the handwritten slip `LN_p148_eq9_8c`.
* `LostNotebook.PartitionTau.EisensteinIdentities`: analytic `E₂..E₁₄ / Δ` `q`-expansion bridges,
  `Q³ - R² = 1728 Δ`, Ramanujan ODEs, and the `Γ₀(2)` Sturm-bound theorem.
* `LostNotebook.PartitionTau.TauCongruences`: `τ(n)` congruences covering moduli
  `2, 3, 5, 7, 9, 11, 16, 23, 25, 27, 32, 120, 168, 256, 691, 1050, 176896`.
* `LostNotebook.PartitionTau.SturmClosure`: algebraic and congruence-subgroup Sturm-bound closures
  including level-7 weight-3 Eisenstein identities, mod-49 `τ(n)` congruences, and mod-13 / mod-121
  results.
-/
