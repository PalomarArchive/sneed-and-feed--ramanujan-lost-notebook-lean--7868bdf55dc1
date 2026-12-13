/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP237.RepZ5
public import LostNotebook.FortyIdentities.SturmP237.RRTheta
public import LostNotebook.FortyIdentities.SturmP237.RRForms
public import LostNotebook.FortyIdentities.SturmP237.RRQExp
public import LostNotebook.FortyIdentities.SturmP237.TruncCheck
public import LostNotebook.FortyIdentities.SturmP237.RRMonomials
public import LostNotebook.FortyIdentities.SturmP237.BatchA
public import LostNotebook.FortyIdentities.SturmP237.BatchB

/-!
# Book p. 237 Rogers–Ramanujan Identities via Modular Sturm Bounds (`SturmP237`)

Thin umbrella re-exporting the `SturmP237` modular-Sturm engine and all 10 remaining
Book p. 237 Rogers–Ramanujan identities (closing `forty_identities.json` to 42/42 = 100%):
* `RepZ5`, `RRTheta`, `RRForms`, `RRQExp`, `TruncCheck`, `RRMonomials`: level-`N` Rogers–Ramanujan
  `A`/`B` and half-shift modular-form engine with exact `ℤ⟦X⟧` `q`-expansions and kernel-checked
  truncated series verification.
* `BatchA`: `LN_p237_id07`, `LN_p237_id09`, `LN_p237_id10`, `LN_p237_id11`, `LN_p237_id12`.
* `BatchB`: `LN_p237_id13`, `LN_p237_id15`, `LN_p237_id16`, `LN_p237_id17`, `LN_p237_id19`.
-/
