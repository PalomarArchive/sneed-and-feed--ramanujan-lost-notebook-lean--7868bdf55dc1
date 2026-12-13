/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP236.Bridge
public import LostNotebook.FortyIdentities.SturmP236.LowLevels
public import LostNotebook.FortyIdentities.SturmP236.HighLevels

/-!
# Book p. 236 Forty Identities via `SturmP236`

Thin umbrella module exporting the `SturmP236` modular-Sturm engine (`Bridge`) together with all
11 remaining Book p. 236 Forty Identities:
* `LowLevels`: `LN_p236_id05`, `LN_p236_id10`, `LN_p236_id11`, `LN_p236_id14`, `LN_p236_id15`,
  `LN_p236_id16`, `LN_p236_id18`, `LN_p236_id19`.
* `HighLevels`: `LN_p236_id22`, `LN_p236_id17`, `LN_p236_id21`.
-/
