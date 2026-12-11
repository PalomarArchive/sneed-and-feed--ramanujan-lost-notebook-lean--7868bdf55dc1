# Phase B Handoff Deliverable — Ramanujan's Lost Notebook in Lean 4

> **Handoff Date:** 2026-12-11
> **Repository:** `c:\Users\x\Documents\antigravity\ramanujan-lost-notebook-lean` (`origin`: `https://github.com/sneed-and-feed/ramanujan-lost-notebook-lean`, branch `main`)
> **Toolchain:** Lean `4.36.0` / Mathlib4 `v4.36.0` (`lean-toolchain`, `lakefile.toml`; `module` system with `public import` and `@[expose] public section`; `autoImplicit = false`, `relaxedAutoImplicit = false`)
> **Primary Manuscript Scan:** `c:\Users\x\Desktop\Srinivasa Ramanujan The Lost Note Book And Other Unpublished Papers 1988 New Delhi - Narosa Publishing House .pdf` (460-page scan; note space before `.pdf`; verified page offset `pdf_index = book_page + 35`).

---

## 1. Executive Summary & Current Status

Waves 1, 2, Phase C (modular refactor & Core promotion), Phase D (full 90-page Section 1 triage → 300/300 CAS entries), and Wave 3A are **complete, Gate-2-verified, and pushed** at commit `067cc49` (**209 / 282** formalizable Catalog IDs, **1,498** audited public theorems, **16 / 16** manuscript slips formally disproved).

**Phase B** was cut short by a Gemini API monthly spend cap (`429 RESOURCE_EXHAUSTED`) after landing **33 new `.lean` files (~29,200 lines, 0 `sorry`, 0 custom `axiom`, every file strictly ≤ 1,400 lines)**:
- **27 / 33 files ALREADY COMPILE CLEANLY** (up-to-date `.olean`s, 0 errors, 0 warnings, 0 `sorry`) and are committed in the first Phase B checkpoint commit. They add **+19 compiled-green Catalog IDs** (**228 / 282** formalizable) plus two complete Core/bridge engines (`Core/ModularSturm` — Gate 2 PASS; `FortyIdentities/SturmP236` bridge — green; `FortyIdentities/SturmP237` 5/6 engine modules — green; `Core/HickersonG` 3/6 core modules — green).
- **6 / 33 files are mid-edit WIP** (zero `sorry`, zero `axiom`, small localized Lean tactic/type errors remaining) and are committed in the second WIP commit along with this `HANDOFF.md`. They already contain **+4 additional tagged Catalog IDs** (`LN_p152_eq12_2`, `LN_p048_qs_01`, `LN_p048_qs_02`, `LN_p053_qs_leg2`).
- **Root umbrella files (`LostNotebook.lean`, `LostNotebook/Core.lean`, `LostNotebook/FortyIdentities.lean`, `LostNotebook/PartitionTau.lean`, `LostNotebook/MockTheta.lean`, `LostNotebook/Wave3.lean`) were intentionally NOT edited yet**, so default `lake build` continues to pass 100% cleanly on `main`.

### Coverage Snapshot (300 Total Entries = 282 Formalizable + 18 `TIER3_ISOLATED`)

| Catalog File | Total | Tier 3 | Formalizable | Wave 1–3A (`067cc49`) | + Phase B Green | + Phase B WIP | Remaining Unwritten |
|---|---:|---:|---:|---:|---:|---:|---:|
| `forty_identities.json` | 42 | 0 | 42 | 21 | +0 *(engines built)* | +0 | **21** |
| `partition_tau.json` | 61 | 0 | 61 | 49 | **+8** (`57/61`) | **+1** (`58/61`) | **3** |
| `mock_theta.json` | 52 | 4 | 48 | 25 | +0 *(3/6 core built)* | +0 | **23** |
| `q_continued_fractions.json` | 45 | 3 | 42 | **42 / 42 (100%)** | — | — | **0** |
| `lost_notebook_partial_theta.json` | 30 | 0 | 30 | 27 | **+3 (`30/30 = 100%`)** | — | **0** |
| `lost_notebook_qseries_lambert.json` | 29 | 0 | 29 | 25 | +0 | **+3** (`28/29`) | **1** |
| `lost_notebook_modular_eqs.json` | 41 | 11 | 30 | 20 | **+8** (`28/30`) | +0 | **2** |
| **Total** | **300** | **18** | **282** | **209 / 282** | **+19 → 228 / 282** | **+4 → 232 / 282** | **50** |

---

## 2. Hard Invariants & Verification Gates (MUST Preserve)

1. **Gate 1 (CAS Gate):** `python tools/cas_gate.py --all --order 50 --strict` (300/300 entries: 266 `CAS_PASS`, 16 `RAMANUJAN_SLIP` with 16/16 corrected forms `CAS_PASS`, 18 `TIER3_ISOLATED`, 0 `OCR_RETRY`).
2. **Gate 2 (Lean Audit Gate):** `python tools/audit_lean.py --strict --report-name <name>` enforces:
   - **Zero forbidden tokens:** no `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, or `native_decide`. Kernel `decide` is allowed and encouraged for fast truncated `ℤ`-series checks.
   - **Catalog ID traceability:** `/-- Catalog ID: LN_... -/` docstrings MUST be attached **strictly to proved `theorem`/`lemma` declarations** (never on `def *_statement : Prop`) and must match IDs in `catalog/pages/*.json` verbatim.
   - **Axioms:** `#print axioms` on every public theorem strictly within `{propext, Classical.choice, Quot.sound}`.
   - **Clean diagnostics:** 0 errors, 0 warnings, 0 `Try this: ring_nf` hints.
3. **Hard File-Size Cap:** Keep every `.lean` file **strictly ≤ 1,400 lines** (split cleanly behind thin `module` + `public import` umbrellas). Larger files cause 3+ min compiles and RAM spikes in Lean 4.36.
4. **Cache & Namespace Hygiene:**
   - Do **NOT** modify `LostNotebook/Core.lean` or Wave 1 Core (`Core/QPochhammer`, `RamanujanTheta`, `RogersRamanujan`, `PartitionTau`) — add new Core umbrellas to root `LostNotebook.lean`.
   - Keep every new track in its own fresh sub-namespace (`LostNotebook.Core.ModularSturm`, `LostNotebook.Core.HickersonG`, `LostNotebook.FortyIdentities.SturmP236`, etc.) so root umbrella re-exports have zero name collisions.
5. **Lean 4.36 Interactive Workflow:** Use `lean-lsp` MCP tools interactively (`lean_goal`, `lean_diagnostic_messages`, `lean_loogle`, `lean_multi_attempt`) and targeted `lake build <Module>` for checkpoints; reserve full `lake build` for integration/final checks.
6. **Never attempt ad-hoc elementary workarounds for the 18 `TIER3_ISOLATED` analytic entries** (asymptotics, elliptic integrals, Mordell integrals, singular-modulus zeros). Keep them isolated.

---

## 3. Inventory of Phase B Files Committed on Disk

### A. Compiled-Green Modules (27 Files — Commit 1)

#### 1. `LostNotebook/Core/ModularSturm` — **GATE 2 PASS** (247 audited theorems, 0 warnings)
- `LostNotebook/Core/ModularSturm/SturmBound.lean` (1,144L): `dedekindPsi` (with pre-evaluated lemmas for `N ∈ {1..15, 21, 25, 26, 31, 34, 35, 36, 44, 46, 54, 66, 94}`), `index_gamma0`, `eq_zero_of_subgroup_sturm`, `eq_zero_of_gamma0_sturm`, `eq_zero_of_gamma0_char_sturm` (sharp bound $\lfloor k\psi(N)/12 \rfloor$ for any finite-order Nebentypus character $\chi$ with $\chi(T)=1$), `restrictGamma0`, `scaleLevel`, `powerSeries_eq_of_gamma0_sturm`.
- `LostNotebook/Core/ModularSturm/EtaQuotients.lean` (1,399L): `etaSq_slash_SL2Z`, `etaQuotient`, `etaQuotient_cusp_bdd` (Ligozat cusp holomorphy for all even/odd integer exponents), `etaQuotientMF` (Newman even-exponent modular form), `etaQuotient_char_of_newman` (general even/odd quadratic character), `etaFormalProd`, `qExpansion_etaQuotient_eq_eulerProd`.
- `LostNotebook/Core/ModularSturm/LambertModular.lean` (316L): `eisenstein2SubScale` ($E_2(\tau)-d E_2(d\tau)$), `eisenstein4Level`, `eisenstein6Level`, `discriminantLevel` + exact `qExpansion_*` bridges.
- `LostNotebook/Core/ModularSturm.lean` (29L): umbrella.
- **Next step:** Add `public import LostNotebook.Core.ModularSturm` to `LostNotebook.lean` during integration.

#### 2. Book p. 2 Generalized Mock Theta $f_a(q)$ — **GATE 2 PASS** (501 audited theorems, **30/30** `partial_theta`)
- `LostNotebook/Wave3/GeneralizedMockP2.lean` (784L): `fa_cubic_general` ($a^2 + ab + b^2 = 3$), **`LN_p002_pt_fa_cubic`**.
- `LostNotebook/Wave3/GeneralizedMockP2PythEngine.lean` (1,398L): formal Laurent/bilateral shift engine over `GaussInt`.
- `LostNotebook/Wave3/GeneralizedMockP2Pyth.lean` (1,176L): `fa_pyth_general` ($a^2 + b^2 = 4$), **`LN_p002_pt_fa_pyth`**, **`LN_p002_pt_fa_sqrt3`**.
- **Next step:** Wire into `LostNotebook/Wave3.lean` during integration.

#### 3. Wave 3B Modular Equations (Level 5/7/35) — **BUILT GREEN, READY FOR GATE 2** (+8 IDs → `28/30`)
- `LostNotebook/Wave3/SturmModular/ZTrunc.lean` (233L): fast kernel-decidable truncated `ℤ`-series arithmetic (`ZTrunc`, `MatchesUpTo`).
- `LostNotebook/Wave3/SturmModular/CotangentEngine.lean` (1,042L): formal cotangent / Lambert engine (`geomC`, `ellS`, `ellM`, `ellD`, `ellE`, `eisensteinP_eq_one_sub_24_ellE`, `coeff_lambertProg_diag`).
- `LostNotebook/Wave3/SturmModular/EisensteinLevel57.lean` (1,294L): **`LN_p051_mod_Qcomb`**, **`LN_p051_mod_R1`**, **`LN_p051_mod_R5`**, **`LN_p053_mod_Q1`**, **`LN_p053_mod_Q7`**, **`LN_p054_mod_lvl3`**.
- `LostNotebook/Wave3/SturmModular/Level35Schlafli.lean` (851L): **`LN_p055_mod_b4_n7`**, **`LN_p055_mod_b1_n7`** (weight-8 `Fe² - Fo²` trivial-character trick on $\Gamma_0(35)$, Sturm bound 32).
- **Next step:** Run Gate 2 audit on these 4 files, finish the remaining 2 cubic modular eqs (`LN_p048_mod_cub1`, `LN_p048_mod_cub2`, planned for `SturmModular/Level30Cubic.lean` or `CubicModP48.lean`), and add thin umbrella `LostNotebook/Wave3/SturmModular.lean`.

#### 4. Section 3 Partition & $\tau$ Closure (8 / 12 Done) — **BUILT GREEN, READY FOR GATE 2** (+8 IDs → `57/61`)
- `LostNotebook/PartitionTau/SturmClosure/AlgebraicClosures.lean` (1,280L): **`LN_p138_eq3_6`**, **`LN_p139_eq4_5`**, **`LN_p139_eq4_6`**, **`LN_p151_eq11_1`**, **`LN_p151_eq11_4`**, **`LN_p151_eq11_5`**.
- `LostNotebook/PartitionTau/SturmClosure/Mod13And121.lean` (1,325L): **`LN_p155_eq14_1`** ($p(13n+6) \bmod 13$ via weight-72/Hecke), **`LN_p166_eq18_8`** ($p(121n+116) \equiv 0 \pmod{121}$ via level-1 weight-60 Hecke $T_{11}(\Delta^5)$ + Sturm bound 5).

#### 5. Book p. 236 Forty Identities Engine (`SturmP236`) — **ALL 6 ENGINE FILES BUILT GREEN**
- `LostNotebook/FortyIdentities/SturmP236/PolyCheck.lean` (471L): truncated `ℤ`-series checker for `rogersG`, `rogersH`, `eulerProd`, `formalU`, `formalV` up to $q^{65}$.
- `LostNotebook/FortyIdentities/SturmP236/SL2Mod5Rep.lean` (379L): exact `Q5` ($\mathbb{Q}(\zeta_5)$) 2×2 representation `rrRep5` of $SL_2(\mathbb{Z})$ factoring through $SL_2(\mathbb{Z}/5\mathbb{Z})$.
- `LostNotebook/FortyIdentities/SturmP236/RRVector.lean` (809L): analytic vector-valued modular transformation `rrGH_slash_SL2Z` for $(G, H)$ via Mathlib's `jacobiTheta₂_functional_equation`.
- `LostNotebook/FortyIdentities/SturmP236/RRCusp.lean` (914L): cusp boundedness `isBoundedAtImInfty_rrU_eta_slash` & `isBoundedAtImInfty_rrV_eta_slash`.
- `LostNotebook/FortyIdentities/SturmP236/QExpBridge.lean` (988L): `qExpansion_rrU_eta`, `qExpansion_rrV_eta`.
- `LostNotebook/FortyIdentities/SturmP236/Bridge.lean` (591L): exports `powerSeries_sum_eq_zero_of_rr_sturm_trunc` — ready for instant proof of all 11 p. 236 identities!

#### 6. Book p. 237 Forty Identities Engine (`SturmP237`) — **5 / 6 ENGINE FILES BUILT GREEN**
- `LostNotebook/FortyIdentities/SturmP237/RepZ5.lean` (611L): `Z5` cyclotomic ring + `rho5` representation of $SL_2(\mathbb{Z}/5\mathbb{Z})$.
- `LostNotebook/FortyIdentities/SturmP237/RRTheta.lean` (825L): analytic `rrVec_slash_SL2Z`.
- `LostNotebook/FortyIdentities/SturmP237/RRForms.lean` (736L): `rrA`, `rrB`, `rrA07` and `rrA5_slash_bdd`, `rrB5_slash_bdd`, `rrA07_5_slash_bdd`.
- `LostNotebook/FortyIdentities/SturmP237/RRQExp.lean` (1,022L): `qExpansion` + shift-by-1/2 (`shiftHalfH`, `etaSq_add_half`) + `rrMono5_*_slash_bdd`.
- `LostNotebook/FortyIdentities/SturmP237/TruncCheck.lean` (547L): fast kernel `Matches` checker up to $B = 96$ (precompute `matches_rogersG 96` / `matches_rogersH 96` once and restrict).

#### 7. Hickerson `g(x, q)` Core (`Core/HickersonG`) — **3 / 6 CORE FILES BUILT GREEN**
- `LostNotebook/Core/HickersonG/LaurentSum.lean` (703L): `LSQ`, `IsSummableLS`, `lsSum`, `toLSQ_psBilateralSum`, `quad_exp_ge_linear`.
- `LostNotebook/Core/HickersonG/ThetaJ.lean` (1,296L): `jTheta`, `schroeter_identity`, `schroeter_det`, `theta_deg2_evalZ_eq_basis`, `weierstrass_three_term`.
- `LostNotebook/Core/HickersonG/AppellLerchM.lean` (1,364L): `invOneSub`, `kroneckerSum`, `kronecker_appell`.

---

### B. WIP Modules (6 Files — Commit 2, 0 `sorry` / 0 `axiom`, Minor Type-Check Fixes Remaining)

1. **`LostNotebook/Wave3/SturmLambert.lean`** (1,156L)
   - Contains `LN_p048_qs_01`, `LN_p048_qs_02`, `LN_p053_qs_leg2`.
   - Status: Bottom & top lemmas (`hqF`, `hqSub`, `six_mul_leg7_theta_sq`) already type-check; minor middle-section tactic fixes remain, then add the 1 remaining Lambert ID **`LN_p053_qs_leg1`** (brings `lost_notebook_qseries_lambert.json` to **29/29 = 100%**).
2. **`LostNotebook/PartitionTau/SturmClosure/WeightThreeEisenstein.lean`** (929L)
   - Contains **`LN_p152_eq12_2`** plus infrastructure for weight-3 Eisenstein series (`E3Type1`, `E3Type2`, `E3Norm_sq_modularForm`).
   - Status: ~13 minor errors cascading from a metavariable issue in `E3Norm_sq_modularForm` (around line 635, which caused a downstream timeout at line 801). Fixing line 635 clears the file.
   - Next: prove **`LN_p145_eq8_1`**, **`LN_p145_eq8_2`**, and **`LN_p146_eq8_6`** (mod-49 $\tau(n)$ congruence in `Mod49Tau.lean`) → brings `partition_tau.json` to **61/61 = 100%**.
3. **`LostNotebook/FortyIdentities/SturmP237/RRMonomials.lean`** (1,211L)
   - Status: 13 localized errors at lines 267, 295 (`rw` pattern mismatch), 653, 830 (dependent function type in `List.map`), 914–915.
   - Next: fix those 13 lines, then instantiate `BatchA.lean` (`LN_p237_id07, id09, id10, id11, id12`) and `BatchB.lean` (`LN_p237_id13, id15, id16, id17, id19`) + umbrella `SturmP237.lean` (10/10 IDs).
   - *(Note: `SturmP236` and `SturmP237` both built independent `SL₂(ℤ/5ℤ)` RR modular engines; in a later polish pass they can optionally share one engine, or stay separate.)*
4. **`LostNotebook/Core/HickersonG/AppellChangeZ.lean`** (1,010L)
   - Proves `jTheta_mul_appellM_eq_basis_strip`, `jTheta_mul_appellM_eq_basis`, and `appellM_change_z` (Hickerson's change-of-$z$ theorem for Appell–Lerch sums — also directly unlocks the 6th-order mock theta relations!).
   - Status: Mid-edit fixing indentation drift (lines 45–361) and `hconv` (`by_cases h1 : 0 ≤ r'`).
5. **`LostNotebook/Core/HickersonG/AppellFamily.lean`** (744L)
   - Defines `appellM`, `cH`, `tailJ`; awaits `AppellChangeZ.lean` compiling.
6. **`LostNotebook/Core/HickersonG/UniversalG.lean`** (1,032L)
   - Defines Hickerson's `universalG` ($g(x,q)$), proves `Psi5_eq_universalG`, `expand_universalG`, `toLSQ_eulerProdPow_mul_universalG_dissect3`, `toLSQ_Phi5_expand2`, `toLSQ_Psi5_expand2`; awaits `AppellFamily.lean` compiling.

---

## 4. Exact Roadmap to Finish Phase B + Wave 3 Golfing

### Step 1 — Close the 3 Quick Sturm Tracks (Low Effort, High Yield: +27 IDs → 255 / 282)
1. **Wave 3B (`SturmLambert` + `SturmModular`):**
   - Fix `LostNotebook/Wave3/SturmLambert.lean` and add **`LN_p053_qs_leg1`** → **29/29** `qseries_lambert`.
   - Prove **`LN_p048_mod_cub1`** and **`LN_p048_mod_cub2`** in `LostNotebook/Wave3/SturmModular/CubicModP48.lean` (≤ 1,400L) + umbrella `SturmModular.lean` → **30/30** `modular_eqs`.
2. **Partition & $\tau$ (`PartitionTau/SturmClosure`):**
   - Fix line 635 in `WeightThreeEisenstein.lean` (`LN_p152_eq12_2`).
   - Add **`LN_p145_eq8_1`**, **`LN_p145_eq8_2`**, and **`LN_p146_eq8_6`** (`Mod49Tau.lean`) + umbrella `SturmClosure.lean` → **61/61** `partition_tau`.
3. **Forty Identities (`SturmP236` + `SturmP237`):**
   - `SturmP236` engine is **already 100% green!** Write `LowLevels.lean` (7 IDs) and `HighLevels.lean` (4 IDs) + umbrella `SturmP236.lean` for all **11 p. 236 IDs**: `LN_p236_id05, id10, id11, id14, id15, id16, id17, id18, id19, id21, id22`.
   - Fix the 13 errors in `SturmP237/RRMonomials.lean`, then write `BatchA.lean` + `BatchB.lean` + umbrella `SturmP237.lean` for all **10 p. 237 IDs**: `LN_p237_id07, id09, id10, id11, id12, id13, id15, id16, id17, id19` → **42/42** `forty_identities`.

### Step 2 — Finish Hickerson `g(x, q)` & Close All Remaining 23 Mock Theta IDs (→ 282 / 282 = 100%!)
1. **All 10/10 Fifth-Order Mock Theta Conjectures (`LN_p019_mtc_01`..`LN_p020_mtc_10`):**
   - Fix `Core/HickersonG/{AppellChangeZ,AppellFamily,UniversalG}.lean`, add Hickerson Thm 1.1 / 1.4 (`HickersonDissect.lean` + umbrella `Core/HickersonG.lean`).
   - In `LostNotebook/MockTheta/FifthOrderConjectures/HickersonProof.lean`, prove `MTC05` (`LN_p019_mtc_05`) and `MTC06` (`LN_p019_mtc_06`), then immediately deduce all 10 MTCs via the **already-proved** `andrews_garvan_group0_equiv` and `andrews_garvan_group1_equiv` in `FifthOrderConjectures/Equivalences.lean`!
2. **8 Remaining Sixth-Order Mock Theta IDs (`LN_p013_mt6_01..06`, `LN_p017_mt6_01`, `LN_p006_mt6_01`):**
   - Create `LostNotebook/MockTheta/SixthOrder/Relations.lean` (split if > 1,400L).
   - **Verified strategy (discovered by `prover-b-mt6`):** `Core/HickersonG/AppellChangeZ.lean` (`appellM_change_z`) + `Core/ModularSturm` + existing `SixthOrder/Infra.lean` (`eulerProd_mul_gamma6`) directly proves the 3-term Appell–Lerch decomposition $\gamma_6(q) = m(q, q^3, \omega) + m(q, q^3, \omega^2) + m(q, q^3, \omega q)$ in $\mathbb{Q}(\omega)$ and reduces all 8 sixth-order relations to `appellM_change_z` + theta/Sturm identities!
3. **5 Remaining Tenth-Order Mock Theta IDs (`LN_p009_mt10_01, 02, 04, 05, 06` + corrected `_03`):**
   - Create `LostNotebook/MockTheta/TenthOrder/Identities.lean` (split if > 1,400L) using `Core/HickersonG` (Choi 1999/2000 Appell–Lerch reductions to $g(x, q)$) + existing `Core/HeckeReduction` Bailey pairs.

### Step 3 — Phase B Integration & Full Gate 2 Audit
- Wire `Core.ModularSturm` and `Core.HickersonG` into `LostNotebook.lean`.
- Wire `SturmP236`/`SturmP237` into `FortyIdentities.lean`, `SturmClosure` into `PartitionTau.lean`, `HickersonProof`/`SixthOrder.Relations`/`TenthOrder.Identities` into `MockTheta.lean`, and `GeneralizedMockP2*`/`SturmLambert`/`SturmModular` into `Wave3.lean`.
- Run:
  ```bash
  lake build
  python tools/cas_gate.py --all --order 50 --strict
  python tools/audit_lean.py --strict --report-name phase_b_final_gate2
  ```

### Step 4 — Wave 3 Golfing Pass (Explicitly Requested by User After Phase B)
- Golf `LostNotebook/Wave3/**`:
  - Deduplicate repeated helpers against `Core/{BilateralTheta,HeineBailey,LowCoeff,ModularSturm}` (for example, `SturmModular/EisensteinLevel57.lean` has a local copy of `ZTrunc` duplicating `SturmModular/ZTrunc.lean`).
  - Shorten verbose tactic blocks using `lean-lsp` `lean_multi_attempt`.
  - Preserve 100% of public theorem signatures and `Catalog ID:` tags, keep every file ≤ 1,400 lines, 0 warnings, 0 `Try this: ring_nf` hints.
- Re-run full `lake build` + `audit_lean.py --strict`, update `README.md`, commit, and push to `origin main`.

---

## 5. Exact List of 50 Still-Untagged Formalizable Catalog IDs

- **`forty_identities.json` (21):** `LN_p236_id05`, `LN_p236_id10`, `LN_p236_id11`, `LN_p236_id14`, `LN_p236_id15`, `LN_p236_id16`, `LN_p236_id17`, `LN_p236_id18`, `LN_p236_id19`, `LN_p236_id21`, `LN_p236_id22`, `LN_p237_id07`, `LN_p237_id09`, `LN_p237_id10`, `LN_p237_id11`, `LN_p237_id12`, `LN_p237_id13`, `LN_p237_id15`, `LN_p237_id16`, `LN_p237_id17`, `LN_p237_id19`
- **`partition_tau.json` (3):** `LN_p145_eq8_1`, `LN_p145_eq8_2`, `LN_p146_eq8_6` *(plus `LN_p152_eq12_2` in WIP `WeightThreeEisenstein.lean`)*
- **`lost_notebook_qseries_lambert.json` (1):** `LN_p053_qs_leg1` *(plus `LN_p048_qs_01`, `LN_p048_qs_02`, `LN_p053_qs_leg2` in WIP `SturmLambert.lean`)*
- **`lost_notebook_modular_eqs.json` (2):** `LN_p048_mod_cub1`, `LN_p048_mod_cub2`
- **`mock_theta.json` (23):**
  - 10 MTCs: `LN_p019_mtc_01`..`LN_p019_mtc_06`, `LN_p020_mtc_07`..`LN_p020_mtc_10`
  - 8 sixth-order: `LN_p013_mt6_01`..`LN_p013_mt6_06`, `LN_p017_mt6_01`, `LN_p006_mt6_01`
  - 5 tenth-order: `LN_p009_mt10_01`, `LN_p009_mt10_02`, `LN_p009_mt10_04`, `LN_p009_mt10_05`, `LN_p009_mt10_06`
