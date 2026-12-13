# Ramanujan's Lost Notebook in Lean 4

A machine-checked Lean 4 formalization of **282 / 282 (100%)** of the formalizable algebraic, combinatorial, $q$-series, continued-fraction, mock-theta, partition, and modular-form identities cataloged from Srinivasa Ramanujan's *The Lost Notebook and Other Unpublished Papers* (Narosa Publishing House, 1988), built in **Lean 4.36.0** with **Mathlib4 `v4.36.0`**.

Every cataloged identity is transcribed directly from manuscript page images, independently checked by a symbolic formal Puiseux/Laurent series engine (**Gate 1**), and formally verified by the Lean 4 kernel with zero `sorry`, zero custom axioms, zero `native_decide`, zero compiler warnings, and complete `#print axioms` certification (**Gate 2**). All **16 / 16** genuine copying and mathematical slips in Ramanujan's manuscripts are formally disproved in Lean 4 by exact power-series coefficient discrepancies, and **13 / 16** are additionally proved in their corrected forms in Lean 4 (all **16 / 16** corrected forms pass Gate 1).

---

## Verification Summary

| Metric | Verified Result |
| :--- | :--- |
| Total cataloged manuscript entries (`catalog/pages/*.json`) | 300 across 7 catalogs (266 `CAS_PASS`, 16 `RAMANUJAN_SLIP`, 18 `TIER3_ISOLATED`) |
| Formalizable entries verified in Lean 4 | 282 / 282 (100%) — 423 `Catalog ID:` tags, 0 violations |
| Manuscript slips formally disproved in Lean 4 | 16 / 16 (100% disproved; 13 / 16 also proved in corrected form in Lean 4; 16 / 16 corrected forms `CAS_PASS`) |
| Analytic boundary entries explicitly isolated | 18 (radial limits, singular moduli, elliptic integrals, Mordell integrals, Euler products) |
| Lean 4 library size | 190 `.lean` modules (100% reachable from `LostNotebook.lean`, 0 orphans), 135,068 lines |
| Public theorems audited via `#print axioms` | 3,229 across 190 modules (22,438 constants checked, 0 violations) |
| Axiom footprint | Strictly `{propext, Classical.choice, Quot.sound}` |
| Build & audit defects (errors / warnings / `Try this:` / `sorry` / custom axioms / `native_decide`) | 0 / 0 / 0 / 0 / 0 / 0 |

---

## Domain Coverage

| Mathematical Domain | Catalog File | Total | Isolated | Formalizable | Lean Verified | Slips Disproved |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| Forty Identities for $G(q)$ and $H(q)$ (pp. 236–237) | `forty_identities.json` | 42 | 0 | 42 | 42 / 42 | 3 / 3 |
| Partition Function $p(n)$ and Ramanujan $\tau(n)$ (pp. 133–216) | `partition_tau.json` | 61 | 0 | 61 | 61 / 61 | 1 / 1 |
| Mock Theta Functions: Orders 3, 5, 6, 10 (Last Letter & Lost Notebook) | `mock_theta.json` | 52 | 4 | 48 | 48 / 48 | 3 / 3 |
| $q$-Continued Fractions (Rogers–Ramanujan, Cubic, Göllnitz–Gordon) | `q_continued_fractions.json` | 45 | 3 | 42 | 42 / 42 | 6 / 6 |
| Partial and False Theta Functions (pp. 2–41) | `lost_notebook_partial_theta.json` | 30 | 0 | 30 | 30 / 30 | 3 / 3 |
| $q$-Series and Lambert Series (pp. 8–53) | `lost_notebook_qseries_lambert.json` | 29 | 0 | 29 | 29 / 29 | 0 / 0 |
| Modular Equations and Dissections (pp. 48–56) | `lost_notebook_modular_eqs.json` | 41 | 11 | 30 | 30 / 30 | 0 / 0 |
| Total | 7 catalogs | 300 | 18 | 282 | 282 / 282 | 16 / 16 |

---

## Formally Disproved Manuscript Slips (16 / 16)

Every `RAMANUJAN_SLIP` entry in the 300-entry catalog is formally refuted in Lean 4 by an exact, kernel-checked power-series coefficient discrepancy (using algebraic coefficient calculus without `native_decide`). Thirteen of the sixteen corrected identities are also formally proved in Lean 4; the remaining three Book p. 237 corrected forms are verified symbolically to high order in Gate 1.

| # | Catalog ID | Book Page | Manuscript Slip & Exact Discrepancy | Corrected Form in Lean 4 | Lean Module |
| ---: | :--- | :--- | :--- | :--- | :--- |
| 1 | `LN_p237_id08` | p. 237 | Omitted minus sign between RHS fractions; discrepancy `-4` at $q^3$ (and juxtaposition fails at $q^0$) | Gate 1 `CAS_PASS` | `FortyIdentities/SlipsAndCorrected.lean` |
| 2 | `LN_p237_id14` | p. 237 | Copying typos $G(x^{19})G(x^4)$ for $G(x^{19})H(x^4)$ and $\chi(-x^4)$ for $\chi(-x^2)$; discrepancy `-1` at $q^2$ (partial fix fails at $q^4$) | Gate 1 `CAS_PASS` | `FortyIdentities/SlipsAndCorrected.lean` |
| 3 | `LN_p237_id18` | p. 237 | Copying typo $H(-x^{19})$ for $H(x^{19})$; vanishes through $q^{60}$ with first exact discrepancy `+2` at $q^{61}$ | Gate 1 `CAS_PASS` | `FortyIdentities/SlipsAndCorrected.lean` |
| 4 | `LN_p148_eq9_8c` | p. 148 | Handwritten exponent omission $x\,dR/dx \neq (PR - Q)/2$; discrepancy `-120` at $q^1$ | Proved: $x\,dR/dx = (PR - Q^2)/2$ | `PartitionTau/Mod11.lean` |
| 5 | `LN_p131_mt5_02_slip` | p. 131 | Last Letter Group 0 sign slip $f_0(q) + 2F_0(q^2) - 2 \neq \phi(-q)G(q)$; discrepancy `+2` at $q^1$ | Proved (`LN_p131_mt5_02_corrected`) | `MockTheta/FifthOrder/Slips.lean` |
| 6 | `LN_p131_mt5_03_slip` | p. 131 | Last Letter Group 0 companion slip $\phi_0(-q^2) + \psi_0(q) \neq \phi(-q)G(q)$; discrepancy `+2` at $q^1$ | Proved (`LN_p131_mt5_03_corrected`) | `MockTheta/FifthOrder/Slips.lean` |
| 7 | `LN_p009_mt10_03_slip` | p. 9 | Tenth-order identity (3) sign slip (`+` written for `-` before the $\omega$-difference of $\chi_{10}$); discrepancy `-2` at $q^1$ | Proved (`LN_p009_mt10_03_corrected`) | `MockTheta/TenthOrder/SlipDisproof.lean`, `Identities/Theta34.lean` |
| 8 | `LN_p364_eq7a` | p. 364 | Rogers–Ramanujan CF eq. (7a) denominator slip $f(-x)$ for $f(-x^5)$; discrepancy `-1` at $q^{4/5}$ | Proved (`LN_p364_eq7a_corrected`) | `ContinuedFractions/RogersRamanujanCF/Core.lean` |
| 9 | `LN_p050_dissect2_u1` | p. 50 | Odd 2-dissection $u$-series sign slip (`+1` for `-1` in numerator); discrepancy `-2` at $q^0$ | Proved (`LN_p050_dissect2_u1_corrected`) | `ContinuedFractions/RogersRamanujanCF/Dissections.lean` |
| 10 | `LN_p050_dissect2_v1` | p. 50 | Odd 2-dissection $v$-series sign slip (`-1` for `+1` in numerator); discrepancy `+2` at $q^0$ | Proved (`LN_p050_dissect2_v1_corrected`) | `ContinuedFractions/RogersRamanujanCF/Dissections.lean` |
| 11 | `LN_p057_rec_slip` | p. 57 | Finite CF recurrence slip $P_{n-2}(ax) \text{ for } P_{n-2}(a)$; discrepancy `+1` at $q^5$ for $n = 4, a = 1$ | Proved (`LN_p057_rec_slip_corrected`) | `ContinuedFractions/RogersRamanujanCF/Finite.lean` |
| 12 | `LN_p366_eq15b1` | p. 366 | Cubic CF eq. (15b1) denominator slip $\psi(q^3)$ for $\psi(q^9)$ under $x \mapsto q^3$; discrepancy `+1` at $q^2$ | Proved (`LN_p366_eq15b1`) | `ContinuedFractions/CubicCF/Modular.lean` |
| 13 | `LN_p366_eq15c1` | p. 366 | Cubic CF eq. (15c1) denominator slip $\phi(-q^3)$ for $\phi(-q^9)$ under $x \mapsto q^3$; discrepancy `+2` at $q^3$ | Proved (`LN_p366_eq15c1`) | `ContinuedFractions/CubicCF/Modular.lean` |
| 14 | `LN_p038_pt_dissect_slip` | p. 38 | Partial theta 3-dissection parameter-cubing slip $\psi(x^9) \text{ for } \psi_{a^3}(x^9)$; exact $[x^3]$ discrepancy $a^4 - a^2$ (`-3/16` at $a = 1/2$) | Proved for general $a$ (`LN_p038_pt_dissect_corrected`) | `Wave3/PartialThetaMod3.lean` |
| 15 | `LN_p038_pt_mod3_1_slip` | p. 38 | Mod-3 partial theta identity (1) inheriting $\psi(x^9) \text{ for } \psi_{a^3}(x^9)$; exact $[x^{10}]$ discrepancy $3(a^2 - a^4)$ (`+9/32` at $a = 1/2$) | Proved for general $a$ (`LN_p038_pt_mod3_1_corrected`) | `Wave3/PartialThetaMod3.lean` |
| 16 | `LN_p038_pt_mod3_2_slip` | p. 38 | Mod-3 partial theta identity (2) inheriting $\psi(x^9) \text{ for } \psi_{a^3}(x^9)$; exact $[x^{10}]$ discrepancy $-3(a^2 - a^4)$ (`-9/32` at $a = 1/2$) | Proved for general $a$ (`LN_p038_pt_mod3_2_corrected`) | `Wave3/PartialThetaMod3.lean` |

---

## Architecture & Formal Engines

The root umbrella `LostNotebook.lean` exports nine reusable formal engines under `LostNotebook/Core/` alongside five thematic libraries covering all 282 formalizable catalog entries. All modules use Lean 4.36's `module` system (`public import`, `@[expose] public section`) with `autoImplicit = false` and `relaxedAutoImplicit = false`.

### Core Formal Engines (`LostNotebook/Core/**`, 27 modules, 25,306 lines)

- **`LostNotebook.Core`** (`QPochhammer`, `RamanujanTheta`, `RogersRamanujan`, `PartitionTau`): finite and formal infinite $q$-Pochhammer symbols, Euler's pentagonal number theorem and Dedekind $\eta$ bridges, Jacobi's triple product and cube identity, algebraic proofs of both Rogers–Ramanujan identities over any commutative ring `R`, partition generating functions linked to `Nat.Partition`, Ramanujan's $\tau(n)$ and discriminant $\Delta$, formal Eisenstein series $P, Q, R$, `qDeriv`, and multisection operators `dissect` / `uOp`.
- **`LostNotebook.Core.HeineBailey`**: division-free formal $q$-binomial theorem, Heine's first/second/third transformations, Rogers–Fine identity, $q$-Chu–Vandermonde, $q$-Pfaff–Saalschütz, Bailey's transform, and weak, 1-parameter, and 2-parameter Bailey's Lemma over arbitrary commutative rings.
- **`LostNotebook.Core.AppellLerch`**: formal bilateral sums, Appell–Lerch sums, Hecke-type double sums, Fine's transformation, Bailey-pair limit theorems, and definitions of all 31 mock theta functions across orders 3, 5, 6, 7, and 10.
- **`LostNotebook.Core.HeckeReduction`** (`HeckeBaileyPairs`, `HeckeSlice`): formal Bailey inversion, nine Bailey pairs for 6th- and 10th-order mock theta functions, eight Hecke-type double-sum representations (`phi6`, `psi6`, `rho6`, `sigma6`, `phi10`, `psi10`, `X10`, `chi10`), and the Hecke-to-Appell–Lerch master slice theorem `hecke121_slice_eq`.
- **`LostNotebook.Core.BilateralTheta`**: canonical `fTheta`, positive Jacobi Triple Product ($0 < r < k$), `theta1D`, coset-splitting, sign-reversing involution cancellation, and a 2D bilateral parity-bijection engine.
- **`LostNotebook.Core.LowCoeff`**: exact low-order formal power-series coefficient calculus (`Low`, `Low2`, `Low3`) over arbitrary `[CommRing R]` for kernel-verified coefficient disproofs.
- **`LostNotebook.Core.QContinuedFraction`**: formal $q$-continued fraction convergence engine (`cfNum`, `cfDen`, `cf_det`, `cfConv`, `cfLimit`, `cfLimit_step`, `cfLimit_of_recurrence`), `rogersCF`, `cubicCF`, `gollitzGordonCF`, and the Rogers–Ramanujan continued fraction evaluation `rogersCF_eq_rogersH_div_rogersG`.
- **`LostNotebook.Core.ModularSturm`** (`SturmBound`, `EtaQuotients`, `LambertModular`): exact Dedekind index formula for congruence subgroups `Γ₀(N)`, general subgroup and character Sturm bounds (`eq_zero_of_gamma0_sturm`, `eq_zero_of_gamma0_char_sturm`), level-raising and restriction operators, Newman modularity and Ligozat cusp-holomorphy theorems for Dedekind $\eta$-quotients, and weight-2/4/6/12 Eisenstein–Lambert `q`-expansion bridges to formal `PowerSeries`.
- **`LostNotebook.Core.HickersonG`** (`LaurentSum`, `ThetaJ`, `ThetaIdentities`, `AppellLerchM`, `AppellFamily`, `AppellChangeZ`, `UniversalG`, `AppellDissect`, `HickersonDissect`): formal bilateral Laurent series (`HahnSeries ℤ ℚ`), Jacobi theta calculus (`jTheta`, Schröter's identity, Weierstrass three-term identity, quintuple product), Appell–Lerch `appellM` change of $z$ and $n$-dissection calculus, and Hickerson's universal mock theta function $g(x, q)$.

### Thematic Libraries

#### 1. Forty Identities (`LostNotebook/FortyIdentities/**`, 32 modules, 21,391 lines — 42 / 42)
- `Basic`: 2D bilateral theta engine, 5-dissection of $f(-q)$, and Watson's algebraic identities (`LN_p236_id01`–`id04`, `LN_p237_id01`–`id04`).
- `ThetaDissection`: theta-dissection identities (`LN_p236_id06`–`id09`, `id12`–`id13`, `LN_p237_id05`–`id06`) in both cleared-denominator `[CommRing R]` and inverse `[Field K]` forms.
- `SlipsAndCorrected`: exact coefficient disproofs of all three Book p. 237 copying slips (`LN_p237_id08`, `id14`, `id18`).
- `ModularEta`: lattice-bijection proofs at levels 19 and 39 (`LN_p236_id20`, `LN_p236_id23`).
- `SturmP236` and `SturmP237`: vector-valued $\mathrm{SL}(2, \mathbb{Z})$ mod-5 Rogers–Ramanujan modular representation and congruence-subgroup Sturm-bound closures of all 21 remaining Book pp. 236–237 identities (through levels 31, 34, 39, 44, 46, 54, 66, and 94).

#### 2. Partition Function $p(n)$ and Ramanujan $\tau(n)$ (`LostNotebook/PartitionTau/**`, 11 modules, 9,229 lines — 61 / 61)
- `Mod5`, `Mod7`, `Mod11`: Ramanujan's partition congruences modulo 5, 7, 11, 25, and 49, Ramanujan's "most beautiful identity" for $p(5n+4)$, the generating-function identity for $p(7n+5)$, Ramanujan's differential equations for $P, Q, R$, and the disproof plus corrected proof of `LN_p148_eq9_8c`.
- `EisensteinIdentities`: analytic `E₂..E₁₄ / Δ` $q$-expansion bridges, $Q^3 - R^2 = 1728 \Delta$, and the `Γ₀(2)` Sturm-bound theorem.
- `TauCongruences`: Ramanujan $\tau(n)$ congruences across moduli 2, 3, 5, 7, 9, 11, 16, 23, 25, 27, 32, 120, 168, 256, 691, 1050, and 176896.
- `SturmClosure` (`AlgebraicClosures`, `WeightThreeEisenstein`, `Mod49Tau`, `Mod13And121`): level-7 weight-3 Eisenstein identities, mod-49 $\tau(n)$ congruences, and mod-13 / mod-121 closures.

#### 3. Mock Theta Functions (`LostNotebook/MockTheta/**`, 77 modules, 48,601 lines — 48 / 48)
- `ThirdOrder`: all 8 algebraic 3rd-order identities (Last Letter p. 130, Lost Notebook pp. 15, 17, 31).
- `FifthOrder`: all 14 elementary 5th-order identities, including disproofs and corrected proofs of both Last Letter p. 131 sign slips.
- `FifthOrderConjectures` (`ThetaLemmas`, `Equivalences`, `HickersonProof`): the Andrews–Garvan (1989) equivalence reductions and complete algebraic proofs of all 10 / 10 Mock Theta Conjectures (`LN_p019_mtc_01`–`LN_p020_mtc_10`) over arbitrary commutative rings following Hickerson (1988).
- `SixthOrder`: all 10 / 10 sixth-order identities (Lost Notebook pp. 4, 6/16, 13, 17), proved via Appell–Lerch slice reductions (`Phi6Appell`, `Psi6Appell`), Lovejoy's two-parameter transformations (`LovejoyEven`, `LovejoyOdd`), elementary `LSQ` cubic dissection (`CubicDissection`), 2D theta bijections (`Gamma6P017`), and degree-2 theta uniqueness plus Slater series (`LambertP006`).
- `TenthOrder`: all 6 / 6 algebraic tenth-order identities on Book p. 9, including the disproof (`SlipDisproof`) and corrected proof (`LN_p009_mt10_03_corrected`) of identity (3), Hecke 2-, 3-, and 4-dissections, and complete proofs of identities (1)–(6) over arbitrary commutative rings following Choi (1999, 2000).

#### 4. $q$-Continued Fractions (`LostNotebook/ContinuedFractions/**`, 13 modules, 10,748 lines — 42 / 42)
- `RogersRamanujanCF`: 26 identities for the Rogers–Ramanujan continued fraction $R(q)$, covering product evaluations, modular equations, 2- and 5-dissections, Watson/Andrews–Berndt relations, finite truncations, and disproofs plus corrected proofs of 4 slips.
- `CubicCF`: all 9 identities for Ramanujan's cubic continued fraction (Book p. 366), including disproofs plus corrected proofs of both denominator slips.
- `GeneralizedCF`: all 7 Eisenstein, Göllnitz–Gordon, and generalized $q$-continued fraction identities (Book pp. 43, 44, 54).

#### 5. Partial & False Theta, $q$-Series & Lambert Series, and Modular Equations (`LostNotebook/Wave3/**`, 29 modules, 19,735 lines — 89 / 89)
- Partial and False Theta (30 / 30): `PartialThetaRF`, `PartialThetaMod3` (including disproofs and general $a$ corrected proofs of all three Book p. 38 parameter-cubing slips), `FalseTheta`, `PartialThetaExtra`, and `GeneralizedMockP2` / `GeneralizedMockP2Pyth` (general cubic $a^2 + ab + b^2 = 3$ and Pythagorean $a^2 + b^2 = 4$ identities for Ramanujan's Book p. 2 generalized mock theta family $f_a(q)$).
- $q$-Series and Lambert Series (29 / 29): `UchimuraLambert` (Book p. 14 Uchimura divisor-generating identities and Book p. 47 cubic/level-5 Lambert identities), `ThetaEulerian` (Book p. 34), `SlaterP24` and `SlaterP33` (Rogers–Ramanujan–Slater & Bailey series), `Bilateral1Psi1` (including Ramanujan's bilateral ${}_1\psi_1$ summation over arbitrary `[CommRing R]`), and `SturmLambert` / `SturmLambertLeg1` (Book pp. 48 & 53 level-5/7/15 Lambert and weight-3 Legendre–Lambert identities).
- Modular Equations and Dissections (30 / 30): `Level5Dissections` (Book pp. 54 & 56 cubic and level-5 theta dissections), `SchlafliCore` (Book p. 55 icosahedral Rogers–Ramanujan identity and Schläfli level-5 modular equations for $n \in \lbrace 2, 3, 4, 5 \rbrace$), and `SturmModular` (degree-7 Schläfli modular equations, Book pp. 51 & 53 level-5/7 Eisenstein and $\eta$-quotient relations, Borwein/Ramanujan cubic identity, and Book p. 48 level-30 cubic identities).

---

## Verification Methodology

The repository enforces a strict two-stage audit pipeline:

1. **Gate 1 — Symbolic CAS Verification (`tools/cas_gate.py`)**: Every entry in `catalog/pages/*.json` is independently parsed and verified as an exact formal Puiseux or Laurent power series (to $O(q^{50})$ by default, and up to $O(q^{105})$ for high-level modular identities) with optional 50-digit `mpmath` numerical checks. Genuine manuscript slips must both fail as written (recording the exact first discrepancy exponent and coefficient) and pass in their documented corrected form.
2. **Gate 2 — Lean 4 Kernel & Strict Audit (`lake build` + `tools/audit_lean.py --strict`)**:
   - **Forbidden-token scan**: enforces zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, and `decidable` bypasses across all 190 `.lean` files.
   - **Catalog traceability**: verifies that every `Catalog ID:` tag is attached directly to a proved `theorem` or `lemma` declaration and matches a verified entry in `catalog/pages/*.json`.
   - **Kernel `#print axioms` audit**: elaborates every public theorem across all 190 modules in Lean 4 and asserts that every transitive axiom dependency lies strictly within `{propext, Classical.choice, Quot.sound}`.

---

## Scope and Analytic Boundary (`TIER3_ISOLATED`, 18 Entries)

Eighteen entries in the 300-entry catalog are purely analytic or transcendental statements outside the formal power-series domain of this library. Each is explicitly tagged `TIER3_ISOLATED` in `catalog/pages/*.json` with its mathematical prerequisites documented:

- **Mock Theta Analytic Claims (4 entries)**: radial-limit root-of-unity asymptotics and Rademacher-type coefficient asymptotics (`LN_p127_asymp_ABC`, `LN_p129_mt3_f_asymp`), harmonic Maass-form linear independence of 7th-order mock theta functions (`LN_p131_mt7_indep`), and 10th-order Mordell-integral modular inversions (`LN_p009_mt10_07_mordell`).
- **Continued-Fraction Modular Reciprocity & Singular Moduli (3 entries)**: modular inversion reciprocity (`LN_p364_eq9`) and explicit radical evaluations at singular moduli $q = e^{-\pi\sqrt{10}}$ and $q = e^{-\pi/\sqrt{5}}$ (`LN_p366_eval_sqrt10`, `LN_p210_eval_s5`).
- **Real-Analytic Asymptotics, Elliptic Integrals & Euler Products (11 entries)**: asymptotic expansions as $\varepsilon \to 0^+$ (`LN_p026_t3_cf_asymp`, `LN_p045_t3_cubic_asymp`, `LN_p045_t3_hyp_asymp`), definite and incomplete elliptic integrals (`LN_p046_t3_rr_int`, `LN_p051_t3_ellint15`, `LN_p051_t3_intQ`, `LN_p052_t3_ellint5`, `LN_p053_t3_ellint35`), singular-modulus zeros (`LN_p047_t3_sing_zeros`), the weight-3 CM cusp-form Euler product (`LN_p054_t3_cm_euler`), and Hardy's transcendental root estimate (`LN_p090_t3_hardy_root`).

---

## Toolchain, Build & Verification

- **Lean 4**: `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`)
- **Mathlib4**: `rev = "v4.36.0"` (pinned in `lakefile.toml`)
- **Compiler options**: `pp.unicode.fun = true`, `autoImplicit = false`, `relaxedAutoImplicit = false`

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 oleans
lake exe cache get

# 2. Build the entire Lean 4 library (190 modules)
lake build

# 3. Gate 1: Run strict symbolic CAS verification over all 300 catalog entries
python tools/cas_gate.py --all --order 50 --strict

# 4. Gate 2: Run full strict Lean 4 audit (forbidden tokens, catalog traceability, #print axioms)
python tools/audit_lean.py --strict --report-name final_complete_gate2
```

---

## References

1. S. Ramanujan, *The Lost Notebook and Other Unpublished Papers*, Narosa Publishing House, New Delhi, 1988.
2. G. E. Andrews and B. C. Berndt, *Ramanujan's Lost Notebook, Parts I–V*, Springer, New York, 2005–2018.
3. G. N. Watson, "The final problem: an account of the mock theta functions," *J. London Math. Soc.* 11 (1936), 55–80; and "The mock theta functions (2)," *Proc. London Math. Soc.* (2) 42 (1937), 274–304.
4. D. Hickerson, "A proof of the mock theta conjectures," *Invent. Math.* 94 (1988), 639–660.
5. G. E. Andrews and F. G. Garvan, "Ramanujan's 'lost' notebook VI: The mock theta conjectures," *Adv. Math.* 73 (1989), 242–255.
6. Y.-S. Choi, "Tenth order mock theta functions in Ramanujan's lost notebook," *Invent. Math.* 136 (1999), 497–569; and "Tenth order mock theta functions in Ramanujan's lost notebook II," *Adv. Math.* 156 (2000), 180–285.
7. J. Lovejoy, "On identities involving the sixth-order mock theta functions," *Proc. Amer. Math. Soc.* 138 (2010), 2547–2552 (preprint 2009).
8. B. C. Berndt, G. Choi, Y.-S. Choi, H. Hahn, B. P. Yeap, A. J. Yee, H. Yesilyurt, and J. Yi, "Ramanujan's Forty Identities for the Rogers–Ramanujan Functions," *Mem. Amer. Math. Soc.* 188 (2007), no. 880.
9. B. C. Berndt and K. Ono, "Ramanujan's unpublished manuscript on the partition and tau functions with proofs and commentary," *Sém. Lothar. Combin.* 42 (1999), B42c.

---

## Author & Citation

Maintained by **Noah Cohen** (`sneed-and-feed`). Machine-readable citation metadata is provided in `CITATION.cff`:

```bibtex
@software{cohen2026ramanujan_lost_notebook_lean,
  author  = {Cohen, Noah},
  title   = {Ramanujan's Lost Notebook in Lean 4},
  year    = {2026},
  url     = {https://github.com/sneed-and-feed/ramanujan-lost-notebook-lean},
  license = {Apache-2.0}
}
```

---

## License

This project is licensed under the **Apache License, Version 2.0**. See `LICENSE` for the full license text.
