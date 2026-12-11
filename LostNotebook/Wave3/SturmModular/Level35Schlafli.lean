/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm
public import LostNotebook.Wave3.SturmModular.EisensteinLevel57

/-!
# Wave 3: Level-35 Schläfli Modular Equations (`LN_p055_mod_b4_n7`, `LN_p055_mod_b1_n7`)

Formal proofs of the two level-35 Schläfli-type modular equations from Book p. 55 of Ramanujan's
Lost Notebook (`catalog/pages/lost_notebook_modular_eqs.json`):

* `LN_p055_mod_b4_n7` (Block 4, `n = 7`):
  With `u = η(τ)/η(7τ)` and `v = η(5τ)/η(35τ)`, clearing denominators in
  `(uv)² + (7/(uv))² - 5 = (v/u)³ - (u/v)³ - 5 ((v/u)² + (u/v)²)` yields
  `((f₁ f₅)⁴ - 5 q³ (f₁ f₅ f₇ f₃₅)² + 49 q⁶ (f₇ f₃₅)⁴) (f₁ f₅ f₇ f₃₅) =`
  `  (f₅ f₇)⁶ - q⁶ (f₁ f₃₅)⁶ - 5 q (f₅ f₇)⁵ (f₁ f₃₅) - 5 q⁵ (f₅ f₇) (f₁ f₃₅)⁵`.
* `LN_p055_mod_b1_n7` (Block 1, `n = 7`):
  With `u = η(τ)/η(5τ)` and `v = η(7τ)/η(35τ)`, clearing denominators in
  `(uv)³ + (5/(uv))³ = -((u/v)⁴ - (v/u)⁴) - 7 ((u/v)³ + (v/u)³) - 7 ((u/v)² - (v/u)²) + 14 (v/u + u/v)`
  yields
  `((f₁ f₇)⁶ + 125 q⁸ (f₅ f₃₅)⁶) (f₁ f₅ f₇ f₃₅) =`
  `  P⁸ - q⁸ Q⁸ - 7 q P⁷ Q - 7 q⁷ P Q⁷ + 7 q² P⁶ Q² - 7 q⁶ P² Q⁶ + 14 q³ P⁵ Q³ + 14 q⁵ P³ Q⁵`
  where `P = f₅ f₇` and `Q = f₁ f₃₅`.

## Proof Strategy
Multiplying each identity by the weight-4 level-35 `η`-product `M = η(τ)² η(5τ)² η(7τ)² η(35τ)²`
splits the difference into `F_even + F_odd`, where `F_even` is a weight-4 holomorphic modular form
on `Γ₀(35)` (trivial character) and `F_odd` is a weight-4 holomorphic modular form on `Γ₀(35)` with
the quadratic Nebentypus character `χ_Q` of `Q_η = η(5τ) η(7τ) / (η(τ) η(35τ))` (`χ_Q² = 1`,
`χ_Q(T) = 1`). Then `G = F_even² - F_odd²` is a holomorphic weight-8 modular form on `Γ₀(35)`
with trivial character, whose Sturm bound is `⌊8 · ψ(35) / 12⌋ = ⌊8 · 48 / 12⌋ = 32`.
Checking `(F_even + F_odd)` vanishes through `q³²` forces `G = 0` via
`eq_zero_of_gamma0_sturm_unbundled`, hence `(qExp F_even + qExp F_odd)(qExp F_even - qExp F_odd) = 0`
in the integral domain `ℂ⟦X⟧`; checking a single nonzero coefficient of `F_even - F_odd` then gives
`qExp F_even + qExp F_odd = 0` and closes each cleared identity over every commutative ring `R`.
-/

@[expose] public section

open Complex Finset Function ModularForm PowerSeries UpperHalfPlane
open LostNotebook
open LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup Manifold MatrixGroups

namespace LostNotebook.Wave3.SturmModular

/-! ### Section 1: Level-35 Quadratic-Character `Γ₀(35)` Sturm Engine -/

section Level35Engine

private lemma divisors_thirtyFive : (35 : ℕ).divisors = {1, 5, 7, 35} := by decide

private lemma matchesUpTo_of_eq {B : ℕ} {f : ℤ⟦X⟧} {p q : ZTrunc}
    (hp : MatchesUpTo B f p) (heq : p = q) : MatchesUpTo B f q :=
  heq ▸ hp

private lemma matchesUpTo_mul_val {B : ℕ} {f g h : ℤ⟦X⟧} {p q r : ZTrunc}
    (heq : h = f * g) (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q)
    (hzt : ztMul B p q = r) : MatchesUpTo B h r := by
  rw [heq, ← hzt]; exact matchesUpTo_mul hf hg

/-- Helper: weight-`k` slash distributes over subtraction of functions on `ℍ`. -/
private lemma slash_sub_SL2 (k : ℤ) (f g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (f - g) ∣[k] γ = (f ∣[k] γ) - (g ∣[k] γ) := by
  ext τ
  simp [SL_slash_apply, sub_mul]

/-- Helper: weight-`k` slash distributes over addition of functions on `ℍ`. -/
private lemma slash_add_SL2 (k : ℤ) (f g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (f + g) ∣[k] γ = (f ∣[k] γ) + (g ∣[k] γ) := by
  ext τ
  simp [SL_slash_apply, add_mul]

/-- Helper: weight-`k` slash commutes with scalar multiplication. -/
private lemma slash_smul_SL2 (k : ℤ) (c : ℂ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (c • f) ∣[k] γ = c • (f ∣[k] γ) := by
  ext τ
  simp [SL_slash_apply, mul_assoc]

/-- Unbundled holomorphic weight-4 form on `Γ₀(35)` transforming with character `χ` (`χ(T) = 1`). -/
private structure Form35 (χ : CongruenceSubgroup.Gamma0 35 →* ℂˣ) where
  toFun : ℍ → ℂ
  holo : MDiff toFun
  slash : ∀ γ : CongruenceSubgroup.Gamma0 35, toFun ∣[(4 : ℤ)] (γ : SL(2, ℤ)) = (χ γ : ℂ) • toFun
  bdd : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (toFun ∣[(4 : ℤ)] γ)

private lemma Form35.analyticAt {χ : CongruenceSubgroup.Gamma0 35 →* ℂˣ}
    (hχT : χ ⟨ModularGroup.T, T_mem_gamma0 35⟩ = 1) (F : Form35 χ) :
    AnalyticAt ℂ (cuspFunction 1 F.toFun) 0 := by
  have hT : F.toFun ∣[(4 : ℤ)] ModularGroup.T = F.toFun := by
    simpa [hχT] using F.slash ⟨ModularGroup.T, T_mem_gamma0 35⟩
  have hb1 : IsBoundedAtImInfty F.toFun := by simpa using F.bdd 1
  exact analyticAt_cuspFunction_zero one_pos (periodic_one_of_slash_T hT) F.holo hb1

private noncomputable def Form35.add {χ : CongruenceSubgroup.Gamma0 35 →* ℂˣ}
    (F G : Form35 χ) : Form35 χ where
  toFun := F.toFun + G.toFun
  holo := F.holo.add G.holo
  slash γ := by rw [slash_add_SL2, F.slash γ, G.slash γ, smul_add]
  bdd γ := by rw [slash_add_SL2]; exact (F.bdd γ).add (G.bdd γ)

private noncomputable def Form35.sub {χ : CongruenceSubgroup.Gamma0 35 →* ℂˣ}
    (F G : Form35 χ) : Form35 χ where
  toFun := F.toFun - G.toFun
  holo := F.holo.sub G.holo
  slash γ := by rw [slash_sub_SL2, F.slash γ, G.slash γ, smul_sub]
  bdd γ := by rw [slash_sub_SL2]; exact (F.bdd γ).sub (G.bdd γ)

private noncomputable def Form35.smul {χ : CongruenceSubgroup.Gamma0 35 →* ℂˣ}
    (c : ℂ) (F : Form35 χ) : Form35 χ where
  toFun := c • F.toFun
  holo := mdifferentiable_const.mul F.holo
  slash γ := by rw [slash_smul_SL2, F.slash γ, smul_comm]
  bdd γ := by
    rw [slash_smul_SL2]
    exact (Filter.const_boundedAtFilter atImInfty c).mul (F.bdd γ)

private lemma Form35.qExpansion_add {χ : CongruenceSubgroup.Gamma0 35 →* ℂˣ}
    (hχT : χ ⟨ModularGroup.T, T_mem_gamma0 35⟩ = 1) (F G : Form35 χ) :
    qExpansion 1 (F.add G).toFun = qExpansion 1 F.toFun + qExpansion 1 G.toFun :=
  UpperHalfPlane.qExpansion_add (F.analyticAt hχT) (G.analyticAt hχT)

private lemma Form35.qExpansion_sub {χ : CongruenceSubgroup.Gamma0 35 →* ℂˣ}
    (hχT : χ ⟨ModularGroup.T, T_mem_gamma0 35⟩ = 1) (F G : Form35 χ) :
    qExpansion 1 (F.sub G).toFun = qExpansion 1 F.toFun - qExpansion 1 G.toFun :=
  UpperHalfPlane.qExpansion_sub (F.analyticAt hχT) (G.analyticAt hχT)

private lemma Form35.qExpansion_smul {χ : CongruenceSubgroup.Gamma0 35 →* ℂˣ}
    (hχT : χ ⟨ModularGroup.T, T_mem_gamma0 35⟩ = 1) (c : ℂ) (F : Form35 χ) :
    qExpansion 1 (F.smul c).toFun = c • qExpansion 1 F.toFun :=
  UpperHalfPlane.qExpansion_smul (F.analyticAt hχT) c

/-- **Master Quadratic-Character Cleared `Γ₀(35)` Sturm Lemma**:
Given `Fe : Form35 1` and `Fo : Form35 χ` (with `χ² = 1`, `χ(T) = 1`), clearing unit `U`
(`U(0) = 1`), and cleared integer series `Pe, Po : ℤ⟦X⟧` with
`map(U) * qExp(Fe) = map(Pe)` and `map(U) * qExp(Fo) = map(Po)`:
if `Pe + Po` vanishes through degree `32 = ⌊8 · ψ(35) / 12⌋` and `(Pe - Po).coeff n ≠ 0`
for some `n`, then `Pe + Po = 0` in `ℤ⟦X⟧`. -/
private lemma powerSeries_add_eq_zero_of_level35_quad_sturm
    {χ : CongruenceSubgroup.Gamma0 35 →* ℂˣ}
    (hχsq : ∀ γ, χ γ ^ 2 = 1) (hχT : χ ⟨ModularGroup.T, T_mem_gamma0 35⟩ = 1)
    {Fe : Form35 1} {Fo : Form35 χ} {Pe Po U : ℤ⟦X⟧} (hU0 : U.constantCoeff = 1)
    (hqe : PowerSeries.map (Int.castRingHom ℂ) U * qExpansion 1 Fe.toFun =
      PowerSeries.map (Int.castRingHom ℂ) Pe)
    (hqo : PowerSeries.map (Int.castRingHom ℂ) U * qExpansion 1 Fo.toFun =
      PowerSeries.map (Int.castRingHom ℂ) Po)
    {p : ZTrunc} (hp : MatchesUpTo 32 (Pe + Po) p)
    (hzero : p = List.replicate 33 0)
    {n : ℕ} (hne : (Pe - Po).coeff n ≠ 0) :
    Pe + Po = 0 := by
  have h1T : (1 : CongruenceSubgroup.Gamma0 35 →* ℂˣ) ⟨ModularGroup.T, T_mem_gamma0 35⟩ = 1 :=
    rfl
  let G : ℍ → ℂ := Fe.toFun ^ 2 - Fo.toFun ^ 2
  have hG_holo : MDiff G := (Fe.holo.pow 2).sub (Fo.holo.pow 2)
  have hG_slash : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 35 →
      G ∣[(8 : ℤ)] γ = G := by
    intro γ hγ
    dsimp only [G]
    rw [slash_sub_SL2, show (8 : ℤ) = (2 : ℕ) * (4 : ℤ) by decide,
      pow_slash_SL2 2 4 Fe.toFun γ, pow_slash_SL2 2 4 Fo.toFun γ,
      Fe.slash ⟨γ, hγ⟩, Fo.slash ⟨γ, hγ⟩]
    simp only [MonoidHom.one_apply, Units.val_one, one_smul, smul_pow,
      ← Units.val_pow_eq_pow_val, hχsq ⟨γ, hγ⟩]
  have hG_bdd : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (G ∣[(8 : ℤ)] γ) := by
    intro γ
    dsimp only [G]
    rw [slash_sub_SL2, show (8 : ℤ) = (2 : ℕ) * (4 : ℤ) by decide,
      pow_slash_SL2 2 4 Fe.toFun γ, pow_slash_SL2 2 4 Fo.toFun γ, sq, sq]
    exact ((Fe.bdd γ).mul (Fe.bdd γ)).sub ((Fo.bdd γ).mul (Fo.bdd γ))
  have han_e := Fe.analyticAt h1T
  have han_o := Fo.analyticAt hχT
  have han_e2 : AnalyticAt ℂ (cuspFunction 1 (Fe.toFun ^ 2)) 0 := by
    rw [sq, UpperHalfPlane.cuspFunction_mul han_e.continuousAt han_e.continuousAt]
    exact han_e.mul han_e
  have han_o2 : AnalyticAt ℂ (cuspFunction 1 (Fo.toFun ^ 2)) 0 := by
    rw [sq, UpperHalfPlane.cuspFunction_mul han_o.continuousAt han_o.continuousAt]
    exact han_o.mul han_o
  have hqG : qExpansion 1 G =
      (qExpansion 1 Fe.toFun + qExpansion 1 Fo.toFun) *
        (qExpansion 1 Fe.toFun - qExpansion 1 Fo.toFun) := by
    dsimp only [G]
    rw [UpperHalfPlane.qExpansion_sub han_e2 han_o2, sq, sq,
      UpperHalfPlane.qExpansion_mul han_e han_e, UpperHalfPlane.qExpansion_mul han_o han_o]
    ring
  have hsum_zero_le : ∀ i ≤ 32, (qExpansion 1 Fe.toFun + qExpansion 1 Fo.toFun).coeff i = 0 := by
    refine coeff_eq_zero_of_unit_mul_coeff_eq_zero (u := PowerSeries.map (Int.castRingHom ℂ) U)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hU0, map_one]) ?_
    intro i hi
    have hmul : PowerSeries.map (Int.castRingHom ℂ) U *
        (qExpansion 1 Fe.toFun + qExpansion 1 Fo.toFun) =
        PowerSeries.map (Int.castRingHom ℂ) (Pe + Po) := by
      rw [mul_add, hqe, hqo, map_add]
    have hz : ztCoeff p i = 0 := by
      rw [hzero, ztCoeff, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    rw [hmul, PowerSeries.coeff_map, hp i hi, hz, map_zero]
  have hG_zero_le : ∀ i ≤ (8 * dedekindPsi 35) / 12, (qExpansion 1 G).coeff i = 0 := by
    intro i hi
    have hi32 : i ≤ 32 := by rw [dedekindPsi_thirtyFive] at hi; omega
    rw [hqG, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        (qExpansion 1 Fe.toFun + qExpansion 1 Fo.toFun).coeff a *
          (qExpansion 1 Fe.toFun - qExpansion 1 Fo.toFun).coeff b)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [hsum_zero_le j (by omega), zero_mul]
  have hG0 : G = 0 :=
    eq_zero_of_gamma0_sturm_unbundled (N := 35) (k := 8) hG_holo hG_slash hG_bdd hG_zero_le
  have hqG0 : qExpansion 1 G = 0 := by rw [hG0, UpperHalfPlane.qExpansion_zero]
  rw [hqG] at hqG0
  have hdiff_ne : qExpansion 1 Fe.toFun - qExpansion 1 Fo.toFun ≠ 0 := by
    intro h0
    have hmul : PowerSeries.map (Int.castRingHom ℂ) (Pe - Po) = 0 := by
      rw [map_sub, ← hqe, ← hqo, ← mul_sub, h0, mul_zero]
    have hc := congrArg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_map, map_zero] at hc
    exact hne (Int.cast_eq_zero.mp hc)
  have hsum0 : qExpansion 1 Fe.toFun + qExpansion 1 Fo.toFun = 0 :=
    (mul_eq_zero.mp hqG0).resolve_right hdiff_ne
  have hmap0 : PowerSeries.map (Int.castRingHom ℂ) (Pe + Po) = 0 := by
    rw [map_add, ← hqe, ← hqo, ← mul_add, hsum0, mul_zero]
  exact powerSeries_eq_of_map_intCast_complex (by simpa using hmap0)

/-- Exponent vector `rQ` for `Q_η(τ) = η(5τ) η(7τ) / (η(τ) η(35τ))` (weight 0 on `Γ₀(35)`). -/
private def rQ35 (δ : ℕ) : ℤ :=
  if δ = 1 then -1 else if δ = 5 then 1 else if δ = 7 then 1 else if δ = 35 then -1 else 0

private lemma exists_charQ35 :
    ∃ χ : CongruenceSubgroup.Gamma0 35 →* ℂˣ,
      (∀ γ, χ γ ^ 2 = 1) ∧
      χ ⟨ModularGroup.T, T_mem_gamma0 35⟩ = 1 ∧
      ∀ γ : CongruenceSubgroup.Gamma0 35,
        etaQuotient 35 rQ35 ∣[(0 : ℤ)] γ.1 = (χ γ : ℂ) • etaQuotient 35 rQ35 :=
  etaQuotient_char_of_newman (N := 35) (r := rQ35) (k := 0) (by decide) (by decide) (by decide)

/-- The canonical quadratic character `χ_Q` of `η(5τ) η(7τ) / (η(τ) η(35τ))` on `Γ₀(35)`. -/
private noncomputable def charQ35 : CongruenceSubgroup.Gamma0 35 →* ℂˣ :=
  Classical.choose exists_charQ35

private lemma charQ35_sq (γ : CongruenceSubgroup.Gamma0 35) : charQ35 γ ^ 2 = 1 :=
  (Classical.choose_spec exists_charQ35).1 γ

private lemma charQ35_T : charQ35 ⟨ModularGroup.T, T_mem_gamma0 35⟩ = 1 :=
  (Classical.choose_spec exists_charQ35).2.1

private lemma etaQuotient_rQ35_slash (γ : CongruenceSubgroup.Gamma0 35) :
    etaQuotient 35 rQ35 ∣[(0 : ℤ)] γ.1 = (charQ35 γ : ℂ) • etaQuotient 35 rQ35 :=
  (Classical.choose_spec exists_charQ35).2.2 γ

/-- Build a weight-4 `Form35 1` from an even-exponent Newman `η`-quotient at level 35. -/
private noncomputable def evenForm35 (m : ℕ → ℤ)
    (hk : ∑ δ ∈ (35 : ℕ).divisors, m δ = 4)
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ (35 : ℕ).divisors, (δ : ℤ) * m δ)
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ (35 : ℕ).divisors, ((35 / δ : ℕ) : ℤ) * m δ)
    (hcusp : ∀ c ∈ (35 : ℕ).divisors, 0 ≤ etaCuspVal24N 35 (fun δ ↦ 2 * m δ) c) :
    Form35 1 where
  toFun := etaQuotient 35 (fun δ ↦ 2 * m δ)
  holo := etaQuotient_mdifferentiable 35 (fun δ ↦ 2 * m δ)
  slash γ := by
    simpa using etaQuotient_even_slash_gamma0 (N := 35) (k := 4) hk ⟨2, rfl⟩ h1 h2 γ
  bdd γ := etaQuotient_cusp_bdd (N := 35) (r := fun δ ↦ 2 * m δ) (k := 4)
    (by rw [← Finset.mul_sum, hk]) hcusp γ

/-- Build a weight-4 `Form35 charQ35` from `(even weight-4 Newman η-quotient) * Q_η`. -/
private noncomputable def oddForm35 (m : ℕ → ℤ)
    (hk : ∑ δ ∈ (35 : ℕ).divisors, m δ = 4)
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ (35 : ℕ).divisors, (δ : ℤ) * m δ)
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ (35 : ℕ).divisors, ((35 / δ : ℕ) : ℤ) * m δ)
    (hcusp : ∀ c ∈ (35 : ℕ).divisors, 0 ≤ etaCuspVal24N 35 (fun δ ↦ 2 * m δ + rQ35 δ) c) :
    Form35 charQ35 where
  toFun := etaQuotient 35 (fun δ ↦ 2 * m δ + rQ35 δ)
  holo := etaQuotient_mdifferentiable 35 (fun δ ↦ 2 * m δ + rQ35 δ)
  slash γ := by
    have hmul : etaQuotient 35 (fun δ ↦ 2 * m δ + rQ35 δ) =
        etaQuotient 35 (fun δ ↦ 2 * m δ) * etaQuotient 35 rQ35 := by
      ext τ
      simp only [Pi.mul_apply, etaQuotient, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun δ hδ ↦ ?_
      have hpos : 0 < (δ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)
      have him : ((δ : ℂ) * (τ : ℂ)) ∈ upperHalfPlaneSet := by
        simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos hpos τ.im_pos
      exact zpow_add₀ (ModularForm.eta_ne_zero him) _ _
    rw [hmul, show (4 : ℤ) = 4 + 0 by decide, ModularForm.mul_slash_SL2,
      etaQuotient_even_slash_gamma0 (N := 35) (k := 4) hk ⟨2, rfl⟩ h1 h2 γ,
      etaQuotient_rQ35_slash γ, mul_smul_comm]
  bdd γ := by
    have hsum : ∑ δ ∈ (35 : ℕ).divisors, (2 * m δ + rQ35 δ) = 2 * (4 : ℤ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hk]
      have hrQ : ∑ δ ∈ (35 : ℕ).divisors, rQ35 δ = 0 := by decide
      rw [hrQ, add_zero]
    exact etaQuotient_cusp_bdd (N := 35) (r := fun δ ↦ 2 * m δ + rQ35 δ) (k := 4) hsum hcusp γ

/-- Clearing helper for a single level-35 `η`-quotient multiplied by `(f₁ f₅ f₇ f₃₅)^a`. -/
private lemma etaQuotient35_qExp_cleared (r : ℕ → ℤ) (v a : ℕ)
    (hv : ∑ δ ∈ (35 : ℕ).divisors, (δ : ℤ) * r δ = 24 * (v : ℤ))
    (ha : ∀ δ ∈ (35 : ℕ).divisors, 0 ≤ r δ + (a : ℤ)) :
    (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ a *
        qExpansion 1 (etaQuotient 35 r) =
      X ^ v *
        eulerProd ℂ ^ (r 1 + (a : ℤ)).toNat *
        eulerProdPow ℂ 5 ^ (r 5 + (a : ℤ)).toNat *
        eulerProdPow ℂ 7 ^ (r 7 + (a : ℤ)).toNat *
        eulerProdPow ℂ 35 ^ (r 35 + (a : ℤ)).toNat := by
  rw [qExpansion_etaQuotient_eq_eulerProd (N := 35) (r := r) (v := v) hv]
  have hclear := etaFormalProd_mul_clearing ℂ 35 r (fun _ ↦ a) ha
  have hprod_a : (∏ δ ∈ (35 : ℕ).divisors, eulerProdPow ℂ δ ^ a) =
      (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ a := by
    rw [divisors_thirtyFive]
    simp [eulerProdPow_one]
    ring
  have hprod_res : (∏ δ ∈ (35 : ℕ).divisors, eulerProdPow ℂ δ ^ (r δ + (a : ℤ)).toNat) =
      eulerProd ℂ ^ (r 1 + (a : ℤ)).toNat * eulerProdPow ℂ 5 ^ (r 5 + (a : ℤ)).toNat *
        eulerProdPow ℂ 7 ^ (r 7 + (a : ℤ)).toNat * eulerProdPow ℂ 35 ^ (r 35 + (a : ℤ)).toNat := by
    rw [divisors_thirtyFive]
    simp [eulerProdPow_one]
    ring
  rw [hprod_a, hprod_res] at hclear
  calc (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ a *
          ((X : ℂ⟦X⟧) ^ v * etaFormalProd ℂ 35 r)
      = (X : ℂ⟦X⟧) ^ v * (etaFormalProd ℂ 35 r *
          (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ a) := by ring
    _ = _ := by rw [hclear]; ring

/-- Concrete exponent vector lookup on `{1, 5, 7, 35}`. -/
private def vec35 (a b c d : ℤ) (δ : ℕ) : ℤ :=
  if δ = 1 then a else if δ = 5 then b else if δ = 7 then c else if δ = 35 then d else 0

end Level35Engine

/-! ### Section 2: Shared Degree-32 Verified `ZTrunc` Building Blocks -/

section SharedZTrunc32

private def valF1 : ZTrunc :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
private def valF5 : ZTrunc :=
  [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
private def valF7 : ZTrunc :=
  [1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def valF35 : ZTrunc :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def valP : ZTrunc :=
  [1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1]
private def valU : ZTrunc :=
  [1, -1, -1, 0, 0, 0, 1, 1, 1, 1, -2, 1, -1, -1, -3, -1, 1, 2, -1, 1, 0, -2, 4, 0, 2, 1, 1, -3, 0, 0, 1, -1, -2]
private def valU2 : ZTrunc :=
  [1, -2, -1, 2, 1, 0, 2, 0, -2, -2, -8, 4, 1, 0, 1, 10, 9, 4, -11, -6, -4, -22, 9, -4, 9, 4, 1, -12, 27, 4, 5, 4, -15]
private def valP2 : ZTrunc :=
  [1, 0, 0, 0, 0, -2, 0, -2, 0, 0, -1, 0, 4, 0, -1, 2, 0, 2, 0, 2, 1, 2, -4, 0, 1, 2, -4, -2, 1, -2, -2, -2, -4]
private def valP3 : ZTrunc :=
  [1, 0, 0, 0, 0, -3, 0, -3, 0, 0, 0, 0, 9, 0, 0, 5, 0, 0, 0, 0, 0, 5, -15, 0, 0, 0, -15, 0, 0, 0, -7, 0, 0]
private def valP4 : ZTrunc :=
  [1, 0, 0, 0, 0, -4, 0, -4, 0, 0, 2, 0, 16, 0, 2, 8, 0, -8, 0, -8, -5, 8, -32, 0, 4, -4, -32, 20, -5, 16, -10, 16, 16]
private def valP5 : ZTrunc :=
  [1, 0, 0, 0, 0, -5, 0, -5, 0, 0, 5, 0, 25, 0, 5, 10, 0, -25, 0, -25, -15, 10, -50, 0, 25, -6, -50, 75, -15, 50, -5, 50, 30]
private def valP6 : ZTrunc :=
  [1, 0, 0, 0, 0, -6, 0, -6, 0, 0, 9, 0, 36, 0, 9, 10, 0, -54, 0, -54, -30, 10, -60, 0, 81, 0, -60, 180, -30, 90, 11, 90, 0]
private def valP7 : ZTrunc :=
  [1, 0, 0, 0, 0, -7, 0, -7, 0, 0, 14, 0, 49, 0, 14, 7, 0, -98, 0, -98, -49, 7, -49, 0, 196, 21, -49, 343, -49, 98, 35, 98, -147]
private def valP8 : ZTrunc :=
  [1, 0, 0, 0, 0, -8, 0, -8, 0, 0, 20, 0, 64, 0, 20, 0, 0, -160, 0, -160, -70, 0, 0, 0, 400, 64, 0, 560, -70, 0, 56, 0, -512]
private def valQ2 : ZTrunc :=
  [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2, 0, 0, -2, -2, 0, 0, -2, -1, 0, 2, 2, -2, 2, 1, 2, 0]
private def valQ3 : ZTrunc :=
  [1, -3, 0, 5, 0, 0, -7, 0, 0, 0, 9, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0]
private def valQ4 : ZTrunc :=
  [1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14, 20, 2, 0, -11, 20, -32, -16, 0, -4, 14, 8, -9, 20, 26, 0, 2]
private def valQ5 : ZTrunc :=
  [1, -5, 5, 10, -15, -6, -5, 25, 15, -20, 9, -45, -5, 25, 20, 10, 15, 20, -50, -35, -30, 55, -50, 15, 80, 1, 50, -35, -45, -15, 5, -50, -25]
private def valQ6 : ZTrunc :=
  [1, -6, 9, 10, -30, 0, 11, 42, 0, -70, 18, -54, 49, 90, 0, -22, -60, 0, -110, 0, 81, 180, -78, 0, 130, -198, 0, -182, -30, 90, 121, 84, 0]
private def valQ7 : ZTrunc :=
  [1, -7, 14, 7, -49, 21, 35, 41, -49, -133, 98, -21, 126, 112, -176, -105, -126, 140, -35, 147, 259, 98, -420, -224, 238, -455, 273, -14, 322, 406, -35, -7, -637]
private def valQ8 : ZTrunc :=
  [1, -8, 20, 0, -70, 64, 56, 0, -125, -160, 308, 0, 110, 0, -520, 0, 57, 560, 0, 0, 182, -512, -880, 0, 1190, -448, 884, 0, 0, 0, -1400, 0, -1330]

private lemma mF1 : MatchesUpTo 32 (eulerProd ℤ) valF1 :=
  matchesUpTo_of_eq (matchesUpTo_eulerProd 32) (by decide)
private lemma mF5 : MatchesUpTo 32 (eulerProdPow ℤ 5) valF5 :=
  matchesUpTo_of_eq (matchesUpTo_eulerProdPow 32 (k := 5) (by decide)) (by decide)
private lemma mF7 : MatchesUpTo 32 (eulerProdPow ℤ 7) valF7 :=
  matchesUpTo_of_eq (matchesUpTo_eulerProdPow 32 (k := 7) (by decide)) (by decide)
private lemma mF35 : MatchesUpTo 32 (eulerProdPow ℤ 35) valF35 :=
  matchesUpTo_of_eq (matchesUpTo_eulerProdPow 32 (k := 35) (by decide)) (by decide)
private lemma mP : MatchesUpTo 32 (eulerProdPow ℤ 5 * eulerProdPow ℤ 7) valP :=
  matchesUpTo_mul_val rfl mF5 mF7 (by decide)
private lemma mQ : MatchesUpTo 32 (eulerProd ℤ * eulerProdPow ℤ 35) valF1 :=
  matchesUpTo_mul_val rfl mF1 mF35 (by decide)
private lemma mU :
    MatchesUpTo 32 (eulerProd ℤ * eulerProdPow ℤ 5 * eulerProdPow ℤ 7 * eulerProdPow ℤ 35) valU :=
  matchesUpTo_mul_val (by ring) mP mQ (by decide)
private lemma mU2 :
    MatchesUpTo 32 ((eulerProd ℤ * eulerProdPow ℤ 5 * eulerProdPow ℤ 7 * eulerProdPow ℤ 35) ^ 2)
      valU2 :=
  matchesUpTo_mul_val (by ring) mU mU (by decide)
private lemma mP2 : MatchesUpTo 32 ((eulerProdPow ℤ 5 * eulerProdPow ℤ 7) ^ 2) valP2 :=
  matchesUpTo_mul_val (by ring) mP mP (by decide)
private lemma mP3 : MatchesUpTo 32 ((eulerProdPow ℤ 5 * eulerProdPow ℤ 7) ^ 3) valP3 :=
  matchesUpTo_mul_val (by ring) mP2 mP (by decide)
private lemma mP4 : MatchesUpTo 32 ((eulerProdPow ℤ 5 * eulerProdPow ℤ 7) ^ 4) valP4 :=
  matchesUpTo_mul_val (by ring) mP2 mP2 (by decide)
private lemma mP5 : MatchesUpTo 32 ((eulerProdPow ℤ 5 * eulerProdPow ℤ 7) ^ 5) valP5 :=
  matchesUpTo_mul_val (by ring) mP4 mP (by decide)
private lemma mP6 : MatchesUpTo 32 ((eulerProdPow ℤ 5 * eulerProdPow ℤ 7) ^ 6) valP6 :=
  matchesUpTo_mul_val (by ring) mP4 mP2 (by decide)
private lemma mP7 : MatchesUpTo 32 ((eulerProdPow ℤ 5 * eulerProdPow ℤ 7) ^ 7) valP7 :=
  matchesUpTo_mul_val (by ring) mP6 mP (by decide)
private lemma mP8 : MatchesUpTo 32 ((eulerProdPow ℤ 5 * eulerProdPow ℤ 7) ^ 8) valP8 :=
  matchesUpTo_mul_val (by ring) mP4 mP4 (by decide)
private lemma mQ2 : MatchesUpTo 32 ((eulerProd ℤ * eulerProdPow ℤ 35) ^ 2) valQ2 :=
  matchesUpTo_mul_val (by ring) mQ mQ (by decide)
private lemma mQ3 : MatchesUpTo 32 ((eulerProd ℤ * eulerProdPow ℤ 35) ^ 3) valQ3 :=
  matchesUpTo_mul_val (by ring) mQ2 mQ (by decide)
private lemma mQ4 : MatchesUpTo 32 ((eulerProd ℤ * eulerProdPow ℤ 35) ^ 4) valQ4 :=
  matchesUpTo_mul_val (by ring) mQ2 mQ2 (by decide)
private lemma mQ5 : MatchesUpTo 32 ((eulerProd ℤ * eulerProdPow ℤ 35) ^ 5) valQ5 :=
  matchesUpTo_mul_val (by ring) mQ4 mQ (by decide)
private lemma mQ6 : MatchesUpTo 32 ((eulerProd ℤ * eulerProdPow ℤ 35) ^ 6) valQ6 :=
  matchesUpTo_mul_val (by ring) mQ4 mQ2 (by decide)
private lemma mQ7 : MatchesUpTo 32 ((eulerProd ℤ * eulerProdPow ℤ 35) ^ 7) valQ7 :=
  matchesUpTo_mul_val (by ring) mQ6 mQ (by decide)
private lemma mQ8 : MatchesUpTo 32 ((eulerProd ℤ * eulerProdPow ℤ 35) ^ 8) valQ8 :=
  matchesUpTo_mul_val (by ring) mQ4 mQ4 (by decide)

end SharedZTrunc32

/-! ### Section 3: Book p. 55 Block 4, `n = 7` (`LN_p055_mod_b4_n7`) -/

section Block4N7

private noncomputable def b4_e1 : Form35 1 :=
  evenForm35 (vec35 2 2 0 0) (by decide) (by decide) (by decide) (by decide)
private noncomputable def b4_e2 : Form35 1 :=
  evenForm35 (vec35 0 0 2 2) (by decide) (by decide) (by decide) (by decide)
private noncomputable def b4_e3 : Form35 1 :=
  evenForm35 (vec35 1 1 1 1) (by decide) (by decide) (by decide) (by decide)
private noncomputable def b4_e4 : Form35 1 :=
  evenForm35 (vec35 0 2 2 0) (by decide) (by decide) (by decide) (by decide)
private noncomputable def b4_e5 : Form35 1 :=
  evenForm35 (vec35 2 0 0 2) (by decide) (by decide) (by decide) (by decide)

private noncomputable def b4_o1 : Form35 charQ35 :=
  oddForm35 (vec35 0 2 2 0) (by decide) (by decide) (by decide) (by decide)
private noncomputable def b4_o2 : Form35 charQ35 :=
  oddForm35 (vec35 3 (-1) (-1) 3) (by decide) (by decide) (by decide) (by decide)

private def valAb4 : ZTrunc :=
  [1, -1, -1, 0, 0, 0, 1, 2, 0, 0, -2, 1, -1, 0, 0, -2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 2, 0, -2, 0, 0, 1, -1, 0]
private def valAb4_2 : ZTrunc :=
  [1, -2, -1, 2, 1, 0, 2, 2, -6, -4, -4, 6, 1, 4, 6, -4, 0, -2, 2, -4, 6, -10, -1, -6, -3, 12, -6, 0, 8, 12, 2, 2, -2]
private def valAb4_4 : ZTrunc :=
  [1, -4, 2, 8, -5, -8, 6, 0, -23, 20, 32, 16, -38, -24, -10, -64, 26, 92, 100, -40, 12, -128, -78, 0, 25, 152, -100, 48, -50, 40, -108, 256, 64]
private def valCb4_2 : ZTrunc :=
  [1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
private def valCb4_4 : ZTrunc :=
  [1, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0]
private def valP5Q : ZTrunc :=
  [1, -1, -1, 0, 0, -4, 5, 1, 5, 5, 0, -5, 9, -25, -25, 9, -15, 0, 25, 35, 25, 55, -59, 40, 0, -51, -88, 26, -30, -20, -56, 0, 99]
private def valPQ5 : ZTrunc :=
  [1, -5, 5, 10, -15, -7, 0, 19, 10, -10, 4, -20, -28, 0, 34, 7, 65, -24, -40, 7, -49, 10, -77, -20, 81, 147, 45, 49, -140, -17, -77, -255, 153]
private def valLhsB4 : ZTrunc :=
  [1, -5, 5, 5, 0, -11, 44, -50, -64, 40, 49, 0, -45, -137, 184, 185, 37, 215, -49, -439, -240, -418, -155, 495, -44, 245, 64, 825, 18, -165, -754, 343, -245]

/-- Catalog ID: LN_p055_mod_b4_n7
**Book p. 55 Level-35 Schläfli Modular Equation (Block 4, `n = 7`)** (cleared form over any
commutative ring `R`):
clearing denominators in `(uv)² + (7/(uv))² - 5 = (v/u)³ - (u/v)³ - 5 ((v/u)² + (u/v)²)` with
`u = η(τ)/η(7τ)` and `v = η(5τ)/η(35τ)` yields
`((f₁ f₅)⁴ - 5 q³ (f₁ f₅ f₇ f₃₅)² + 49 q⁶ (f₇ f₃₅)⁴) (f₁ f₅ f₇ f₃₅) =`
`  (f₅ f₇)⁶ - q⁶ (f₁ f₃₅)⁶ - 5 q (f₅ f₇)⁵ (f₁ f₃₅) - 5 q⁵ (f₅ f₇) (f₁ f₃₅)⁵`. -/
theorem LN_p055_mod_b4_n7 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f7 : R⟦X⟧ := eulerProdPow R 7
    let f35 : R⟦X⟧ := eulerProdPow R 35
    ((f1 * f5) ^ 4 - 5 * X ^ 3 * (f1 * f5 * f7 * f35) ^ 2 + 49 * X ^ 6 * (f7 * f35) ^ 4) *
        (f1 * f5 * f7 * f35) =
      (f5 * f7) ^ 6 - X ^ 6 * (f1 * f35) ^ 6 - 5 * X * (f5 * f7) ^ 5 * (f1 * f35) -
        5 * X ^ 5 * (f5 * f7) * (f1 * f35) ^ 5 := by
  suffices hZ :
      let f1 : ℤ⟦X⟧ := eulerProd ℤ
      let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
      let f7 : ℤ⟦X⟧ := eulerProdPow ℤ 7
      let f35 : ℤ⟦X⟧ := eulerProdPow ℤ 35
      ((f1 * f5) ^ 4 - 5 * X ^ 3 * (f1 * f5 * f7 * f35) ^ 2 + 49 * X ^ 6 * (f7 * f35) ^ 4) *
          (f1 * f5 * f7 * f35) =
        (f5 * f7) ^ 6 - X ^ 6 * (f1 * f35) ^ 6 - 5 * X * (f5 * f7) ^ 5 * (f1 * f35) -
          5 * X ^ 5 * (f5 * f7) * (f1 * f35) ^ 5 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow] using h
  set f1 : ℤ⟦X⟧ := eulerProd ℤ
  set f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
  set f7 : ℤ⟦X⟧ := eulerProdPow ℤ 7
  set f35 : ℤ⟦X⟧ := eulerProdPow ℤ 35
  set U : ℤ⟦X⟧ := f1 * f5 * f7 * f35
  set LHS : ℤ⟦X⟧ :=
    ((f1 * f5) ^ 4 - 5 * X ^ 3 * U ^ 2 + 49 * X ^ 6 * (f7 * f35) ^ 4) * U
  set Pe : ℤ⟦X⟧ :=
    X * LHS + 5 * X ^ 2 * (f5 * f7) ^ 5 * (f1 * f35) + 5 * X ^ 6 * (f5 * f7) * (f1 * f35) ^ 5
  set Po : ℤ⟦X⟧ := X ^ 7 * (f1 * f35) ^ 6 - X * (f5 * f7) ^ 6
  let Fe : Form35 1 :=
    ((((b4_e1.add (b4_e2.smul 49)).sub (b4_e3.smul 5)).add (b4_e4.smul 5)).add (b4_e5.smul 5))
  let Fo : Form35 charQ35 := b4_o2.sub b4_o1
  have h1T : (1 : CongruenceSubgroup.Gamma0 35 →* ℂˣ) ⟨ModularGroup.T, T_mem_gamma0 35⟩ = 1 :=
    rfl
  have hqe : PowerSeries.map (Int.castRingHom ℂ) U * qExpansion 1 Fe.toFun =
      PowerSeries.map (Int.castRingHom ℂ) Pe := by
    have hq_exp : qExpansion 1 Fe.toFun =
        qExpansion 1 b4_e1.toFun + (49 : ℂ) • qExpansion 1 b4_e2.toFun -
          (5 : ℂ) • qExpansion 1 b4_e3.toFun + (5 : ℂ) • qExpansion 1 b4_e4.toFun +
          (5 : ℂ) • qExpansion 1 b4_e5.toFun := by
      dsimp only [Fe]
      simp only [Form35.qExpansion_add h1T, Form35.qExpansion_sub h1T, Form35.qExpansion_smul h1T]
    rw [hq_exp]
    dsimp only [Pe, LHS, U, f1, f5, f7, f35]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow, Algebra.smul_def]
    have hc1 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 2 2 0 0 δ) 1 1 (by decide) (by decide)
    have hc2 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 0 0 2 2 δ) 7 1 (by decide) (by decide)
    have hc3 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 1 1 1 1 δ) 4 1 (by decide) (by decide)
    have hc4 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 0 2 2 0 δ) 2 1 (by decide) (by decide)
    have hc5 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 2 0 0 2 δ) 6 1 (by decide) (by decide)
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 1 *
      qExpansion 1 b4_e1.toFun = _ at hc1
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 1 *
      qExpansion 1 b4_e2.toFun = _ at hc2
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 1 *
      qExpansion 1 b4_e3.toFun = _ at hc3
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 1 *
      qExpansion 1 b4_e4.toFun = _ at hc4
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 1 *
      qExpansion 1 b4_e5.toFun = _ at hc5
    norm_num [vec35] at hc1 hc2 hc3 hc4 hc5
    linear_combination hc1 + 49 * hc2 - 5 * hc3 + 5 * hc4 + 5 * hc5
  have hqo : PowerSeries.map (Int.castRingHom ℂ) U * qExpansion 1 Fo.toFun =
      PowerSeries.map (Int.castRingHom ℂ) Po := by
    have hq_exp : qExpansion 1 Fo.toFun =
        qExpansion 1 b4_o2.toFun - qExpansion 1 b4_o1.toFun := by
      dsimp only [Fo]
      exact Form35.qExpansion_sub charQ35_T b4_o2 b4_o1
    rw [hq_exp]
    dsimp only [Po, U, f1, f5, f7, f35]
    simp only [map_sub, map_mul, map_pow, PowerSeries.map_X, map_eulerProd, map_eulerProdPow]
    have ho1 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 0 2 2 0 δ + rQ35 δ) 1 1
      (by decide) (by decide)
    have ho2 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 3 (-1) (-1) 3 δ + rQ35 δ) 7 1
      (by decide) (by decide)
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 1 *
      qExpansion 1 b4_o1.toFun = _ at ho1
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 1 *
      qExpansion 1 b4_o2.toFun = _ at ho2
    norm_num [vec35, rQ35] at ho1 ho2
    linear_combination ho2 - ho1
  have hmatch : MatchesUpTo 32 (Pe + Po) (List.replicate 33 0) := by
    have hA : MatchesUpTo 32 (f1 * f5) valAb4 := matchesUpTo_mul_val rfl mF1 mF5 (by decide)
    have hA2 : MatchesUpTo 32 ((f1 * f5) ^ 2) valAb4_2 :=
      matchesUpTo_mul_val (by ring) hA hA (by decide)
    have hA4 : MatchesUpTo 32 ((f1 * f5) ^ 4) valAb4_4 :=
      matchesUpTo_mul_val (by ring) hA2 hA2 (by decide)
    have hC : MatchesUpTo 32 (f7 * f35) valF7 := matchesUpTo_mul_val rfl mF7 mF35 (by decide)
    have hC2 : MatchesUpTo 32 ((f7 * f35) ^ 2) valCb4_2 :=
      matchesUpTo_mul_val (by ring) hC hC (by decide)
    have hC4 : MatchesUpTo 32 ((f7 * f35) ^ 4) valCb4_4 :=
      matchesUpTo_mul_val (by ring) hC2 hC2 (by decide)
    have hLHS : MatchesUpTo 32 LHS valLhsB4 :=
      matchesUpTo_mul_val rfl
        (matchesUpTo_add (matchesUpTo_sub hA4 (matchesUpTo_ofNat_X_pow_mul (m := 3) 5 mU2))
          (matchesUpTo_ofNat_X_pow_mul (m := 6) 49 hC4))
        mU (by decide)
    have hP5Q : MatchesUpTo 32 ((f5 * f7) ^ 5 * (f1 * f35)) valP5Q :=
      matchesUpTo_mul_val rfl mP5 mQ (by decide)
    have hPQ5 : MatchesUpTo 32 ((f5 * f7) * (f1 * f35) ^ 5) valPQ5 :=
      matchesUpTo_mul_val rfl mP mQ5 (by decide)
    have hPe : MatchesUpTo 32 Pe
        (ztAdd 32 (ztAdd 32 (ztShift 32 1 valLhsB4) (ztSmul 32 5 (ztShift 32 2 valP5Q)))
          (ztSmul 32 5 (ztShift 32 6 valPQ5))) :=
      matchesUpTo_add
        (matchesUpTo_add (matchesUpTo_X_mul hLHS)
          (by simpa only [mul_assoc] using matchesUpTo_ofNat_X_pow_mul (m := 2) 5 hP5Q))
        (by simpa only [mul_assoc] using matchesUpTo_ofNat_X_pow_mul (m := 6) 5 hPQ5)
    have hPo : MatchesUpTo 32 Po (ztSub 32 (ztShift 32 7 valQ6) (ztShift 32 1 valP6)) :=
      matchesUpTo_sub (matchesUpTo_X_pow_mul (k := 7) mQ6) (matchesUpTo_X_mul mP6)
    exact matchesUpTo_of_eq (matchesUpTo_add hPe hPo) (by decide)
  have hne : (Pe - Po).coeff 1 ≠ 0 := by
    have h0_1 : (5 * X ^ 2 * (f5 * f7) ^ 5 * (f1 * f35)).coeff 1 = 0 := by
      rw [show 5 * X ^ 2 * (f5 * f7) ^ 5 * (f1 * f35) =
        X ^ 2 * (5 * (f5 * f7) ^ 5 * (f1 * f35)) by ring, PowerSeries.coeff_X_pow_mul']
      simp
    have h0_2 : (5 * X ^ 6 * (f5 * f7) * (f1 * f35) ^ 5).coeff 1 = 0 := by
      rw [show 5 * X ^ 6 * (f5 * f7) * (f1 * f35) ^ 5 =
        X ^ 6 * (5 * (f5 * f7) * (f1 * f35) ^ 5) by ring, PowerSeries.coeff_X_pow_mul']
      simp
    have h0_3 : (X ^ 7 * (f1 * f35) ^ 6).coeff 1 = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']; simp
    have h1 : (Pe - Po).coeff 1 = 2 := by
      dsimp only [Pe, Po]
      rw [map_sub, map_add, map_add, map_sub, h0_1, h0_2, h0_3, add_zero, add_zero,
        zero_sub, sub_neg_eq_add,
        show (X : ℤ⟦X⟧) * LHS = X ^ 1 * LHS by rw [pow_one], PowerSeries.coeff_X_pow_mul',
        show (X : ℤ⟦X⟧) * (f5 * f7) ^ 6 = X ^ 1 * (f5 * f7) ^ 6 by rw [pow_one],
        PowerSeries.coeff_X_pow_mul']
      simp [LHS, U, f1, f5, f7, f35, PowerSeries.coeff_zero_eq_constantCoeff]
    rw [h1]; decide
  have hsum0 : Pe + Po = 0 :=
    powerSeries_add_eq_zero_of_level35_quad_sturm charQ35_sq charQ35_T
      (by simp [U, f1, f5, f7, f35]) hqe hqo hmatch rfl hne
  have hXmul : X * (LHS - ((f5 * f7) ^ 6 - X ^ 6 * (f1 * f35) ^ 6 -
      5 * X * (f5 * f7) ^ 5 * (f1 * f35) - 5 * X ^ 5 * (f5 * f7) * (f1 * f35) ^ 5)) = 0 := by
    linear_combination hsum0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hXmul).resolve_left PowerSeries.X_ne_zero)

end Block4N7

/-! ### Section 4: Book p. 55 Block 1, `n = 7` (`LN_p055_mod_b1_n7`) -/

section Block1N7

private noncomputable def b1_e1 : Form35 1 :=
  evenForm35 (vec35 (-1) 3 3 (-1)) (by decide) (by decide) (by decide) (by decide)
private noncomputable def b1_e2 : Form35 1 :=
  evenForm35 (vec35 3 (-1) (-1) 3) (by decide) (by decide) (by decide) (by decide)

private noncomputable def b1_o1 : Form35 charQ35 :=
  oddForm35 (vec35 3 (-1) 2 0) (by decide) (by decide) (by decide) (by decide)
private noncomputable def b1_o2 : Form35 charQ35 :=
  oddForm35 (vec35 0 2 (-1) 3) (by decide) (by decide) (by decide) (by decide)
private noncomputable def b1_o5 : Form35 charQ35 :=
  oddForm35 (vec35 1 1 1 1) (by decide) (by decide) (by decide) (by decide)
private noncomputable def b1_o6 : Form35 charQ35 :=
  oddForm35 (vec35 2 0 0 2) (by decide) (by decide) (by decide) (by decide)

private def valAb1 : ZTrunc :=
  [1, -1, -1, 0, 0, 1, 0, 0, 1, 1, 0, 0, -2, 0, -2, 0, 1, 0, 0, 0, 0, -1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]
private def valAb1_2 : ZTrunc :=
  [1, -2, -1, 2, 1, 2, -2, -2, 2, 0, -3, -2, -4, 6, 2, 4, 7, -4, -1, -4, -4, -4, 2, -6, 2, 2, 10, 0, -4, -2, -2, 8, 1]
private def valAb1_4 : ZTrunc :=
  [1, -4, 2, 8, -5, -4, -10, 4, 25, -8, -18, 4, 6, 36, -30, -52, 18, -20, 56, 32, -15, 44, -14, -56, 12, -84, -38, -36, -30, 224, 108, 112, -81]
private def valAb1_6 : ZTrunc :=
  [1, -6, 9, 10, -30, 0, 11, 36, 36, -124, -42, 126, 49, 24, -243, -76, 441, -18, -56, -294, -360, 568, -6, -180, 392, -324, 441, 252, -720, 540, -1389, -816, 558]
private def valCb1_2 : ZTrunc :=
  [1, 0, 0, 0, 0, -2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, -2, 0, 0]
private def valCb1_4 : ZTrunc :=
  [1, 0, 0, 0, 0, -4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 8, 0, 0, 0, 0, -5, 0, 0, 0, 0, -4, 0, 0, 0, 0, -10, 0, 0]
private def valCb1_6 : ZTrunc :=
  [1, 0, 0, 0, 0, -6, 0, 0, 0, 0, 9, 0, 0, 0, 0, 10, 0, 0, 0, 0, -30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0]
private def valP6Q2 : ZTrunc :=
  [1, -2, -1, 2, 1, -4, 10, 0, -2, -2, -14, -12, 15, -28, -3, 86, 3, 20, 35, -10, -93, -52, -236, 70, 50, -40, 127, 336, 168, 0, -46, -110, 133]
private def valP2Q6 : ZTrunc :=
  [1, -6, 9, 10, -30, -2, 23, 22, -8, -28, -3, -10, -40, 34, 121, -10, 36, -166, -100, 100, -75, 8, 86, 118, 207, 250, -389, -118, -581, -222, 92, 10, 1257]
private def valP7Q : ZTrunc :=
  [1, -1, -1, 0, 0, -6, 7, 1, 7, 7, 7, -14, 20, -49, -42, 6, -21, -35, 98, 70, 63, 168, -104, 42, 0, -238, -370, 210, -336, 28, 0, 203, 245]
private def valPQ7 : ZTrunc :=
  [1, -7, 14, 7, -49, 20, 42, 26, -49, -98, 69, 0, 51, 112, -22, -161, -70, -110, 0, 365, 70, 212, -406, -77, 218, -461, -233, -140, 337, 882, 623, -583, 544]
private def valP5Q3 : ZTrunc :=
  [1, -3, 0, 5, 0, -5, 8, -5, -10, 0, -11, 20, 25, -15, 5, 64, -65, -45, -50, -25, 0, -2, 75, 250, 120, -121, 8, -220, 0, -435, -200, 187, 305]
private def valP3Q5 : ZTrunc :=
  [1, -5, 5, 10, -15, -9, 10, 7, 0, 10, -3, 15, -53, -50, 50, 33, 50, -21, 15, 70, -30, -250, 26, -110, -45, 286, 125, 410, 130, -275, -550, -210, -413]
private def valLhsB1 : ZTrunc :=
  [1, -7, 14, 7, -49, 20, 42, 20, 118, -307, -98, 294, -69, -890, 706, 945, 769, -336, 434, -1511, -2224, -287, -1076, 2226, 819, -76, -14, 4368, -6153, 6714, 1930, -1526, 2155]

/-- Catalog ID: LN_p055_mod_b1_n7
**Book p. 55 Level-35 Schläfli Modular Equation (Block 1, `n = 7`)** (cleared form over any
commutative ring `R`):
clearing denominators in
`(uv)³ + (5/(uv))³ = -((u/v)⁴ - (v/u)⁴) - 7 ((u/v)³ + (v/u)³) - 7 ((u/v)² - (v/u)²) + 14 (v/u + u/v)`
with `u = η(τ)/η(5τ)` and `v = η(7τ)/η(35τ)` yields
`((f₁ f₇)⁶ + 125 q⁸ (f₅ f₃₅)⁶) (f₁ f₅ f₇ f₃₅) =`
`  P⁸ - q⁸ Q⁸ - 7 q P⁷ Q - 7 q⁷ P Q⁷ + 7 q² P⁶ Q² - 7 q⁶ P² Q⁶ + 14 q³ P⁵ Q³ + 14 q⁵ P³ Q⁵`
where `P = f₅ f₇` and `Q = f₁ f₃₅`. -/
theorem LN_p055_mod_b1_n7 (R : Type*) [CommRing R] :
    let f1 : R⟦X⟧ := eulerProd R
    let f5 : R⟦X⟧ := eulerProdPow R 5
    let f7 : R⟦X⟧ := eulerProdPow R 7
    let f35 : R⟦X⟧ := eulerProdPow R 35
    let P : R⟦X⟧ := f5 * f7
    let Q : R⟦X⟧ := f1 * f35
    ((f1 * f7) ^ 6 + 125 * X ^ 8 * (f5 * f35) ^ 6) * (f1 * f5 * f7 * f35) =
      P ^ 8 - X ^ 8 * Q ^ 8 - 7 * X * P ^ 7 * Q - 7 * X ^ 7 * P * Q ^ 7 +
        7 * X ^ 2 * P ^ 6 * Q ^ 2 - 7 * X ^ 6 * P ^ 2 * Q ^ 6 +
        14 * X ^ 3 * P ^ 5 * Q ^ 3 + 14 * X ^ 5 * P ^ 3 * Q ^ 5 := by
  suffices hZ :
      let f1 : ℤ⟦X⟧ := eulerProd ℤ
      let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
      let f7 : ℤ⟦X⟧ := eulerProdPow ℤ 7
      let f35 : ℤ⟦X⟧ := eulerProdPow ℤ 35
      let P : ℤ⟦X⟧ := f5 * f7
      let Q : ℤ⟦X⟧ := f1 * f35
      ((f1 * f7) ^ 6 + 125 * X ^ 8 * (f5 * f35) ^ 6) * (f1 * f5 * f7 * f35) =
        P ^ 8 - X ^ 8 * Q ^ 8 - 7 * X * P ^ 7 * Q - 7 * X ^ 7 * P * Q ^ 7 +
          7 * X ^ 2 * P ^ 6 * Q ^ 2 - 7 * X ^ 6 * P ^ 2 * Q ^ 6 +
          14 * X ^ 3 * P ^ 5 * Q ^ 3 + 14 * X ^ 5 * P ^ 3 * Q ^ 5 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow] using h
  set f1 : ℤ⟦X⟧ := eulerProd ℤ
  set f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
  set f7 : ℤ⟦X⟧ := eulerProdPow ℤ 7
  set f35 : ℤ⟦X⟧ := eulerProdPow ℤ 35
  set P : ℤ⟦X⟧ := f5 * f7
  set Q : ℤ⟦X⟧ := f1 * f35
  set U : ℤ⟦X⟧ := f1 * f5 * f7 * f35
  set LHS : ℤ⟦X⟧ := ((f1 * f7) ^ 6 + 125 * X ^ 8 * (f5 * f35) ^ 6) * U
  set Pe : ℤ⟦X⟧ :=
    X ^ 8 * Q ^ 8 - P ^ 8 - 7 * X ^ 2 * P ^ 6 * Q ^ 2 + 7 * X ^ 6 * P ^ 2 * Q ^ 6
  set Po : ℤ⟦X⟧ :=
    LHS + 7 * X * P ^ 7 * Q + 7 * X ^ 7 * P * Q ^ 7 -
      14 * X ^ 3 * P ^ 5 * Q ^ 3 - 14 * X ^ 5 * P ^ 3 * Q ^ 5
  let Fe : Form35 1 :=
    ((b1_e2.sub b1_e1).sub (b4_e4.smul 7)).add (b4_e5.smul 7)
  let Fo : Form35 charQ35 :=
    ((((b1_o1.add (b1_o2.smul 125)).add (b4_o1.smul 7)).add (b4_o2.smul 7)).sub
      (b1_o5.smul 14)).sub (b1_o6.smul 14)
  have h1T : (1 : CongruenceSubgroup.Gamma0 35 →* ℂˣ) ⟨ModularGroup.T, T_mem_gamma0 35⟩ = 1 :=
    rfl
  have hqe : PowerSeries.map (Int.castRingHom ℂ) (U ^ 2) * qExpansion 1 Fe.toFun =
      PowerSeries.map (Int.castRingHom ℂ) Pe := by
    have hq_exp : qExpansion 1 Fe.toFun =
        qExpansion 1 b1_e2.toFun - qExpansion 1 b1_e1.toFun -
          (7 : ℂ) • qExpansion 1 b4_e4.toFun + (7 : ℂ) • qExpansion 1 b4_e5.toFun := by
      dsimp only [Fe]
      simp only [Form35.qExpansion_add h1T, Form35.qExpansion_sub h1T, Form35.qExpansion_smul h1T]
    rw [hq_exp]
    dsimp only [Pe, P, Q, U, f1, f5, f7, f35]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow, Algebra.smul_def]
    have hc1 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 (-1) 3 3 (-1) δ) 0 2
      (by decide) (by decide)
    have hc2 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 3 (-1) (-1) 3 δ) 8 2
      (by decide) (by decide)
    have hc4 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 0 2 2 0 δ) 2 2
      (by decide) (by decide)
    have hc5 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 2 0 0 2 δ) 6 2
      (by decide) (by decide)
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 2 *
      qExpansion 1 b1_e1.toFun = _ at hc1
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 2 *
      qExpansion 1 b1_e2.toFun = _ at hc2
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 2 *
      qExpansion 1 b4_e4.toFun = _ at hc4
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 2 *
      qExpansion 1 b4_e5.toFun = _ at hc5
    norm_num [vec35] at hc1 hc2 hc4 hc5
    linear_combination hc2 - hc1 - 7 * hc4 + 7 * hc5
  have hqo : PowerSeries.map (Int.castRingHom ℂ) (U ^ 2) * qExpansion 1 Fo.toFun =
      PowerSeries.map (Int.castRingHom ℂ) Po := by
    have hq_exp : qExpansion 1 Fo.toFun =
        qExpansion 1 b1_o1.toFun + (125 : ℂ) • qExpansion 1 b1_o2.toFun +
          (7 : ℂ) • qExpansion 1 b4_o1.toFun + (7 : ℂ) • qExpansion 1 b4_o2.toFun -
          (14 : ℂ) • qExpansion 1 b1_o5.toFun - (14 : ℂ) • qExpansion 1 b1_o6.toFun := by
      dsimp only [Fo]
      simp only [Form35.qExpansion_add charQ35_T, Form35.qExpansion_sub charQ35_T,
        Form35.qExpansion_smul charQ35_T]
    rw [hq_exp]
    dsimp only [Po, LHS, P, Q, U, f1, f5, f7, f35]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      map_eulerProd, map_eulerProdPow, Algebra.smul_def]
    have ho1 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 3 (-1) 2 0 δ + rQ35 δ) 0 2
      (by decide) (by decide)
    have ho2 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 0 2 (-1) 3 δ + rQ35 δ) 8 2
      (by decide) (by decide)
    have ho3 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 0 2 2 0 δ + rQ35 δ) 1 2
      (by decide) (by decide)
    have ho4 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 3 (-1) (-1) 3 δ + rQ35 δ) 7 2
      (by decide) (by decide)
    have ho5 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 1 1 1 1 δ + rQ35 δ) 3 2
      (by decide) (by decide)
    have ho6 := etaQuotient35_qExp_cleared (fun δ ↦ 2 * vec35 2 0 0 2 δ + rQ35 δ) 5 2
      (by decide) (by decide)
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 2 *
      qExpansion 1 b1_o1.toFun = _ at ho1
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 2 *
      qExpansion 1 b1_o2.toFun = _ at ho2
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 2 *
      qExpansion 1 b4_o1.toFun = _ at ho3
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 2 *
      qExpansion 1 b4_o2.toFun = _ at ho4
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 2 *
      qExpansion 1 b1_o5.toFun = _ at ho5
    change (eulerProd ℂ * eulerProdPow ℂ 5 * eulerProdPow ℂ 7 * eulerProdPow ℂ 35) ^ 2 *
      qExpansion 1 b1_o6.toFun = _ at ho6
    norm_num [vec35, rQ35] at ho1 ho2 ho3 ho4 ho5 ho6
    linear_combination ho1 + 125 * ho2 + 7 * ho3 + 7 * ho4 - 14 * ho5 - 14 * ho6
  have hmatch : MatchesUpTo 32 (Pe + Po) (List.replicate 33 0) := by
    have hA : MatchesUpTo 32 (f1 * f7) valAb1 := matchesUpTo_mul_val rfl mF1 mF7 (by decide)
    have hA2 : MatchesUpTo 32 ((f1 * f7) ^ 2) valAb1_2 :=
      matchesUpTo_mul_val (by ring) hA hA (by decide)
    have hA4 : MatchesUpTo 32 ((f1 * f7) ^ 4) valAb1_4 :=
      matchesUpTo_mul_val (by ring) hA2 hA2 (by decide)
    have hA6 : MatchesUpTo 32 ((f1 * f7) ^ 6) valAb1_6 :=
      matchesUpTo_mul_val (by ring) hA4 hA2 (by decide)
    have hC : MatchesUpTo 32 (f5 * f35) valF5 := matchesUpTo_mul_val rfl mF5 mF35 (by decide)
    have hC2 : MatchesUpTo 32 ((f5 * f35) ^ 2) valCb1_2 :=
      matchesUpTo_mul_val (by ring) hC hC (by decide)
    have hC4 : MatchesUpTo 32 ((f5 * f35) ^ 4) valCb1_4 :=
      matchesUpTo_mul_val (by ring) hC2 hC2 (by decide)
    have hC6 : MatchesUpTo 32 ((f5 * f35) ^ 6) valCb1_6 :=
      matchesUpTo_mul_val (by ring) hC4 hC2 (by decide)
    have hLHS : MatchesUpTo 32 LHS valLhsB1 :=
      matchesUpTo_mul_val rfl
        (matchesUpTo_add hA6 (matchesUpTo_ofNat_X_pow_mul (m := 8) 125 hC6)) mU (by decide)
    have hP6Q2 : MatchesUpTo 32 (P ^ 6 * Q ^ 2) valP6Q2 :=
      matchesUpTo_mul_val rfl mP6 mQ2 (by decide)
    have hP2Q6 : MatchesUpTo 32 (P ^ 2 * Q ^ 6) valP2Q6 :=
      matchesUpTo_mul_val rfl mP2 mQ6 (by decide)
    have hP7Q : MatchesUpTo 32 (P ^ 7 * Q) valP7Q := matchesUpTo_mul_val rfl mP7 mQ (by decide)
    have hPQ7 : MatchesUpTo 32 (P * Q ^ 7) valPQ7 := matchesUpTo_mul_val rfl mP mQ7 (by decide)
    have hP5Q3 : MatchesUpTo 32 (P ^ 5 * Q ^ 3) valP5Q3 :=
      matchesUpTo_mul_val rfl mP5 mQ3 (by decide)
    have hP3Q5 : MatchesUpTo 32 (P ^ 3 * Q ^ 5) valP3Q5 :=
      matchesUpTo_mul_val rfl mP3 mQ5 (by decide)
    have hPe : MatchesUpTo 32 Pe
        (ztAdd 32 (ztSub 32 (ztSub 32 (ztShift 32 8 valQ8) valP8)
            (ztSmul 32 7 (ztShift 32 2 valP6Q2)))
          (ztSmul 32 7 (ztShift 32 6 valP2Q6))) :=
      matchesUpTo_add
        (matchesUpTo_sub (matchesUpTo_sub (matchesUpTo_X_pow_mul (k := 8) mQ8) mP8)
          (by simpa only [mul_assoc] using matchesUpTo_ofNat_X_pow_mul (m := 2) 7 hP6Q2))
        (by simpa only [mul_assoc] using matchesUpTo_ofNat_X_pow_mul (m := 6) 7 hP2Q6)
    have hPo : MatchesUpTo 32 Po
        (ztSub 32 (ztSub 32
            (ztAdd 32 (ztAdd 32 valLhsB1 (ztSmul 32 7 (ztShift 32 1 valP7Q)))
              (ztSmul 32 7 (ztShift 32 7 valPQ7)))
            (ztSmul 32 14 (ztShift 32 3 valP5Q3)))
          (ztSmul 32 14 (ztShift 32 5 valP3Q5))) :=
      matchesUpTo_sub
        (matchesUpTo_sub
          (matchesUpTo_add
            (matchesUpTo_add hLHS
              (by simpa only [mul_assoc] using matchesUpTo_ofNat_X_mul 7 hP7Q))
            (by simpa only [mul_assoc] using matchesUpTo_ofNat_X_pow_mul (m := 7) 7 hPQ7))
          (by simpa only [mul_assoc] using matchesUpTo_ofNat_X_pow_mul (m := 3) 14 hP5Q3))
        (by simpa only [mul_assoc] using matchesUpTo_ofNat_X_pow_mul (m := 5) 14 hP3Q5)
    exact matchesUpTo_of_eq (matchesUpTo_add hPe hPo) (by decide)
  have hne : (Pe - Po).coeff 0 ≠ 0 := by
    have h0 : (Pe - Po).coeff 0 = -2 := by
      dsimp only [Pe, Po, LHS, P, Q, U, f1, f5, f7, f35]
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [h0]; decide
  have hsum0 : Pe + Po = 0 :=
    powerSeries_add_eq_zero_of_level35_quad_sturm charQ35_sq charQ35_T
      (by simp [U, f1, f5, f7, f35]) hqe hqo hmatch rfl hne
  linear_combination hsum0

end Block1N7

end LostNotebook.Wave3.SturmModular
