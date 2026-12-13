/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP237.RRForms
public import LostNotebook.FortyIdentities.SturmP237.TruncCheck

/-!
# General Monomial Engine (`RRFactor`, `RRModPiece`, `rrMonomialPiece`, `rrA07SqPiece`)

Packages Rogers–Ramanujan `A`/`B` factors and `η`-quotients into level-`N` modular pieces
`RRModPiece N k` with exact `ℤ⟦X⟧` `q`-expansions, linear combinations, and kernel-checked
Sturm zero verification via `TruncCheck.Matches`.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open LostNotebook LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.FortyIdentities.SturmP237

/-! ### Section 1: `RRFactor` and `η`-Shift Bookkeeping -/

section RRFactorSec

/-- A single Rogers–Ramanujan `A`-factor or `B`-factor at level `N`. -/
structure RRFactor (N : ℕ) where
  isB : Bool
  r : ℕ
  s : ℕ
  hr : r ∣ N
  hs : s ∣ N
  hr0 : r ≠ 0
  hs0 : s ≠ 0
  hn5 : ¬ 5 ∣ r
  hcond : if isB then s ≤ r ∧ 5 ∣ r - s else 5 ∣ r + s

/-- Construct an `A`-factor `g(r τ) g(s τ) + h(r τ) h(s τ)` at level `N`. -/
def RRFactor.mkA {N : ℕ} (r s : ℕ) (hr : r ∣ N) (hs : s ∣ N) (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (h5 : 5 ∣ r + s) (hn5 : ¬ 5 ∣ r) : RRFactor N :=
  ⟨false, r, s, hr, hs, hr0, hs0, hn5, h5⟩

/-- Construct a `B`-factor `g(r τ) h(s τ) - h(r τ) g(s τ)` at level `N`. -/
def RRFactor.mkB {N : ℕ} (r s : ℕ) (hr : r ∣ N) (hs : s ∣ N) (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hle : s ≤ r) (h5 : 5 ∣ r - s) (hn5 : ¬ 5 ∣ r) : RRFactor N :=
  ⟨true, r, s, hr, hs, hr0, hs0, hn5, ⟨hle, h5⟩⟩

noncomputable def RRFactor.eval {N : ℕ} (F : RRFactor N) (τ : ℍ) : ℂ :=
  haveI : NeZero F.r := ⟨F.hr0⟩
  haveI : NeZero F.s := ⟨F.hs0⟩
  if F.isB then rrB F.r F.s τ else rrA F.r F.s τ

noncomputable def RRFactor.tilde {N : ℕ} (F : RRFactor N) (τ : ℍ) : ℂ :=
  haveI : NeZero F.r := ⟨F.hr0⟩
  haveI : NeZero F.s := ⟨F.hs0⟩
  F.eval τ * etaSq (scaleH F.r τ) ^ 5 * etaSq (scaleH F.s τ) ^ 5

noncomputable def RRFactor.fiveEta {N : ℕ} (F : RRFactor N) (τ : ℍ) : ℂ :=
  haveI : NeZero F.r := ⟨F.hr0⟩
  haveI : NeZero F.s := ⟨F.hs0⟩
  F.eval τ ^ 5 * etaSq (scaleH F.r τ) * etaSq (scaleH F.s τ)

def RRFactor.etaShift {N : ℕ} (F : RRFactor N) (δ : ℕ) : ℤ :=
  (if δ = F.r then 1 else 0) + (if δ = F.s then 1 else 0)

def RRFactor.qExpNum {N : ℕ} (F : RRFactor N) : ℤ :=
  if F.isB then 11 * (F.s : ℤ) - (F.r : ℤ) else -((F.r : ℤ) + (F.s : ℤ))

noncomputable def RRFactor.holPart {N : ℕ} (F : RRFactor N) (τ : ℍ) : ℂ :=
  haveI : NeZero F.r := ⟨F.hr0⟩
  haveI : NeZero F.s := ⟨F.hs0⟩
  if F.isB then
    rrG_hol (scaleH F.r τ) * rrH_hol (scaleH F.s τ) -
      Function.Periodic.qParam 1 τ ^ ((F.r - F.s) / 5) *
        (rrH_hol (scaleH F.r τ) * rrG_hol (scaleH F.s τ))
  else
    rrG_hol (scaleH F.r τ) * rrG_hol (scaleH F.s τ) +
      Function.Periodic.qParam 1 τ ^ ((F.r + F.s) / 5) *
        (rrH_hol (scaleH F.r τ) * rrH_hol (scaleH F.s τ))

noncomputable def RRFactor.formalSeries {N : ℕ} (F : RRFactor N) : ℤ⟦X⟧ :=
  if F.isB then
    (rogersG ℤ).expand F.r F.hr0 * (rogersH ℤ).expand F.s F.hs0 -
      X ^ ((F.r - F.s) / 5) * ((rogersH ℤ).expand F.r F.hr0 * (rogersG ℤ).expand F.s F.hs0)
  else
    (rogersG ℤ).expand F.r F.hr0 * (rogersG ℤ).expand F.s F.hs0 +
      X ^ ((F.r + F.s) / 5) * ((rogersH ℤ).expand F.r F.hr0 * (rogersH ℤ).expand F.s F.hs0)

lemma RRFactor.mdiff {N : ℕ} (F : RRFactor N) : MDiff F.eval := by
  rcases F with ⟨isB, r, s, _, _, hr0, hs0, _, _⟩
  have : NeZero r := ⟨hr0⟩; have : NeZero s := ⟨hs0⟩
  cases isB; exacts [rrA_mdiff r s, rrB_mdiff r s]

lemma RRFactor.tilde_slash_gamma0 {N : ℕ} [NeZero N] (F : RRFactor N)
    (γ : CongruenceSubgroup.Gamma0 N) : F.tilde ∣[(10 : ℤ)] γ.1 = F.tilde := by
  rcases F with ⟨isB, r, s, hr, hs, hr0, hs0, hn5, hcond⟩
  have : NeZero r := ⟨hr0⟩; have : NeZero s := ⟨hs0⟩
  cases isB
  · exact rrATilde_slash_gamma0 hr hs hcond hn5 γ
  · exact rrBTilde_slash_gamma0 hr hs hcond.1 hcond.2 hn5 γ

lemma RRFactor.fiveEta_slash_bdd {N : ℕ} (F : RRFactor N) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (F.fiveEta ∣[(2 : ℤ)] γ) := by
  rcases F with ⟨isB, r, s, _, _, hr0, hs0, _, _⟩
  have : NeZero r := ⟨hr0⟩; have : NeZero s := ⟨hs0⟩
  cases isB; exacts [rrA5_slash_bdd r s γ, rrB5_slash_bdd r s γ]

lemma RRFactor.eval_eq_exp_mul_holPart {N : ℕ} (F : RRFactor N) (τ : ℍ) :
    F.eval τ = Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (F.qExpNum : ℂ) / 60) *
      F.holPart τ := by
  rcases F with ⟨isB, r, s, _, _, hr0, hs0, _, hcond⟩
  have : NeZero r := ⟨hr0⟩; have : NeZero s := ⟨hs0⟩
  cases isB
  · simp only [RRFactor.eval, RRFactor.qExpNum, RRFactor.holPart, Bool.false_eq_true, ↓reduceIte,
      rrA, rrG_eq_exp_mul_hol, rrH_eq_exp_mul_hol, coe_scaleH]
    have hdiv5 : (5 : ℂ) * (((r + s) / 5 : ℕ) : ℂ) = (r : ℂ) + (s : ℂ) := by
      exact_mod_cast Nat.mul_div_cancel' hcond
    have he1 : Complex.exp (-(2 * ↑Real.pi * Complex.I * ((r : ℂ) * (τ : ℂ)) / 60)) *
        Complex.exp (-(2 * ↑Real.pi * Complex.I * ((s : ℂ) * (τ : ℂ)) / 60)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (-((r : ℤ) + (s : ℤ)) : ℤ) / 60) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (22 * ↑Real.pi * Complex.I * ((r : ℂ) * (τ : ℂ)) / 60) *
        Complex.exp (22 * ↑Real.pi * Complex.I * ((s : ℂ) * (τ : ℂ)) / 60) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (-((r : ℤ) + (s : ℤ)) : ℤ) / 60) *
          Function.Periodic.qParam 1 τ ^ ((r + s) / 5) := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1; push_cast; linear_combination -(2 * ↑Real.pi * Complex.I * (τ : ℂ) / 5) * hdiv5
    push_cast at he1 he2 ⊢
    linear_combination (rrG_hol (scaleH r τ) * rrG_hol (scaleH s τ)) * he1 +
      (rrH_hol (scaleH r τ) * rrH_hol (scaleH s τ)) * he2
  · simp only [RRFactor.eval, RRFactor.qExpNum, RRFactor.holPart, ↓reduceIte,
      rrB, rrG_eq_exp_mul_hol, rrH_eq_exp_mul_hol, coe_scaleH]
    have hdiv5 : (5 : ℂ) * (((r - s) / 5 : ℕ) : ℂ) = (r : ℂ) - (s : ℂ) := by
      have h := congrArg (Nat.cast (R := ℂ)) (Nat.mul_div_cancel' hcond.2)
      rw [Nat.cast_mul, Nat.cast_sub hcond.1] at h; simpa using h
    have he1 : Complex.exp (-(2 * ↑Real.pi * Complex.I * ((r : ℂ) * (τ : ℂ)) / 60)) *
        Complex.exp (22 * ↑Real.pi * Complex.I * ((s : ℂ) * (τ : ℂ)) / 60) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * ((11 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) / 60) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (22 * ↑Real.pi * Complex.I * ((r : ℂ) * (τ : ℂ)) / 60) *
        Complex.exp (-(2 * ↑Real.pi * Complex.I * ((s : ℂ) * (τ : ℂ)) / 60)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * ((11 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) / 60) *
          Function.Periodic.qParam 1 τ ^ ((r - s) / 5) := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1; push_cast; linear_combination -(2 * ↑Real.pi * Complex.I * (τ : ℂ) / 5) * hdiv5
    push_cast at he1 he2 ⊢
    linear_combination (rrG_hol (scaleH r τ) * rrH_hol (scaleH s τ)) * he1 -
      (rrH_hol (scaleH r τ) * rrG_hol (scaleH s τ)) * he2

lemma qParam_pow_props (v : ℕ) :
    Periodic ((fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) ∘ ofComplex) 1 ∧
    MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) ∧
    IsBoundedAtImInfty (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) ∧
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v)) 0 ∧
    qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) = (X : ℂ⟦X⟧) ^ v := by
  have hper : Periodic ((fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) ∘ ofComplex) 1 :=
    periodic_of_T fun τ ↦ by
      rw [modular_T_smul]
      simp [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]
  have hhol : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (show DifferentiableOn ℂ (fun z : ℂ ↦ Function.Periodic.qParam 1 z ^ v) upperHalfPlaneSet
      by fun_prop).congr fun z hz ↦ by simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]
  have hbdd : IsBoundedAtImInfty (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) :=
    ((UpperHalfPlane.qParam_tendsto_atImInfty one_pos).pow v).isBigO_one ℝ
  exact ⟨hper, hhol, hbdd, analyticAt_cuspFunction_zero one_pos hper hhol hbdd, qExpansion_qParam_pow v⟩

lemma periodic_mul {f g : ℍ → ℂ} (hf : Periodic (f ∘ ofComplex) 1)
    (hg : Periodic (g ∘ ofComplex) 1) : Periodic ((f * g) ∘ ofComplex) 1 := fun z ↦ by
  simpa [Function.comp_apply, Pi.mul_apply] using congrArg₂ (· * ·) (hf z) (hg z)

lemma periodic_add {f g : ℍ → ℂ} (hf : Periodic (f ∘ ofComplex) 1)
    (hg : Periodic (g ∘ ofComplex) 1) : Periodic ((f + g) ∘ ofComplex) 1 := fun z ↦ by
  simpa [Function.comp_apply, Pi.add_apply] using congrArg₂ (· + ·) (hf z) (hg z)

lemma periodic_sub {f g : ℍ → ℂ} (hf : Periodic (f ∘ ofComplex) 1)
    (hg : Periodic (g ∘ ofComplex) 1) : Periodic ((f - g) ∘ ofComplex) 1 := fun z ↦ by
  simpa [Function.comp_apply, Pi.sub_apply] using congrArg₂ (· - ·) (hf z) (hg z)

/-- Private bundle of periodicity, holomorphy, cusp boundedness, analyticity at 0, and `q`-expansion. -/
private structure HolQ (f : ℍ → ℂ) (P : ℂ⟦X⟧) : Prop where
  per : Periodic (f ∘ ofComplex) 1
  hol : MDiff f
  bdd : IsBoundedAtImInfty f
  ana : AnalyticAt ℂ (cuspFunction 1 f) 0
  qexp : qExpansion 1 f = P

private lemma HolQ.of_tuple {f : ℍ → ℂ} {P : ℂ⟦X⟧}
    (h : Periodic (f ∘ ofComplex) 1 ∧ MDiff f ∧ IsBoundedAtImInfty f ∧
      AnalyticAt ℂ (cuspFunction 1 f) 0 ∧ qExpansion 1 f = P) : HolQ f P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma HolQ.to_tuple {f : ℍ → ℂ} {P : ℂ⟦X⟧} (h : HolQ f P) :
    Periodic (f ∘ ofComplex) 1 ∧ MDiff f ∧ IsBoundedAtImInfty f ∧
      AnalyticAt ℂ (cuspFunction 1 f) 0 ∧ qExpansion 1 f = P :=
  ⟨h.per, h.hol, h.bdd, h.ana, h.qexp⟩

private lemma HolQ.one : HolQ (1 : ℍ → ℂ) 1 :=
  ⟨fun _ ↦ rfl, mdifferentiable_const, Filter.const_boundedAtFilter atImInfty (1 : ℂ),
    analyticAt_cuspFunction_zero one_pos (fun _ ↦ rfl) mdifferentiable_const
      (Filter.const_boundedAtFilter atImInfty (1 : ℂ)),
    by have h := qExpansion_qParam_pow 0; simp only [pow_zero] at h; exact h⟩

private lemma HolQ.mul {f g : ℍ → ℂ} {P Q : ℂ⟦X⟧} (hf : HolQ f P) (hg : HolQ g Q) :
    HolQ (f * g) (P * Q) :=
  ⟨periodic_mul hf.per hg.per, hf.hol.mul hg.hol, hf.bdd.mul hg.bdd,
    analyticAt_cuspFunction_zero one_pos (periodic_mul hf.per hg.per) (hf.hol.mul hg.hol)
      (hf.bdd.mul hg.bdd),
    by rw [UpperHalfPlane.qExpansion_mul hf.ana hg.ana, hf.qexp, hg.qexp]⟩

private lemma HolQ.add {f g : ℍ → ℂ} {P Q : ℂ⟦X⟧} (hf : HolQ f P) (hg : HolQ g Q) :
    HolQ (f + g) (P + Q) :=
  ⟨periodic_add hf.per hg.per, hf.hol.add hg.hol, hf.bdd.add hg.bdd,
    analyticAt_cuspFunction_zero one_pos (periodic_add hf.per hg.per) (hf.hol.add hg.hol)
      (hf.bdd.add hg.bdd),
    by rw [UpperHalfPlane.qExpansion_add hf.ana hg.ana, hf.qexp, hg.qexp]⟩

private lemma HolQ.sub {f g : ℍ → ℂ} {P Q : ℂ⟦X⟧} (hf : HolQ f P) (hg : HolQ g Q) :
    HolQ (f - g) (P - Q) :=
  ⟨periodic_sub hf.per hg.per, hf.hol.sub hg.hol, hf.bdd.sub hg.bdd,
    analyticAt_cuspFunction_zero one_pos (periodic_sub hf.per hg.per) (hf.hol.sub hg.hol)
      (hf.bdd.sub hg.bdd),
    by rw [UpperHalfPlane.qExpansion_sub hf.ana hg.ana, hf.qexp, hg.qexp]⟩

private lemma HolQ.congr {f g : ℍ → ℂ} {P Q : ℂ⟦X⟧} (h : HolQ f P) (hfg : f = g) (hPQ : P = Q) :
    HolQ g Q := hfg ▸ hPQ ▸ h

private lemma holQ_rrG_scale (r : ℕ) [NeZero r] :
    HolQ (fun τ : ℍ ↦ rrG_hol (scaleH r τ)) ((rogersG ℂ).expand r (NeZero.ne r)) := by
  have h := HolQ.of_tuple (analyticAt_and_qExpansion_scale r (periodic_of_T rrG_hol_T)
    rrG_hol_mdiff isBoundedAtImInfty_rrG_hol)
  rwa [qExpansion_rrG_hol] at h

private lemma holQ_rrH_scale (r : ℕ) [NeZero r] :
    HolQ (fun τ : ℍ ↦ rrH_hol (scaleH r τ)) ((rogersH ℂ).expand r (NeZero.ne r)) := by
  have h := HolQ.of_tuple (analyticAt_and_qExpansion_scale r (periodic_of_T rrH_hol_T)
    rrH_hol_mdiff isBoundedAtImInfty_rrH_hol)
  rwa [qExpansion_rrH_hol] at h

lemma RRFactor.holPart_props {N : ℕ} (F : RRFactor N) :
    Periodic (F.holPart ∘ ofComplex) 1 ∧
    MDiff F.holPart ∧
    IsBoundedAtImInfty F.holPart ∧
    AnalyticAt ℂ (cuspFunction 1 F.holPart) 0 ∧
    qExpansion 1 F.holPart = PowerSeries.map (Int.castRingHom ℂ) F.formalSeries := by
  rcases F with ⟨isB, r, s, hr, hs, hr0, hs0, hn5, hcond⟩
  have : NeZero r := ⟨hr0⟩; have : NeZero s := ⟨hs0⟩
  cases isB
  · exact (((holQ_rrG_scale r).mul (holQ_rrG_scale s)).add
      ((HolQ.of_tuple (qParam_pow_props ((r + s) / 5))).mul
        ((holQ_rrH_scale r).mul (holQ_rrH_scale s)))).congr (by ext τ; rfl) (by
      simp [RRFactor.formalSeries, map_add, map_mul, map_pow, PowerSeries.map_X,
        map_rogersG, map_rogersH]) |>.to_tuple
  · exact (((holQ_rrG_scale r).mul (holQ_rrH_scale s)).sub
      ((HolQ.of_tuple (qParam_pow_props ((r - s) / 5))).mul
        ((holQ_rrH_scale r).mul (holQ_rrG_scale s)))).congr (by ext τ; rfl) (by
      simp [RRFactor.formalSeries, map_sub, map_mul, map_pow, PowerSeries.map_X,
        map_rogersG, map_rogersH]) |>.to_tuple

/-- Shifted exponent `mTilde L m δ = m δ - 5 * ∑_{F ∈ L} F.etaShift δ`. -/
def mTilde {N : ℕ} (L : List (RRFactor N)) (m : ℕ → ℤ) (δ : ℕ) : ℤ :=
  m δ - 5 * (L.map (fun F ↦ F.etaShift δ)).sum

/-- Remaining `η`-exponent for 5th-power cusp check:
`rRem L m δ = 10 * m δ - 2 * ∑_{F ∈ L} F.etaShift δ`. -/
def rRem {N : ℕ} (L : List (RRFactor N)) (m : ℕ → ℤ) (δ : ℕ) : ℤ :=
  10 * m δ - 2 * (L.map (fun F ↦ F.etaShift δ)).sum

/-- Monomial function `(∏_{F ∈ L} F.eval) * etaQuotient N (2 m)`. -/
noncomputable def rrMonomial (N : ℕ) (L : List (RRFactor N)) (m : ℕ → ℤ) (τ : ℍ) : ℂ :=
  (L.map (fun F ↦ F.eval τ)).prod * etaQuotient N (fun δ ↦ 2 * m δ) τ

private lemma etaQuotient_single {N d : ℕ} [NeZero N] (hd : d ∈ N.divisors) (e : ℤ) (τ : ℍ) :
    etaQuotient N (fun δ ↦ if δ = d then e else 0) τ = ModularForm.eta ((d : ℂ) * (τ : ℂ)) ^ e := by
  rw [etaQuotient, Finset.prod_eq_single d]
  · simp
  · intro δ _ hne; simp [hne]
  · intro h; exact absurd hd h

lemma etaQuotient_add {N : ℕ} [NeZero N] (r₁ r₂ : ℕ → ℤ) (τ : ℍ) :
    etaQuotient N (fun δ ↦ r₁ δ + r₂ δ) τ = etaQuotient N r₁ τ * etaQuotient N r₂ τ := by
  simp only [etaQuotient, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ hδ ↦ zpow_add₀ (ModularForm.eta_ne_zero (by
    simpa [mul_im] using mul_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)) τ.im_pos)) _ _

private lemma prod_eta_zpow_shift {N : ℕ} [NeZero N] (r s : ℕ) (hr : r ∣ N) (hs : s ∣ N)
    (c : ℤ) (τ : ℍ) :
    etaQuotient N (fun δ ↦ c * ((if δ = r then (1 : ℤ) else 0) + (if δ = s then (1 : ℤ) else 0))) τ =
      ModularForm.eta ((r : ℂ) * (τ : ℂ)) ^ c * ModularForm.eta ((s : ℂ) * (τ : ℂ)) ^ c := by
  have heq : (fun δ ↦ c * ((if δ = r then (1 : ℤ) else 0) + (if δ = s then (1 : ℤ) else 0))) =
      fun δ ↦ (if δ = r then c else 0) + (if δ = s then c else 0) := by ext δ; split_ifs <;> ring
  rw [heq, etaQuotient_add, etaQuotient_single (Nat.mem_divisors.mpr ⟨hr, NeZero.ne N⟩),
    etaQuotient_single (Nat.mem_divisors.mpr ⟨hs, NeZero.ne N⟩)]

private lemma sum_etaShift {N : ℕ} [NeZero N] (F : RRFactor N) :
    ∑ δ ∈ N.divisors, F.etaShift δ = 2 := by
  simp only [RRFactor.etaShift, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Nat.mem_divisors.mpr ⟨F.hr, NeZero.ne N⟩, Nat.mem_divisors.mpr ⟨F.hs, NeZero.ne N⟩, ↓reduceIte]
  norm_num

lemma sum_mTilde {N : ℕ} [NeZero N] (L : List (RRFactor N)) (m : ℕ → ℤ) :
    ∑ δ ∈ N.divisors, mTilde L m δ = (∑ δ ∈ N.divisors, m δ) - 10 * (L.length : ℤ) := by
  induction L with
  | nil => simp [mTilde]
  | cons F L ih =>
    rw [Finset.sum_congr rfl fun δ _ ↦ by
        show mTilde (F :: L) m δ = mTilde L m δ - 5 * F.etaShift δ
        simp only [mTilde, List.map_cons, List.sum_cons]; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sum_etaShift, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

lemma sum_rRem {N : ℕ} [NeZero N] (L : List (RRFactor N)) (m : ℕ → ℤ) :
    ∑ δ ∈ N.divisors, rRem L m δ = 10 * (∑ δ ∈ N.divisors, m δ) - 4 * (L.length : ℤ) := by
  induction L with
  | nil => simp [rRem, Finset.mul_sum]
  | cons F L ih =>
    rw [Finset.sum_congr rfl fun δ _ ↦ by
        show rRem (F :: L) m δ = rRem L m δ - 2 * F.etaShift δ
        simp only [rRem, List.map_cons, List.sum_cons]; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sum_etaShift, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

lemma rrMonomial_eq_tilde {N : ℕ} [NeZero N] (L : List (RRFactor N)) (m : ℕ → ℤ) (τ : ℍ) :
    rrMonomial N L m τ =
      (L.map (fun F ↦ F.tilde τ)).prod * etaQuotient N (fun δ ↦ 2 * mTilde L m δ) τ := by
  induction L with
  | nil => simp [rrMonomial, mTilde]
  | cons F L ih =>
    have : NeZero F.r := ⟨F.hr0⟩; have : NeZero F.s := ⟨F.hs0⟩
    simp only [rrMonomial, List.map_cons, List.prod_cons] at ih ⊢
    have hshift : etaQuotient N (fun δ ↦ 2 * mTilde L m δ) τ =
        etaSq (scaleH F.r τ) ^ 5 * etaSq (scaleH F.s τ) ^ 5 *
          etaQuotient N (fun δ ↦ 2 * mTilde (F :: L) m δ) τ := by
      rw [show (fun δ ↦ 2 * mTilde L m δ) = fun δ ↦ (10 * F.etaShift δ) + 2 * mTilde (F :: L) m δ by
          ext δ; simp only [mTilde, List.map_cons, List.sum_cons]; ring, etaQuotient_add]
      congr 1
      have hpow : ∀ z : ℂ, z ^ (10 : ℤ) = (z ^ 2) ^ 5 := fun z ↦ by
        rw [show (10 : ℤ) = ((10 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
      simpa [RRFactor.etaShift, etaSq, scaleH, hpow] using prod_eta_zpow_shift F.r F.s F.hr F.hs 10 τ
    rw [mul_assoc, ih, hshift]; simp only [RRFactor.tilde]; ring

lemma rrMonomial_pow_five {N : ℕ} [NeZero N] (L : List (RRFactor N)) (m : ℕ → ℤ) (τ : ℍ) :
    rrMonomial N L m τ ^ 5 =
      (L.map (fun F ↦ F.fiveEta τ)).prod * etaQuotient N (rRem L m) τ := by
  induction L with
  | nil =>
    simp only [rrMonomial, List.map_nil, List.prod_nil, one_mul, rRem, List.sum_nil, mul_zero,
      sub_zero, etaQuotient, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun δ _ ↦ by rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
  | cons F L ih =>
    have : NeZero F.r := ⟨F.hr0⟩; have : NeZero F.s := ⟨F.hs0⟩
    simp only [rrMonomial, List.map_cons, List.prod_cons] at ih ⊢
    have hshift : etaQuotient N (rRem L m) τ =
        etaSq (scaleH F.r τ) * etaSq (scaleH F.s τ) * etaQuotient N (rRem (F :: L) m) τ := by
      rw [show rRem L m = fun δ ↦ (2 * F.etaShift δ) + rRem (F :: L) m δ by
          ext δ; simp only [rRem, List.map_cons, List.sum_cons]; ring, etaQuotient_add]
      congr 1
      simpa [RRFactor.etaShift, etaSq, scaleH] using prod_eta_zpow_shift F.r F.s F.hr F.hs 2 τ
    rw [mul_assoc, mul_pow, ih, hshift]; simp only [RRFactor.fiveEta]; ring

end RRFactorSec

/-! ### Section 2: `RRModPiece` and Kernel-Checked Sturm Zero Criterion -/

section RRModPieceSec

/-- Bundled modular piece of weight `k` on `Γ₀(N)` together with its exact `ℤ⟦X⟧` `q`-expansion. -/
structure RRModPiece (N k : ℕ) where
  fn : ℍ → ℂ
  series : ℤ⟦X⟧
  hol : MDiff fn
  inv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → fn ∣[(k : ℤ)] γ = fn
  bdd : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (fn ∣[(k : ℤ)] γ)
  ana : AnalyticAt ℂ (cuspFunction 1 fn) 0
  qexp : qExpansion 1 fn = PowerSeries.map (Int.castRingHom ℂ) series

noncomputable def RRModPiece.add {N k : ℕ} (A B : RRModPiece N k) : RRModPiece N k where
  fn := A.fn + B.fn
  series := A.series + B.series
  hol := A.hol.add B.hol
  inv := fun γ hγ ↦ by rw [SlashAction.add_slash, A.inv γ hγ, B.inv γ hγ]
  bdd := fun γ ↦ by rw [SlashAction.add_slash]; exact (A.bdd γ).add (B.bdd γ)
  ana := analyticAt_cuspFunction_zero one_pos
    (periodic_add (periodic_of_T fun τ ↦ T_inv_of_slash (A.inv ModularGroup.T (T_mem_gamma0 N)) τ)
      (periodic_of_T fun τ ↦ T_inv_of_slash (B.inv ModularGroup.T (T_mem_gamma0 N)) τ))
    (A.hol.add B.hol) (by
      have h1 : A.fn + B.fn = A.fn ∣[(k : ℤ)] (1 : SL(2, ℤ)) + B.fn ∣[(k : ℤ)] (1 : SL(2, ℤ)) := by simp
      exact h1 ▸ (A.bdd 1).add (B.bdd 1))
  qexp := by rw [UpperHalfPlane.qExpansion_add A.ana B.ana, A.qexp, B.qexp, map_add]

noncomputable def RRModPiece.sub {N k : ℕ} (A B : RRModPiece N k) : RRModPiece N k where
  fn := A.fn - B.fn
  series := A.series - B.series
  hol := A.hol.sub B.hol
  inv := fun γ hγ ↦ by
    rw [show (A.fn - B.fn) ∣[(k : ℤ)] γ = A.fn ∣[(k : ℤ)] γ - B.fn ∣[(k : ℤ)] γ by
      ext τ; simp [SL_slash_apply, sub_mul], A.inv γ hγ, B.inv γ hγ]
  bdd := fun γ ↦ by
    rw [show (A.fn - B.fn) ∣[(k : ℤ)] γ = A.fn ∣[(k : ℤ)] γ - B.fn ∣[(k : ℤ)] γ by
      ext τ; simp [SL_slash_apply, sub_mul]]
    exact (A.bdd γ).sub (B.bdd γ)
  ana := analyticAt_cuspFunction_zero one_pos
    (periodic_sub (periodic_of_T fun τ ↦ T_inv_of_slash (A.inv ModularGroup.T (T_mem_gamma0 N)) τ)
      (periodic_of_T fun τ ↦ T_inv_of_slash (B.inv ModularGroup.T (T_mem_gamma0 N)) τ))
    (A.hol.sub B.hol) (by
      have h1 : A.fn - B.fn = A.fn ∣[(k : ℤ)] (1 : SL(2, ℤ)) - B.fn ∣[(k : ℤ)] (1 : SL(2, ℤ)) := by simp
      exact h1 ▸ (A.bdd 1).sub (B.bdd 1))
  qexp := by rw [UpperHalfPlane.qExpansion_sub A.ana B.ana, A.qexp, B.qexp, map_sub]

noncomputable def RRModPiece.smulInt {N k : ℕ} (c : ℤ) (A : RRModPiece N k) : RRModPiece N k where
  fn := (c : ℂ) • A.fn
  series := PowerSeries.C c * A.series
  hol := mdifferentiable_const.mul A.hol
  inv := fun γ hγ ↦ by rw [SL_smul_slash, A.inv γ hγ]
  bdd := fun γ ↦ by rw [SL_smul_slash]; exact (Filter.const_boundedAtFilter atImInfty (c : ℂ)).mul (A.bdd γ)
  ana := analyticAt_cuspFunction_zero one_pos
    (periodic_of_T fun τ ↦ by simp only [Pi.smul_apply, T_inv_of_slash (A.inv ModularGroup.T (T_mem_gamma0 N)) τ])
    (mdifferentiable_const.mul A.hol)
    (by have h1 : A.fn = A.fn ∣[(k : ℤ)] (1 : SL(2, ℤ)) := by simp
        exact h1 ▸ (Filter.const_boundedAtFilter atImInfty (c : ℂ)).mul (A.bdd 1))
  qexp := by rw [UpperHalfPlane.qExpansion_smul A.ana, A.qexp, map_mul, PowerSeries.map_C]; simp [Algebra.smul_def]

/-- **Sturm Zero Criterion for `RRModPiece`**: if all coefficients of `P.series` up to
`⌊k · ψ(N) / 12⌋` vanish, then `P.series = 0` in `ℤ⟦X⟧`! -/
theorem RRModPiece.eq_zero_of_sturm {N k : ℕ} [NeZero N] (P : RRModPiece N k)
    (hcoeff : ∀ i ≤ (k * dedekindPsi N) / 12, P.series.coeff i = 0) :
    P.series = 0 := by
  have hF0 : P.fn = 0 := eq_zero_of_gamma0_sturm_unbundled P.hol P.inv P.bdd fun i hi ↦ by
    rw [P.qexp, PowerSeries.coeff_map, hcoeff i hi, map_zero]
  have hq0 : qExpansion 1 P.fn = 0 := by rw [hF0]; exact UpperHalfPlane.qExpansion_zero 1
  rw [P.qexp] at hq0
  exact powerSeries_eq_of_map_intCast_complex (by simpa using hq0)

/-- **Kernel-Checked Truncation Sturm Criterion**: combine `RRModPiece.eq_zero_of_sturm` with
`TruncCheck.Matches` and `lEq B a [] = true`! -/
theorem RRModPiece.eq_zero_of_matches {N k : ℕ} [NeZero N] (P : RRModPiece N k)
    (a : List ℤ) (hM : Matches ((k * dedekindPsi N) / 12) P.series a)
    (h0 : lEq ((k * dedekindPsi N) / 12) a [] = true) :
    P.series = 0 :=
  P.eq_zero_of_sturm (hM.coeff_eq_zero_of_lEq_zero h0)

end RRModPieceSec

/-! ### Section 3: `q`-Expansion Bridge and Master Monomial Constructors -/

section MasterConstructors

private lemma T_eq_of_periodic {f : ℍ → ℂ} (hf : Periodic (f ∘ ofComplex) 1) (τ : ℍ) :
    f (ModularGroup.T • τ) = f τ := by
  have hz := hf (τ : ℂ)
  have him1 : 0 < ((τ : ℂ) + 1).im := by simpa using τ.im_pos
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos τ.im_pos,
    ofComplex_apply_of_im_pos him1] at hz
  rwa [show (⟨(τ : ℂ) + 1, him1⟩ : ℍ) = ModularGroup.T • τ by
    apply UpperHalfPlane.ext; rw [modular_T_smul]; simp [add_comm]] at hz

private lemma eulerFn_std_props {δ : ℕ} (hδ : δ ≠ 0) :
    let e : ℍ → ℂ := fun τ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ δ)
    HolQ e (eulerProdPow ℂ δ) ∧ Tendsto e atImInfty (𝓝 1) := by
  have : NeZero δ := ⟨hδ⟩
  have he1_per : Periodic ((fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ)) ∘ ofComplex) 1 :=
    periodic_of_T fun τ ↦ by
      rw [modular_T_smul]; simp [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]
  have he1_hol : MDiff (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hd : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∏' n : ℕ, (1 - Function.Periodic.qParam 1 z ^ (n + 1))) upperHalfPlaneSet :=
      ModularForm.differentiableOn_tprod_one_sub_pow.comp (by fun_prop) fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
    refine hd.congr fun z hz ↦ by
      simp [Function.comp_apply, ofComplex_apply_of_im_pos hz,
        eulerFunction_eq_tprod (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩)]
  have hfun : (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 (scaleH δ τ))) =
      fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ δ) := by
    ext τ; congr 1
    simp only [coe_scaleH, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1; ring
  have hsc := HolQ.of_tuple (analyticAt_and_qExpansion_scale δ he1_per he1_hol
    (tendsto_eulerFunction_qParam.isBigO_one ℝ))
  have ht : Tendsto (scaleH δ) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff,
      show UpperHalfPlane.im ∘ scaleH δ = fun τ : ℍ ↦ (δ : ℝ) * τ.im by ext τ; simp [scaleH]]
    exact Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hδ)) Filter.tendsto_comap
  refine ⟨⟨hfun ▸ hsc.per, hfun ▸ hsc.hol, hfun ▸ hsc.bdd, hfun ▸ hsc.ana,
    qExpansion_eulerFunction_pow hδ⟩, hfun ▸ tendsto_eulerFunction_qParam.comp ht⟩

/-- **General `q`-Expansion Bridge for `RR` × `η` Monomials**: handles arbitrary fractional
`q`-powers canceling between a holistic factor `H` and `etaQuotient N (2 m)`. -/
lemma qExpansion_hol_mul_etaQuotient {N : ℕ} [NeZero N] {F H : ℍ → ℂ} {PH : ℤ⟦X⟧}
    {m : ℕ → ℤ} {qH : ℤ} {v : ℕ}
    (hF_eq : ∀ τ : ℍ, F τ =
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (qH : ℂ) / 60) * H τ *
        etaQuotient N (fun δ ↦ 2 * m δ) τ)
    (hF_hol : MDiff F)
    (hH_per : Periodic (H ∘ ofComplex) 1) (hH_hol : MDiff H) (hH_bdd : IsBoundedAtImInfty H)
    (hH_q : qExpansion 1 H = PowerSeries.map (Int.castRingHom ℂ) PH)
    (hv : qH + 5 * ∑ δ ∈ N.divisors, (δ : ℤ) * m δ = 60 * (v : ℤ)) :
    AnalyticAt ℂ (cuspFunction 1 F) 0 ∧
    qExpansion 1 F = PowerSeries.map (Int.castRingHom ℂ)
      (X ^ v * PH * etaFormalProd ℤ N (fun δ ↦ 2 * m δ)) := by
  let eFn (δ : ℕ) : ℍ → ℂ := fun τ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ δ)
  let D : ℍ → ℂ := ∏ δ ∈ N.divisors, (eFn δ) ^ ((-2 * m δ).toNat)
  let P : ℍ → ℂ := ∏ δ ∈ N.divisors, (eFn δ) ^ ((2 * m δ).toNat)
  have he_tprod : ∀ δ ∈ N.divisors, ∀ τ : ℍ,
      ∏' n : ℕ, (1 - ModularForm.eta_q n ((δ : ℂ) * (τ : ℂ))) = eFn δ τ := fun δ hδ τ ↦ by
    have hq : ‖Function.Periodic.qParam 1 τ ^ δ‖ < 1 := by
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg _)
        (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ) (Nat.pos_of_mem_divisors hδ).ne'
    have hqδ : Function.Periodic.qParam 1 ((δ : ℂ) * (τ : ℂ)) = Function.Periodic.qParam 1 τ ^ δ := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; ring
    change _ = eulerFunction (Function.Periodic.qParam 1 τ ^ δ)
    rw [eulerFunction_eq_tprod hq]
    exact tprod_congr fun n ↦ by simp [ModularForm.eta_q, hqδ]
  have he_ne : ∀ δ ∈ N.divisors, ∀ τ : ℍ, eFn δ τ ≠ 0 := fun δ hδ τ ↦ by
    rw [← he_tprod δ hδ τ]
    exact ModularForm.eta_tprod_ne_zero (by
      simp [upperHalfPlaneSet, Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ), τ.im_pos])
  have hpoint : F * D = (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) * H * P := by
    ext τ
    simp only [Pi.mul_apply, hF_eq, etaQuotient, D, P, Finset.prod_apply, Pi.pow_apply]
    have hη_split : ∀ δ ∈ N.divisors,
        ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (2 * m δ) =
          Function.Periodic.qParam 24 ((δ : ℂ) * (τ : ℂ)) ^ (2 * m δ) * (eFn δ τ) ^ (2 * m δ) :=
      fun δ hδ ↦ by rw [ModularForm.eta, he_tprod δ hδ τ, mul_zpow]
    rw [Finset.prod_congr rfl hη_split, Finset.prod_mul_distrib]
    have hpre : Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (qH : ℂ) / 60) *
        (∏ δ ∈ N.divisors, Function.Periodic.qParam 24 ((δ : ℂ) * (τ : ℂ)) ^ (2 * m δ)) =
        Function.Periodic.qParam 1 τ ^ v := by
      have hterm : ∀ δ ∈ N.divisors, Function.Periodic.qParam 24 ((δ : ℂ) * (τ : ℂ)) ^ (2 * m δ) =
          Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60 * (5 * (((δ : ℤ) * m δ : ℤ) : ℂ))) := by
        intro δ _
        simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, ← Complex.exp_int_mul]
        congr 1; push_cast; ring
      rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Complex.exp_add]
      have hvC : (qH : ℂ) + 5 * ∑ δ ∈ N.divisors, (((δ : ℤ) * m δ : ℤ) : ℂ) = 60 * (v : ℂ) := by
        exact_mod_cast hv
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; linear_combination (2 * ↑Real.pi * Complex.I * (τ : ℂ) / 60) * hvC
    have heul : (∏ δ ∈ N.divisors, eFn δ τ ^ (2 * m δ)) * (∏ δ ∈ N.divisors, eFn δ τ ^ (-2 * m δ).toNat) =
        ∏ δ ∈ N.divisors, eFn δ τ ^ (2 * m δ).toNat := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun δ hδ ↦ by
        rw [← zpow_natCast, ← zpow_add₀ (he_ne δ hδ τ), ← zpow_natCast]; congr 1; omega
    linear_combination (H τ * (∏ δ ∈ N.divisors, eFn δ τ ^ (2 * m δ)) *
        ∏ δ ∈ N.divisors, eFn δ τ ^ (-2 * m δ).toNat) * hpre +
      (Function.Periodic.qParam 1 τ ^ v * H τ) * heul
  have hprod_props : ∀ e : ℕ → ℕ,
      let Q : ℍ → ℂ := ∏ δ ∈ N.divisors, (eFn δ) ^ (e δ)
      HolQ Q (∏ δ ∈ N.divisors, (eulerProdPow ℂ δ) ^ (e δ)) ∧ Tendsto Q atImInfty (𝓝 1) := fun e ↦ by
    have hstep : ∀ s : Finset ℕ, (∀ δ ∈ s, δ ≠ 0) →
        HolQ (∏ δ ∈ s, (eFn δ) ^ (e δ)) (∏ δ ∈ s, (eulerProdPow ℂ δ) ^ (e δ)) ∧
          Tendsto (∏ δ ∈ s, (eFn δ) ^ (e δ)) atImInfty (𝓝 1) := fun s hs ↦ by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact ⟨HolQ.one, tendsto_const_nhds⟩
      | insert a s ha ih =>
        obtain ⟨hsq, hst⟩ := ih fun δ hδ ↦ hs δ (Finset.mem_insert_of_mem hδ)
        obtain ⟨heq, het⟩ := eulerFn_std_props (hs a (Finset.mem_insert_self a s))
        have hpow : ∀ n : ℕ, HolQ ((eFn a) ^ n) ((eulerProdPow ℂ a) ^ n) ∧
            Tendsto ((eFn a) ^ n) atImInfty (𝓝 1) := fun n ↦ by
          induction n with
          | zero =>
            simp only [pow_zero]
            exact ⟨HolQ.one, tendsto_const_nhds⟩
          | succ n ihn =>
            refine ⟨(ihn.1.mul heq).congr (pow_succ _ _).symm (pow_succ _ _).symm, ?_⟩
            rw [pow_succ]; change Tendsto (fun x ↦ eFn a x ^ n * eFn a x) atImInfty (𝓝 1)
            simpa [mul_one] using ihn.2.mul het
        obtain ⟨hap, hat⟩ := hpow (e a)
        refine ⟨(hap.mul hsq).congr (by rw [Finset.prod_insert ha]) (by rw [Finset.prod_insert ha]), ?_⟩
        rw [Finset.prod_insert ha]
        change Tendsto (fun x ↦ eFn a x ^ e a * (∏ δ ∈ s, eFn δ ^ e δ) x) atImInfty (𝓝 1)
        simpa [mul_one] using hat.mul hst
    exact hstep N.divisors fun δ hδ ↦ (Nat.pos_of_mem_divisors hδ).ne'
  obtain ⟨hD_holQ, hD_tend⟩ := hprod_props fun δ ↦ (-2 * m δ).toNat
  obtain ⟨hP_holQ, hP_tend⟩ := hprod_props fun δ ↦ (2 * m δ).toNat
  have hqv := HolQ.of_tuple (qParam_pow_props v)
  have hH_holQ : HolQ H (PowerSeries.map (Int.castRingHom ℂ) PH) :=
    ⟨hH_per, hH_hol, hH_bdd, analyticAt_cuspFunction_zero one_pos hH_per hH_hol hH_bdd, hH_q⟩
  have hD_ne : ∀ τ : ℍ, D τ ≠ 0 := fun τ ↦ by
    simp only [D, Finset.prod_apply, Pi.pow_apply]
    exact Finset.prod_ne_zero_iff.mpr fun δ hδ ↦ pow_ne_zero _ (he_ne δ hδ τ)
  have hF_per : Periodic (F ∘ ofComplex) 1 := periodic_of_T fun τ ↦ by
    have h1 := congrFun hpoint (ModularGroup.T • τ)
    have h2 := congrFun hpoint τ
    simp only [Pi.mul_apply] at h1 h2
    have hDT : D (ModularGroup.T • τ) = D τ := T_eq_of_periodic hD_holQ.per τ
    have hPT : P (ModularGroup.T • τ) = P τ := T_eq_of_periodic hP_holQ.per τ
    have hHT : H (ModularGroup.T • τ) = H τ := T_eq_of_periodic hH_per τ
    have hqT : Function.Periodic.qParam 1 ((ModularGroup.T • τ : ℍ) : ℂ) =
        Function.Periodic.qParam 1 τ := by
      rw [modular_T_smul]; simp [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]
    rw [hDT, hPT, hHT, hqT] at h1
    exact mul_right_cancel₀ (hD_ne τ) (h1.trans h2.symm)
  have hF_bdd : IsBoundedAtImInfty F := by
    have hEq : F = ((fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ v) * H * P) * (fun τ ↦ (D τ)⁻¹) := by
      ext τ; have hp := congrFun hpoint τ; simp only [Pi.mul_apply] at hp ⊢
      rw [← hp, mul_assoc, mul_inv_cancel₀ (hD_ne τ), mul_one]
    exact hEq ▸ ((hqv.bdd.mul hH_bdd).mul (hP_tend.isBigO_one ℝ)).mul
      ((hD_tend.inv₀ one_ne_zero).isBigO_one ℝ)
  have hF_ana : AnalyticAt ℂ (cuspFunction 1 F) 0 :=
    analyticAt_cuspFunction_zero one_pos hF_per hF_hol hF_bdd
  refine ⟨hF_ana, ?_⟩
  have hmul_q : qExpansion 1 F * qExpansion 1 D =
      PowerSeries.map (Int.castRingHom ℂ) (X ^ v * PH * etaFormalProd ℤ N (fun δ ↦ 2 * m δ)) *
        qExpansion 1 D := by
    rw [← UpperHalfPlane.qExpansion_mul hF_ana hD_holQ.ana, hpoint,
      ((hqv.mul hH_holQ).mul hP_holQ).qexp, hD_holQ.qexp]
    simp only [map_mul, map_pow, PowerSeries.map_X, map_etaFormalProd, mul_assoc]
    congr 2
    rw [etaFormalProd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    have hδne : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
    rw [dite_eq_right hδne,
      show ((eulerProdUnit ℂ hδne ^ (2 * m δ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) * (eulerProdPow ℂ δ) ^ ((-2 * m δ).toNat) =
        ((eulerProdUnit ℂ hδne ^ (2 * m δ) * eulerProdUnit ℂ hδne ^ ((-2 * m δ).toNat : ℤ) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)
        by rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit],
      ← _root_.zpow_add, show 2 * m δ + ((-2 * m δ).toNat : ℤ) = ((2 * m δ).toNat : ℤ) by omega,
      zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
  have hunitD : IsUnit (qExpansion 1 D) := by
    have hDeq : etaFormalProd ℂ N (fun δ ↦ ((-2 * m δ).toNat : ℤ)) = qExpansion 1 D := by
      rw [hD_holQ.qexp, etaFormalProd]
      exact Finset.prod_congr rfl fun δ hδ ↦ by
        have hδne : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
        rw [dite_eq_right hδne, zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
    exact hDeq ▸ isUnit_etaFormalProd ℂ N (fun δ ↦ ((-2 * m δ).toNat : ℤ))
  exact hunitD.mul_right_cancel hmul_q

/-- **Master Monomial Constructor (`rrMonomialPiece`)**:
Given any list `L` of `A`/`B` factors at level `N`, integer `η`-exponents `m`, even weight `k`,
and `q`-shift `v : ℕ`, discharges holomorphy, `Γ₀(N)`-invariance, ALL cusp bounds, and the exact
`ℤ⟦X⟧` `q`-expansion from 6 `decide`-able arithmetic conditions! -/
noncomputable def rrMonomialPiece (N k v : ℕ) [NeZero N] (L : List (RRFactor N)) (m : ℕ → ℤ)
    (hk : ∑ δ ∈ N.divisors, m δ = (k : ℤ))
    (hk_even : Even k)
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * mTilde L m δ)
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * mTilde L m δ)
    (hcusp : ∀ c ∈ N.divisors, 0 ≤ etaCuspVal24N N (rRem L m) c)
    (hv : (L.map RRFactor.qExpNum).sum + 5 * ∑ δ ∈ N.divisors, (δ : ℤ) * m δ = 60 * (v : ℤ)) :
    RRModPiece N k := by
  have hhol_list : ∀ M : List (RRFactor N),
      MDiff (fun τ : ℍ ↦ ((M.map (fun F ↦ F.eval τ)).prod : ℂ)) := fun M ↦ by
    induction M with
    | nil => exact mdifferentiable_const
    | cons F M ih => exact (show (fun τ : ℍ ↦ (((F :: M).map (fun G ↦ G.eval τ)).prod : ℂ)) =
        F.eval * (fun τ : ℍ ↦ ((M.map (fun G ↦ G.eval τ)).prod : ℂ)) by ext τ; simp) ▸ F.mdiff.mul ih
  have hhol : MDiff (rrMonomial N L m) :=
    (hhol_list L).mul (etaQuotient_mdifferentiable N (fun δ ↦ 2 * m δ))
  have hinv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N →
      rrMonomial N L m ∣[(k : ℤ)] γ = rrMonomial N L m := fun γ hγ ↦ by
    have hL_inv : ∀ M : List (RRFactor N),
        (fun τ : ℍ ↦ (M.map (fun F ↦ F.tilde τ)).prod) ∣[(10 * (M.length : ℤ) : ℤ)] γ =
          fun τ : ℍ ↦ (M.map (fun F ↦ F.tilde τ)).prod := fun M ↦ by
      induction M with
      | nil => ext τ; simp [SL_slash_apply]
      | cons F M ih =>
        rw [show (10 * ((F :: M).length : ℤ) : ℤ) = 10 + 10 * (M.length : ℤ) by simp; ring,
          show (fun τ : ℍ ↦ ((F :: M).map (fun G ↦ G.tilde τ)).prod) =
            fun τ ↦ F.tilde τ * (M.map (fun G ↦ G.tilde τ)).prod by ext τ; simp,
          mul_slash_SL2, F.tilde_slash_gamma0 ⟨γ, hγ⟩, ih]
    have hη_inv : etaQuotient N (fun δ ↦ 2 * mTilde L m δ) ∣[((k : ℤ) - 10 * (L.length : ℤ))] γ =
        etaQuotient N (fun δ ↦ 2 * mTilde L m δ) :=
      etaQuotient_even_slash_gamma0 (by rw [sum_mTilde, hk])
        (by obtain ⟨k', rfl⟩ := hk_even; exact ⟨(k' : ℤ) - 5 * (L.length : ℤ), by push_cast; ring⟩)
        h1 h2 ⟨γ, hγ⟩
    rw [show rrMonomial N L m = fun τ ↦ (L.map (fun F ↦ F.tilde τ)).prod *
          etaQuotient N (fun δ ↦ 2 * mTilde L m δ) τ by ext τ; exact rrMonomial_eq_tilde L m τ,
      show (k : ℤ) = (10 * (L.length : ℤ)) + ((k : ℤ) - 10 * (L.length : ℤ)) by ring,
      mul_slash_SL2, hL_inv L, hη_inv]
  have hbdd : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (rrMonomial N L m ∣[(k : ℤ)] γ) := fun γ ↦ by
    refine isBoundedAtImInfty_of_pow_five ?_
    have hL_bdd : ∀ M : List (RRFactor N),
        IsBoundedAtImInfty ((fun τ : ℍ ↦ (M.map (fun F ↦ F.fiveEta τ)).prod)
          ∣[(2 * (M.length : ℤ) : ℤ)] γ) := fun M ↦ by
      induction M with
      | nil =>
        have h0 : ((fun _ : ℍ ↦ (1 : ℂ)) ∣[(0 : ℤ)] γ) = Function.const ℍ (1 : ℂ) := by
          ext τ; simp [SL_slash_apply]
        simpa [List.map_nil, List.prod_nil, List.length_nil] using
          (h0.symm ▸ Filter.const_boundedAtFilter atImInfty (1 : ℂ))
      | cons F M ih =>
        rw [show (2 * ((F :: M).length : ℤ) : ℤ) = 2 + 2 * (M.length : ℤ) by simp; ring,
          show (fun τ : ℍ ↦ ((F :: M).map (fun G ↦ G.fiveEta τ)).prod) =
            fun τ ↦ F.fiveEta τ * (M.map (fun G ↦ G.fiveEta τ)).prod by ext τ; simp,
          mul_slash_SL2]
        exact (F.fiveEta_slash_bdd γ).mul ih
    rw [show (fun τ : ℍ ↦ rrMonomial N L m τ ^ 5) = fun τ ↦ (L.map (fun F ↦ F.fiveEta τ)).prod *
          etaQuotient N (rRem L m) τ by ext τ; exact rrMonomial_pow_five L m τ,
      show (5 * (k : ℤ) : ℤ) = (2 * (L.length : ℤ)) + (5 * (k : ℤ) - 2 * (L.length : ℤ)) by ring,
      mul_slash_SL2]
    exact (hL_bdd L).mul (etaQuotient_cusp_bdd (by rw [sum_rRem, hk]; ring) hcusp γ)
  have hH_list : ∀ M : List (RRFactor N),
      let H : ℍ → ℂ := fun τ ↦ (M.map (fun F ↦ F.holPart τ)).prod
      Periodic (H ∘ ofComplex) 1 ∧ MDiff H ∧ IsBoundedAtImInfty H ∧
      AnalyticAt ℂ (cuspFunction 1 H) 0 ∧
      qExpansion 1 H = PowerSeries.map (Int.castRingHom ℂ) (M.map RRFactor.formalSeries).prod := fun M ↦ by
    induction M with
    | nil =>
      refine ⟨fun _ ↦ rfl, mdifferentiable_const, Filter.const_boundedAtFilter atImInfty (1 : ℂ),
        analyticAt_cuspFunction_zero one_pos (fun _ ↦ rfl) mdifferentiable_const
          (Filter.const_boundedAtFilter atImInfty (1 : ℂ)), by simpa using qExpansion_qParam_pow 0⟩
    | cons F M ih =>
      obtain ⟨hp1, hh1, hb1, ha1, hq1⟩ := F.holPart_props
      obtain ⟨hp2, hh2, hb2, ha2, hq2⟩ := ih
      have hprod : (fun τ : ℍ ↦ ((F :: M).map (fun G ↦ G.holPart τ)).prod) =
          F.holPart * (fun τ : ℍ ↦ (M.map (fun G ↦ G.holPart τ)).prod) := by ext τ; simp
      dsimp only; rw [hprod]
      refine ⟨periodic_mul hp1 hp2, hh1.mul hh2, hb1.mul hb2,
        analyticAt_cuspFunction_zero one_pos (periodic_mul hp1 hp2) (hh1.mul hh2) (hb1.mul hb2), ?_⟩
      rw [UpperHalfPlane.qExpansion_mul ha1 ha2, hq1, hq2]; simp [map_mul]
  obtain ⟨hHp, hHh, hHb, _, hHq⟩ := hH_list L
  have hF_eq : ∀ τ : ℍ, rrMonomial N L m τ =
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * ((L.map RRFactor.qExpNum).sum : ℂ) / 60) *
        (L.map (fun F ↦ F.holPart τ)).prod * etaQuotient N (fun δ ↦ 2 * m δ) τ := fun τ ↦ by
    have hsplit : ∀ M : List (RRFactor N), (M.map (fun F ↦ F.eval τ)).prod =
        Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * ((M.map RRFactor.qExpNum).sum : ℂ) / 60) *
          (M.map (fun F ↦ F.holPart τ)).prod := fun M ↦ by
      induction M with
      | nil => simp
      | cons F M ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, Int.cast_add,
          F.eval_eq_exp_mul_holPart, ih]
        rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring
    simp only [rrMonomial, hsplit L]
  obtain ⟨hana, hqexp⟩ := qExpansion_hol_mul_etaQuotient hF_eq hhol hHp hHh hHb hHq hv
  exact ⟨rrMonomial N L m,
    X ^ v * (L.map RRFactor.formalSeries).prod * etaFormalProd ℤ N (fun δ ↦ 2 * m δ),
    hhol, hinv, hbdd, hana, hqexp⟩

/-- Formal series for `LN_p237_id07`: `G(-q) G(q^9) - q^2 H(-q) H(q^9)`. -/
noncomputable def formalA07 : ℤ⟦X⟧ :=
  negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 9 (by decide) -
    X ^ 2 * (negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 9 (by decide))

/-- Shifted `η`-exponent for `rrA07^2 * etaQuotient 36 (2 m)` under `Γ₀(36)`. -/
def mTilde07 (m : ℕ → ℤ) (δ : ℕ) : ℤ :=
  m δ + (if δ = 1 then 10 else 0) + (if δ = 2 then -30 else 0) +
    (if δ = 4 then 10 else 0) + (if δ = 9 then -10 else 0)

/-- Remaining `η`-exponent for 5th-power cusp check of `rrA07^2 * etaQuotient 36 (2 m)`. -/
def rRem07 (m : ℕ → ℤ) (δ : ℕ) : ℤ :=
  10 * m δ + (if δ = 1 then 4 else 0) + (if δ = 2 then -12 else 0) +
    (if δ = 4 then 4 else 0) + (if δ = 9 then -4 else 0)

/-- **Level-36 Half-Shift Monomial Constructor (`rrA07SqPiece`)** for `LN_p237_id07`:
produces `RRModPiece 36 k` for `rrA07^2 * etaQuotient 36 (2 m)`. -/
noncomputable def rrA07SqPiece (k v : ℕ) (m : ℕ → ℤ)
    (hk : ∑ δ ∈ (36 : ℕ).divisors, m δ = (k : ℤ))
    (hk_even : Even k)
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ (36 : ℕ).divisors, (δ : ℤ) * mTilde07 m δ)
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ (36 : ℕ).divisors, ((36 / δ : ℕ) : ℤ) * mTilde07 m δ)
    (hcusp : ∀ c ∈ (36 : ℕ).divisors, 0 ≤ etaCuspVal24N 36 (rRem07 m) c)
    (hv : -20 + 5 * ∑ δ ∈ (36 : ℕ).divisors, (δ : ℤ) * m δ = 60 * (v : ℤ)) :
    RRModPiece 36 k := by
  let F : ℍ → ℂ := fun τ ↦ rrA07 τ ^ 2 * etaQuotient 36 (fun δ ↦ 2 * m δ) τ
  have hhol : MDiff F := (rrA07_mdiff.pow 2).mul (etaQuotient_mdifferentiable 36 _)
  have hη_half_prod : ∀ (c : ℤ) (τ : ℍ),
      etaQuotient 36 (fun δ ↦ (if δ = 1 then -2 * c else 0) + (if δ = 2 then 6 * c else 0) +
        (if δ = 4 then -2 * c else 0) + (if δ = 9 then 2 * c else 0)) τ =
      Complex.exp (-(↑Real.pi * Complex.I / 12) * (c : ℂ)) *
        etaSq (shiftHalfH τ) ^ c * etaSq (scaleH 9 τ) ^ c := fun c τ ↦ by
    rw [etaQuotient_add, etaQuotient_add, etaQuotient_add,
      etaQuotient_single (by decide), etaQuotient_single (by decide),
      etaQuotient_single (by decide), etaQuotient_single (by decide)]
    have h1n : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
    have h4n : ModularForm.eta (4 * (τ : ℂ)) ≠ 0 :=
      ModularForm.eta_ne_zero (by simpa [mul_im] using mul_pos (by norm_num : (0 : ℝ) < 4) τ.im_pos)
    have hsh_eq : etaSq (shiftHalfH τ) = Complex.exp (↑Real.pi * Complex.I / 12) *
        (ModularForm.eta (2 * (τ : ℂ)) ^ (6 : ℤ) * ModularForm.eta (τ : ℂ) ^ (-2 : ℤ) *
          ModularForm.eta (4 * (τ : ℂ)) ^ (-2 : ℤ)) := by
      simp only [etaSq, coe_shiftHalfH, etaSq_add_half τ, _root_.zpow_neg,
        show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      field_simp [h1n, h4n]
    rw [hsh_eq, mul_zpow, mul_zpow, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul,
      ← _root_.zpow_mul, ← Complex.exp_int_mul,
      show etaSq (scaleH 9 τ) ^ c = ModularForm.eta (9 * (τ : ℂ)) ^ (2 * c) by
        simp only [etaSq, coe_scaleH, ← zpow_natCast, ← _root_.zpow_mul]; push_cast; rfl]
    have hexp : Complex.exp (-(↑Real.pi * Complex.I / 12) * (c : ℂ)) *
        Complex.exp ((c : ℂ) * (↑Real.pi * Complex.I / 12)) = 1 := by
      rw [← Complex.exp_add, show -(↑Real.pi * Complex.I / 12) * (c : ℂ) +
        (c : ℂ) * (↑Real.pi * Complex.I / 12) = 0 by ring, Complex.exp_zero]
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    linear_combination -(ModularForm.eta (τ : ℂ) ^ (-2 * c) * ModularForm.eta (2 * (τ : ℂ)) ^ (6 * c) *
      ModularForm.eta (4 * (τ : ℂ)) ^ (-2 * c) * ModularForm.eta (9 * (τ : ℂ)) ^ (2 * c)) * hexp
  have hinv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 36 → F ∣[(k : ℤ)] γ = F := fun γ hγ ↦ by
    have hF_tilde : F = fun τ ↦ Complex.exp (-(↑Real.pi * Complex.I / 12) * (10 : ℂ)) *
        ((rrA07Tilde τ * rrA07Tilde τ) * etaQuotient 36 (fun δ ↦ 2 * mTilde07 m δ) τ) := by
      ext τ
      have h10 := hη_half_prod 10 τ
      simp only [show (-2 : ℤ) * 10 = -20 by decide, show (6 : ℤ) * 10 = 60 by decide,
        show (2 : ℤ) * 10 = 20 by decide, Int.cast_ofNat] at h10
      dsimp only [F, rrA07Tilde]
      rw [show (fun δ ↦ 2 * m δ) = fun δ ↦ ((if δ = 1 then (-20 : ℤ) else 0) +
          (if δ = 2 then 60 else 0) + (if δ = 4 then -20 else 0) + (if δ = 9 then 20 else 0)) +
          2 * mTilde07 m δ by ext δ; simp only [mTilde07]; split_ifs <;> ring,
        etaQuotient_add, h10]
      have hp10 : ∀ z : ℂ, z ^ (10 : ℤ) = z ^ 5 * z ^ 5 := fun z ↦ by
        rw [show (10 : ℤ) = ((10 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
      rw [hp10, hp10]; ring
    have hsum_mT : ∑ δ ∈ (36 : ℕ).divisors, mTilde07 m δ = (k : ℤ) - 20 := by
      simp only [mTilde07, Finset.sum_add_distrib, Finset.sum_ite_eq',
        (by decide : 1 ∈ (36 : ℕ).divisors), (by decide : 2 ∈ (36 : ℕ).divisors),
        (by decide : 4 ∈ (36 : ℕ).divisors), (by decide : 9 ∈ (36 : ℕ).divisors), ↓reduceIte, hk]; ring
    have hη_inv := etaQuotient_even_slash_gamma0 hsum_mT
      (by obtain ⟨k', rfl⟩ := hk_even; exact ⟨(k' : ℤ) - 10, by push_cast; ring⟩) h1 h2 ⟨γ, hγ⟩
    rw [hF_tilde, const_mul_slash_SL2, show (k : ℤ) = (10 + 10) + ((k : ℤ) - 20) by ring,
      mul_slash_SL2, mul_slash_SL2, rrA07Tilde_slash_gamma0 ⟨γ, hγ⟩, hη_inv]
  have hbdd : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (F ∣[(k : ℤ)] γ) := fun γ ↦ by
    refine isBoundedAtImInfty_of_pow_five ?_
    have hF5 : (fun τ : ℍ ↦ F τ ^ 5) = fun τ ↦
        Complex.exp (-(↑Real.pi * Complex.I / 12) * (2 : ℂ)) *
          (((rrA07 τ ^ 5 * etaSq (shiftHalfH τ) * etaSq (scaleH 9 τ)) *
            (rrA07 τ ^ 5 * etaSq (shiftHalfH τ) * etaSq (scaleH 9 τ))) *
           etaQuotient 36 (rRem07 m) τ) := by
      ext τ
      have hpow : etaQuotient 36 (fun δ ↦ 2 * m δ) τ ^ 5 = etaQuotient 36 (fun δ ↦ 10 * m δ) τ := by
        simp only [etaQuotient, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun δ _ ↦ by rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      have h2 := hη_half_prod 2 τ
      simp only [show (-2 : ℤ) * 2 = -4 by decide, show (6 : ℤ) * 2 = 12 by decide,
        show (2 : ℤ) * 2 = 4 by decide, Int.cast_ofNat] at h2
      dsimp only [F]
      rw [mul_pow, hpow,
        show (fun δ ↦ 10 * m δ) = fun δ ↦ ((if δ = 1 then (-4 : ℤ) else 0) +
          (if δ = 2 then 12 else 0) + (if δ = 4 then -4 else 0) + (if δ = 9 then 4 else 0)) +
          rRem07 m δ by ext δ; simp only [rRem07]; split_ifs <;> ring,
        etaQuotient_add, h2]
      have hp2 : ∀ z : ℂ, z ^ (2 : ℤ) = z * z := fun z ↦ by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
      rw [hp2, hp2]; ring
    have hsum_rR : ∑ δ ∈ (36 : ℕ).divisors, rRem07 m δ = 2 * (5 * (k : ℤ) - 4) := by
      simp only [rRem07, Finset.sum_add_distrib, Finset.sum_ite_eq',
        (by decide : 1 ∈ (36 : ℕ).divisors), (by decide : 2 ∈ (36 : ℕ).divisors),
        (by decide : 4 ∈ (36 : ℕ).divisors), (by decide : 9 ∈ (36 : ℕ).divisors), ↓reduceIte,
        ← Finset.mul_sum, hk]; ring
    rw [hF5, const_mul_slash_SL2, show (5 * (k : ℤ) : ℤ) = (2 + 2) + (5 * (k : ℤ) - 4) by ring,
      mul_slash_SL2, mul_slash_SL2]
    exact (Filter.const_boundedAtFilter atImInfty _).mul
      (((rrA07_5_slash_bdd γ).mul (rrA07_5_slash_bdd γ)).mul (etaQuotient_cusp_bdd hsum_rR hcusp γ))
  let H1 : ℍ → ℂ :=
    (fun τ : ℍ ↦ rrG_hol (shiftHalfH τ)) * (fun τ : ℍ ↦ rrG_hol (scaleH 9 τ)) -
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ 2) *
        ((fun τ : ℍ ↦ rrH_hol (shiftHalfH τ)) * (fun τ : ℍ ↦ rrH_hol (scaleH 9 τ)))
  have hA07_eq : ∀ τ : ℍ, rrA07 τ =
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (-10 : ℤ) / 60) * H1 τ := fun τ ↦ by
    simp only [rrA07, H1, Pi.sub_apply, Pi.mul_apply, rrG_eq_exp_mul_hol, rrH_eq_exp_mul_hol,
      coe_shiftHalfH, coe_scaleH]
    have he1 : Complex.exp (↑Real.pi * Complex.I / 60) *
        (Complex.exp (-(2 * ↑Real.pi * Complex.I * ((τ : ℂ) + 1 / 2) / 60)) *
         Complex.exp (-(2 * ↑Real.pi * Complex.I * (9 * (τ : ℂ)) / 60))) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (-10 : ℤ) / 60) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (↑Real.pi * Complex.I / 60) * Z5.zeta5C ^ 2 *
        (Complex.exp (22 * ↑Real.pi * Complex.I * ((τ : ℂ) + 1 / 2) / 60) *
         Complex.exp (22 * ↑Real.pi * Complex.I * (9 * (τ : ℂ)) / 60)) =
        -(Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (-10 : ℤ) / 60) *
          Function.Periodic.qParam 1 τ ^ 2) := by
      simp only [Z5.zeta5C, Function.Periodic.qParam, Complex.ofReal_one, div_one,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ↑Real.pi * Complex.I / 60 + ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) +
          (22 * ↑Real.pi * Complex.I * ((τ : ℂ) + 1 / 2) / 60 +
            22 * ↑Real.pi * Complex.I * (9 * (τ : ℂ)) / 60) =
          (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (-10 : ℤ) / 60 +
            ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (τ : ℂ))) + ↑Real.pi * Complex.I by
          push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    push_cast at he1 he2 ⊢
    linear_combination (rrG_hol (shiftHalfH τ) * rrG_hol (scaleH 9 τ)) * he1 +
      (rrH_hol (shiftHalfH τ) * rrH_hol (scaleH 9 τ)) * he2
  have hF_eq : ∀ τ : ℍ, F τ =
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ) * (-20 : ℤ) / 60) * (H1 τ * H1 τ) *
        etaQuotient 36 (fun δ ↦ 2 * m δ) τ := fun τ ↦ by
    dsimp only [F]; rw [hA07_eq, sq, mul_mul_mul_comm, ← Complex.exp_add]; congr 3; push_cast; ring
  obtain ⟨hGh_p, hGh_h, hGh_b, hGh_a, hGh_q⟩ :=
    analyticAt_and_qExpansion_shiftHalf (periodic_of_T rrG_hol_T) rrG_hol_mdiff isBoundedAtImInfty_rrG_hol
  obtain ⟨hG9_p, hG9_h, hG9_b, hG9_a, hG9_q⟩ :=
    analyticAt_and_qExpansion_scale 9 (periodic_of_T rrG_hol_T) rrG_hol_mdiff isBoundedAtImInfty_rrG_hol
  obtain ⟨hHh_p, hHh_h, hHh_b, hHh_a, hHh_q⟩ :=
    analyticAt_and_qExpansion_shiftHalf (periodic_of_T rrH_hol_T) rrH_hol_mdiff isBoundedAtImInfty_rrH_hol
  obtain ⟨hH9_p, hH9_h, hH9_b, hH9_a, hH9_q⟩ :=
    analyticAt_and_qExpansion_scale 9 (periodic_of_T rrH_hol_T) rrH_hol_mdiff isBoundedAtImInfty_rrH_hol
  obtain ⟨hq2_p, hq2_h, hq2_b, hq2_a, hq2_q⟩ := qParam_pow_props 2
  rw [qExpansion_rrG_hol] at hGh_q hG9_q; rw [qExpansion_rrH_hol] at hHh_q hH9_q
  have ht1_a := analyticAt_cuspFunction_zero one_pos (periodic_mul hGh_p hG9_p) (hGh_h.mul hG9_h) (hGh_b.mul hG9_b)
  have ht2a_a := analyticAt_cuspFunction_zero one_pos (periodic_mul hHh_p hH9_p) (hHh_h.mul hH9_h) (hHh_b.mul hH9_b)
  have ht2_a := analyticAt_cuspFunction_zero one_pos (periodic_mul hq2_p (periodic_mul hHh_p hH9_p))
    (hq2_h.mul (hHh_h.mul hH9_h)) (hq2_b.mul (hHh_b.mul hH9_b))
  have hH1_p := periodic_sub (periodic_mul hGh_p hG9_p) (periodic_mul hq2_p (periodic_mul hHh_p hH9_p))
  have hH1_h : MDiff H1 := (hGh_h.mul hG9_h).sub (hq2_h.mul (hHh_h.mul hH9_h))
  have hH1_b : IsBoundedAtImInfty H1 := (hGh_b.mul hG9_b).sub (hq2_b.mul (hHh_b.mul hH9_b))
  have hH1_a : AnalyticAt ℂ (cuspFunction 1 H1) 0 := analyticAt_cuspFunction_zero one_pos hH1_p hH1_h hH1_b
  have hH2_q : qExpansion 1 (H1 * H1) = PowerSeries.map (Int.castRingHom ℂ) (formalA07 ^ 2) := by
    rw [UpperHalfPlane.qExpansion_mul hH1_a hH1_a]
    have hH1_q : qExpansion 1 H1 = PowerSeries.map (Int.castRingHom ℂ) formalA07 := by
      dsimp only [H1]
      rw [UpperHalfPlane.qExpansion_sub ht1_a ht2_a, UpperHalfPlane.qExpansion_mul hGh_a hG9_a,
        UpperHalfPlane.qExpansion_mul hq2_a ht2a_a, UpperHalfPlane.qExpansion_mul hHh_a hH9_a,
        hGh_q, hG9_q, hHh_q, hH9_q, hq2_q]
      simp [formalA07, map_sub, map_mul, map_pow, PowerSeries.map_X, map_negSubst,
        map_rogersG, map_rogersH]
    rw [hH1_q, sq, map_mul]
  obtain ⟨hana, hqexp⟩ := qExpansion_hol_mul_etaQuotient (H := H1 * H1) hF_eq hhol
    (periodic_mul hH1_p hH1_p) (hH1_h.mul hH1_h) (hH1_b.mul hH1_b) hH2_q hv
  exact ⟨F, X ^ v * formalA07 ^ 2 * etaFormalProd ℤ 36 (fun δ ↦ 2 * m δ),
    hhol, hinv, hbdd, hana, hqexp⟩

/-- Helper lemma: when `r δ ≥ 0` for all `δ ∈ N.divisors`, `etaFormalProd R N r` equals the plain
product `∏ δ ∈ N.divisors, eulerProdPow R δ ^ (r δ).toNat`. -/
theorem etaFormalProd_eq_prod_pow {R : Type*} [CommRing R] (N : ℕ) (r : ℕ → ℤ)
    (hnn : ∀ δ ∈ N.divisors, 0 ≤ r δ) :
    etaFormalProd R N r = ∏ δ ∈ N.divisors, eulerProdPow R δ ^ (r δ).toNat := by
  rw [etaFormalProd]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  rw [dite_eq_right (Nat.pos_of_mem_divisors hδ).ne']
  conv_lhs => rw [(Int.toNat_of_nonneg (hnn δ hδ)).symm, zpow_natCast, Units.val_pow_eq_pow_val,
    coe_eulerProdUnit]

/-- Helper lemma: cancel `X ^ v` from an equality `X ^ v * f = 0` in `ℤ⟦X⟧`. -/
theorem eq_zero_of_X_pow_mul_eq_zero {v : ℕ} {f : ℤ⟦X⟧} (h : (X : ℤ⟦X⟧) ^ v * f = 0) : f = 0 := by
  ext n; simpa [PowerSeries.coeff_X_pow_mul'] using congrArg (PowerSeries.coeff (v + n)) h

end MasterConstructors

end LostNotebook.FortyIdentities.SturmP237
