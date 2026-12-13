/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.ModularSturm
public import LostNotebook.Wave3.SturmModular.ZTrunc

/-!
# Level-15 and Level-30 Modular `η`-Quotient Engine for the 10th-Order Mock Theta Identities

This module builds a zero-character, low-Sturm-bound (`B ≤ 24`) `ModularForm` toolkit on `Γ₀(15)`
and `Γ₀(30)` and proves the five core algebraic/modular identities eliminating all square roots in
the 3-dissections of the 10th-order mock theta functions:

1. **`eta15MF`**: proves `η(τ)η(3τ)η(5τ)η(15τ) ∈ M₂(Γ₀(15))` with **trivial** character via the
   weight-4 (`Sturm = 8`) identity `16 f₁ f₂ = (2 f₁ - 14 f₂ - E₂,₃ + E₂,₅)²`. This immediately
   unlocks trivial-character `ModularForm` constructors for all-odd `η`-quotients on `Γ₀(15)` and
   for all 4 parity classes `{even, odd15, odd30, allOdd}` on `Γ₀(30)`.
2. **`xi1_eta_cleared`** (`Γ₀(15)`, weight 4, `Sturm = 8`):
   `5 q J₁ J₃ J₅² J₁₅² (1 - v₁) = (1 + v₁) (J₃⁵ J₅ - J₁⁵ J₁₅)`.
3. **`S15_eta_cleared`** (`Γ₀(15)`, weight 4, `Sturm = 8`):
   `1/s₁ - s₁ = J₃³ J₅³ / (q J₁³ J₁₅³) - 9 q J₃² J₁₅² / (J₁² J₅²) - 1`.
4. **`u0v0_sub_qu1v2_eq`** (`Γ₀(15)`, weight 4, `Sturm = 8`):
   `u₀ v₀ - q u₁ v₂ = J₁²`.
5. **`R0_mul_xi1_cleared`** (`Γ₀(15)`, weight 4, `Sturm = 8`):
   `(u₀ v₀ + q u₁ v₂) (1 - v₁) J₅² = (1 + v₁) (J₁² J₅² + 2 q J₃² J₁₅²)`.
6. **`W_eta_cleared`** (`Γ₀(30)`, weight 4, `Sturm = 24`):
   `1/k₁ + k₁ = J₂ J₃² J₅ J₁₅² / (q J₁ J₆ J₁₀³ J₃₀) + 2 q J₅² J₆² J₃₀² / (J₃ J₁₀⁴ J₁₅)`.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: `ZTrunc` Helpers for `etaFormalProd` and `eisensteinP` -/

section ZTruncHelpers

/-- Kernel-computable truncated integer series for `eisensteinP ℤ = 1 - 24 ∑ σ₁(n) qⁿ`. -/
def ztEisensteinP (B : ℕ) : ZTrunc :=
  ztOfFn B fun n ↦ if n = 0 then 1 else -24 * ((∑ d ∈ n.divisors, d : ℕ) : ℤ)

lemma matchesUpTo_eisensteinP (B : ℕ) : MatchesUpTo B (eisensteinP ℤ) (ztEisensteinP B) := fun i hi ↦ by
  rw [ztEisensteinP, ztCoeff_ztOfFn B _ hi]
  cases i with
  | zero => simp [eisensteinP, sigmaGen]
  | succ k => simp [eisensteinP, sigmaGen, ArithmeticFunction.sigma_apply]

/-- Kernel-computable integer power `(X^δ; X^δ)_∞ ^ e` truncated to degree `B`. -/
def ztEulerZPow (B δ : ℕ) (e : ℤ) : ZTrunc :=
  if 0 ≤ e then ztPow B (ztEulerProdPow B δ) e.toNat
  else ztPow B (ztInvUnit B (ztEulerProdPow B δ)) (-e).toNat

lemma matchesUpTo_eulerProdUnit_zpow (B : ℕ) {δ : ℕ} (hδ : δ ≠ 0) (e : ℤ) :
    MatchesUpTo B ((eulerProdUnit ℤ hδ ^ e : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) (ztEulerZPow B δ e) := by
  unfold ztEulerZPow
  split_ifs with h
  · have he : e = (e.toNat : ℤ) := (Int.toNat_of_nonneg h).symm
    conv_lhs => rw [he, zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
    exact matchesUpTo_pow (matchesUpTo_eulerProdPow B hδ) e.toNat
  · have hneg : e = -(((-e).toNat : ℤ)) := by omega
    have hinv_eq : (((eulerProdUnit ℤ hδ)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
        PowerSeries.invOfUnit (eulerProdPow ℤ δ) 1 := by
      apply (isUnit_eulerProdPow ℤ hδ).mul_right_cancel
      rw [← coe_eulerProdUnit ℤ hδ, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        coe_eulerProdUnit, PowerSeries.invOfUnit_mul _ 1 (constantCoeff_eulerProdPow ℤ hδ)]
    conv_lhs => rw [hneg, _root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hinv_eq]
    exact matchesUpTo_pow
      (matchesUpTo_invOfUnit (matchesUpTo_eulerProdPow B hδ) (constantCoeff_eulerProdPow ℤ hδ))
      (-e).toNat

/-- Truncated integer series for `X^v * etaFormalProd ℤ N r` via explicit divisor list `ds`. -/
def ztEtaTermList (B : ℕ) (ds : List ℕ) (r : ℕ → ℤ) (v : ℕ) : ZTrunc :=
  ztShift B v (ds.foldl (fun acc δ ↦ ztMul B acc (ztEulerZPow B δ (r δ))) (ztConst B 1))

private lemma matchesUpTo_foldl_prod {B : ℕ} (ds : List ℕ) (hnd : ds.Nodup)
    (hpos : ∀ δ ∈ ds, δ ≠ 0) (r : ℕ → ℤ) :
    MatchesUpTo B
      (∏ δ ∈ ds.toFinset, if h : δ = 0 then (1 : ℤ⟦X⟧) else ((eulerProdUnit ℤ h ^ r δ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧))
      (ds.foldl (fun acc δ ↦ ztMul B acc (ztEulerZPow B δ (r δ))) (ztConst B 1)) := by
  have hgen : ∀ (l : List ℕ) (hnd : l.Nodup) (hpos : ∀ δ ∈ l, δ ≠ 0) (init : ℤ⟦X⟧) (zinit : ZTrunc),
      MatchesUpTo B init zinit →
      MatchesUpTo B
        (init * ∏ δ ∈ l.toFinset, if h : δ = 0 then (1 : ℤ⟦X⟧) else ((eulerProdUnit ℤ h ^ r δ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧))
        (l.foldl (fun acc δ ↦ ztMul B acc (ztEulerZPow B δ (r δ))) zinit) := by
    intro l
    induction l with
    | nil =>
      intro _ _ init zinit hinit
      simpa using hinit
    | cons a t ih =>
      intro hnd hpos init zinit hinit
      rw [List.nodup_cons] at hnd
      have ha0 : a ≠ 0 := hpos a (by simp)
      have ha_not : a ∉ t.toFinset := by simpa using hnd.1
      rw [List.toFinset_cons, Finset.prod_insert ha_not, List.foldl_cons, dite_eq_right ha0]
      have hstep : MatchesUpTo B (init * ((eulerProdUnit ℤ ha0 ^ r a : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧))
          (ztMul B zinit (ztEulerZPow B a (r a))) :=
        matchesUpTo_mul hinit (matchesUpTo_eulerProdUnit_zpow B ha0 (r a))
      have hrec := ih hnd.2 (fun δ hδ ↦ hpos δ (by simp [hδ])) _ _ hstep
      simpa [mul_assoc] using hrec
  simpa [one_mul] using hgen ds hnd hpos 1 (ztConst B 1) (matchesUpTo_one (B := B))

lemma matchesUpTo_etaTerm_list {B N : ℕ} (ds : List ℕ) (hnd : ds.Nodup)
    (hdiv : ds.toFinset = N.divisors) (hpos : ∀ δ ∈ ds, δ ≠ 0) (r : ℕ → ℤ) (v : ℕ) :
    MatchesUpTo B ((X : ℤ⟦X⟧) ^ v * etaFormalProd ℤ N r) (ztEtaTermList B ds r v) := by
  rw [etaFormalProd, ← hdiv]
  exact matchesUpTo_X_pow_mul (matchesUpTo_foldl_prod ds hnd hpos r)

/-- Divisors of `15` and `30` as explicit `List ℕ`. -/
def divs15 : List ℕ := [1, 3, 5, 15]
def divs30 : List ℕ := [1, 2, 3, 5, 6, 10, 15, 30]

lemma matchesUpTo_etaTerm15 (B : ℕ) (r : ℕ → ℤ) (v : ℕ) :
    MatchesUpTo B ((X : ℤ⟦X⟧) ^ v * etaFormalProd ℤ 15 r) (ztEtaTermList B divs15 r v) :=
  matchesUpTo_etaTerm_list divs15 (by decide) (by decide) (by decide) r v

lemma matchesUpTo_etaTerm30 (B : ℕ) (r : ℕ → ℤ) (v : ℕ) :
    MatchesUpTo B ((X : ℤ⟦X⟧) ^ v * etaFormalProd ℤ 30 r) (ztEtaTermList B divs30 r v) :=
  matchesUpTo_etaTerm_list divs30 (by decide) (by decide) (by decide) r v

/-- Kernel-computable `ZTrunc` for a finite `ℤ`-linear combination of `η`-quotient terms. -/
def ztEtaCombo (B : ℕ) (ds : List ℕ) (terms : List (ℤ × (ℕ → ℤ) × ℕ)) : ZTrunc :=
  terms.foldl (fun acc t ↦ ztAdd B acc (ztSmul B t.1 (ztEtaTermList B ds t.2.1 t.2.2))) (ztConst B 0)

lemma matchesUpTo_etaCombo {B N : ℕ} (ds : List ℕ) (hnd : ds.Nodup)
    (hdiv : ds.toFinset = N.divisors) (hpos : ∀ δ ∈ ds, δ ≠ 0)
    (terms : List (ℤ × (ℕ → ℤ) × ℕ)) :
    MatchesUpTo B
      ((terms.map fun t ↦ (t.1 : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.2.2 * etaFormalProd ℤ N t.2.1)).sum)
      (ztEtaCombo B ds terms) := by
  have hgen : ∀ (l : List (ℤ × (ℕ → ℤ) × ℕ)) (init : ℤ⟦X⟧) (zinit : ZTrunc),
      MatchesUpTo B init zinit →
      MatchesUpTo B
        (init + (l.map fun t ↦ (t.1 : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.2.2 * etaFormalProd ℤ N t.2.1)).sum)
        (l.foldl (fun acc t ↦ ztAdd B acc (ztSmul B t.1 (ztEtaTermList B ds t.2.1 t.2.2))) zinit) := by
    intro l
    induction l with
    | nil => intro init zinit hinit; simpa using hinit
    | cons a t ih =>
      intro init zinit hinit
      rw [List.map_cons, List.sum_cons, List.foldl_cons]
      have hstep := matchesUpTo_add hinit
        (matchesUpTo_intCast_mul a.1 (matchesUpTo_etaTerm_list ds hnd hdiv hpos a.2.1 a.2.2))
      simpa [add_assoc] using ih _ _ hstep
  have h0 : MatchesUpTo B (0 : ℤ⟦X⟧) (ztConst B 0) := by
    simpa using matchesUpTo_const (B := B) 0
  simpa [zero_add, ztEtaCombo] using hgen terms 0 (ztConst B 0) h0

/-- Helper: `qExpansion` of a finite sum of `ModularForm (Gamma0 N) k`. -/
lemma qExp_list_sum_gamma0 (N : ℕ) [NeZero N] {k : ℤ}
    (fs : List (ModularForm (CongruenceSubgroup.Gamma0 N) k)) :
    qExpansion 1 ((fs.sum : ModularForm (CongruenceSubgroup.Gamma0 N) k) : ℍ → ℂ) =
      (fs.map fun (f : ModularForm (CongruenceSubgroup.Gamma0 N) k) ↦ qExpansion 1 (f : ℍ → ℂ)).sum := by
  induction fs with
  | nil =>
    rw [List.sum_nil, List.map_nil, List.sum_nil, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  | cons a t ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons,
      show ((a + t.sum : ModularForm (CongruenceSubgroup.Gamma0 N) k) : ℍ → ℂ) =
        (a : ℍ → ℂ) + (t.sum : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 N) a t.sum, ih]

/-- Helper: `dedekindPsi 30 = 72`. -/
theorem dedekindPsi_thirty : dedekindPsi 30 = 72 := by
  rw [show (30 : ℕ) = 2 * 15 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_fifteen]

/-- Helper: `qExpansion` of `restrictGamma0` is unchanged. -/
lemma qExpansion_restrictGamma0 {M N : ℕ} (hMN : M ∣ N) {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma0 M) k) :
    qExpansion 1 (restrictGamma0 hMN f : ℍ → ℂ) = qExpansion 1 (f : ℍ → ℂ) := rfl

end ZTruncHelpers

/-! ### Section 2: Trivial-Character `η(τ)η(3τ)η(5τ)η(15τ) ∈ M₂(Γ₀(15))` and Odd-Parity Constructors -/

section Eta15ModularForm

/-- Weight-2 even-exponent basis form `f₁ = η(3τ)⁴η(5τ)⁴ / (η(τ)²η(15τ)²) ∈ M₂(Γ₀(15))`. -/
def m15_f1 (δ : ℕ) : ℤ :=
  if δ = 1 then -1 else if δ = 3 then 2 else if δ = 5 then 2 else if δ = 15 then -1 else 0

/-- Weight-2 even-exponent basis form `f₂ = η(τ)⁴η(15τ)⁴ / (η(3τ)²η(5τ)²) ∈ M₂(Γ₀(15))`. -/
def m15_f2 (δ : ℕ) : ℤ :=
  if δ = 1 then 2 else if δ = 3 then -1 else if δ = 5 then -1 else if δ = 15 then 2 else 0

noncomputable def eta15_f1MF : ModularForm (CongruenceSubgroup.Gamma0 15) 2 :=
  etaQuotientMF (N := 15) m15_f1 (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)

noncomputable def eta15_f2MF : ModularForm (CongruenceSubgroup.Gamma0 15) 2 :=
  etaQuotientMF (N := 15) m15_f2 (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)

/-- Weight-2 trivial-character `ModularForm` `R := 2 f₁ - 14 f₂ - E₂,₃ + E₂,₅ ∈ M₂(Γ₀(15))`,
which equals `4 η(τ)η(3τ)η(5τ)η(15τ)` on all of `ℍ`! -/
noncomputable def eta15_four_rhsMF : ModularForm (CongruenceSubgroup.Gamma0 15) 2 :=
  (2 : ℂ) • eta15_f1MF - (14 : ℂ) • eta15_f2MF -
    restrictGamma0 (by decide : 3 ∣ 15) (eisenstein2SubScale 3) +
    restrictGamma0 (by decide : 5 ∣ 15) (eisenstein2SubScale 5)

private lemma map_eisensteinP_int_complex :
    PowerSeries.map (Int.castRingHom ℂ) (eisensteinP ℤ) = eisensteinP ℂ := by
  ext n
  rw [PowerSeries.coeff_map]
  cases n with
  | zero => simp [eisensteinP, sigmaGen]
  | succ k => simp [eisensteinP, sigmaGen]

private lemma map_expand_int_complex (k : ℕ) (hk : k ≠ 0) (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom ℂ) (f.expand k hk) =
      (PowerSeries.map (Int.castRingHom ℂ) f).expand k hk := by
  ext n
  by_cases hd : k ∣ n
  · obtain ⟨m, rfl⟩ := hd; simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hd]

private lemma qExp_eta15_f1MF :
    qExpansion 1 (eta15_f1MF : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) (etaFormalProd ℤ 15 (fun δ ↦ 2 * m15_f1 δ)) := by
  rw [show (eta15_f1MF : ℍ → ℂ) = etaQuotient 15 (fun δ ↦ 2 * m15_f1 δ) from rfl,
    qExpansion_etaQuotient_eq_eulerProd (N := 15) (v := 0) (by decide), pow_zero, one_mul,
    map_etaFormalProd]

private lemma qExp_eta15_f2MF :
    qExpansion 1 (eta15_f2MF : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) ((X : ℤ⟦X⟧) ^ 2 * etaFormalProd ℤ 15 (fun δ ↦ 2 * m15_f2 δ)) := by
  rw [show (eta15_f2MF : ℍ → ℂ) = etaQuotient 15 (fun δ ↦ 2 * m15_f2 δ) from rfl,
    qExpansion_etaQuotient_eq_eulerProd (N := 15) (v := 2) (by decide),
    map_mul, map_pow, PowerSeries.map_X, map_etaFormalProd]

private lemma qExp_eta15_four_rhsMF :
    qExpansion 1 (eta15_four_rhsMF : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        (2 * etaFormalProd ℤ 15 (fun δ ↦ 2 * m15_f1 δ) -
         14 * ((X : ℤ⟦X⟧) ^ 2 * etaFormalProd ℤ 15 (fun δ ↦ 2 * m15_f2 δ)) -
         (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide)) +
         (eisensteinP ℤ - 5 * (eisensteinP ℤ).expand 5 (by decide))) := by
  set a1 : ModularForm (CongruenceSubgroup.Gamma0 15) 2 := (2 : ℂ) • eta15_f1MF
  set a2 : ModularForm (CongruenceSubgroup.Gamma0 15) 2 := (14 : ℂ) • eta15_f2MF
  set a3 : ModularForm (CongruenceSubgroup.Gamma0 15) 2 := restrictGamma0 (by decide : 3 ∣ 15) (eisenstein2SubScale 3)
  set a4 : ModularForm (CongruenceSubgroup.Gamma0 15) 2 := restrictGamma0 (by decide : 5 ∣ 15) (eisenstein2SubScale 5)
  have hcoe : (eta15_four_rhsMF : ℍ → ℂ) = (((a1 - a2 - a3 : ModularForm _ 2) : ℍ → ℂ) + (a4 : ℍ → ℂ)) := rfl
  rw [hcoe, ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 15) (a1 - a2 - a3) a4,
    show ((a1 - a2 - a3 : ModularForm _ 2) : ℍ → ℂ) = ((a1 - a2 : ModularForm _ 2) : ℍ → ℂ) - (a3 : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 15) (a1 - a2) a3,
    show ((a1 - a2 : ModularForm _ 2) : ℍ → ℂ) = (a1 : ℍ → ℂ) - (a2 : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 15) a1 a2,
    show (a1 : ℍ → ℂ) = (2 : ℂ) • (eta15_f1MF : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 15) (2 : ℂ) eta15_f1MF,
    show (a2 : ℍ → ℂ) = (14 : ℂ) • (eta15_f2MF : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 15) (14 : ℂ) eta15_f2MF,
    show qExpansion 1 (a3 : ℍ → ℂ) = qExpansion 1 (eisenstein2SubScale 3 : ℍ → ℂ) from rfl,
    show qExpansion 1 (a4 : ℍ → ℂ) = qExpansion 1 (eisenstein2SubScale 5 : ℍ → ℂ) from rfl,
    qExp_eta15_f1MF, qExp_eta15_f2MF,
    qExpansion_eisenstein2SubScale 3, qExpansion_eisenstein2SubScale 5]
  simp only [map_add, map_sub, map_mul, map_ofNat, map_eisensteinP_int_complex,
    map_expand_int_complex, Algebra.smul_def]
  rfl

/-- **Key Weight-4 Level-15 Square Identity** (`Sturm = 8`):
`16 f₁ f₂ = (2 f₁ - 14 f₂ - E₂,₃ + E₂,₅)²` in `M₄(Γ₀(15))`. -/
private lemma eta15_sq_eq_rhs_sq :
    (16 : ℂ) • (eta15_f1MF.mul eta15_f2MF) = eta15_four_rhsMF.mul eta15_four_rhsMF := by
  apply sub_eq_zero.mp
  apply eq_zero_of_gamma0_sturm (N := 15) (k := 4)
  let P1 : ℤ⟦X⟧ := etaFormalProd ℤ 15 (fun δ ↦ 2 * m15_f1 δ)
  let P2 : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ 2 * etaFormalProd ℤ 15 (fun δ ↦ 2 * m15_f2 δ)
  let PR : ℤ⟦X⟧ := 2 * P1 - 14 * P2 - (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide)) +
      (eisensteinP ℤ - 5 * (eisensteinP ℤ).expand 5 (by decide))
  let D : ℤ⟦X⟧ := 16 * (P1 * P2) - PR * PR
  have hq : qExpansion 1 (((16 : ℂ) • (eta15_f1MF.mul eta15_f2MF) -
      eta15_four_rhsMF.mul eta15_four_rhsMF : ModularForm (CongruenceSubgroup.Gamma0 15) 4) : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) D := by
    have hsub : (((16 : ℂ) • (eta15_f1MF.mul eta15_f2MF) -
        eta15_four_rhsMF.mul eta15_four_rhsMF : ModularForm (CongruenceSubgroup.Gamma0 15) 4) : ℍ → ℂ) =
        (((16 : ℂ) • (eta15_f1MF.mul eta15_f2MF) : ModularForm _ 4) : ℍ → ℂ) -
        ((eta15_four_rhsMF.mul eta15_four_rhsMF : ModularForm _ 4) : ℍ → ℂ) := rfl
    rw [hsub,
      ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 15)
        ((16 : ℂ) • (eta15_f1MF.mul eta15_f2MF)) (eta15_four_rhsMF.mul eta15_four_rhsMF),
      show (((16 : ℂ) • (eta15_f1MF.mul eta15_f2MF) : ModularForm _ 4) : ℍ → ℂ) =
        (16 : ℂ) • ((eta15_f1MF.mul eta15_f2MF : ModularForm _ 4) : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 15) (16 : ℂ)
        (eta15_f1MF.mul eta15_f2MF),
      ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_gamma0 15) eta15_f1MF eta15_f2MF,
      ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_gamma0 15) eta15_four_rhsMF eta15_four_rhsMF,
      qExp_eta15_f1MF, qExp_eta15_f2MF, qExp_eta15_four_rhsMF]
    simp only [D, PR, P1, P2, map_sub, map_mul, map_ofNat, Algebra.smul_def]
  rw [hq]
  have hB : (4 * dedekindPsi 15) / 12 = 8 := by rw [dedekindPsi_fifteen]
  rw [hB]
  let z1 : ZTrunc := ztEtaTermList 8 divs15 (fun δ ↦ 2 * m15_f1 δ) 0
  let z2 : ZTrunc := ztEtaTermList 8 divs15 (fun δ ↦ 2 * m15_f2 δ) 2
  let zP : ZTrunc := ztEisensteinP 8
  let zE3 : ZTrunc := ztSub 8 zP (ztSmul 8 3 (ztScale 8 3 zP))
  let zE5 : ZTrunc := ztSub 8 zP (ztSmul 8 5 (ztScale 8 5 zP))
  let zR : ZTrunc := ztAdd 8 (ztSub 8 (ztSub 8 (ztSmul 8 2 z1) (ztSmul 8 14 z2)) zE3) zE5
  let zD : ZTrunc := ztSub 8 (ztSmul 8 16 (ztMul 8 z1 z2)) (ztMul 8 zR zR)
  have hm1 : MatchesUpTo 8 P1 z1 := by
    simpa [P1] using matchesUpTo_etaTerm15 8 (fun δ ↦ 2 * m15_f1 δ) 0
  have hm2 : MatchesUpTo 8 P2 z2 := matchesUpTo_etaTerm15 8 (fun δ ↦ 2 * m15_f2 δ) 2
  have hmP : MatchesUpTo 8 (eisensteinP ℤ) zP := matchesUpTo_eisensteinP 8
  have hmE3 : MatchesUpTo 8 (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide)) zE3 :=
    matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 3 (matchesUpTo_expand (by decide) hmP))
  have hmE5 : MatchesUpTo 8 (eisensteinP ℤ - 5 * (eisensteinP ℤ).expand 5 (by decide)) zE5 :=
    matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 5 (matchesUpTo_expand (by decide) hmP))
  have hmR : MatchesUpTo 8 PR zR :=
    matchesUpTo_add
      (matchesUpTo_sub
        (matchesUpTo_sub
          (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 2 hm1)
          (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 14 hm2))
        hmE3)
      hmE5
  have hmD : MatchesUpTo 8 D zD :=
    matchesUpTo_sub
      (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 16 (matchesUpTo_mul hm1 hm2))
      (matchesUpTo_mul hmR hmR)
  have hz : ∀ i ≤ 8, D.coeff i = 0 := coeff_eq_zero_of_matchesUpTo hmD (by decide)
  intro i hi
  rw [PowerSeries.coeff_map, hz i hi, map_zero]

/-- Pointwise identity on `ℍ`: `4 η(τ)η(3τ)η(5τ)η(15τ) = 2 f₁ - 14 f₂ - E₂,₃ + E₂,₅`! -/
private lemma four_mul_eta15_eq_rhs :
    (4 : ℂ) • etaQuotient 15 (fun _ ↦ 1) = (eta15_four_rhsMF : ℍ → ℂ) := by
  have hsq_eta : (etaQuotient 15 (fun _ ↦ 1)) ^ 2 = (eta15_f1MF.mul eta15_f2MF : ℍ → ℂ) := by
    ext τ
    change (∏ δ ∈ (15 : ℕ).divisors, ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (1 : ℤ)) ^ 2 =
      (∏ δ ∈ (15 : ℕ).divisors, ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (2 * m15_f1 δ)) *
        (∏ δ ∈ (15 : ℕ).divisors, ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ^ (2 * m15_f2 δ))
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    have hη : ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ≠ 0 := by
      have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)
      exact ModularForm.eta_ne_zero (by simp [upperHalfPlaneSet, hδpos, τ.im_pos])
    rw [zpow_one, ← zpow_add₀ hη, show (2 : ℤ) * m15_f1 δ + 2 * m15_f2 δ = 2 by
      have hmem : δ ∈ ({1, 3, 5, 15} : Finset ℕ) := by
        simpa [show (15 : ℕ).divisors = {1, 3, 5, 15} by decide] using hδ
      fin_cases hmem <;> decide]
    norm_cast
  have hsq : ∀ τ : ℍ, (4 * etaQuotient 15 (fun _ ↦ 1) τ) ^ 2 = (eta15_four_rhsMF τ) ^ 2 := fun τ ↦ by
    have h1 : (16 : ℂ) * (eta15_f1MF.mul eta15_f2MF) τ = eta15_four_rhsMF τ * eta15_four_rhsMF τ :=
      congrFun (congrArg DFunLike.coe eta15_sq_eq_rhs_sq) τ
    have h2 : etaQuotient 15 (fun _ ↦ 1) τ ^ 2 = (eta15_f1MF.mul eta15_f2MF) τ := congrFun hsq_eta τ
    linear_combination 16 * h2 + h1
  let g : ℍ → ℂ := fun τ ↦ eta15_four_rhsMF τ / (4 * etaQuotient 15 (fun _ ↦ 1) τ)
  have hden_ne : ∀ τ : ℍ, (4 : ℂ) * etaQuotient 15 (fun _ ↦ 1) τ ≠ 0 := fun τ ↦
    mul_ne_zero (by norm_num) (etaQuotient_ne_zero _ τ)
  have hg_sq : ∀ τ : ℍ, g τ ^ 2 = 1 := fun τ ↦ by
    dsimp only [g]; rw [div_pow, ← hsq τ, div_self (pow_ne_zero 2 (hden_ne τ))]
  have hg_cont : Continuous g :=
    eta15_four_rhsMF.holo'.continuous.div
      (continuous_const.mul (etaQuotient_mdifferentiable 15 (fun _ ↦ 1)).continuous) hden_ne
  have hconst : ∀ τ : ℍ, g τ = g UpperHalfPlane.I := by
    have hmem : ∀ τ : ℍ, g τ = 1 ∨ g τ = -1 := fun τ ↦ sq_eq_one_iff.mp (hg_sq τ)
    let S : Set ℍ := {τ | g τ = g UpperHalfPlane.I}
    have hS_closed : IsClosed S := isClosed_eq hg_cont continuous_const
    have hS_open : IsOpen S := by
      have hcomp : S = g ⁻¹' Metric.ball (g UpperHalfPlane.I) 1 := by
        ext τ
        simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, Complex.dist_eq]
        constructor
        · intro h; rw [h, sub_self, norm_zero]; exact zero_lt_one
        · intro hlt
          rcases hmem τ with h1 | h1 <;> rcases hmem UpperHalfPlane.I with h2 | h2
          · rw [h1, h2]
          · exfalso; rw [h1, h2] at hlt; norm_num at hlt
          · exfalso; rw [h1, h2] at hlt; norm_num at hlt
          · rw [h1, h2]
      rw [hcomp]
      exact Metric.isOpen_ball.preimage hg_cont
    have hS_univ : S = Set.univ :=
      IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨UpperHalfPlane.I, rfl⟩
    intro τ
    have hmemS : τ ∈ S := by rw [hS_univ]; trivial
    exact hmemS
  rcases sq_eq_one_iff.mp (hg_sq UpperHalfPlane.I) with hpos | hneg
  · ext τ
    have h1 := hconst τ; rw [hpos] at h1
    simp only [g, div_eq_iff (hden_ne τ), one_mul] at h1
    simpa [Pi.smul_apply, smul_eq_mul] using h1.symm
  · exfalso
    have hneg_fn : ((-(1 / 4 : ℂ) • eta15_four_rhsMF : ModularForm (CongruenceSubgroup.Gamma0 15) 2) : ℍ → ℂ) =
        etaQuotient 15 (fun _ ↦ 1) := by
      ext τ
      have h1 := hconst τ; rw [hneg] at h1
      simp only [g, div_eq_iff (hden_ne τ)] at h1
      change -(1 / 4 : ℂ) * eta15_four_rhsMF τ = etaQuotient 15 (fun _ ↦ 1) τ
      linear_combination -(1 / 4 : ℂ) * h1
    have hq_eta : qExpansion 1 (etaQuotient 15 (fun _ ↦ 1)) =
        (X : ℂ⟦X⟧) ^ 1 * etaFormalProd ℂ 15 (fun _ ↦ 1) :=
      qExpansion_etaQuotient_eq_eulerProd (N := 15) (r := fun _ ↦ 1) (v := 1) (by decide)
    have hq_neg : (-(1 / 4 : ℂ)) • qExpansion 1 (eta15_four_rhsMF : ℍ → ℂ) =
        (X : ℂ⟦X⟧) ^ 1 * etaFormalProd ℂ 15 (fun _ ↦ 1) := by
      rw [← ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 15) (-(1 / 4 : ℂ)) eta15_four_rhsMF]
      change qExpansion 1 ((-(1 / 4 : ℂ) • eta15_four_rhsMF : ModularForm _ 2) : ℍ → ℂ) = _
      rw [hneg_fn, hq_eta]
    have hc1 := congrArg (PowerSeries.coeff 1) hq_neg
    rw [PowerSeries.coeff_smul, qExp_eta15_four_rhsMF] at hc1
    have hL : (PowerSeries.map (Int.castRingHom ℂ)
        (2 * etaFormalProd ℤ 15 (fun δ ↦ 2 * m15_f1 δ) -
         14 * ((X : ℤ⟦X⟧) ^ 2 * etaFormalProd ℤ 15 (fun δ ↦ 2 * m15_f2 δ)) -
         (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide)) +
         (eisensteinP ℤ - 5 * (eisensteinP ℤ).expand 5 (by decide)))).coeff 1 = (4 : ℂ) := by
      rw [PowerSeries.coeff_map]
      let z1 := ztEtaTermList 1 divs15 (fun δ ↦ 2 * m15_f1 δ) 0
      let z2 := ztEtaTermList 1 divs15 (fun δ ↦ 2 * m15_f2 δ) 2
      let zP := ztEisensteinP 1
      let zR := ztAdd 1 (ztSub 1 (ztSub 1 (ztSmul 1 2 z1) (ztSmul 1 14 z2))
        (ztSub 1 zP (ztSmul 1 3 (ztScale 1 3 zP))))
        (ztSub 1 zP (ztSmul 1 5 (ztScale 1 5 zP)))
      have hm1 : MatchesUpTo 1 (etaFormalProd ℤ 15 (fun δ ↦ 2 * m15_f1 δ)) z1 := by
        simpa using matchesUpTo_etaTerm15 1 (fun δ ↦ 2 * m15_f1 δ) 0
      have hm2 := matchesUpTo_etaTerm15 1 (fun δ ↦ 2 * m15_f2 δ) 2
      have hmP := matchesUpTo_eisensteinP 1
      have hmR : MatchesUpTo 1 _ zR :=
        matchesUpTo_add
          (matchesUpTo_sub
            (matchesUpTo_sub
              (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 2 hm1)
              (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 14 hm2))
            (matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 3 (matchesUpTo_expand (by decide) hmP))))
          (matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul 5 (matchesUpTo_expand (by decide) hmP)))
      rw [hmR 1 le_rfl, show ztCoeff zR 1 = 4 by decide]
      norm_num
    have hR : ((X : ℂ⟦X⟧) ^ 1 * etaFormalProd ℂ 15 (fun _ ↦ 1)).coeff 1 = (1 : ℂ) := by
      rw [pow_one, PowerSeries.coeff_succ_X_mul, ← map_etaFormalProd (Int.castRingHom ℂ),
        PowerSeries.coeff_map]
      have hcc : (etaFormalProd ℤ 15 (fun _ ↦ 1)).coeff 0 = 1 := by
        have hm := matchesUpTo_etaTerm15 0 (fun _ ↦ 1) 0
        have h0 := hm 0 le_rfl
        simp only [pow_zero, one_mul] at h0
        rw [h0]; decide
      rw [hcc]; norm_num
    rw [hL, hR] at hc1
    norm_num at hc1

/-- **Weight-2 Trivial-Character Cusp Form `η(τ)η(3τ)η(5τ)η(15τ) ∈ M₂(Γ₀(15))`**! -/
noncomputable def eta15MF : ModularForm (CongruenceSubgroup.Gamma0 15) 2 :=
  (1 / 4 : ℂ) • eta15_four_rhsMF

theorem coe_eta15MF : (eta15MF : ℍ → ℂ) = etaQuotient 15 (fun _ ↦ 1) := by
  change (1 / 4 : ℂ) • (eta15_four_rhsMF : ℍ → ℂ) = _
  rw [← four_mul_eta15_eq_rhs, smul_smul]; norm_num

theorem eta15_slash_gamma0 (γ : CongruenceSubgroup.Gamma0 15) :
    etaQuotient 15 (fun _ ↦ 1) ∣[(2 : ℤ)] γ.1 = etaQuotient 15 (fun _ ↦ 1) := by
  rw [← coe_eta15MF]
  exact eta15MF.slash_action_eq' _ ⟨γ.1, γ.2, rfl⟩

/-- `η(2τ)η(6τ)η(10τ)η(30τ) ∈ M₂(Γ₀(30))` with trivial character, obtained via `scaleLevel 2`. -/
noncomputable def eta15DoubleMF : ModularForm (CongruenceSubgroup.Gamma0 30) 2 :=
  scaleLevel 2 eta15MF

private lemma etaQuotient_15_eq_30_odd15 :
    etaQuotient 15 (fun _ ↦ 1) = etaQuotient 30 (fun δ ↦ if δ ∣ 15 then 1 else 0) := by
  ext τ
  unfold etaQuotient
  have h15 : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide
  have h30 : (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} := by decide
  rw [h15, h30]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, show (1 : ℕ) ∣ 15 by decide,
    show ¬ ((2 : ℕ) ∣ 15) by decide, show (3 : ℕ) ∣ 15 by decide, show (5 : ℕ) ∣ 15 by decide,
    show ¬ ((6 : ℕ) ∣ 15) by decide, show ¬ ((10 : ℕ) ∣ 15) by decide,
    show (15 : ℕ) ∣ 15 by decide, show ¬ ((30 : ℕ) ∣ 15) by decide, ↓reduceIte, zpow_zero,
    one_mul, mul_one]

private lemma coe_eta15DoubleMF :
    (eta15DoubleMF : ℍ → ℂ) = etaQuotient 30 (fun δ ↦ if Even δ then 1 else 0) := by
  ext τ
  rw [eta15DoubleMF, scaleLevel_apply, coe_eta15MF]
  unfold etaQuotient
  have h15 : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide
  have h30 : (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} := by decide
  rw [h15, h30]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, zpow_one, zpow_zero,
    show ¬ Even (1 : ℕ) by decide, show Even (2 : ℕ) by decide, show ¬ Even (3 : ℕ) by decide,
    show ¬ Even (5 : ℕ) by decide, show Even (6 : ℕ) by decide, show Even (10 : ℕ) by decide,
    show ¬ Even (15 : ℕ) by decide, show Even (30 : ℕ) by decide, ↓reduceIte, one_mul]
  have h1 : (1 : ℂ) * (2 * (τ : ℂ)) = 2 * (τ : ℂ) := by ring
  have h3 : (3 : ℂ) * (2 * (τ : ℂ)) = 6 * (τ : ℂ) := by ring
  have h5 : (5 : ℂ) * (2 * (τ : ℂ)) = 10 * (τ : ℂ) := by ring
  have h15 : (15 : ℂ) * (2 * (τ : ℂ)) = 30 * (τ : ℂ) := by ring
  simp only [Nat.cast_one, Nat.cast_ofNat, h1, h3, h5, h15]

private lemma etaQuotient_mul (N : ℕ) (r₁ r₂ : ℕ → ℤ) :
    etaQuotient N r₁ * etaQuotient N r₂ = etaQuotient N (fun δ ↦ r₁ δ + r₂ δ) := by
  ext τ
  simp only [Pi.mul_apply, etaQuotient, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  have hη : ModularForm.eta ((δ : ℂ) * (τ : ℂ)) ≠ 0 := by
    have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)
    exact ModularForm.eta_ne_zero (by simp [upperHalfPlaneSet, hδpos, τ.im_pos])
  exact (zpow_add₀ hη (r₁ δ) (r₂ δ)).symm

/-- **Bundled `ModularForm (Gamma0 15) k` for All-Odd `η`-Quotients** (`r δ = 2 m δ + 1`). -/
noncomputable def eta15OddMF (r : ℕ → ℤ) {k : ℤ}
    (hodd : ∀ δ ∈ (15 : ℕ).divisors, r δ = 2 * ((r δ - 1) / 2) + 1)
    (hk : ∑ δ ∈ (15 : ℕ).divisors, (r δ - 1) / 2 = k - 2) (hk_even : Even (k - 2))
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ (15 : ℕ).divisors, (δ : ℤ) * ((r δ - 1) / 2))
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ (15 : ℕ).divisors, ((15 / δ : ℕ) : ℤ) * ((r δ - 1) / 2))
    (hcusp : ∀ c ∈ (15 : ℕ).divisors, 0 ≤ etaCuspVal24N 15 r c) :
    ModularForm (CongruenceSubgroup.Gamma0 15) k where
  toFun := etaQuotient 15 r
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    have hsplit : etaQuotient 15 r =
        etaQuotient 15 (fun _ ↦ 1) * etaQuotient 15 (fun δ ↦ 2 * ((r δ - 1) / 2)) := by
      rw [etaQuotient_mul]
      ext τ; unfold etaQuotient
      refine Finset.prod_congr rfl fun δ hδ ↦ ?_
      dsimp only
      rw [show 1 + 2 * ((r δ - 1) / 2) = r δ by linarith [hodd δ hδ]]
    change etaQuotient 15 r ∣[k] γ = etaQuotient 15 r
    rw [hsplit, show k = 2 + (k - 2) by ring, ModularForm.mul_slash_SL2,
      eta15_slash_gamma0 ⟨γ, hγ⟩, etaQuotient_even_slash_gamma0 hk hk_even h1 h2 ⟨γ, hγ⟩]
  holo' := etaQuotient_mdifferentiable 15 r
  bdd_at_cusps' := fun {c} hc ↦ by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hsum : ∑ δ ∈ (15 : ℕ).divisors, r δ = 2 * k := by
      have h1' : ∑ δ ∈ (15 : ℕ).divisors, r δ =
          ∑ δ ∈ (15 : ℕ).divisors, (2 * ((r δ - 1) / 2) + 1) :=
        Finset.sum_congr rfl fun δ hδ ↦ hodd δ hδ
      rw [h1', Finset.sum_add_distrib, ← Finset.mul_sum, hk,
        show ∑ _δ ∈ (15 : ℕ).divisors, (1 : ℤ) = 4 by decide]
      ring
    exact etaQuotient_cusp_bdd hsum hcusp γ

/-- The four trivial-character parity classes on `Γ₀(30)`. -/
inductive EtaParity30 where
  | even
  | odd15
  | odd30
  | allOdd
  deriving DecidableEq

/-- Base offset exponent vector `p_δ ∈ {0, 1}` for each parity class on `Γ₀(30)`. -/
def parityOffset30 (p : EtaParity30) (δ : ℕ) : ℤ :=
  match p with
  | .even => 0
  | .odd15 => if δ ∣ 15 then 1 else 0
  | .odd30 => if Even δ then 1 else 0
  | .allOdd => 1

/-- Weight of the base parity form on `Γ₀(30)`: `0` (even), `2` (odd15 / odd30), `4` (allOdd). -/
def parityWeight30 (p : EtaParity30) : ℤ :=
  match p with
  | .even => 0
  | .odd15 => 2
  | .odd30 => 2
  | .allOdd => 4

private lemma parityBase30_slash (p : EtaParity30) (γ : CongruenceSubgroup.Gamma0 30) :
    etaQuotient 30 (parityOffset30 p) ∣[parityWeight30 p] γ.1 = etaQuotient 30 (parityOffset30 p) := by
  cases p with
  | even =>
    have h0 : etaQuotient 30 (parityOffset30 .even) = (1 : ℍ → ℂ) := by
      ext τ; simp [etaQuotient, parityOffset30]
    rw [h0]; ext τ; simp [SL_slash_apply, parityWeight30]
  | odd15 =>
    have h15 : (etaQuotient 30 (parityOffset30 .odd15)) =
        (restrictGamma0 (by decide : 15 ∣ 30) eta15MF : ℍ → ℂ) := by
      rw [show (restrictGamma0 (by decide : 15 ∣ 30) eta15MF : ℍ → ℂ) = (eta15MF : ℍ → ℂ) from rfl,
        coe_eta15MF, etaQuotient_15_eq_30_odd15]; rfl
    rw [h15]
    exact (restrictGamma0 (by decide : 15 ∣ 30) eta15MF).slash_action_eq' _ ⟨γ.1, γ.2, rfl⟩
  | odd30 =>
    have h30 : etaQuotient 30 (parityOffset30 .odd30) = (eta15DoubleMF : ℍ → ℂ) :=
      coe_eta15DoubleMF.symm
    rw [h30]
    exact eta15DoubleMF.slash_action_eq' _ ⟨γ.1, γ.2, rfl⟩
  | allOdd =>
    have hall : etaQuotient 30 (parityOffset30 .allOdd) =
        ((restrictGamma0 (by decide : 15 ∣ 30) eta15MF).mul eta15DoubleMF : ℍ → ℂ) := by
      change etaQuotient 30 (parityOffset30 .allOdd) =
        (restrictGamma0 (by decide : 15 ∣ 30) eta15MF : ℍ → ℂ) * (eta15DoubleMF : ℍ → ℂ)
      rw [show (restrictGamma0 (by decide : 15 ∣ 30) eta15MF : ℍ → ℂ) = (eta15MF : ℍ → ℂ) from rfl,
        coe_eta15MF, etaQuotient_15_eq_30_odd15, coe_eta15DoubleMF, etaQuotient_mul]
      ext τ; unfold etaQuotient
      refine Finset.prod_congr rfl fun δ hδ ↦ ?_
      have hmem : δ ∈ ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ) := by
        simpa [show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide] using hδ
      congr 1; fin_cases hmem <;> decide
    rw [hall]
    exact ((restrictGamma0 (by decide : 15 ∣ 30) eta15MF).mul eta15DoubleMF).slash_action_eq' _
      ⟨γ.1, γ.2, rfl⟩

/-- **Universal Trivial-Character `ModularForm (Gamma0 30) k` Constructor** covering ALL FOUR
parity classes `{even, odd15, odd30, allOdd}` with decidable side conditions! -/
noncomputable def eta30MF (p : EtaParity30) (r : ℕ → ℤ) {k : ℤ}
    (hpar : ∀ δ ∈ (30 : ℕ).divisors, r δ = 2 * ((r δ - parityOffset30 p δ) / 2) + parityOffset30 p δ)
    (hk : ∑ δ ∈ (30 : ℕ).divisors, (r δ - parityOffset30 p δ) / 2 = k - parityWeight30 p)
    (hk_even : Even (k - parityWeight30 p))
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * ((r δ - parityOffset30 p δ) / 2))
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, ((30 / δ : ℕ) : ℤ) * ((r δ - parityOffset30 p δ) / 2))
    (hcusp : ∀ c ∈ (30 : ℕ).divisors, 0 ≤ etaCuspVal24N 30 r c) :
    ModularForm (CongruenceSubgroup.Gamma0 30) k where
  toFun := etaQuotient 30 r
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    have hsplit : etaQuotient 30 r =
        etaQuotient 30 (parityOffset30 p) *
          etaQuotient 30 (fun δ ↦ 2 * ((r δ - parityOffset30 p δ) / 2)) := by
      rw [etaQuotient_mul]
      ext τ; unfold etaQuotient
      refine Finset.prod_congr rfl fun δ hδ ↦ ?_
      dsimp only
      rw [show parityOffset30 p δ + 2 * ((r δ - parityOffset30 p δ) / 2) = r δ by linarith [hpar δ hδ]]
    change etaQuotient 30 r ∣[k] γ = etaQuotient 30 r
    rw [hsplit, show k = parityWeight30 p + (k - parityWeight30 p) by ring, ModularForm.mul_slash_SL2,
      parityBase30_slash p ⟨γ, hγ⟩, etaQuotient_even_slash_gamma0 hk hk_even h1 h2 ⟨γ, hγ⟩]
  holo' := etaQuotient_mdifferentiable 30 r
  bdd_at_cusps' := fun {c} hc ↦ by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hsum : ∑ δ ∈ (30 : ℕ).divisors, r δ = 2 * k := by
      have h1' : ∑ δ ∈ (30 : ℕ).divisors, r δ =
          ∑ δ ∈ (30 : ℕ).divisors, (2 * ((r δ - parityOffset30 p δ) / 2) + parityOffset30 p δ) :=
        Finset.sum_congr rfl fun δ hδ ↦ hpar δ hδ
      have hp : ∑ δ ∈ (30 : ℕ).divisors, parityOffset30 p δ = 2 * parityWeight30 p := by
        cases p <;> decide
      rw [h1', Finset.sum_add_distrib, ← Finset.mul_sum, hk, hp]
      ring
    exact etaQuotient_cusp_bdd hsum hcusp γ

end Eta15ModularForm

/-! ### Section 3: One-Line Sturm Identity Engines for `Γ₀(15)` and `Γ₀(30)` -/

section SturmEngines

/-- Compact descriptor for a single `η`-quotient term `c * q^v * ∏ η(δτ)^{r δ}` on `Γ₀(15)`. -/
structure EtaTerm15 where
  coeff : ℤ
  exp : ℕ → ℤ
  isOdd : Bool
  shift : ℕ

/-- Compact descriptor for a single `η`-quotient term `c * q^v * ∏ η(δτ)^{r δ}` on `Γ₀(30)`. -/
structure EtaTerm30 where
  coeff : ℤ
  exp : ℕ → ℤ
  parity : EtaParity30
  shift : ℕ

/-- Decidable check that `t : EtaTerm15` defines a holomorphic weight-`k` form on `Γ₀(15)`. -/
def EtaTerm15.Valid (k : ℕ) (t : EtaTerm15) : Prop :=
  (∑ δ ∈ (15 : ℕ).divisors, (δ : ℤ) * t.exp δ = 24 * (t.shift : ℤ)) ∧
  (∀ c ∈ (15 : ℕ).divisors, 0 ≤ etaCuspVal24N 15 t.exp c) ∧
  if t.isOdd then
    (∀ δ ∈ (15 : ℕ).divisors, t.exp δ = 2 * ((t.exp δ - 1) / 2) + 1) ∧
    (∑ δ ∈ (15 : ℕ).divisors, (t.exp δ - 1) / 2 = (k : ℤ) - 2) ∧
    Even ((k : ℤ) - 2) ∧
    ((12 : ℤ) ∣ ∑ δ ∈ (15 : ℕ).divisors, (δ : ℤ) * ((t.exp δ - 1) / 2)) ∧
    ((12 : ℤ) ∣ ∑ δ ∈ (15 : ℕ).divisors, ((15 / δ : ℕ) : ℤ) * ((t.exp δ - 1) / 2))
  else
    (∀ δ ∈ (15 : ℕ).divisors, t.exp δ = 2 * (t.exp δ / 2)) ∧
    (∑ δ ∈ (15 : ℕ).divisors, t.exp δ / 2 = (k : ℤ)) ∧
    Even (k : ℤ) ∧
    ((12 : ℤ) ∣ ∑ δ ∈ (15 : ℕ).divisors, (δ : ℤ) * (t.exp δ / 2)) ∧
    ((12 : ℤ) ∣ ∑ δ ∈ (15 : ℕ).divisors, ((15 / δ : ℕ) : ℤ) * (t.exp δ / 2))

instance (k : ℕ) (t : EtaTerm15) : Decidable (t.Valid k) := by
  unfold EtaTerm15.Valid; infer_instance

/-- Decidable check that `t : EtaTerm30` defines a holomorphic weight-`k` form on `Γ₀(30)`. -/
def EtaTerm30.Valid (k : ℕ) (t : EtaTerm30) : Prop :=
  (∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * t.exp δ = 24 * (t.shift : ℤ)) ∧
  (∀ c ∈ (30 : ℕ).divisors, 0 ≤ etaCuspVal24N 30 t.exp c) ∧
  (∀ δ ∈ (30 : ℕ).divisors,
    t.exp δ = 2 * ((t.exp δ - parityOffset30 t.parity δ) / 2) + parityOffset30 t.parity δ) ∧
  (∑ δ ∈ (30 : ℕ).divisors, (t.exp δ - parityOffset30 t.parity δ) / 2 = (k : ℤ) - parityWeight30 t.parity) ∧
  Even ((k : ℤ) - parityWeight30 t.parity) ∧
  ((12 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * ((t.exp δ - parityOffset30 t.parity δ) / 2)) ∧
  ((12 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, ((30 / δ : ℕ) : ℤ) * ((t.exp δ - parityOffset30 t.parity δ) / 2))

instance (k : ℕ) (t : EtaTerm30) : Decidable (t.Valid k) := by
  unfold EtaTerm30.Valid; infer_instance

private noncomputable def EtaTerm15.toMF {k : ℕ} (t : EtaTerm15) (ht : t.Valid k) :
    ModularForm (CongruenceSubgroup.Gamma0 15) (k : ℤ) :=
  (t.coeff : ℂ) •
    if hodd : t.isOdd = true then
      eta15OddMF t.exp
        (by have hv := ht.2.2; simp only [hodd, ↓reduceIte] at hv; exact hv.1)
        (by have hv := ht.2.2; simp only [hodd, ↓reduceIte] at hv; exact hv.2.1)
        (by have hv := ht.2.2; simp only [hodd, ↓reduceIte] at hv; exact hv.2.2.1)
        (by have hv := ht.2.2; simp only [hodd, ↓reduceIte] at hv; exact hv.2.2.2.1)
        (by have hv := ht.2.2; simp only [hodd, ↓reduceIte] at hv; exact hv.2.2.2.2)
        ht.2.1
    else
      etaQuotientMF (N := 15) (fun δ ↦ t.exp δ / 2)
        (by have hv := ht.2.2; simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hv; exact hv.2.1)
        (by have hv := ht.2.2; simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hv; exact hv.2.2.1)
        (by have hv := ht.2.2; simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hv; exact hv.2.2.2.1)
        (by have hv := ht.2.2; simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hv; exact hv.2.2.2.2)
        (by
          have hv := ht.2.2; simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hv
          intro c hc
          have heq : etaCuspVal24N 15 (fun δ ↦ 2 * (t.exp δ / 2)) c = etaCuspVal24N 15 t.exp c := by
            unfold etaCuspVal24N; exact Finset.sum_congr rfl fun δ hδ ↦ by dsimp only; rw [← hv.1 δ hδ]
          rw [heq]; exact ht.2.1 c hc)

private lemma EtaTerm15.qExp_toMF {k : ℕ} (t : EtaTerm15) (ht : t.Valid k) :
    qExpansion 1 (t.toMF ht : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 15 t.exp)) := by
  unfold EtaTerm15.toMF
  split_ifs with hodd
  · rw [show (((t.coeff : ℂ) • eta15OddMF t.exp _ _ _ _ _ _ : ModularForm _ _) : ℍ → ℂ) =
        (t.coeff : ℂ) • (eta15OddMF t.exp _ _ _ _ _ _ : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 15),
      show (eta15OddMF t.exp _ _ _ _ _ _ : ℍ → ℂ) = etaQuotient 15 t.exp from rfl,
      qExpansion_etaQuotient_eq_eulerProd ht.1, map_mul, map_mul, map_pow, PowerSeries.map_X,
      map_etaFormalProd, map_intCast, Algebra.smul_def, map_intCast]
  · have hv := ht.2.2; simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hv
    have hfun : etaQuotient 15 (fun δ ↦ 2 * (t.exp δ / 2)) = etaQuotient 15 t.exp := by
      ext τ; unfold etaQuotient; exact Finset.prod_congr rfl fun δ hδ ↦ by dsimp only; rw [← hv.1 δ hδ]
    rw [show (((t.coeff : ℂ) • etaQuotientMF (N := 15) (fun δ ↦ t.exp δ / 2) _ _ _ _ _ : ModularForm _ _) : ℍ → ℂ) =
        (t.coeff : ℂ) • (etaQuotientMF (N := 15) (fun δ ↦ t.exp δ / 2) _ _ _ _ _ : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 15),
      show (etaQuotientMF (N := 15) (fun δ ↦ t.exp δ / 2) _ _ _ _ _ : ℍ → ℂ) =
        etaQuotient 15 t.exp from hfun,
      qExpansion_etaQuotient_eq_eulerProd ht.1, map_mul, map_mul, map_pow, PowerSeries.map_X,
      map_etaFormalProd, map_intCast, Algebra.smul_def, map_intCast]

private noncomputable def EtaTerm30.toMF {k : ℕ} (t : EtaTerm30) (ht : t.Valid k) :
    ModularForm (CongruenceSubgroup.Gamma0 30) (k : ℤ) :=
  (t.coeff : ℂ) • eta30MF t.parity t.exp ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1
    ht.2.2.2.2.2.1 ht.2.2.2.2.2.2 ht.2.1

private lemma EtaTerm30.qExp_toMF {k : ℕ} (t : EtaTerm30) (ht : t.Valid k) :
    qExpansion 1 (t.toMF ht : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)) := by
  unfold EtaTerm30.toMF
  rw [show (((t.coeff : ℂ) • eta30MF t.parity t.exp _ _ _ _ _ _ : ModularForm _ _) : ℍ → ℂ) =
      (t.coeff : ℂ) • (eta30MF t.parity t.exp _ _ _ _ _ _ : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 30),
    show (eta30MF t.parity t.exp _ _ _ _ _ _ : ℍ → ℂ) = etaQuotient 30 t.exp from rfl,
    qExpansion_etaQuotient_eq_eulerProd ht.1, map_mul, map_mul, map_pow, PowerSeries.map_X,
    map_etaFormalProd, map_intCast, Algebra.smul_def, map_intCast]

/-- **Master `Γ₀(15)` Sturm Engine**: proves any valid linear combination of `η`-quotient terms
equals `0` in `ℤ⟦X⟧` from a single `decide` check up to degree `B = 2 * k`! -/
theorem etaSum15_eq_zero (k : ℕ) (ts : List EtaTerm15)
    (hval : ∀ t ∈ ts, t.Valid k)
    (hzero : ∀ i : Fin (2 * k + 1),
      ztCoeff (ztEtaCombo (2 * k) divs15 (ts.map fun t ↦ (t.coeff, t.exp, t.shift))) i.1 = 0) :
    (ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 15 t.exp)).sum = 0 := by
  let fs : List (ModularForm (CongruenceSubgroup.Gamma0 15) (k : ℤ)) :=
    ts.attach.map fun x ↦ x.1.toMF (hval x.1 x.2)
  have hq : qExpansion 1 (fs.sum : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 15 t.exp)).sum) := by
    rw [qExp_list_sum_gamma0 15 fs, map_list_sum]
    congr 1
    simp only [fs, List.map_map]
    have hstep : List.map ((fun f : ModularForm (CongruenceSubgroup.Gamma0 15) (k : ℤ) ↦ qExpansion 1 (f : ℍ → ℂ)) ∘
        fun x : {t // t ∈ ts} ↦ x.1.toMF (hval x.1 x.2)) ts.attach =
        List.map (fun x : {t // t ∈ ts} ↦ PowerSeries.map (Int.castRingHom ℂ)
          ((x.1.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ x.1.shift * etaFormalProd ℤ 15 x.1.exp))) ts.attach :=
      List.map_congr_left fun x _ ↦ x.1.qExp_toMF (hval x.1 x.2)
    rw [hstep]
    exact List.attach_map_val (f := fun t : EtaTerm15 ↦ PowerSeries.map (Int.castRingHom ℂ)
      ((t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 15 t.exp)))
  have hB : (k * dedekindPsi 15) / 12 = 2 * k := by rw [dedekindPsi_fifteen]; omega
  have hm := matchesUpTo_etaCombo (B := 2 * k) (N := 15) divs15 (by decide) (by decide) (by decide)
    (ts.map fun t ↦ (t.coeff, t.exp, t.shift))
  simp only [List.map_map, Function.comp_def] at hm
  have hcz := coeff_eq_zero_of_matchesUpTo hm hzero
  have hf0 : fs.sum = 0 := eq_zero_of_gamma0_sturm (N := 15) (k := k) fun i hi ↦ by
    rw [hq, PowerSeries.coeff_map, hcz i (hB ▸ hi), map_zero]
  rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero] at hq
  exact powerSeries_eq_of_map_intCast_complex (by simpa using hq.symm)

/-- **Master `Γ₀(30)` Sturm Engine**: proves any valid linear combination of `η`-quotient terms
equals `0` in `ℤ⟦X⟧` from a single `decide` check up to degree `B = 6 * k`! -/
theorem etaSum30_eq_zero (k : ℕ) (ts : List EtaTerm30)
    (hval : ∀ t ∈ ts, t.Valid k)
    (hzero : ∀ i : Fin (6 * k + 1),
      ztCoeff (ztEtaCombo (6 * k) divs30 (ts.map fun t ↦ (t.coeff, t.exp, t.shift))) i.1 = 0) :
    (ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum = 0 := by
  let fs : List (ModularForm (CongruenceSubgroup.Gamma0 30) (k : ℤ)) :=
    ts.attach.map fun x ↦ x.1.toMF (hval x.1 x.2)
  have hq : qExpansion 1 (fs.sum : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum) := by
    rw [qExp_list_sum_gamma0 30 fs, map_list_sum]
    congr 1
    simp only [fs, List.map_map]
    have hstep : List.map ((fun f : ModularForm (CongruenceSubgroup.Gamma0 30) (k : ℤ) ↦ qExpansion 1 (f : ℍ → ℂ)) ∘
        fun x : {t // t ∈ ts} ↦ x.1.toMF (hval x.1 x.2)) ts.attach =
        List.map (fun x : {t // t ∈ ts} ↦ PowerSeries.map (Int.castRingHom ℂ)
          ((x.1.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ x.1.shift * etaFormalProd ℤ 30 x.1.exp))) ts.attach :=
      List.map_congr_left fun x _ ↦ x.1.qExp_toMF (hval x.1 x.2)
    rw [hstep]
    exact List.attach_map_val (f := fun t : EtaTerm30 ↦ PowerSeries.map (Int.castRingHom ℂ)
      ((t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)))
  have hB : (k * dedekindPsi 30) / 12 = 6 * k := by rw [dedekindPsi_thirty]; omega
  have hm := matchesUpTo_etaCombo (B := 6 * k) (N := 30) divs30 (by decide) (by decide) (by decide)
    (ts.map fun t ↦ (t.coeff, t.exp, t.shift))
  simp only [List.map_map, Function.comp_def] at hm
  have hcz := coeff_eq_zero_of_matchesUpTo hm hzero
  have hf0 : fs.sum = 0 := eq_zero_of_gamma0_sturm (N := 30) (k := k) fun i hi ↦ by
    rw [hq, PowerSeries.coeff_map, hcz i (hB ▸ hi), map_zero]
  rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero] at hq
  exact powerSeries_eq_of_map_intCast_complex (by simpa using hq.symm)

/-! ### Helper to clear `etaFormalProd` denominators into explicit `eulerProdPow` powers -/

private lemma eulerUnit_zpow_mul_pow {δ : ℕ} (hδ : δ ≠ 0) (a : ℤ) (b : ℕ) (ha : 0 ≤ a + (b : ℤ)) :
    ((eulerProdUnit ℤ hδ ^ a : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * (eulerProdPow ℤ δ) ^ b =
      (eulerProdPow ℤ δ) ^ (a + (b : ℤ)).toNat := by
  rw [← coe_eulerProdUnit ℤ hδ, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul,
    ← _root_.zpow_add]
  have hnat : a + (b : ℤ) = ((a + (b : ℤ)).toNat : ℤ) := by omega
  conv_lhs => rw [hnat]
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

/-- Clear a Level-15 `etaFormalProd` by multiplying by `J₁^b₁ J₃^b₃ J₅^b₅ J₁₅^b₁₅`. -/
lemma etaFormalProd15_mul_clear (r : ℕ → ℤ) (b1 b3 b5 b15 : ℕ)
    (h1 : 0 ≤ r 1 + b1) (h3 : 0 ≤ r 3 + b3) (h5 : 0 ≤ r 5 + b5) (h15 : 0 ≤ r 15 + b15) :
    etaFormalProd ℤ 15 r *
        (eulerProdPow ℤ 1 ^ b1 * eulerProdPow ℤ 3 ^ b3 * eulerProdPow ℤ 5 ^ b5 * eulerProdPow ℤ 15 ^ b15) =
      eulerProdPow ℤ 1 ^ (r 1 + b1).toNat * eulerProdPow ℤ 3 ^ (r 3 + b3).toNat *
        eulerProdPow ℤ 5 ^ (r 5 + b5).toNat * eulerProdPow ℤ 15 ^ (r 15 + b15).toNat := by
  rw [etaFormalProd, show (15 : ℕ).divisors = {1, 3, 5, 15} by decide]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceDIte]
  rw [← eulerUnit_zpow_mul_pow (by decide : 1 ≠ 0) (r 1) b1 h1,
    ← eulerUnit_zpow_mul_pow (by decide : 3 ≠ 0) (r 3) b3 h3,
    ← eulerUnit_zpow_mul_pow (by decide : 5 ≠ 0) (r 5) b5 h5,
    ← eulerUnit_zpow_mul_pow (by decide : 15 ≠ 0) (r 15) b15 h15]
  ring

/-- Clear a Level-30 `etaFormalProd` by multiplying by `∏ J_δ^{b_δ}`. -/
lemma etaFormalProd30_mul_clear (r : ℕ → ℤ) (b1 b2 b3 b5 b6 b10 b15 b30 : ℕ)
    (h1 : 0 ≤ r 1 + b1) (h2 : 0 ≤ r 2 + b2) (h3 : 0 ≤ r 3 + b3) (h5 : 0 ≤ r 5 + b5)
    (h6 : 0 ≤ r 6 + b6) (h10 : 0 ≤ r 10 + b10) (h15 : 0 ≤ r 15 + b15) (h30 : 0 ≤ r 30 + b30) :
    etaFormalProd ℤ 30 r *
        (eulerProdPow ℤ 1 ^ b1 * eulerProdPow ℤ 2 ^ b2 * eulerProdPow ℤ 3 ^ b3 *
         eulerProdPow ℤ 5 ^ b5 * eulerProdPow ℤ 6 ^ b6 * eulerProdPow ℤ 10 ^ b10 *
         eulerProdPow ℤ 15 ^ b15 * eulerProdPow ℤ 30 ^ b30) =
      eulerProdPow ℤ 1 ^ (r 1 + b1).toNat * eulerProdPow ℤ 2 ^ (r 2 + b2).toNat *
        eulerProdPow ℤ 3 ^ (r 3 + b3).toNat * eulerProdPow ℤ 5 ^ (r 5 + b5).toNat *
        eulerProdPow ℤ 6 ^ (r 6 + b6).toNat * eulerProdPow ℤ 10 ^ (r 10 + b10).toNat *
        eulerProdPow ℤ 15 ^ (r 15 + b15).toNat * eulerProdPow ℤ 30 ^ (r 30 + b30).toNat := by
  rw [etaFormalProd, show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceDIte]
  rw [← eulerUnit_zpow_mul_pow (by decide : 1 ≠ 0) (r 1) b1 h1,
    ← eulerUnit_zpow_mul_pow (by decide : 2 ≠ 0) (r 2) b2 h2,
    ← eulerUnit_zpow_mul_pow (by decide : 3 ≠ 0) (r 3) b3 h3,
    ← eulerUnit_zpow_mul_pow (by decide : 5 ≠ 0) (r 5) b5 h5,
    ← eulerUnit_zpow_mul_pow (by decide : 6 ≠ 0) (r 6) b6 h6,
    ← eulerUnit_zpow_mul_pow (by decide : 10 ≠ 0) (r 10) b10 h10,
    ← eulerUnit_zpow_mul_pow (by decide : 15 ≠ 0) (r 15) b15 h15,
    ← eulerUnit_zpow_mul_pow (by decide : 30 ≠ 0) (r 30) b30 h30]
  ring

/-- Helper constructor for an exponent map on `{1, 3, 5, 15}`. -/
def e15 (a1 a3 a5 a15 : ℤ) (δ : ℕ) : ℤ :=
  if δ = 1 then a1 else if δ = 3 then a3 else if δ = 5 then a5 else if δ = 15 then a15 else 0

/-- Helper constructor for an exponent map on `{1, 2, 3, 5, 6, 10, 15, 30}`. -/
def e30 (a1 a2 a3 a5 a6 a10 a15 a30 : ℤ) (δ : ℕ) : ℤ :=
  if δ = 1 then a1 else if δ = 2 then a2 else if δ = 3 then a3 else if δ = 5 then a5
  else if δ = 6 then a6 else if δ = 10 then a10 else if δ = 15 then a15 else if δ = 30 then a30 else 0

end SturmEngines

end LostNotebook.MockTheta.TenthOrder
