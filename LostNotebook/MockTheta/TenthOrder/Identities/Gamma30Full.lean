/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.EtaSturmEngine

/-!
# Full 16-Parity Trivial-Character `Γ₀(30)` Modular `η`-Quotient Sturm Engine

Extends `EtaSturmEngine` from 4 parities to **all 16 trivial-character parity classes** on `Γ₀(30)`
by proving two additional trivial-character weight-2 generators:
1. `eta6MF : ModularForm (CongruenceSubgroup.Gamma0 6) 2` for `η(1)⁻¹ η(2)⁻¹ η(3)³ η(6)³`
   via `72 η₆ = -3 E₂,₂ - E₂,₃ + E₂,₆` (squared in `M₄(Γ₀(6))`, Sturm bound = `4`).
2. `eta30_p36MF : ModularForm (CongruenceSubgroup.Gamma0 30) 2` for
   `η(1)⁻² η(2)⁴ η(3)⁻¹ η(6) η(15)³ η(30)⁻¹`
   via `48 η₃₆ = -E₂,₂ - 2 E₂,₃ + E₂,₆ - 48 η(1)⁻² η(2)⁴ η(15)⁻² η(30)⁴`
   (squared in `M₄(Γ₀(30))`, Sturm bound = `24`).

Together with `eta15MF` (restricted to `Γ₀(30)`) and `scaleLevel 2 eta15MF`, the 4 generators
form an upper-triangular `𝔽₂`-basis of all 16 trivial-character parity classes on `Γ₀(30)`,
giving `etaSum30Full_eq_zero` with ZERO parity annotations required!
-/

@[expose] public section

open Complex Finset Function ModularForm PowerSeries UpperHalfPlane
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular
open scoped CongruenceSubgroup Manifold MatrixGroups

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Shared Connectivity & `q`-Expansion Helpers -/

section Helpers

private lemma map_eisensteinP_int_complex' :
    PowerSeries.map (Int.castRingHom ℂ) (eisensteinP ℤ) = eisensteinP ℂ := by
  ext n; rw [PowerSeries.coeff_map]; cases n <;> simp [eisensteinP, sigmaGen]

private lemma map_expand_int_complex' {k : ℕ} (hk : k ≠ 0) (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom ℂ) (f.expand k hk) =
      (PowerSeries.map (Int.castRingHom ℂ) f).expand k hk := by
  ext n
  by_cases hd : k ∣ n
  · obtain ⟨m, rfl⟩ := hd; simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hd]

private lemma etaQuotient_ne_zero' (N : ℕ) (r : ℕ → ℤ) (τ : ℍ) :
    etaQuotient N r τ ≠ 0 := by
  unfold etaQuotient
  rw [Finset.prod_ne_zero_iff]
  intro δ hδ
  have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)
  exact zpow_ne_zero _ (ModularForm.eta_ne_zero (by simp [upperHalfPlaneSet, hδpos, τ.im_pos]))

/-- On the connected upper half-plane `ℍ`, if `(c * f τ)^2 = g τ^2` with `f` continuous and
nowhere zero and `g` continuous, then either `c • f = g` or `(-c) • f = g`. -/
private lemma eq_or_neg_of_sq_eq_on_H {c : ℂ} (hc : c ≠ 0) {f g : ℍ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfne : ∀ τ, f τ ≠ 0)
    (hsq : ∀ τ, (c * f τ) ^ 2 = g τ ^ 2) :
    (∀ τ, c * f τ = g τ) ∨ (∀ τ, c * f τ = -g τ) := by
  let q : ℍ → ℂ := fun τ ↦ g τ / (c * f τ)
  have hden : ∀ τ, c * f τ ≠ 0 := fun τ ↦ mul_ne_zero hc (hfne τ)
  have hq_sq : ∀ τ, q τ ^ 2 = 1 := fun τ ↦ by
    dsimp only [q]; rw [div_pow, ← hsq τ, div_self (pow_ne_zero 2 (hden τ))]
  have hq_cont : Continuous q := hg.div (continuous_const.mul hf) hden
  have hmem : ∀ τ, q τ = 1 ∨ q τ = -1 := fun τ ↦ sq_eq_one_iff.mp (hq_sq τ)
  let S : Set ℍ := {τ | q τ = q UpperHalfPlane.I}
  have hS_closed : IsClosed S := isClosed_eq hq_cont continuous_const
  have hS_open : IsOpen S := by
    have hcomp : S = q ⁻¹' Metric.ball (q UpperHalfPlane.I) 1 := by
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
    exact Metric.isOpen_ball.preimage hq_cont
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨UpperHalfPlane.I, rfl⟩
  have hconst : ∀ τ, q τ = q UpperHalfPlane.I := fun τ ↦ by
    have h : τ ∈ S := by rw [hS_univ]; trivial
    exact h
  rcases hmem UpperHalfPlane.I with hpos | hneg
  · left; intro τ
    have h1 := hconst τ; rw [hpos] at h1
    simp only [q, div_eq_iff (hden τ), one_mul] at h1
    exact h1.symm
  · right; intro τ
    have h1 := hconst τ; rw [hneg] at h1
    simp only [q, div_eq_iff (hden τ)] at h1
    linear_combination h1

private lemma matchesUpTo_intCast_mul' {B : ℕ} (c : ℤ) {f : ℤ⟦X⟧} {p : ZTrunc}
    (hf : MatchesUpTo B f p) :
    MatchesUpTo B ((c : ℤ⟦X⟧) * f) (ztSmul B c p) := by
  have h1 : ((c : ℤ⟦X⟧) * f) = c • f := by rw [zsmul_eq_mul]
  rw [h1]; exact matchesUpTo_smul c hf

private lemma constantCoeff_etaFormalProd_one (N : ℕ) (r : ℕ → ℤ) :
    (etaFormalProd ℤ N r).constantCoeff = 1 := by
  unfold etaFormalProd
  rw [map_prod]
  refine Finset.prod_eq_one fun δ hδ ↦ ?_
  have hδ0 : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
  simp only [hδ0, ↓reduceDIte]
  have h1 := matchesUpTo_eulerProdUnit_zpow 0 hδ0 (r δ) 0 (le_refl 0)
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at h1
  rw [h1]
  unfold ztEulerZPow
  split_ifs with h
  · have hm := matchesUpTo_pow (matchesUpTo_eulerProdPow 0 hδ0) (r δ).toNat 0 (le_refl 0)
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_eulerProdPow ℤ hδ0, one_pow] at hm
    exact hm.symm
  · have hm := matchesUpTo_pow
      (matchesUpTo_invOfUnit (matchesUpTo_eulerProdPow 0 hδ0) (constantCoeff_eulerProdPow ℤ hδ0))
      (-r δ).toNat 0 (le_refl 0)
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow] at hm
    have hi : ((eulerProdPow ℤ δ).invOfUnit 1).constantCoeff = 1 := by
      have hmul := congrArg PowerSeries.constantCoeff
        (PowerSeries.invOfUnit_mul (eulerProdPow ℤ δ) 1 (constantCoeff_eulerProdPow ℤ hδ0))
      rw [map_mul, constantCoeff_eulerProdPow ℤ hδ0, mul_one, map_one] at hmul
      exact hmul
    rw [hi, one_pow] at hm
    exact hm.symm

end Helpers

/-! ### Section 1: Level-6 Generator `η(1)⁻¹ η(2)⁻¹ η(3)³ η(6)³ ∈ M₂(Γ₀(6))` (`Sturm = 4`) -/

section Level6Generator

private lemma dedekindPsi_six : dedekindPsi 6 = 12 := by
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  rw [h6, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_prime (by decide), dedekindPsi_prime (by decide)]

private def divs6 : List ℕ := [1, 2, 3, 6]

def r6_gen : ℕ → ℤ
  | 1 => -1 | 2 => -1 | 3 => 3 | 6 => 3 | _ => 0

private noncomputable def eta6_sqMF : ModularForm (CongruenceSubgroup.Gamma0 6) (2 + 2) :=
  etaQuotientMF (N := 6) r6_gen (k := 2 + 2) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma qExp_eta6_sqMF :
    qExpansion 1 (eta6_sqMF : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) ((X : ℤ⟦X⟧) ^ 2 * etaFormalProd ℤ 6 (fun δ ↦ 2 * r6_gen δ)) := by
  change qExpansion 1 (etaQuotient 6 (fun δ ↦ 2 * r6_gen δ)) = _
  rw [qExpansion_etaQuotient_eq_eulerProd (N := 6) (v := 2) (by decide),
    map_mul, map_pow, PowerSeries.map_X, map_etaFormalProd]

noncomputable def eta6_72rhsMF : ModularForm (CongruenceSubgroup.Gamma0 6) 2 :=
  ((-3 : ℂ) • restrictGamma0 (by decide : 2 ∣ 6) (eisenstein2SubScale 2) -
    restrictGamma0 (by decide : 3 ∣ 6) (eisenstein2SubScale 3)) +
    eisenstein2SubScale 6

private lemma qExp_eta6_72rhsMF :
    qExpansion 1 (eta6_72rhsMF : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((-3 : ℤ⟦X⟧) * (eisensteinP ℤ - 2 * (eisensteinP ℤ).expand 2 (by decide)) -
          (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide)) +
          (eisensteinP ℤ - 6 * (eisensteinP ℤ).expand 6 (by decide))) := by
  set a1 : ModularForm (CongruenceSubgroup.Gamma0 6) 2 :=
    (-3 : ℂ) • restrictGamma0 (by decide : 2 ∣ 6) (eisenstein2SubScale 2)
  set a2 : ModularForm (CongruenceSubgroup.Gamma0 6) 2 :=
    restrictGamma0 (by decide : 3 ∣ 6) (eisenstein2SubScale 3)
  set a3 : ModularForm (CongruenceSubgroup.Gamma0 6) 2 := eisenstein2SubScale 6
  rw [show (eta6_72rhsMF : ℍ → ℂ) = ((a1 - a2 : ModularForm _ 2) : ℍ → ℂ) + (a3 : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 6) (a1 - a2) a3,
    show ((a1 - a2 : ModularForm _ 2) : ℍ → ℂ) = (a1 : ℍ → ℂ) - (a2 : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 6) a1 a2,
    show (a1 : ℍ → ℂ) = (-3 : ℂ) • (restrictGamma0 (by decide : 2 ∣ 6) (eisenstein2SubScale 2) : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 6) (-3 : ℂ) _,
    show qExpansion 1 (restrictGamma0 (by decide : 2 ∣ 6) (eisenstein2SubScale 2) : ℍ → ℂ) =
      qExpansion 1 (eisenstein2SubScale 2 : ℍ → ℂ) from rfl,
    show qExpansion 1 (a2 : ℍ → ℂ) = qExpansion 1 (eisenstein2SubScale 3 : ℍ → ℂ) from rfl,
    show qExpansion 1 (a3 : ℍ → ℂ) = qExpansion 1 (eisenstein2SubScale 6 : ℍ → ℂ) from rfl,
    qExpansion_eisenstein2SubScale 2, qExpansion_eisenstein2SubScale 3, qExpansion_eisenstein2SubScale 6]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_eisensteinP_int_complex',
    map_expand_int_complex', Algebra.smul_def, map_neg, map_ofNat]
  rfl

private lemma eta6_sq_eq_72rhs_sq :
    (5184 : ℂ) • eta6_sqMF = eta6_72rhsMF.mul eta6_72rhsMF := by
  apply sub_eq_zero.mp
  apply eq_zero_of_gamma0_sturm (N := 6) (k := 4)
  let Psq : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ 2 * etaFormalProd ℤ 6 (fun δ ↦ 2 * r6_gen δ)
  let PR : ℤ⟦X⟧ := (-3 : ℤ⟦X⟧) * (eisensteinP ℤ - 2 * (eisensteinP ℤ).expand 2 (by decide)) -
    (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide)) +
    (eisensteinP ℤ - 6 * (eisensteinP ℤ).expand 6 (by decide))
  let D : ℤ⟦X⟧ := 5184 * Psq - PR * PR
  have hq : qExpansion 1 (((5184 : ℂ) • eta6_sqMF - eta6_72rhsMF.mul eta6_72rhsMF :
      ModularForm (CongruenceSubgroup.Gamma0 6) (2 + 2)) : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) D := by
    rw [show (((5184 : ℂ) • eta6_sqMF - eta6_72rhsMF.mul eta6_72rhsMF : ModularForm _ (2 + 2)) : ℍ → ℂ) =
        (((5184 : ℂ) • eta6_sqMF : ModularForm _ (2 + 2)) : ℍ → ℂ) -
        ((eta6_72rhsMF.mul eta6_72rhsMF : ModularForm _ (2 + 2)) : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 6)
        ((5184 : ℂ) • eta6_sqMF) (eta6_72rhsMF.mul eta6_72rhsMF),
      show (((5184 : ℂ) • eta6_sqMF : ModularForm _ (2 + 2)) : ℍ → ℂ) =
        (5184 : ℂ) • (eta6_sqMF : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 6) (5184 : ℂ) eta6_sqMF,
      ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_gamma0 6) eta6_72rhsMF eta6_72rhsMF,
      qExp_eta6_sqMF, qExp_eta6_72rhsMF]
    simp only [D, PR, Psq, map_sub, map_mul, map_ofNat, Algebra.smul_def]
  rw [hq]
  have hB : (4 * dedekindPsi 6) / 12 = 4 := by rw [dedekindPsi_six]
  rw [hB]
  let zsq : ZTrunc := ztEtaCombo 4 divs6 [(1, fun δ ↦ 2 * r6_gen δ, 2)]
  let zP : ZTrunc := ztEisensteinP 4
  let zE2 : ZTrunc := ztSub 4 zP (ztSmul 4 2 (ztScale 4 2 zP))
  let zE3 : ZTrunc := ztSub 4 zP (ztSmul 4 3 (ztScale 4 3 zP))
  let zE6 : ZTrunc := ztSub 4 zP (ztSmul 4 6 (ztScale 4 6 zP))
  let zR : ZTrunc := ztAdd 4 (ztSub 4 (ztSmul 4 (-3) zE2) zE3) zE6
  let zD : ZTrunc := ztSub 4 (ztSmul 4 5184 zsq) (ztMul 4 zR zR)
  have hmsq : MatchesUpTo 4 Psq zsq := by
    simpa [Psq, zsq] using matchesUpTo_etaCombo (B := 4) (N := 6) divs6 (by decide) (by decide) (by decide)
      [(1, fun δ ↦ 2 * r6_gen δ, 2)]
  have hmP : MatchesUpTo 4 (eisensteinP ℤ) zP := matchesUpTo_eisensteinP 4
  have hmE2 : MatchesUpTo 4 (eisensteinP ℤ - 2 * (eisensteinP ℤ).expand 2 (by decide)) zE2 :=
    matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 2 (matchesUpTo_expand (by decide) hmP))
  have hmE3 : MatchesUpTo 4 (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide)) zE3 :=
    matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 3 (matchesUpTo_expand (by decide) hmP))
  have hmE6 : MatchesUpTo 4 (eisensteinP ℤ - 6 * (eisensteinP ℤ).expand 6 (by decide)) zE6 :=
    matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 6 (matchesUpTo_expand (by decide) hmP))
  have hmR : MatchesUpTo 4 PR zR :=
    matchesUpTo_add (matchesUpTo_sub (by simpa only [Int.cast_neg, Int.cast_ofNat] using matchesUpTo_intCast_mul' (-3) hmE2) hmE3) hmE6
  have hmD : MatchesUpTo 4 D zD :=
    matchesUpTo_sub (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 5184 hmsq) (matchesUpTo_mul hmR hmR)
  have hz := coeff_eq_zero_of_matchesUpTo hmD (by decide)
  intro i hi
  rw [PowerSeries.coeff_map, hz i hi, map_zero]

private lemma eta6_eq_div72_rhs :
    etaQuotient 6 r6_gen = (1 / 72 : ℂ) • (eta6_72rhsMF : ℍ → ℂ) := by
  have hsq : ∀ τ : ℍ, (72 * etaQuotient 6 r6_gen τ) ^ 2 = (eta6_72rhsMF τ) ^ 2 := fun τ ↦ by
    have hval := congrFun (congrArg DFunLike.coe eta6_sq_eq_72rhs_sq) τ
    change (5184 : ℂ) * etaQuotient 6 (fun δ ↦ 2 * r6_gen δ) τ = eta6_72rhsMF τ * eta6_72rhsMF τ at hval
    have hsq_eta : (etaQuotient 6 r6_gen τ) ^ 2 = etaQuotient 6 (fun δ ↦ 2 * r6_gen δ) τ := by
      unfold etaQuotient
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun δ _ ↦ ?_
      rw [← zpow_natCast, ← zpow_mul, show r6_gen δ * (2 : ℕ) = 2 * r6_gen δ by ring]
    linear_combination 5184 * hsq_eta + hval
  rcases eq_or_neg_of_sq_eq_on_H (by norm_num) (etaQuotient_mdifferentiable 6 r6_gen).continuous
      eta6_72rhsMF.holo'.continuous (etaQuotient_ne_zero' 6 r6_gen) hsq with hpos | hneg
  · ext τ; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination (1 / 72 : ℂ) * hpos τ
  · exfalso
    have hneg_fn : ((-(1 / 72 : ℂ) • eta6_72rhsMF : ModularForm (CongruenceSubgroup.Gamma0 6) 2) : ℍ → ℂ) =
        etaQuotient 6 r6_gen := by
      ext τ; change -(1 / 72 : ℂ) * eta6_72rhsMF τ = etaQuotient 6 r6_gen τ
      linear_combination -(1 / 72 : ℂ) * hneg τ
    have hq_neg : (-(1 / 72 : ℂ)) • qExpansion 1 (eta6_72rhsMF : ℍ → ℂ) =
        (X : ℂ⟦X⟧) ^ 1 * etaFormalProd ℂ 6 r6_gen := by
      rw [← ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 6) (-(1 / 72 : ℂ)) eta6_72rhsMF]
      change qExpansion 1 ((-(1 / 72 : ℂ) • eta6_72rhsMF : ModularForm _ 2) : ℍ → ℂ) = _
      rw [hneg_fn, qExpansion_etaQuotient_eq_eulerProd (N := 6) (v := 1) (by decide)]
    have hc1 := congrArg (PowerSeries.coeff 1) hq_neg
    rw [PowerSeries.coeff_smul, qExp_eta6_72rhsMF, PowerSeries.coeff_map, pow_one,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] at hc1
    have hccC : (etaFormalProd ℂ 6 r6_gen).constantCoeff = 1 := by
      rw [← map_etaFormalProd (φ := Int.castRingHom ℂ), ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_etaFormalProd_one, map_one]
    have hR1 : (((-3 : ℤ⟦X⟧) * (eisensteinP ℤ - 2 * (eisensteinP ℤ).expand 2 (by decide)) -
          (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide)) +
          (eisensteinP ℤ - 6 * (eisensteinP ℤ).expand 6 (by decide)))).coeff 1 = 72 := by
      let zP := ztEisensteinP 1
      let zR := ztAdd 1 (ztSub 1 (ztSmul 1 (-3) (ztSub 1 zP (ztSmul 1 2 (ztScale 1 2 zP))))
        (ztSub 1 zP (ztSmul 1 3 (ztScale 1 3 zP)))) (ztSub 1 zP (ztSmul 1 6 (ztScale 1 6 zP)))
      have hmP := matchesUpTo_eisensteinP 1
      have hmE2 := matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 2 (matchesUpTo_expand (k := 2) (by decide) hmP))
      have hmE3 := matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 3 (matchesUpTo_expand (k := 3) (by decide) hmP))
      have hmE6 := matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 6 (matchesUpTo_expand (k := 6) (by decide) hmP))
      have hmR : MatchesUpTo 1 _ zR :=
        matchesUpTo_add
          (matchesUpTo_sub (by simpa only [Int.cast_neg, Int.cast_ofNat] using matchesUpTo_intCast_mul' (-3) hmE2) hmE3)
          hmE6
      rw [hmR 1 (le_refl 1)]; decide
    rw [hccC, hR1] at hc1
    simp only [smul_eq_mul, map_ofNat] at hc1
    norm_num at hc1

/-- **Bundled `ModularForm (Gamma0 6) 2`** for `η(1)⁻¹ η(2)⁻¹ η(3)³ η(6)³` (trivial character!). -/
noncomputable def eta6MF : ModularForm (CongruenceSubgroup.Gamma0 6) 2 :=
  (1 / 72 : ℂ) • eta6_72rhsMF

lemma coe_eta6MF : (eta6MF : ℍ → ℂ) = etaQuotient 6 r6_gen :=
  eta6_eq_div72_rhs.symm

end Level6Generator

/-! ### Section 2: Level-30 Generator `η(1)⁻² η(2)⁴ η(3)⁻¹ η(6) η(15)³ η(30)⁻¹ ∈ M₂(Γ₀(30))` (`Sturm = 24`) -/

section Level30P36Generator

def r36_gen : ℕ → ℤ := e30 (-2) 4 (-1) 0 1 0 3 (-1)

def m36_even : ℕ → ℤ := e30 (-1) 2 0 0 0 0 (-1) 2

noncomputable def eta36_evenMF : ModularForm (CongruenceSubgroup.Gamma0 30) 2 :=
  etaQuotientMF (N := 30) m36_even (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

private noncomputable def eta36_sqMF : ModularForm (CongruenceSubgroup.Gamma0 30) (2 + 2) :=
  etaQuotientMF (N := 30) r36_gen (k := 2 + 2) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma qExp_eta36_sqMF :
    qExpansion 1 (eta36_sqMF : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) ((X : ℤ⟦X⟧) ^ 2 * etaFormalProd ℤ 30 (fun δ ↦ 2 * r36_gen δ)) := by
  change qExpansion 1 (etaQuotient 30 (fun δ ↦ 2 * r36_gen δ)) = _
  rw [qExpansion_etaQuotient_eq_eulerProd (N := 30) (v := 2) (by decide),
    map_mul, map_pow, PowerSeries.map_X, map_etaFormalProd]

private lemma qExp_eta36_evenMF :
    qExpansion 1 (eta36_evenMF : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) ((X : ℤ⟦X⟧) ^ 4 * etaFormalProd ℤ 30 (fun δ ↦ 2 * m36_even δ)) := by
  change qExpansion 1 (etaQuotient 30 (fun δ ↦ 2 * m36_even δ)) = _
  rw [qExpansion_etaQuotient_eq_eulerProd (N := 30) (v := 4) (by decide),
    map_mul, map_pow, PowerSeries.map_X, map_etaFormalProd]

noncomputable def eta36_48rhsMF : ModularForm (CongruenceSubgroup.Gamma0 30) 2 :=
  ((-1 : ℂ) • restrictGamma0 (by decide : 2 ∣ 30) (eisenstein2SubScale 2) -
    (2 : ℂ) • restrictGamma0 (by decide : 3 ∣ 30) (eisenstein2SubScale 3)) +
    restrictGamma0 (by decide : 6 ∣ 30) (eisenstein2SubScale 6) -
    (48 : ℂ) • eta36_evenMF

private lemma qExp_eta36_48rhsMF :
    qExpansion 1 (eta36_48rhsMF : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        (((-1 : ℤ⟦X⟧) * (eisensteinP ℤ - 2 * (eisensteinP ℤ).expand 2 (by decide)) -
          2 * (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide))) +
          (eisensteinP ℤ - 6 * (eisensteinP ℤ).expand 6 (by decide)) -
          48 * ((X : ℤ⟦X⟧) ^ 4 * etaFormalProd ℤ 30 (fun δ ↦ 2 * m36_even δ))) := by
  set a1 : ModularForm (CongruenceSubgroup.Gamma0 30) 2 :=
    (-1 : ℂ) • restrictGamma0 (by decide : 2 ∣ 30) (eisenstein2SubScale 2)
  set a2 : ModularForm (CongruenceSubgroup.Gamma0 30) 2 :=
    (2 : ℂ) • restrictGamma0 (by decide : 3 ∣ 30) (eisenstein2SubScale 3)
  set a3 : ModularForm (CongruenceSubgroup.Gamma0 30) 2 :=
    restrictGamma0 (by decide : 6 ∣ 30) (eisenstein2SubScale 6)
  set a4 : ModularForm (CongruenceSubgroup.Gamma0 30) 2 := (48 : ℂ) • eta36_evenMF
  rw [show (eta36_48rhsMF : ℍ → ℂ) = (((a1 - a2 + a3 : ModularForm _ 2) : ℍ → ℂ) - (a4 : ℍ → ℂ)) from rfl,
    ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 30) (a1 - a2 + a3) a4,
    show ((a1 - a2 + a3 : ModularForm _ 2) : ℍ → ℂ) = ((a1 - a2 : ModularForm _ 2) : ℍ → ℂ) + (a3 : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 30) (a1 - a2) a3,
    show ((a1 - a2 : ModularForm _ 2) : ℍ → ℂ) = (a1 : ℍ → ℂ) - (a2 : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 30) a1 a2,
    show (a1 : ℍ → ℂ) = (-1 : ℂ) • (restrictGamma0 (by decide : 2 ∣ 30) (eisenstein2SubScale 2) : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 30) (-1 : ℂ) _,
    show (a2 : ℍ → ℂ) = (2 : ℂ) • (restrictGamma0 (by decide : 3 ∣ 30) (eisenstein2SubScale 3) : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 30) (2 : ℂ) _,
    show (a4 : ℍ → ℂ) = (48 : ℂ) • (eta36_evenMF : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 30) (48 : ℂ) _,
    show qExpansion 1 (restrictGamma0 (by decide : 2 ∣ 30) (eisenstein2SubScale 2) : ℍ → ℂ) =
      qExpansion 1 (eisenstein2SubScale 2 : ℍ → ℂ) from rfl,
    show qExpansion 1 (restrictGamma0 (by decide : 3 ∣ 30) (eisenstein2SubScale 3) : ℍ → ℂ) =
      qExpansion 1 (eisenstein2SubScale 3 : ℍ → ℂ) from rfl,
    show qExpansion 1 (a3 : ℍ → ℂ) = qExpansion 1 (eisenstein2SubScale 6 : ℍ → ℂ) from rfl,
    qExpansion_eisenstein2SubScale 2, qExpansion_eisenstein2SubScale 3, qExpansion_eisenstein2SubScale 6,
    qExp_eta36_evenMF]
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, map_eisensteinP_int_complex',
    map_expand_int_complex', Algebra.smul_def, map_neg, map_one, map_ofNat]
  rfl

private lemma eta36_sq_eq_48rhs_sq :
    (2304 : ℂ) • eta36_sqMF = eta36_48rhsMF.mul eta36_48rhsMF := by
  apply sub_eq_zero.mp
  apply eq_zero_of_gamma0_sturm (N := 30) (k := 4)
  let Psq : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ 2 * etaFormalProd ℤ 30 (fun δ ↦ 2 * r36_gen δ)
  let Pev : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ 4 * etaFormalProd ℤ 30 (fun δ ↦ 2 * m36_even δ)
  let PR : ℤ⟦X⟧ := ((-1 : ℤ⟦X⟧) * (eisensteinP ℤ - 2 * (eisensteinP ℤ).expand 2 (by decide)) -
    2 * (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide))) +
    (eisensteinP ℤ - 6 * (eisensteinP ℤ).expand 6 (by decide)) - 48 * Pev
  let D : ℤ⟦X⟧ := 2304 * Psq - PR * PR
  have hq : qExpansion 1 (((2304 : ℂ) • eta36_sqMF - eta36_48rhsMF.mul eta36_48rhsMF :
      ModularForm (CongruenceSubgroup.Gamma0 30) (2 + 2)) : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) D := by
    rw [show (((2304 : ℂ) • eta36_sqMF - eta36_48rhsMF.mul eta36_48rhsMF : ModularForm _ (2 + 2)) : ℍ → ℂ) =
        (((2304 : ℂ) • eta36_sqMF : ModularForm _ (2 + 2)) : ℍ → ℂ) -
        ((eta36_48rhsMF.mul eta36_48rhsMF : ModularForm _ (2 + 2)) : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_gamma0 30)
        ((2304 : ℂ) • eta36_sqMF) (eta36_48rhsMF.mul eta36_48rhsMF),
      show (((2304 : ℂ) • eta36_sqMF : ModularForm _ (2 + 2)) : ℍ → ℂ) =
        (2304 : ℂ) • (eta36_sqMF : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 30) (2304 : ℂ) eta36_sqMF,
      ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_gamma0 30) eta36_48rhsMF eta36_48rhsMF,
      qExp_eta36_sqMF, qExp_eta36_48rhsMF]
    simp only [D, PR, Psq, Pev, map_sub, map_mul, map_ofNat, Algebra.smul_def]
  rw [hq]
  have hB : (4 * dedekindPsi 30) / 12 = 24 := by rw [dedekindPsi_thirty]
  rw [hB]
  let zsq : ZTrunc := ztEtaCombo 24 divs30 [(1, fun δ ↦ 2 * r36_gen δ, 2)]
  let zev : ZTrunc := ztEtaCombo 24 divs30 [(1, fun δ ↦ 2 * m36_even δ, 4)]
  let zP : ZTrunc := ztEisensteinP 24
  let zE2 : ZTrunc := ztSub 24 zP (ztSmul 24 2 (ztScale 24 2 zP))
  let zE3 : ZTrunc := ztSub 24 zP (ztSmul 24 3 (ztScale 24 3 zP))
  let zE6 : ZTrunc := ztSub 24 zP (ztSmul 24 6 (ztScale 24 6 zP))
  let zR : ZTrunc := ztSub 24 (ztAdd 24 (ztSub 24 (ztSmul 24 (-1) zE2) (ztSmul 24 2 zE3)) zE6) (ztSmul 24 48 zev)
  let zD : ZTrunc := ztSub 24 (ztSmul 24 2304 zsq) (ztMul 24 zR zR)
  have hmsq : MatchesUpTo 24 Psq zsq := by
    simpa [Psq, zsq] using matchesUpTo_etaCombo (B := 24) (N := 30) divs30 (by decide) (by decide) (by decide)
      [(1, fun δ ↦ 2 * r36_gen δ, 2)]
  have hmev : MatchesUpTo 24 Pev zev := by
    simpa [Pev, zev] using matchesUpTo_etaCombo (B := 24) (N := 30) divs30 (by decide) (by decide) (by decide)
      [(1, fun δ ↦ 2 * m36_even δ, 4)]
  have hmP : MatchesUpTo 24 (eisensteinP ℤ) zP := matchesUpTo_eisensteinP 24
  have hmE2 : MatchesUpTo 24 (eisensteinP ℤ - 2 * (eisensteinP ℤ).expand 2 (by decide)) zE2 :=
    matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 2 (matchesUpTo_expand (by decide) hmP))
  have hmE3 : MatchesUpTo 24 (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide)) zE3 :=
    matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 3 (matchesUpTo_expand (by decide) hmP))
  have hmE6 : MatchesUpTo 24 (eisensteinP ℤ - 6 * (eisensteinP ℤ).expand 6 (by decide)) zE6 :=
    matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 6 (matchesUpTo_expand (by decide) hmP))
  have hmR : MatchesUpTo 24 PR zR :=
    matchesUpTo_sub
      (matchesUpTo_add
        (matchesUpTo_sub
          (by simpa only [Int.cast_neg, Int.cast_one] using matchesUpTo_intCast_mul' (-1) hmE2)
          (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 2 hmE3))
        hmE6)
      (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 48 hmev)
  have hmD : MatchesUpTo 24 D zD :=
    matchesUpTo_sub (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 2304 hmsq) (matchesUpTo_mul hmR hmR)
  have hz := coeff_eq_zero_of_matchesUpTo hmD (by decide +kernel)
  intro i hi
  rw [PowerSeries.coeff_map, hz i hi, map_zero]

private lemma eta36_eq_div48_rhs :
    etaQuotient 30 r36_gen = (1 / 48 : ℂ) • (eta36_48rhsMF : ℍ → ℂ) := by
  have hsq : ∀ τ : ℍ, (48 * etaQuotient 30 r36_gen τ) ^ 2 = (eta36_48rhsMF τ) ^ 2 := fun τ ↦ by
    have hval := congrFun (congrArg DFunLike.coe eta36_sq_eq_48rhs_sq) τ
    change (2304 : ℂ) * etaQuotient 30 (fun δ ↦ 2 * r36_gen δ) τ = eta36_48rhsMF τ * eta36_48rhsMF τ at hval
    have hsq_eta : (etaQuotient 30 r36_gen τ) ^ 2 = etaQuotient 30 (fun δ ↦ 2 * r36_gen δ) τ := by
      unfold etaQuotient
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun δ _ ↦ ?_
      rw [← zpow_natCast, ← zpow_mul, show r36_gen δ * (2 : ℕ) = 2 * r36_gen δ by ring]
    linear_combination 2304 * hsq_eta + hval
  rcases eq_or_neg_of_sq_eq_on_H (by norm_num) (etaQuotient_mdifferentiable 30 r36_gen).continuous
      eta36_48rhsMF.holo'.continuous (etaQuotient_ne_zero' 30 r36_gen) hsq with hpos | hneg
  · ext τ; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination (1 / 48 : ℂ) * hpos τ
  · exfalso
    have hneg_fn : ((-(1 / 48 : ℂ) • eta36_48rhsMF : ModularForm (CongruenceSubgroup.Gamma0 30) 2) : ℍ → ℂ) =
        etaQuotient 30 r36_gen := by
      ext τ; change -(1 / 48 : ℂ) * eta36_48rhsMF τ = etaQuotient 30 r36_gen τ
      linear_combination -(1 / 48 : ℂ) * hneg τ
    have hq_neg : (-(1 / 48 : ℂ)) • qExpansion 1 (eta36_48rhsMF : ℍ → ℂ) =
        (X : ℂ⟦X⟧) ^ 1 * etaFormalProd ℂ 30 r36_gen := by
      rw [← ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 30) (-(1 / 48 : ℂ)) eta36_48rhsMF]
      change qExpansion 1 ((-(1 / 48 : ℂ) • eta36_48rhsMF : ModularForm _ 2) : ℍ → ℂ) = _
      rw [hneg_fn, qExpansion_etaQuotient_eq_eulerProd (N := 30) (v := 1) (by decide)]
    have hc1 := congrArg (PowerSeries.coeff 1) hq_neg
    rw [PowerSeries.coeff_smul, qExp_eta36_48rhsMF, PowerSeries.coeff_map, pow_one,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] at hc1
    have hccC : (etaFormalProd ℂ 30 r36_gen).constantCoeff = 1 := by
      rw [← map_etaFormalProd (φ := Int.castRingHom ℂ), ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_etaFormalProd_one, map_one]
    have hR1 : ((((-1 : ℤ⟦X⟧) * (eisensteinP ℤ - 2 * (eisensteinP ℤ).expand 2 (by decide)) -
          2 * (eisensteinP ℤ - 3 * (eisensteinP ℤ).expand 3 (by decide))) +
          (eisensteinP ℤ - 6 * (eisensteinP ℤ).expand 6 (by decide)) -
          48 * ((X : ℤ⟦X⟧) ^ 4 * etaFormalProd ℤ 30 (fun δ ↦ 2 * m36_even δ)))).coeff 1 = 48 := by
      let zev := ztEtaCombo 1 divs30 [(1, fun δ ↦ 2 * m36_even δ, 4)]
      let zP := ztEisensteinP 1
      let zR := ztSub 1 (ztAdd 1 (ztSub 1 (ztSmul 1 (-1) (ztSub 1 zP (ztSmul 1 2 (ztScale 1 2 zP))))
        (ztSmul 1 2 (ztSub 1 zP (ztSmul 1 3 (ztScale 1 3 zP))))) (ztSub 1 zP (ztSmul 1 6 (ztScale 1 6 zP))))
        (ztSmul 1 48 zev)
      have hmP := matchesUpTo_eisensteinP 1
      have hmev : MatchesUpTo 1 ((X : ℤ⟦X⟧) ^ 4 * etaFormalProd ℤ 30 (fun δ ↦ 2 * m36_even δ)) zev := by
        simpa [zev] using matchesUpTo_etaCombo (B := 1) (N := 30) divs30 (by decide) (by decide) (by decide)
          [(1, fun δ ↦ 2 * m36_even δ, 4)]
      have hmE2 := matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 2 (matchesUpTo_expand (k := 2) (by decide) hmP))
      have hmE3 := matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 3 (matchesUpTo_expand (k := 3) (by decide) hmP))
      have hmE6 := matchesUpTo_sub hmP (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 6 (matchesUpTo_expand (k := 6) (by decide) hmP))
      have hmR : MatchesUpTo 1 _ zR :=
        matchesUpTo_sub
          (matchesUpTo_add
            (matchesUpTo_sub
              (by simpa only [Int.cast_neg, Int.cast_one] using matchesUpTo_intCast_mul' (-1) hmE2)
              (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 2 hmE3))
            hmE6)
          (by simpa only [Int.cast_ofNat] using matchesUpTo_intCast_mul' 48 hmev)
      rw [hmR 1 (le_refl 1)]; decide
    rw [hccC, hR1] at hc1
    simp only [smul_eq_mul, map_ofNat] at hc1
    norm_num at hc1

/-- **Bundled `ModularForm (Gamma0 30) 2`** for `η(1)⁻² η(2)⁴ η(3)⁻¹ η(6) η(15)³ η(30)⁻¹`. -/
noncomputable def eta30_p36MF : ModularForm (CongruenceSubgroup.Gamma0 30) 2 :=
  (1 / 48 : ℂ) • eta36_48rhsMF

lemma coe_eta30_p36MF : (eta30_p36MF : ℍ → ℂ) = etaQuotient 30 r36_gen :=
  eta36_eq_div48_rhs.symm

end Level30P36Generator

/-! ### Section 3: Universal 16-Parity Trivial-Character `Γ₀(30)` Sturm Engine -/

section FullGamma30Engine

private lemma etaQuotient30_mul (r₁ r₂ : ℕ → ℤ) :
    etaQuotient 30 r₁ * etaQuotient 30 r₂ = etaQuotient 30 (fun δ ↦ r₁ δ + r₂ δ) := by
  ext τ
  simp only [Pi.mul_apply, etaQuotient, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  have hδpos : (0 : ℝ) < δ := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)
  exact (zpow_add₀ (ModularForm.eta_ne_zero (by simp [upperHalfPlaneSet, hδpos, τ.im_pos]))
    (r₁ δ) (r₂ δ)).symm

private lemma etaQuotient30_zero : etaQuotient 30 (fun _ ↦ 0) = (1 : ℍ → ℂ) := by
  ext τ; simp [etaQuotient]

def r15_30 : ℕ → ℤ := e30 1 0 1 1 0 0 1 0
def r30_30 : ℕ → ℤ := e30 0 1 0 0 1 1 0 1
def r6_30  : ℕ → ℤ := e30 (-1) (-1) 3 0 3 0 0 0

private lemma slash_r15_30 (γ : CongruenceSubgroup.Gamma0 30) :
    etaQuotient 30 r15_30 ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 30 r15_30 :=
  (eta30MF .odd15 r15_30 (k := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

private lemma slash_r30_30 (γ : CongruenceSubgroup.Gamma0 30) :
    etaQuotient 30 r30_30 ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 30 r30_30 :=
  (eta30MF .odd30 r30_30 (k := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

private lemma slash_r6_30 (γ : CongruenceSubgroup.Gamma0 30) :
    etaQuotient 30 r6_30 ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 30 r6_30 := by
  have hfun : etaQuotient 30 r6_30 = etaQuotient 6 r6_gen := by
    ext τ
    unfold etaQuotient
    rw [show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide,
      show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    simp [r6_30, r6_gen, e30]
  rw [hfun, ← coe_eta6MF]
  exact (restrictGamma0 (by decide : 6 ∣ 30) eta6MF).slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

private lemma slash_r36_30 (γ : CongruenceSubgroup.Gamma0 30) :
    etaQuotient 30 r36_gen ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 30 r36_gen := by
  rw [← coe_eta30_p36MF]
  exact eta30_p36MF.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γ.1) ⟨γ.1, γ.2, rfl⟩

/-- Canonical upper-triangular 4-generator parity offset on `Γ₀(30)` for any exponent vector `r`. -/
def fullOffset30 (r : ℕ → ℤ) (δ : ℕ) : ℤ :=
  (if r 5 % 2 ≠ 0 then r15_30 δ else 0) +
  (if r 10 % 2 ≠ 0 then r30_30 δ else 0) +
  (if (r 30 + r 10) % 2 ≠ 0 then r36_gen δ else 0) +
  (if (r 6 + r 30) % 2 ≠ 0 then r6_30 δ else 0)

/-- Weight of the canonical 4-generator parity form for `r`. -/
def fullWeight30 (r : ℕ → ℤ) : ℤ :=
  (if r 5 % 2 ≠ 0 then 2 else 0) +
  (if r 10 % 2 ≠ 0 then 2 else 0) +
  (if (r 30 + r 10) % 2 ≠ 0 then 2 else 0) +
  (if (r 6 + r 30) % 2 ≠ 0 then 2 else 0)

private lemma slash_cond_eta30 (b : Prop) [Decidable b] (g : ℕ → ℤ)
    (hg : ∀ γ : CongruenceSubgroup.Gamma0 30, etaQuotient 30 g ∣[(2 : ℤ)] (γ : SL(2, ℤ)) = etaQuotient 30 g)
    (γ : CongruenceSubgroup.Gamma0 30) :
    etaQuotient 30 (fun δ ↦ if b then g δ else 0) ∣[(if b then (2 : ℤ) else 0)] (γ : SL(2, ℤ)) =
      etaQuotient 30 (fun δ ↦ if b then g δ else 0) := by
  by_cases hb : b
  · simp only [hb, ↓reduceIte]; exact hg γ
  · simp only [hb, ↓reduceIte, etaQuotient30_zero]
    ext τ; simp [SL_slash_apply]

private lemma slash_fullOffset30 (r : ℕ → ℤ) (γ : CongruenceSubgroup.Gamma0 30) :
    etaQuotient 30 (fullOffset30 r) ∣[fullWeight30 r] (γ : SL(2, ℤ)) =
      etaQuotient 30 (fullOffset30 r) := by
  have h1 := slash_cond_eta30 (r 5 % 2 ≠ 0) r15_30 slash_r15_30 γ
  have h2 := slash_cond_eta30 (r 10 % 2 ≠ 0) r30_30 slash_r30_30 γ
  have h3 := slash_cond_eta30 ((r 30 + r 10) % 2 ≠ 0) r36_gen slash_r36_30 γ
  have h4 := slash_cond_eta30 ((r 6 + r 30) % 2 ≠ 0) r6_30 slash_r6_30 γ
  unfold fullOffset30 fullWeight30
  rw [← etaQuotient30_mul, ← etaQuotient30_mul, ← etaQuotient30_mul,
    ModularForm.mul_slash_SL2, ModularForm.mul_slash_SL2, ModularForm.mul_slash_SL2,
    h1, h2, h3, h4]

/-- **Universal `ModularForm (Gamma0 30) k` for ANY of the 16 Trivial-Character Parities!** -/
noncomputable def eta30FullMF (r : ℕ → ℤ) {k : ℤ}
    (heven : ∀ δ ∈ (30 : ℕ).divisors, r δ - fullOffset30 r δ = 2 * ((r δ - fullOffset30 r δ) / 2))
    (hk : ∑ δ ∈ (30 : ℕ).divisors, (r δ - fullOffset30 r δ) / 2 = k - fullWeight30 r)
    (hk_even : Even (k - fullWeight30 r))
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * ((r δ - fullOffset30 r δ) / 2))
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, ((30 / δ : ℕ) : ℤ) * ((r δ - fullOffset30 r δ) / 2))
    (hcusp : ∀ c ∈ (30 : ℕ).divisors, 0 ≤ etaCuspVal24N 30 r c) :
    ModularForm (CongruenceSubgroup.Gamma0 30) k where
  toFun := etaQuotient 30 r
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    have hsplit : etaQuotient 30 r =
        etaQuotient 30 (fullOffset30 r) * etaQuotient 30 (fun δ ↦ 2 * ((r δ - fullOffset30 r δ) / 2)) := by
      rw [etaQuotient30_mul]
      ext τ; unfold etaQuotient
      refine Finset.prod_congr rfl fun δ hδ ↦ ?_
      dsimp only
      rw [show fullOffset30 r δ + 2 * ((r δ - fullOffset30 r δ) / 2) = r δ by linarith [heven δ hδ]]
    change etaQuotient 30 r ∣[k] γ = etaQuotient 30 r
    rw [hsplit, show k = fullWeight30 r + (k - fullWeight30 r) by ring, ModularForm.mul_slash_SL2,
      slash_fullOffset30 r ⟨γ, hγ⟩, etaQuotient_even_slash_gamma0 hk hk_even h1 h2 ⟨γ, hγ⟩]
  holo' := etaQuotient_mdifferentiable 30 r
  bdd_at_cusps' := fun {c} hc ↦ by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hsum_off : ∑ δ ∈ (30 : ℕ).divisors, fullOffset30 r δ = 2 * fullWeight30 r := by
      unfold fullOffset30 fullWeight30
      simp only [Finset.sum_add_distrib]
      have h15 : (∑ δ ∈ (30 : ℕ).divisors, if r 5 % 2 ≠ 0 then r15_30 δ else 0) =
          2 * (if r 5 % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      have h30 : (∑ δ ∈ (30 : ℕ).divisors, if r 10 % 2 ≠ 0 then r30_30 δ else 0) =
          2 * (if r 10 % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      have h36 : (∑ δ ∈ (30 : ℕ).divisors, if (r 30 + r 10) % 2 ≠ 0 then r36_gen δ else 0) =
          2 * (if (r 30 + r 10) % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      have h6 : (∑ δ ∈ (30 : ℕ).divisors, if (r 6 + r 30) % 2 ≠ 0 then r6_30 δ else 0) =
          2 * (if (r 6 + r 30) % 2 ≠ 0 then 2 else 0) := by split_ifs <;> decide
      linarith
    have hsum : ∑ δ ∈ (30 : ℕ).divisors, r δ = 2 * k := by
      have h1' : ∑ δ ∈ (30 : ℕ).divisors, r δ =
          ∑ δ ∈ (30 : ℕ).divisors, (fullOffset30 r δ + 2 * ((r δ - fullOffset30 r δ) / 2)) :=
        Finset.sum_congr rfl fun δ hδ ↦ by linarith [heven δ hδ]
      rw [h1', Finset.sum_add_distrib, ← Finset.mul_sum, hsum_off, hk]
      ring
    exact etaQuotient_cusp_bdd hsum hcusp γ

/-- A parity-free term `(c, r, v)` representing `c * q^v * ∏_{δ∣30} J_δ^{r δ}` on `Γ₀(30)`. -/
structure EtaTerm30Full where
  coeff : ℤ
  exp : ℕ → ℤ
  shift : ℕ

/-- Decidable validity of an `EtaTerm30Full` of even weight `k` on `Γ₀(30)` (ALL 16 parities!). -/
def EtaTerm30Full.Valid (k : ℕ) (t : EtaTerm30Full) : Prop :=
  (∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * t.exp δ = 24 * (t.shift : ℤ)) ∧
  (∀ c ∈ (30 : ℕ).divisors, 0 ≤ etaCuspVal24N 30 t.exp c) ∧
  (∀ δ ∈ (30 : ℕ).divisors, t.exp δ - fullOffset30 t.exp δ = 2 * ((t.exp δ - fullOffset30 t.exp δ) / 2)) ∧
  (∑ δ ∈ (30 : ℕ).divisors, (t.exp δ - fullOffset30 t.exp δ) / 2 = (k : ℤ) - fullWeight30 t.exp) ∧
  Even ((k : ℤ) - fullWeight30 t.exp) ∧
  ((12 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * ((t.exp δ - fullOffset30 t.exp δ) / 2)) ∧
  ((12 : ℤ) ∣ ∑ δ ∈ (30 : ℕ).divisors, ((30 / δ : ℕ) : ℤ) * ((t.exp δ - fullOffset30 t.exp δ) / 2))

instance (k : ℕ) (t : EtaTerm30Full) : Decidable (t.Valid k) := by
  unfold EtaTerm30Full.Valid; infer_instance

private noncomputable def EtaTerm30Full.toMF {k : ℕ} (t : EtaTerm30Full) (ht : t.Valid k) :
    ModularForm (CongruenceSubgroup.Gamma0 30) (k : ℤ) :=
  (t.coeff : ℂ) • eta30FullMF t.exp ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1
    ht.2.2.2.2.2.1 ht.2.2.2.2.2.2 ht.2.1

private lemma EtaTerm30Full.qExp_toMF {k : ℕ} (t : EtaTerm30Full) (ht : t.Valid k) :
    qExpansion 1 (t.toMF ht : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)) := by
  unfold EtaTerm30Full.toMF
  rw [show (((t.coeff : ℂ) • eta30FullMF t.exp _ _ _ _ _ _ : ModularForm _ _) : ℍ → ℂ) =
      (t.coeff : ℂ) • (eta30FullMF t.exp _ _ _ _ _ _ : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_gamma0 30),
    show (eta30FullMF t.exp _ _ _ _ _ _ : ℍ → ℂ) = etaQuotient 30 t.exp from rfl,
    qExpansion_etaQuotient_eq_eulerProd ht.1, map_mul, map_mul, map_pow, PowerSeries.map_X,
    map_etaFormalProd, map_intCast, Algebra.smul_def, map_intCast]

private lemma qExp_list_sum_30 {k : ℤ}
    (fs : List (ModularForm (CongruenceSubgroup.Gamma0 30) k)) :
    qExpansion 1 (fs.sum : ℍ → ℂ) =
      (fs.map fun f : ModularForm (CongruenceSubgroup.Gamma0 30) k ↦ qExpansion 1 (f : ℍ → ℂ)).sum := by
  induction fs with
  | nil => simp [UpperHalfPlane.qExpansion_zero]
  | cons f fs ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons,
      show ((f + fs.sum : ModularForm (CongruenceSubgroup.Gamma0 30) k) : ℍ → ℂ) =
        (f : ℍ → ℂ) + (fs.sum : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_gamma0 30) f fs.sum, ih]

private lemma powerSeries_eq_of_map_intCast_complex_30 {f : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom ℂ) f = 0) : f = 0 := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, map_zero] at hn
  rw [map_zero]
  exact Int.cast_eq_zero.mp hn

/-- **Master Full-16-Parity `Γ₀(30)` Sturm Engine**: proves ANY valid trivial-character linear
combination of `η`-quotient terms equals `0` in `ℤ⟦X⟧` from a single `decide +kernel` check up
to degree `B = 6 * k`! -/
theorem etaSum30Full_eq_zero (k : ℕ) (ts : List EtaTerm30Full)
    (hval : ∀ t ∈ ts, t.Valid k)
    (hzero : ∀ i : Fin (6 * k + 1),
      ztCoeff (ztEtaCombo (6 * k) divs30 (ts.map fun t ↦ (t.coeff, t.exp, t.shift))) i.1 = 0) :
    (ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum = 0 := by
  let fs : List (ModularForm (CongruenceSubgroup.Gamma0 30) (k : ℤ)) :=
    ts.attach.map fun x ↦ x.1.toMF (hval x.1 x.2)
  have hq : qExpansion 1 (fs.sum : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum) := by
    rw [qExp_list_sum_30 fs, map_list_sum]
    congr 1
    simp only [fs, List.map_map]
    have hstep : List.map ((fun f : ModularForm (CongruenceSubgroup.Gamma0 30) (k : ℤ) ↦ qExpansion 1 (f : ℍ → ℂ)) ∘
        fun x : {t // t ∈ ts} ↦ x.1.toMF (hval x.1 x.2)) ts.attach =
        List.map (fun x : {t // t ∈ ts} ↦ PowerSeries.map (Int.castRingHom ℂ)
          ((x.1.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ x.1.shift * etaFormalProd ℤ 30 x.1.exp))) ts.attach :=
      List.map_congr_left fun x _ ↦ x.1.qExp_toMF (hval x.1 x.2)
    rw [hstep]
    exact List.attach_map_val (f := fun t : EtaTerm30Full ↦ PowerSeries.map (Int.castRingHom ℂ)
      ((t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)))
  have hB : (k * dedekindPsi 30) / 12 = 6 * k := by rw [dedekindPsi_thirty]; omega
  have hm := matchesUpTo_etaCombo (B := 6 * k) (N := 30) divs30 (by decide) (by decide) (by decide)
    (ts.map fun t ↦ (t.coeff, t.exp, t.shift))
  simp only [List.map_map, Function.comp_def] at hm
  have hcz := coeff_eq_zero_of_matchesUpTo hm hzero
  have hf0 : fs.sum = 0 := eq_zero_of_gamma0_sturm (N := 30) (k := k) fun i hi ↦ by
    rw [hq, PowerSeries.coeff_map, hcz i (hB ▸ hi), map_zero]
  rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero] at hq
  exact powerSeries_eq_of_map_intCast_complex_30 (by simpa using hq.symm)

private lemma etaFormalProd30_unfold (r : ℕ → ℤ) :
    etaFormalProd ℤ 30 r =
      ((1 : ℤ⟦X⟧) *
        ((eulerProdUnit ℤ (by decide : (1 : ℕ) ≠ 0) ^ r 1 : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
        ((eulerProdUnit ℤ (by decide : (2 : ℕ) ≠ 0) ^ r 2 : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
        ((eulerProdUnit ℤ (by decide : (3 : ℕ) ≠ 0) ^ r 3 : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
        ((eulerProdUnit ℤ (by decide : (5 : ℕ) ≠ 0) ^ r 5 : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
        ((eulerProdUnit ℤ (by decide : (6 : ℕ) ≠ 0) ^ r 6 : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
        ((eulerProdUnit ℤ (by decide : (10 : ℕ) ≠ 0) ^ r 10 : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
        ((eulerProdUnit ℤ (by decide : (15 : ℕ) ≠ 0) ^ r 15 : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
        ((eulerProdUnit ℤ (by decide : (30 : ℕ) ≠ 0) ^ r 30 : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by
  unfold etaFormalProd
  rw [show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceDIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true]
  ring

/-! ### Multiplicative Algebra of `etaFormalProd ℤ 30 (e30 ...)` -/

/-- Shorthand for `etaFormalProd ℤ 30 (e30 a1 a2 a3 a5 a6 a10 a15 a30)`. -/
noncomputable def E30 (a1 a2 a3 a5 a6 a10 a15 a30 : ℤ) : ℤ⟦X⟧ :=
  etaFormalProd ℤ 30 (e30 a1 a2 a3 a5 a6 a10 a15 a30)

lemma etaFormalProd30_mul (r s : ℕ → ℤ) :
    etaFormalProd ℤ 30 r * etaFormalProd ℤ 30 s = etaFormalProd ℤ 30 (fun δ ↦ r δ + s δ) := by
  unfold etaFormalProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ _ ↦ ?_
  split_ifs with h
  · simp
  · rw [← Units.val_mul, ← zpow_add]

lemma E30_mul (a1 a2 a3 a5 a6 a10 a15 a30 b1 b2 b3 b5 b6 b10 b15 b30 : ℤ) :
    E30 a1 a2 a3 a5 a6 a10 a15 a30 * E30 b1 b2 b3 b5 b6 b10 b15 b30 =
      E30 (a1 + b1) (a2 + b2) (a3 + b3) (a5 + b5) (a6 + b6) (a10 + b10) (a15 + b15) (a30 + b30) := by
  unfold E30
  rw [etaFormalProd30_mul]
  unfold etaFormalProd
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  rw [show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide] at hδ
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_singleton.mp hδ with rfl
  · simp [e30]

lemma E30_zero : E30 0 0 0 0 0 0 0 0 = 1 := by
  unfold E30 etaFormalProd
  refine Finset.prod_eq_one fun δ hδ ↦ ?_
  rw [show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide] at hδ
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_insert.mp hδ with rfl | hδ
  · simp [e30]
  rcases Finset.mem_singleton.mp hδ with rfl
  · simp [e30]

lemma isUnit_E30 (a1 a2 a3 a5 a6 a10 a15 a30 : ℤ) :
    IsUnit (E30 a1 a2 a3 a5 a6 a10 a15 a30) :=
  isUnit_iff_exists_inv.mpr ⟨E30 (-a1) (-a2) (-a3) (-a5) (-a6) (-a10) (-a15) (-a30), by
    rw [E30_mul]; simp [E30_zero]⟩

lemma E30_eq_eulerProdPow_nonneg {a1 a2 a3 a5 a6 a10 a15 a30 : ℕ} :
    E30 a1 a2 a3 a5 a6 a10 a15 a30 =
      eulerProdPow ℤ 1 ^ a1 * eulerProdPow ℤ 2 ^ a2 * eulerProdPow ℤ 3 ^ a3 *
      eulerProdPow ℤ 5 ^ a5 * eulerProdPow ℤ 6 ^ a6 * eulerProdPow ℤ 10 ^ a10 *
      eulerProdPow ℤ 15 ^ a15 * eulerProdPow ℤ 30 ^ a30 := by
  have h := etaFormalProd30_mul_clear (e30 a1 a2 a3 a5 a6 a10 a15 a30) 0 0 0 0 0 0 0 0
    (by simp [e30]) (by simp [e30]) (by simp [e30]) (by simp [e30])
    (by simp [e30]) (by simp [e30]) (by simp [e30]) (by simp [e30])
  simp only [pow_zero, mul_one, e30, ↓reduceIte, Nat.reduceEqDiff] at h
  exact h

/-! ### Sparse `O(B^2)` Kernel Polynomial Engine (`pMul`) & Partition Certificate (`B ≤ 60`) -/

def pAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: pAdd xs ys

def pSmul (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: pSmul c xs

def pShift (k : ℕ) (xs : List ℤ) : List ℤ := List.replicate k 0 ++ xs

def pMulAux : ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, _ => []
  | _, [], _ => []
  | k + 1, x :: xs, ys =>
      let rest := 0 :: pMulAux k xs ys
      if x == 0 then rest else pAdd (pSmul x (ys.take (k + 1))) rest

def pMul (B : ℕ) (xs ys : List ℤ) : List ℤ := pMulAux (B + 1) xs ys

def pPow (B : ℕ) (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | 1 => xs.take (B + 1)
  | n + 2 =>
      let half := pPow B xs ((n + 2) / 2)
      let sq := pMul B half half
      if (n + 2) % 2 == 0 then sq else pMul B sq xs
termination_by n => n

def pExpand (B d : ℕ) (xs : List ℤ) : List ℤ :=
  (List.range (B + 1)).map fun i ↦ if i % d = 0 then ztCoeff xs (i / d) else 0

def pAllZero (B : ℕ) (xs : List ℤ) : Bool :=
  (xs.take (B + 1)).all (· == 0)

def pIsOne (B : ℕ) (xs : List ℤ) : Bool :=
  match xs with
  | [] => false
  | x :: rest => (x == 1) && (rest.take B).all (· == 0)

lemma ztCoeff_pAdd (xs ys : List ℤ) (i : ℕ) :
    ztCoeff (pAdd xs ys) i = ztCoeff xs i + ztCoeff ys i := by
  induction xs generalizing ys i with
  | nil => simp [pAdd, ztCoeff]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pAdd, ztCoeff]
    | cons y ys =>
      cases i with
      | zero => simp [pAdd, ztCoeff]
      | succ i' => simpa [pAdd, ztCoeff] using ih ys i'

lemma ztCoeff_pSmul (c : ℤ) (xs : List ℤ) (i : ℕ) :
    ztCoeff (pSmul c xs) i = c * ztCoeff xs i := by
  induction xs generalizing i with
  | nil => simp [pSmul, ztCoeff]
  | cons x xs ih =>
    cases i with
    | zero => simp [pSmul, ztCoeff]
    | succ i' => simpa [pSmul, ztCoeff] using ih i'

lemma ztCoeff_take_of_le (xs : List ℤ) {i m : ℕ} (hi : i < m) :
    ztCoeff (xs.take m) i = ztCoeff xs i := by
  simp only [ztCoeff, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

lemma ztCoeff_pShift (k : ℕ) (xs : List ℤ) (i : ℕ) :
    ztCoeff (pShift k xs) i = if k ≤ i then ztCoeff xs (i - k) else 0 := by
  unfold pShift ztCoeff
  rw [List.getD_eq_getElem?_getD]
  by_cases h : k ≤ i
  · rw [ite_eq_left h, List.getElem?_append_right (by simp; omega), List.length_replicate,
      List.getD_eq_getElem?_getD]
  · rw [ite_eq_right h, List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate, ite_eq_left (by omega), Option.getD_some]

lemma ztCoeff_pMulAux (k : ℕ) (xs ys : List ℤ) (i : ℕ) (hi : i < k) :
    ztCoeff (pMulAux k xs ys) i =
      ∑ j ∈ Finset.range (i + 1), ztCoeff xs j * ztCoeff ys (i - j) := by
  induction k generalizing xs i with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [pMulAux, ztCoeff, List.getD_nil]
      exact (Finset.sum_eq_zero fun j _ ↦ zero_mul _).symm
    | cons x xs =>
      have hbody : ztCoeff (pMulAux (k + 1) (x :: xs) ys) i =
          x * ztCoeff ys i + (match i with | 0 => 0 | i' + 1 => ztCoeff (pMulAux k xs ys) i') := by
        rw [pMulAux]
        split_ifs with hx
        · have hx0 : x = 0 := beq_iff_eq.mp hx
          subst hx0
          cases i with
          | zero => simp [ztCoeff]
          | succ i' => simp [ztCoeff]
        · rw [ztCoeff_pAdd, ztCoeff_pSmul, ztCoeff_take_of_le ys hi]
          cases i with
          | zero => simp [ztCoeff]
          | succ i' => simp [ztCoeff]
      rw [hbody]
      cases i with
      | zero => simp [ztCoeff]
      | succ i' =>
        dsimp only
        rw [ih xs i' (by omega)]
        conv_rhs => rw [Finset.sum_range_succ']
        have hstep : ∑ j ∈ Finset.range (i' + 1), ztCoeff (x :: xs) (j + 1) * ztCoeff ys (i' + 1 - (j + 1)) =
            ∑ j ∈ Finset.range (i' + 1), ztCoeff xs j * ztCoeff ys (i' - j) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [ztCoeff]
        rw [hstep, add_comm]; simp [ztCoeff]

lemma matchesUpTo_pAdd {B : ℕ} {f g : ℤ⟦X⟧} {p q : List ℤ}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) :
    MatchesUpTo B (f + g) (pAdd p q) := fun i hi ↦ by
  rw [map_add, hf i hi, hg i hi, ztCoeff_pAdd]

lemma matchesUpTo_pSmul {B : ℕ} (c : ℤ) {f : ℤ⟦X⟧} {p : List ℤ}
    (hf : MatchesUpTo B f p) :
    MatchesUpTo B ((c : ℤ⟦X⟧) * f) (pSmul c p) := fun i hi ↦ by
  rw [show (c : ℤ⟦X⟧) = PowerSeries.C c from (map_intCast (PowerSeries.C (R := ℤ)) c).symm,
    PowerSeries.coeff_C_mul, hf i hi, ztCoeff_pSmul]

lemma matchesUpTo_pShift {B k : ℕ} {f : ℤ⟦X⟧} {p : List ℤ}
    (hf : MatchesUpTo B f p) :
    MatchesUpTo B ((X : ℤ⟦X⟧) ^ k * f) (pShift k p) := fun i hi ↦ by
  rw [PowerSeries.coeff_X_pow_mul', ztCoeff_pShift]
  split_ifs with h
  · exact hf (i - k) (by omega)
  · rfl

lemma matchesUpTo_pMul {B : ℕ} {f g : ℤ⟦X⟧} {p q : List ℤ}
    (hf : MatchesUpTo B f p) (hg : MatchesUpTo B g q) :
    MatchesUpTo B (f * g) (pMul B p q) := fun i hi ↦ by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b),
    pMul, ztCoeff_pMulAux (B + 1) p q i (by omega)]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hf j (by omega), hg (i - j) (by omega)]

lemma matchesUpTo_pPow {B : ℕ} {f : ℤ⟦X⟧} {p : List ℤ}
    (hf : MatchesUpTo B f p) (n : ℕ) :
    MatchesUpTo B (f ^ n) (pPow B p n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      intro i _
      rw [pow_zero, PowerSeries.coeff_one]
      cases i <;> simp [pPow, ztCoeff]
    | 1 =>
      intro i hi
      rw [pow_one, pPow, ztCoeff_take_of_le p (by omega)]
      exact hf i hi
    | m + 2 =>
      have hlt : (m + 2) / 2 < m + 2 := by omega
      have hhalf := ih ((m + 2) / 2) hlt
      have hsq := matchesUpTo_pMul hhalf hhalf
      unfold pPow
      split_ifs with hev
      · have hmod : (m + 2) % 2 = 0 := beq_iff_eq.mp hev
        have hexp : m + 2 = (m + 2) / 2 + (m + 2) / 2 := by omega
        simpa only [← pow_add, ← hexp] using hsq
      · have hmod : (m + 2) % 2 = 1 := by
          have : (m + 2) % 2 ≠ 0 := fun hc ↦ hev (beq_iff_eq.mpr hc)
          omega
        have hexp : m + 2 = (m + 2) / 2 + (m + 2) / 2 + 1 := by omega
        have hmul := matchesUpTo_pMul hsq hf
        simpa only [← pow_add, ← pow_succ, ← hexp] using hmul

lemma matchesUpTo_pExpand {B d : ℕ} (hd : d ≠ 0) {f : ℤ⟦X⟧} {p : List ℤ}
    (hf : MatchesUpTo B f p) :
    MatchesUpTo B (f.expand d hd) (pExpand B d p) := fun i hi ↦ by
  unfold pExpand ztCoeff
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hi), Option.map_some, Option.getD_some]
  by_cases hdiv : d ∣ i
  · obtain ⟨m, rfl⟩ := hdiv
    have hm0 : d * m % d = 0 := Nat.mul_mod_right d m
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    rw [ite_eq_left hm0, Nat.mul_div_cancel_left m hdpos, PowerSeries.coeff_expand_mul]
    exact hf m (by nlinarith)
  · have hmne : i % d ≠ 0 := fun hc ↦ hdiv (Nat.dvd_of_mod_eq_zero hc)
    rw [ite_eq_right hmne, PowerSeries.coeff_expand_of_not_dvd d hd f hdiv]

lemma matchesUpTo_mono {B B' : ℕ} (hBB : B ≤ B') {f : ℤ⟦X⟧} {p : List ℤ}
    (hf : MatchesUpTo B' f p) : MatchesUpTo B f p :=
  fun i hi ↦ hf i (le_trans hi hBB)

lemma ztCoeff_eq_zero_of_pAllZero {B : ℕ} {p : List ℤ} (h : pAllZero B p = true) :
    ∀ i ≤ B, ztCoeff p i = 0 := by
  intro i hi
  by_cases hlt : i < p.length
  · have hmem : p[i] ∈ p.take (B + 1) := by
      have hi' : i < (p.take (B + 1)).length := by simp; omega
      have heq : (p.take (B + 1))[i] = p[i] := List.getElem_take
      rw [← heq]
      exact List.getElem_mem hi'
    have h0 := beq_iff_eq.mp (List.all_eq_true.mp h p[i] hmem)
    simp only [ztCoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, h0]
  · have hnone : p[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
    simp only [ztCoeff, List.getD_eq_getElem?_getD, hnone, Option.getD_none]

lemma matchesUpTo_invOfUnit_of_cert {B : ℕ} {f : ℤ⟦X⟧} {p q : List ℤ}
    (hf : MatchesUpTo B f p) (h0 : f.constantCoeff = 1)
    (hcert : pIsOne B (pMul B p q) = true) :
    MatchesUpTo B (PowerSeries.invOfUnit f 1) q := by
  have h1 : ∀ i ≤ B, ztCoeff (pMul B p q) i = if i = 0 then 1 else 0 := by
    intro i hi
    unfold pIsOne at hcert
    cases hm : pMul B p q with
    | nil => simp [hm] at hcert
    | cons x rest =>
      simp only [hm, Bool.and_eq_true, beq_iff_eq] at hcert
      cases i with
      | zero => simp [ztCoeff, hcert.1]
      | succ i' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hrest : pAllZero (B - 1) rest = true := by
          unfold pAllZero
          have : B - 1 + 1 = B := by omega
          rw [this]; exact hcert.2
        simpa [ztCoeff] using ztCoeff_eq_zero_of_pAllZero hrest i' (by omega)
  set g := PowerSeries.invOfUnit f 1
  have hmul : f * g = 1 := by rw [mul_comm]; exact PowerSeries.invOfUnit_mul f 1 h0
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b),
      PowerSeries.coeff_one] at hc
    have hp := h1 n hn
    rw [pMul, ztCoeff_pMulAux (B + 1) p q n (by omega)] at hp
    have hdiff : ∑ j ∈ Finset.range (n + 1), f.coeff j * g.coeff (n - j) =
        ∑ j ∈ Finset.range (n + 1), f.coeff j * ztCoeff q (n - j) := by
      rw [hc, ← hp]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hf j (by omega)]
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hdiff
    have htail : ∑ j ∈ Finset.range n, f.coeff (j + 1) * g.coeff (n - (j + 1)) =
        ∑ j ∈ Finset.range n, f.coeff (j + 1) * ztCoeff q (n - (j + 1)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjn : j < n := Finset.mem_range.mp hj
        rw [ih (n - (j + 1)) (by omega) (by omega)]
    rw [htail, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, h0, one_mul, one_mul] at hdiff
    linarith

/-- Precomputed `J₁ = (q; q)_∞` up to degree `60`. -/
def pJ1_60 : List ℤ :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
   0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- Precomputed partition numbers `1 / J₁ = 1 / (q; q)_∞` up to degree `60`. -/
def pInv1_60 : List ℤ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792,
   1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977,
   21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525,
   204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467]

lemma matchesUpTo_pJ1_60 : MatchesUpTo 60 (eulerProdPow ℤ 1) pJ1_60 := by
  have heq : ztEulerProdPow 60 1 = pJ1_60 := by decide +kernel
  rw [← heq]; exact matchesUpTo_eulerProdPow 60 (by decide)

lemma matchesUpTo_pInv1_60 : MatchesUpTo 60 (PowerSeries.invOfUnit (eulerProdPow ℤ 1) 1) pInv1_60 :=
  matchesUpTo_invOfUnit_of_cert matchesUpTo_pJ1_60 (constantCoeff_eulerProdPow ℤ (by decide))
    (by decide +kernel)

private lemma invOfUnit_eulerProdPow_eq_expand {d : ℕ} (hd : d ≠ 0) :
    PowerSeries.invOfUnit (eulerProdPow ℤ d) 1 =
      (PowerSeries.invOfUnit (eulerProdPow ℤ 1) 1).expand d hd := by
  apply (isUnit_eulerProdPow ℤ hd).mul_right_cancel
  rw [PowerSeries.invOfUnit_mul _ 1 (constantCoeff_eulerProdPow ℤ hd)]
  have h1 : eulerProdPow ℤ d = (eulerProdPow ℤ 1).expand d hd := by
    rw [eulerProdPow_one, eulerProdPow_eq_expand ℤ hd]
  rw [h1, ← map_mul, PowerSeries.invOfUnit_mul _ 1 (constantCoeff_eulerProdPow ℤ (by decide)), map_one]

def pZPowFrom (B : ℕ) (p inv : List ℤ) (e : ℤ) : List ℤ :=
  if e = 0 then [1]
  else if 0 ≤ e then pPow B p e.toNat
  else pPow B inv (-e).toNat

def pMulIfNe (B : ℕ) (acc p inv : List ℤ) (e : ℤ) : List ℤ :=
  if e = 0 then acc else pMul B acc (pZPowFrom B p inv e)

/-- Ultra-fast sparse `O(B^2)` kernel evaluator for `Γ₀(30)` `η`-quotient sums (`B ≤ 60`). -/
def pEtaCombo30 (B : ℕ) (ts : List EtaTerm30Full) : List ℤ :=
  let p1 := pJ1_60.take (B + 1);   let i1 := pInv1_60.take (B + 1)
  let p2 := pExpand B 2 pJ1_60;    let i2 := pExpand B 2 pInv1_60
  let p3 := pExpand B 3 pJ1_60;    let i3 := pExpand B 3 pInv1_60
  let p5 := pExpand B 5 pJ1_60;    let i5 := pExpand B 5 pInv1_60
  let p6 := pExpand B 6 pJ1_60;    let i6 := pExpand B 6 pInv1_60
  let p10 := pExpand B 10 pJ1_60;  let i10 := pExpand B 10 pInv1_60
  let p15 := pExpand B 15 pJ1_60;  let i15 := pExpand B 15 pInv1_60
  let p30 := pExpand B 30 pJ1_60;  let i30 := pExpand B 30 pInv1_60
  ts.foldl (fun acc t ↦
    let r := t.exp
    let a0 := pMulIfNe B [1] p1 i1 (r 1)
    let a1 := pMulIfNe B a0 p2 i2 (r 2)
    let a2 := pMulIfNe B a1 p3 i3 (r 3)
    let a3 := pMulIfNe B a2 p5 i5 (r 5)
    let a4 := pMulIfNe B a3 p6 i6 (r 6)
    let a5 := pMulIfNe B a4 p10 i10 (r 10)
    let a6 := pMulIfNe B a5 p15 i15 (r 15)
    let a7 := pMulIfNe B a6 p30 i30 (r 30)
    pAdd acc (pSmul t.coeff (pShift t.shift a7))) []

private lemma matchesUpTo_pZPowFrom {B δ : ℕ} (hδ : δ ≠ 0) {p inv : List ℤ}
    (hp : MatchesUpTo B (eulerProdPow ℤ δ) p)
    (hinv : MatchesUpTo B (PowerSeries.invOfUnit (eulerProdPow ℤ δ) 1) inv) (e : ℤ) :
    MatchesUpTo B (((eulerProdUnit ℤ hδ ^ e : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) (pZPowFrom B p inv e) := by
  unfold pZPowFrom
  split_ifs with h0 hpos
  · subst h0
    intro i _
    rw [zpow_zero, Units.val_one, PowerSeries.coeff_one]
    cases i <;> simp [ztCoeff]
  · have he : e = (e.toNat : ℤ) := (Int.toNat_of_nonneg hpos).symm
    conv_lhs => rw [he, zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
    exact matchesUpTo_pPow hp e.toNat
  · have hneg : e = -(((-e).toNat : ℤ)) := by omega
    have hinv_eq : (((eulerProdUnit ℤ hδ)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
        PowerSeries.invOfUnit (eulerProdPow ℤ δ) 1 := by
      apply (isUnit_eulerProdPow ℤ hδ).mul_right_cancel
      rw [← coe_eulerProdUnit ℤ hδ, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        coe_eulerProdUnit, PowerSeries.invOfUnit_mul _ 1 (constantCoeff_eulerProdPow ℤ hδ)]
    conv_lhs => rw [hneg, _root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hinv_eq]
    exact matchesUpTo_pPow hinv (-e).toNat

private lemma matchesUpTo_pMulIfNe {B δ : ℕ} (hδ : δ ≠ 0) {f : ℤ⟦X⟧} {acc p inv : List ℤ}
    (hacc : MatchesUpTo B f acc) (hp : MatchesUpTo B (eulerProdPow ℤ δ) p)
    (hinv : MatchesUpTo B (PowerSeries.invOfUnit (eulerProdPow ℤ δ) 1) inv) (e : ℤ) :
    MatchesUpTo B (f * ((eulerProdUnit ℤ hδ ^ e : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) (pMulIfNe B acc p inv e) := by
  unfold pMulIfNe
  split_ifs with h0
  · subst h0; simpa using hacc
  · exact matchesUpTo_pMul hacc (matchesUpTo_pZPowFrom hδ hp hinv e)

private lemma matchesUpTo_pExpand_euler {B d : ℕ} (hB : B ≤ 60) (hd : d ≠ 0) :
    MatchesUpTo B (eulerProdPow ℤ d) (pExpand B d pJ1_60) ∧
    MatchesUpTo B (PowerSeries.invOfUnit (eulerProdPow ℤ d) 1) (pExpand B d pInv1_60) := by
  constructor
  · rw [eulerProdPow_eq_expand ℤ hd, ← eulerProdPow_one]
    exact matchesUpTo_pExpand hd (matchesUpTo_mono hB matchesUpTo_pJ1_60)
  · rw [invOfUnit_eulerProdPow_eq_expand hd]
    exact matchesUpTo_pExpand hd (matchesUpTo_mono hB matchesUpTo_pInv1_60)

lemma matchesUpTo_pEtaCombo30 {B : ℕ} (hB : B ≤ 60) (ts : List EtaTerm30Full) :
    MatchesUpTo B
      ((ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum)
      (pEtaCombo30 B ts) := by
  have h1p : MatchesUpTo B (eulerProdPow ℤ 1) (pJ1_60.take (B + 1)) := fun i hi ↦ by
    rw [ztCoeff_take_of_le pJ1_60 (by omega)]; exact matchesUpTo_pJ1_60 i (by omega)
  have h1i : MatchesUpTo B (PowerSeries.invOfUnit (eulerProdPow ℤ 1) 1) (pInv1_60.take (B + 1)) := fun i hi ↦ by
    rw [ztCoeff_take_of_le pInv1_60 (by omega)]; exact matchesUpTo_pInv1_60 i (by omega)
  have h2 := matchesUpTo_pExpand_euler hB (d := 2) (by decide)
  have h3 := matchesUpTo_pExpand_euler hB (d := 3) (by decide)
  have h5 := matchesUpTo_pExpand_euler hB (d := 5) (by decide)
  have h6 := matchesUpTo_pExpand_euler hB (d := 6) (by decide)
  have h10 := matchesUpTo_pExpand_euler hB (d := 10) (by decide)
  have h15 := matchesUpTo_pExpand_euler hB (d := 15) (by decide)
  have h30 := matchesUpTo_pExpand_euler hB (d := 30) (by decide)
  have h1 : MatchesUpTo B (1 : ℤ⟦X⟧) [1] := fun i _ ↦ by
    rw [PowerSeries.coeff_one]; cases i <;> simp [ztCoeff]
  have h0 : MatchesUpTo B (0 : ℤ⟦X⟧) [] := fun i _ ↦ by simp [ztCoeff]
  let step : List ℤ → EtaTerm30Full → List ℤ := fun acc t ↦
    let r := t.exp
    let a0 := pMulIfNe B [1] (pJ1_60.take (B + 1)) (pInv1_60.take (B + 1)) (r 1)
    let a1 := pMulIfNe B a0 (pExpand B 2 pJ1_60) (pExpand B 2 pInv1_60) (r 2)
    let a2 := pMulIfNe B a1 (pExpand B 3 pJ1_60) (pExpand B 3 pInv1_60) (r 3)
    let a3 := pMulIfNe B a2 (pExpand B 5 pJ1_60) (pExpand B 5 pInv1_60) (r 5)
    let a4 := pMulIfNe B a3 (pExpand B 6 pJ1_60) (pExpand B 6 pInv1_60) (r 6)
    let a5 := pMulIfNe B a4 (pExpand B 10 pJ1_60) (pExpand B 10 pInv1_60) (r 10)
    let a6 := pMulIfNe B a5 (pExpand B 15 pJ1_60) (pExpand B 15 pInv1_60) (r 15)
    let a7 := pMulIfNe B a6 (pExpand B 30 pJ1_60) (pExpand B 30 pInv1_60) (r 30)
    pAdd acc (pSmul t.coeff (pShift t.shift a7))
  have hgen : ∀ (l : List EtaTerm30Full) (init : ℤ⟦X⟧) (zinit : List ℤ),
      MatchesUpTo B init zinit →
      MatchesUpTo B
        (init + (l.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum)
        (l.foldl step zinit) := by
    intro l
    induction l with
    | nil => intro init zinit hinit; simpa using hinit
    | cons a t ih =>
      intro init zinit hinit
      rw [List.map_cons, List.sum_cons, List.foldl_cons]
      have hterm : MatchesUpTo B
          ((a.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ a.shift * etaFormalProd ℤ 30 a.exp))
          (pSmul a.coeff (pShift a.shift
            (pMulIfNe B (pMulIfNe B (pMulIfNe B (pMulIfNe B (pMulIfNe B (pMulIfNe B (pMulIfNe B
              (pMulIfNe B [1] (pJ1_60.take (B + 1)) (pInv1_60.take (B + 1)) (a.exp 1))
              (pExpand B 2 pJ1_60) (pExpand B 2 pInv1_60) (a.exp 2))
              (pExpand B 3 pJ1_60) (pExpand B 3 pInv1_60) (a.exp 3))
              (pExpand B 5 pJ1_60) (pExpand B 5 pInv1_60) (a.exp 5))
              (pExpand B 6 pJ1_60) (pExpand B 6 pInv1_60) (a.exp 6))
              (pExpand B 10 pJ1_60) (pExpand B 10 pInv1_60) (a.exp 10))
              (pExpand B 15 pJ1_60) (pExpand B 15 pInv1_60) (a.exp 15))
              (pExpand B 30 pJ1_60) (pExpand B 30 pInv1_60) (a.exp 30)))) := by
        rw [etaFormalProd30_unfold]
        exact matchesUpTo_pSmul a.coeff (matchesUpTo_pShift
          (matchesUpTo_pMulIfNe (by decide)
            (matchesUpTo_pMulIfNe (by decide)
              (matchesUpTo_pMulIfNe (by decide)
                (matchesUpTo_pMulIfNe (by decide)
                  (matchesUpTo_pMulIfNe (by decide)
                    (matchesUpTo_pMulIfNe (by decide)
                      (matchesUpTo_pMulIfNe (by decide)
                        (matchesUpTo_pMulIfNe (by decide) h1 h1p h1i (a.exp 1))
                        h2.1 h2.2 (a.exp 2)) h3.1 h3.2 (a.exp 3)) h5.1 h5.2 (a.exp 5))
                  h6.1 h6.2 (a.exp 6)) h10.1 h10.2 (a.exp 10)) h15.1 h15.2 (a.exp 15))
            h30.1 h30.2 (a.exp 30)))
      simpa [add_assoc] using ih _ _ (matchesUpTo_pAdd hinit hterm)
  simpa [zero_add, pEtaCombo30, step] using hgen ts 0 [] h0

/-- **General `Γ₀(30)` Sturm Theorem from Coefficient Vanishing**: proves any valid trivial-character
`η`-quotient sum equals `0` once its coefficients up to `6 * k` vanish (by any proof!). -/
theorem etaSum30Full_of_coeff_zero (k : ℕ) (ts : List EtaTerm30Full)
    (hval : ∀ t ∈ ts, t.Valid k)
    (hcz : ∀ i ≤ 6 * k,
      ((ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum).coeff i = 0) :
    (ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum = 0 := by
  let fs : List (ModularForm (CongruenceSubgroup.Gamma0 30) (k : ℤ)) :=
    ts.attach.map fun x ↦ x.1.toMF (hval x.1 x.2)
  have hq : qExpansion 1 (fs.sum : ℍ → ℂ) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum) := by
    rw [qExp_list_sum_30 fs, map_list_sum]
    congr 1
    simp only [fs, List.map_map]
    have hstep : List.map ((fun f : ModularForm (CongruenceSubgroup.Gamma0 30) (k : ℤ) ↦ qExpansion 1 (f : ℍ → ℂ)) ∘
        fun x : {t // t ∈ ts} ↦ x.1.toMF (hval x.1 x.2)) ts.attach =
        List.map (fun x : {t // t ∈ ts} ↦ PowerSeries.map (Int.castRingHom ℂ)
          ((x.1.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ x.1.shift * etaFormalProd ℤ 30 x.1.exp))) ts.attach :=
      List.map_congr_left fun x _ ↦ x.1.qExp_toMF (hval x.1 x.2)
    rw [hstep]
    exact List.attach_map_val (f := fun t : EtaTerm30Full ↦ PowerSeries.map (Int.castRingHom ℂ)
      ((t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)))
  have hB : (k * dedekindPsi 30) / 12 = 6 * k := by rw [dedekindPsi_thirty]; omega
  have hf0 : fs.sum = 0 := eq_zero_of_gamma0_sturm (N := 30) (k := k) fun i hi ↦ by
    rw [hq, PowerSeries.coeff_map, hcz i (hB ▸ hi), map_zero]
  rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero] at hq
  exact powerSeries_eq_of_map_intCast_complex_30 (by simpa using hq.symm)

/-- **Ultra-Fast Sparse Partition-Certificate `Γ₀(30)` Sturm Engine** (`k ≤ 10`, `B = 6 * k ≤ 60`). -/
theorem etaSum30Full_pFast_eq_zero (k : ℕ) (hk : 6 * k ≤ 60) (ts : List EtaTerm30Full)
    (hval : ∀ t ∈ ts, t.Valid k)
    (hzero : pAllZero (6 * k) (pEtaCombo30 (6 * k) ts) = true) :
    (ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum = 0 :=
  etaSum30Full_of_coeff_zero k ts hval fun i hi ↦ by
    rw [matchesUpTo_pEtaCombo30 hk ts i hi]
    exact ztCoeff_eq_zero_of_pAllZero hzero i hi

end FullGamma30Engine

end LostNotebook.MockTheta.TenthOrder
