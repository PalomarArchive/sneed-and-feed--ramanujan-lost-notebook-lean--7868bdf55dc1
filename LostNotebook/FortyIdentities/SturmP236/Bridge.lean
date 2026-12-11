/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP236.QExpBridge

/-!
# Unified Rogers–Ramanujan / `η`-Quotient Sturm Engine (`Bridge`)

Constructs the 12th-root-of-unity `Γ₀(N)` multiplier character `chiEven N m`, proves Newman
character equivalence, and packages the master Sturm-bound theorem
`powerSeries_sum_eq_zero_of_rr_sturm` for arbitrary linear combinations of
`(rrU/rrV)^p * etaQuotient N (2 * m)` sharing a common Nebentypus character.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open LostNotebook.Core.ModularSturm
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.FortyIdentities.SturmP236

/-! ### Section 1: 12th-Root Multiplier Character `chiEven` and Newman Character Equivalence -/

section CharacterBridge

/-- `etaSqChar` valued in `ℂˣ`. -/
noncomputable def etaSqCharUnit : SL(2, ℤ) →* ℂˣ where
  toFun γ := Units.mk0 (etaSqChar γ) (etaSqChar_ne_zero γ)
  map_one' := Units.ext etaSqChar_one
  map_mul' γ₁ γ₂ := Units.ext (etaSqChar_mul γ₁ γ₂)

@[simp]
theorem coe_etaSqCharUnit (γ : SL(2, ℤ)) : (etaSqCharUnit γ : ℂ) = etaSqChar γ := rfl

theorem etaSqCharUnit_pow_twelve (γ : SL(2, ℤ)) : etaSqCharUnit γ ^ 12 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, coe_etaSqCharUnit, etaSqChar, mul_pow]
  have h1 : (zeta3 ^ (phi3SL γ).val) ^ 12 = 1 := by
    rw [← pow_mul, show (phi3SL γ).val * 12 = 3 * (4 * (phi3SL γ).val) by ring, pow_mul,
      zeta3_pow_three, one_pow]
  have h2 : ((-Complex.I) ^ (phi4SL γ).val) ^ 12 = 1 := by
    rw [← pow_mul, show (phi4SL γ).val * 12 = 4 * (3 * (phi4SL γ).val) by ring, pow_mul,
      negI_pow_four, one_pow]
  rw [h1, h2, mul_one]

/-- The 12th-root-of-unity `Γ₀(N)` multiplier character of `etaQuotient N (2 * m)`:
`chiEven N m γ = ∏_{δ ∣ N} etaSqCharUnit (gamma0Conj γ hδ) ^ (m δ)`. -/
noncomputable def chiEven (N : ℕ) (m : ℕ → ℤ) : CongruenceSubgroup.Gamma0 N →* ℂˣ where
  toFun γ :=
    ∏ δ ∈ N.divisors.attach,
      etaSqCharUnit (gamma0Conj γ (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1)
  map_one' := by
    refine Finset.prod_eq_one fun δ _ ↦ ?_
    have h1 : gamma0Conj (1 : CongruenceSubgroup.Gamma0 N) (Nat.dvd_of_mem_divisors δ.2) = 1 :=
      (gamma0ConjHom (Nat.dvd_of_mem_divisors δ.2)).map_one
    rw [h1, map_one, _root_.one_zpow]
  map_mul' γ₁ γ₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ _ ↦ ?_
    have hm : gamma0Conj (γ₁ * γ₂) (Nat.dvd_of_mem_divisors δ.2) =
        gamma0Conj γ₁ (Nat.dvd_of_mem_divisors δ.2) *
          gamma0Conj γ₂ (Nat.dvd_of_mem_divisors δ.2) :=
      (gamma0ConjHom (Nat.dvd_of_mem_divisors δ.2)).map_mul γ₁ γ₂
    rw [hm, map_mul, mul_zpow]

theorem chiEven_pow_twelve (N : ℕ) (m : ℕ → ℤ) (γ : CongruenceSubgroup.Gamma0 N) :
    chiEven N m γ ^ 12 = 1 := by
  change (∏ δ ∈ N.divisors.attach,
    etaSqCharUnit (gamma0Conj γ (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1)) ^ 12 = 1
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun δ _ ↦ ?_
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
    etaSqCharUnit_pow_twelve, _root_.one_zpow]

theorem chiEven_T {N : ℕ} {m : ℕ → ℤ}
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * m δ) :
    chiEven N m ⟨ModularGroup.T, T_mem_gamma0 N⟩ = 1 := by
  apply Units.ext
  rw [Units.val_one]
  change ((∏ δ ∈ N.divisors.attach,
    etaSqCharUnit (gamma0Conj ⟨ModularGroup.T, T_mem_gamma0 N⟩ (Nat.dvd_of_mem_divisors δ.2)) ^
      (m δ.1) : ℂˣ) : ℂ) = 1
  rw [show ∀ (u : ℂˣ), (u : ℂ) = Units.coeHom ℂ u from fun _ ↦ rfl, map_prod]
  have hfac : ∀ δ ∈ N.divisors.attach,
      Units.coeHom ℂ (etaSqCharUnit (gamma0Conj ⟨ModularGroup.T, T_mem_gamma0 N⟩
        (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1)) =
      Complex.exp (2 * ↑Real.pi * Complex.I / 12 * (((δ.1 : ℤ) * m δ.1 : ℤ) : ℂ)) := by
    intro δ _
    change ((etaSqCharUnit (gamma0Conj ⟨ModularGroup.T, T_mem_gamma0 N⟩
        (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1) : ℂˣ) : ℂ) = _
    rw [Units.val_zpow_eq_zpow_val, coe_etaSqCharUnit, gamma0Conj_T,
      show etaSqChar (ModularGroup.T ^ δ.1) = etaSqChar ModularGroup.T ^ δ.1 from by
        have hpow := congrArg Units.val (etaSqCharUnit.map_pow ModularGroup.T δ.1)
        simpa only [Units.val_pow_eq_pow_val, coe_etaSqCharUnit] using hpow,
      etaSqChar_T, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  rw [Finset.prod_congr rfl hfac, ← Complex.exp_sum, ← Finset.mul_sum,
    Finset.sum_attach N.divisors (fun d ↦ (((d : ℤ) * m d : ℤ) : ℂ))]
  obtain ⟨q, hq⟩ := h1
  have hsumC : (∑ d ∈ N.divisors, (((d : ℤ) * m d : ℤ) : ℂ)) = 12 * (q : ℂ) := by
    exact_mod_cast hq
  rw [hsumC, show 2 * ↑Real.pi * Complex.I / 12 * (12 * (q : ℂ)) =
      (q : ℂ) * (2 * ↑Real.pi * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]

theorem chiEven_add (N : ℕ) (m₁ m₂ : ℕ → ℤ) (γ : CongruenceSubgroup.Gamma0 N) :
    chiEven N (fun δ ↦ m₁ δ + m₂ δ) γ = chiEven N m₁ γ * chiEven N m₂ γ := by
  change (∏ δ ∈ N.divisors.attach,
      etaSqCharUnit (gamma0Conj γ (Nat.dvd_of_mem_divisors δ.2)) ^ (m₁ δ.1 + m₂ δ.1)) = _
  simp_rw [_root_.zpow_add]
  exact Finset.prod_mul_distrib

theorem chiEven_sub (N : ℕ) (m₁ m₂ : ℕ → ℤ) (γ : CongruenceSubgroup.Gamma0 N) :
    chiEven N (fun δ ↦ m₁ δ - m₂ δ) γ = chiEven N m₁ γ * (chiEven N m₂ γ)⁻¹ := by
  have h := chiEven_add N (fun δ ↦ m₁ δ - m₂ δ) m₂ γ
  have hfun : (fun δ ↦ m₁ δ - m₂ δ + m₂ δ) = m₁ := funext fun δ ↦ by ring
  rw [hfun] at h
  exact _root_.eq_mul_inv_of_mul_eq h.symm

theorem etaQuotient_even_slash_chiEven {N : ℕ} [NeZero N] (m : ℕ → ℤ) {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, m δ = k) (γ : CongruenceSubgroup.Gamma0 N) :
    etaQuotient N (fun δ ↦ 2 * m δ) ∣[k] γ.1 =
      (chiEven N m γ : ℂ) • etaQuotient N (fun δ ↦ 2 * m δ) := by
  ext τ
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul]
  have hden_ne : denom (mapGL ℝ γ.1) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have hfac : ∀ δ ∈ N.divisors.attach,
      ModularForm.eta ((δ.1 : ℂ) * ((γ.1 • τ : ℍ) : ℂ)) ^ (2 * m δ.1) =
        ((etaSqCharUnit (gamma0Conj γ (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1) : ℂˣ) : ℂ) *
          (denom (mapGL ℝ γ.1) τ ^ (m δ.1)) *
          ModularForm.eta ((δ.1 : ℂ) * (τ : ℂ)) ^ (2 * m δ.1) := by
    intro δ _
    have hδpos : 0 < δ.1 := Nat.pos_of_mem_divisors δ.2
    have hδdvd : δ.1 ∣ N := Nat.dvd_of_mem_divisors δ.2
    have hslash := congrFun (etaSq_slash_SL2Z (gamma0Conj γ hδdvd)) (scalePoint hδpos τ)
    rw [SL_slash_apply, gamma0Conj_smul_scalePoint, Pi.smul_apply, smul_eq_mul,
      etaSq, etaSq, coe_scalePoint, coe_scalePoint] at hslash
    have hden_eq : denom (mapGL ℝ (gamma0Conj γ hδdvd)) (scalePoint hδpos τ) =
        denom (mapGL ℝ γ.1) τ := by
      have hcN : (N : ℤ) ∣ γ.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp γ.2
      have hc_eq : (δ.1 : ℂ) * ((((N / δ.1 : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℂ) = (γ.1 1 0 : ℂ) := by
        have h1 : (δ.1 : ℤ) * ((N / δ.1 : ℕ) : ℤ) = (N : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hδdvd
        have h2 : (N : ℤ) * (γ.1 1 0 / N) = γ.1 1 0 := Int.mul_ediv_cancel' hcN
        have h3 : (δ.1 : ℤ) * (((N / δ.1 : ℕ) : ℤ) * (γ.1 1 0 / N)) = γ.1 1 0 := by
          rw [← mul_assoc, h1, h2]
        exact_mod_cast h3
      change (((((N / δ.1 : ℕ) : ℤ) * (γ.1 1 0 / N) : ℤ) : ℝ) : ℂ) * ((δ.1 : ℂ) * (τ : ℂ)) +
          ((γ.1 1 1 : ℝ) : ℂ) =
        ((γ.1 1 0 : ℝ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℝ) : ℂ)
      simp only [Complex.ofReal_intCast]
      linear_combination (τ : ℂ) * hc_eq
    have hden_eq' : denom (toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (gamma0Conj γ hδdvd)))
        ((δ.1 : ℂ) * (τ : ℂ)) = denom (mapGL ℝ γ.1) τ := by
      rw [coe_scalePoint] at hden_eq
      exact hden_eq
    rw [hden_eq', _root_.zpow_neg_one] at hslash
    have hη2 : ModularForm.eta ((δ.1 : ℂ) * ((γ.1 • τ : ℍ) : ℂ)) ^ 2 =
        etaSqChar (gamma0Conj γ hδdvd) * denom (mapGL ℝ γ.1) τ *
          ModularForm.eta ((δ.1 : ℂ) * (τ : ℂ)) ^ 2 := by
      have := congrArg (· * denom (mapGL ℝ γ.1) τ) hslash
      rw [mul_assoc, inv_mul_cancel₀ hden_ne, mul_one] at this
      rw [this]; ring
    rw [show (2 * m δ.1 : ℤ) = ((2 : ℕ) : ℤ) * m δ.1 by rfl, _root_.zpow_mul, zpow_natCast,
      hη2, mul_zpow, mul_zpow, ← zpow_natCast, ← _root_.zpow_mul]
    simp [Units.val_zpow_eq_zpow_val]
  change (∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * ((γ.1 • τ : ℍ) : ℂ)) ^ (2 * m δ)) *
      denom (mapGL ℝ γ.1) τ ^ (-k) = _
  rw [← Finset.prod_attach N.divisors, Finset.prod_congr rfl hfac, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  have hchi : (∏ δ ∈ N.divisors.attach,
      ((etaSqCharUnit (gamma0Conj γ (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1) : ℂˣ) : ℂ)) =
      (chiEven N m γ : ℂ) := by
    change _ = ((∏ δ ∈ N.divisors.attach,
      etaSqCharUnit (gamma0Conj γ (Nat.dvd_of_mem_divisors δ.2)) ^ (m δ.1) : ℂˣ) : ℂ)
    rw [show ∀ (u : ℂˣ), (u : ℂ) = Units.coeHom ℂ u from fun _ ↦ rfl, map_prod]
    rfl
  have hden_cancel : (∏ δ ∈ N.divisors.attach, denom (mapGL ℝ γ.1) τ ^ (m δ.1)) *
      denom (mapGL ℝ γ.1) τ ^ (-k) = 1 := by
    have hprod_z : ∀ (s : Finset {x // x ∈ N.divisors}),
        ∏ δ ∈ s, denom (mapGL ℝ γ.1) τ ^ (m δ.1) =
          denom (mapGL ℝ γ.1) τ ^ (∑ δ ∈ s, m δ.1) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hden_ne]
    rw [hprod_z, Finset.sum_attach N.divisors m, hk, ← zpow_add₀ hden_ne, add_neg_cancel, zpow_zero]
  rw [hchi, Finset.prod_attach N.divisors (fun d ↦ ModularForm.eta ((d : ℂ) * (τ : ℂ)) ^ (2 * m d))]
  calc (chiEven N m γ : ℂ) * (∏ δ ∈ N.divisors.attach, denom (mapGL ℝ γ.1) τ ^ m δ.1) *
          etaQuotient N (fun δ ↦ 2 * m δ) τ * denom (mapGL ℝ γ.1) τ ^ (-k)
      = (chiEven N m γ : ℂ) *
          ((∏ δ ∈ N.divisors.attach, denom (mapGL ℝ γ.1) τ ^ m δ.1) *
            denom (mapGL ℝ γ.1) τ ^ (-k)) *
          etaQuotient N (fun δ ↦ 2 * m δ) τ := by ring
    _ = (chiEven N m γ : ℂ) * etaQuotient N (fun δ ↦ 2 * m δ) τ := by rw [hden_cancel, mul_one]

theorem chiEven_eq_one_of_newman {N : ℕ} [NeZero N] {m : ℕ → ℤ}
    (hk_even : (2 : ℤ) ∣ ∑ δ ∈ N.divisors, m δ)
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * m δ)
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * m δ)
    (γ : CongruenceSubgroup.Gamma0 N) :
    chiEven N m γ = 1 := by
  apply Units.ext
  rw [Units.val_one]
  have hev : Even (∑ δ ∈ N.divisors, m δ) := even_iff_two_dvd.mpr hk_even
  have hslash1 := etaQuotient_even_slash_chiEven m rfl γ
  have hslash2 := etaQuotient_even_slash_gamma0 rfl hev h1 h2 γ
  have hI := congrFun (hslash1.symm.trans hslash2) UpperHalfPlane.I
  simp only [Pi.smul_apply, smul_eq_mul] at hI
  exact mul_right_cancel₀ (etaQuotient_ne_zero _ UpperHalfPlane.I) (by simpa [one_mul] using hI)

theorem chiEven_eq_of_newman {N : ℕ} [NeZero N] {m₁ m₂ : ℕ → ℤ}
    (hsum : (2 : ℤ) ∣ ∑ δ ∈ N.divisors, (m₁ δ - m₂ δ))
    (h1 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * (m₁ δ - m₂ δ))
    (h2 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * (m₁ δ - m₂ δ))
    (γ : CongruenceSubgroup.Gamma0 N) :
    chiEven N m₁ γ = chiEven N m₂ γ := by
  have hsub := chiEven_eq_one_of_newman hsum h1 h2 γ
  rw [chiEven_sub] at hsub
  exact eq_of_mul_inv_eq_one hsub

private lemma chiEven_point {N : ℕ} [NeZero N] {a : ℕ} (haN : a ∣ N) (e : ℤ)
    (γ : CongruenceSubgroup.Gamma0 N) :
    chiEven N (fun δ ↦ if δ = a then e else 0) γ =
      etaSqCharUnit (gamma0Conj γ haN) ^ e := by
  have ha_mem : a ∈ N.divisors := Nat.mem_divisors.mpr ⟨haN, NeZero.ne N⟩
  change ∏ δ ∈ N.divisors.attach,
      etaSqCharUnit (gamma0Conj γ (Nat.dvd_of_mem_divisors δ.2)) ^
        (if δ.1 = a then e else 0) = _
  rw [Finset.prod_eq_single ⟨a, ha_mem⟩]
  · simp
  · intro δ _ hne
    have hne' : δ.1 ≠ a := fun h ↦ hne (Subtype.ext h)
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_attach _ ⟨a, ha_mem⟩) hnot

private lemma chiEven_rr_shift {N a b : ℕ} [NeZero N] (haN : a ∣ N) (hbN : b ∣ N)
    (p : ℕ) (m : ℕ → ℤ) (γ : CongruenceSubgroup.Gamma0 N) :
    ((etaSqChar (gamma0Conj γ haN) ^ (-5 : ℤ) * etaSqChar (gamma0Conj γ hbN) ^ (-5 : ℤ)) ^ p) *
      (chiEven N m γ : ℂ) =
    (chiEven N (fun δ ↦ m δ - (if δ = a then 5 * (p : ℤ) else 0) -
        (if δ = b then 5 * (p : ℤ) else 0)) γ : ℂ) := by
  have hsplit : (fun δ ↦ m δ - (if δ = a then 5 * (p : ℤ) else 0) -
      (if δ = b then 5 * (p : ℤ) else 0)) =
      fun δ ↦ m δ + ((if δ = a then -(5 * (p : ℤ)) else 0) +
        (if δ = b then -(5 * (p : ℤ)) else 0)) := by
    ext δ; split_ifs <;> ring
  rw [hsplit, chiEven_add, chiEven_add, chiEven_point haN, chiEven_point hbN]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, coe_etaSqCharUnit]
  rw [mul_pow, ← zpow_natCast _ p, ← zpow_natCast _ p, ← _root_.zpow_mul, ← _root_.zpow_mul]
  have hneg : (-5 : ℤ) * (p : ℤ) = -(5 * (p : ℤ)) := by ring
  rw [hneg]; ring

theorem rrU_eta_slash_chiEven {N a b : ℕ} [NeZero N] (ha : 0 < a) (hb : 0 < b)
    (haN : a ∣ N) (hbN : b ∣ N) (p : ℕ)
    (hp : p = 0 ∨ ((b : ZMod 5) = -(a : ZMod 5) ∧ ((N / b : ℕ) : ZMod 5) = -((N / a : ℕ) : ZMod 5)))
    (m : ℕ → ℤ) {k : ℤ} (hk : ∑ δ ∈ N.divisors, m δ = k)
    (γ : CongruenceSubgroup.Gamma0 N) :
    ((fun τ ↦ rrU a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) ∣[k] γ.1 =
      (chiEven N (fun δ ↦ m δ - (if δ = a then 5 * (p : ℤ) else 0) -
          (if δ = b then 5 * (p : ℤ) else 0)) γ : ℂ) •
        ((fun τ ↦ rrU a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) := by
  rcases hp with rfl | ⟨hab1, hab2⟩
  · have hfun : (fun τ ↦ rrU a b ha hb τ ^ 0) * etaQuotient N (fun δ ↦ 2 * m δ) =
        etaQuotient N (fun δ ↦ 2 * m δ) := by ext τ; simp
    have hm : (fun δ ↦ m δ - (if δ = a then 5 * ((0 : ℕ) : ℤ) else 0) -
        (if δ = b then 5 * ((0 : ℕ) : ℤ) else 0)) = m := by ext δ; simp
    rw [hfun, hm]
    exact etaQuotient_even_slash_chiEven m hk γ
  · ext τ
    have hsplit : (((fun z ↦ rrU a b ha hb z ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) ∣[k] γ.1) τ =
        ((rrU a b ha hb ∣[(0 : ℤ)] γ.1) τ) ^ p * (etaQuotient N (fun δ ↦ 2 * m δ) ∣[k] γ.1) τ := by
      simp [SL_slash_apply, mul_assoc]
    rw [hsplit, rrU_slash_gamma0 ha hb haN hbN hab1 hab2 γ, etaQuotient_even_slash_chiEven m hk γ]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, mul_pow]
    rw [← chiEven_rr_shift haN hbN p m γ]; ring

theorem rrV_eta_slash_chiEven {N a b : ℕ} [NeZero N] (ha : 0 < a) (hb : 0 < b)
    (haN : a ∣ N) (hbN : b ∣ N) (p : ℕ)
    (hp : p = 0 ∨ ((a : ZMod 5) = (b : ZMod 5) ∧ ((N / a : ℕ) : ZMod 5) = ((N / b : ℕ) : ZMod 5)))
    (m : ℕ → ℤ) {k : ℤ} (hk : ∑ δ ∈ N.divisors, m δ = k)
    (γ : CongruenceSubgroup.Gamma0 N) :
    ((fun τ ↦ rrV a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) ∣[k] γ.1 =
      (chiEven N (fun δ ↦ m δ - (if δ = a then 5 * (p : ℤ) else 0) -
          (if δ = b then 5 * (p : ℤ) else 0)) γ : ℂ) •
        ((fun τ ↦ rrV a b ha hb τ ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) := by
  rcases hp with rfl | ⟨hab1, hab2⟩
  · have hfun : (fun τ ↦ rrV a b ha hb τ ^ 0) * etaQuotient N (fun δ ↦ 2 * m δ) =
        etaQuotient N (fun δ ↦ 2 * m δ) := by ext τ; simp
    have hm : (fun δ ↦ m δ - (if δ = a then 5 * ((0 : ℕ) : ℤ) else 0) -
        (if δ = b then 5 * ((0 : ℕ) : ℤ) else 0)) = m := by ext δ; simp
    rw [hfun, hm]
    exact etaQuotient_even_slash_chiEven m hk γ
  · ext τ
    have hsplit : (((fun z ↦ rrV a b ha hb z ^ p) * etaQuotient N (fun δ ↦ 2 * m δ)) ∣[k] γ.1) τ =
        ((rrV a b ha hb ∣[(0 : ℤ)] γ.1) τ) ^ p * (etaQuotient N (fun δ ↦ 2 * m δ) ∣[k] γ.1) τ := by
      simp [SL_slash_apply, mul_assoc]
    rw [hsplit, rrV_slash_gamma0 ha hb haN hbN hab1 hab2 γ, etaQuotient_even_slash_chiEven m hk γ]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, mul_pow]
    rw [← chiEven_rr_shift haN hbN p m γ]; ring

end CharacterBridge

/-! ### Section 2: Unified `SturmTerm` & Master `powerSeries_sum_eq_zero_of_rr_sturm` -/

section MasterSturm

/-- Whether a `SturmTerm` uses `U_{a,b}` (`G(q^a)G(q^b) + q^{(a+b)/5} H(q^a)H(q^b)`) or
`V_{a,b}` (`G(q^a)H(q^b) - q^{(a-b)/5} G(q^b)H(q^a)`). Pure `η`-quotients use `p = 0`. -/
inductive SturmKind
  | u
  | v
  deriving DecidableEq

/-- A single verified summand `coeff * (rrU/rrV a b)^p * etaQuotient N (2 * m)` of weight `k`
on `Γ₀(N)` transforming with the reference multiplier character `chiEven N m_ref`. -/
structure SturmTerm (N k : ℕ) [NeZero N] (m_ref : ℕ → ℤ) where
  kind : SturmKind
  coeff : ℤ
  a : ℕ
  b : ℕ
  ha : 0 < a
  hb : 0 < b
  haN : a ∣ N
  hbN : b ∣ N
  p : ℕ
  m : ℕ → ℤ
  v : ℕ
  hkind : match kind with
    | .u => 5 ∣ (a + b) ∧
        (p = 0 ∨ ((b : ZMod 5) = -(a : ZMod 5) ∧ ((N / b : ℕ) : ZMod 5) = -((N / a : ℕ) : ZMod 5)))
    | .v => (b ≤ a ∧ 5 ∣ (a - b)) ∧
        (p = 0 ∨ ((a : ZMod 5) = (b : ZMod 5) ∧ ((N / a : ℕ) : ZMod 5) = ((N / b : ℕ) : ZMod 5)))
  hk : ∑ δ ∈ N.divisors, m δ = (k : ℤ)
  hv : match kind with
    | .u => 5 * (∑ δ ∈ N.divisors, (δ : ℤ) * m δ) - (p : ℤ) * ((a + b : ℕ) : ℤ) = 60 * (v : ℤ)
    | .v => 5 * (∑ δ ∈ N.divisors, (δ : ℤ) * m δ) + (p : ℤ) * (11 * (b : ℤ) - (a : ℤ)) = 60 * (v : ℤ)
  hcusp : ∀ c ∈ N.divisors,
    2 * (p : ℤ) * (((Nat.gcd a c) ^ 2 * (N / a) + (Nat.gcd b c) ^ 2 * (N / b) : ℕ) : ℤ) ≤
      5 * etaCuspVal24N N (fun δ ↦ 2 * m δ) c
  hchar_even : (2 : ℤ) ∣ ∑ δ ∈ N.divisors,
    (m δ - (if δ = a then 5 * (p : ℤ) else 0) - (if δ = b then 5 * (p : ℤ) else 0) - m_ref δ)
  hchar_1 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) *
    (m δ - (if δ = a then 5 * (p : ℤ) else 0) - (if δ = b then 5 * (p : ℤ) else 0) - m_ref δ)
  hchar_2 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) *
    (m δ - (if δ = a then 5 * (p : ℤ) else 0) - (if δ = b then 5 * (p : ℤ) else 0) - m_ref δ)

/-- Analytic function on `ℍ` associated to a `SturmTerm`. -/
noncomputable def SturmTerm.analytic {N k : ℕ} [NeZero N] {m_ref : ℕ → ℤ}
    (t : SturmTerm N k m_ref) : ℍ → ℂ :=
  (t.coeff : ℂ) • match t.kind with
    | .u => (fun τ ↦ rrU t.a t.b t.ha t.hb τ ^ t.p) * etaQuotient N (fun δ ↦ 2 * t.m δ)
    | .v => (fun τ ↦ rrV t.a t.b t.ha t.hb τ ^ t.p) * etaQuotient N (fun δ ↦ 2 * t.m δ)

/-- Formal power series in `ℤ⟦X⟧` associated to a `SturmTerm`. -/
noncomputable def SturmTerm.formal {N k : ℕ} [NeZero N] {m_ref : ℕ → ℤ}
    (t : SturmTerm N k m_ref) : ℤ⟦X⟧ :=
  PowerSeries.C t.coeff * match t.kind with
    | .u => (X : ℤ⟦X⟧) ^ t.v * formalU t.a t.b t.ha.ne' t.hb.ne' ^ t.p *
        etaFormalProd ℤ N (fun δ ↦ 2 * t.m δ)
    | .v => (X : ℤ⟦X⟧) ^ t.v * formalV t.a t.b t.ha.ne' t.hb.ne' ^ t.p *
        etaFormalProd ℤ N (fun δ ↦ 2 * t.m δ)

private lemma SturmTerm.props {N k : ℕ} [NeZero N] {m_ref : ℕ → ℤ} (t : SturmTerm N k m_ref) :
    Periodic (t.analytic ∘ ofComplex) 1 ∧
    MDiff t.analytic ∧
    (∀ γ : SL(2, ℤ), IsBoundedAtImInfty (t.analytic ∣[(k : ℤ)] γ)) ∧
    (∀ γ : CongruenceSubgroup.Gamma0 N,
      t.analytic ∣[(k : ℤ)] γ.1 = (chiEven N m_ref γ : ℂ) • t.analytic) ∧
    qExpansion 1 t.analytic = PowerSeries.map (Int.castRingHom ℂ) t.formal := by
  rcases t with ⟨kind, coeff, a, b, ha, hb, haN, hbN, p, m, v,
    hkind, hk, hv, hcusp, hchar_even, hchar_1, hchar_2⟩
  have hchi_eq : ∀ γ : CongruenceSubgroup.Gamma0 N,
      chiEven N (fun δ ↦ m δ - (if δ = a then 5 * (p : ℤ) else 0) -
        (if δ = b then 5 * (p : ℤ) else 0)) γ = chiEven N m_ref γ :=
    fun γ ↦ chiEven_eq_of_newman hchar_even hchar_1 hchar_2 γ
  cases kind with
  | u =>
    dsimp only [SturmTerm.analytic, SturmTerm.formal] at *
    obtain ⟨hper, hhol, hbdd, hq⟩ := qExpansion_rrU_eta ha hb hkind.1 p m hv
    refine ⟨periodic_smul _ hper, hhol.const_smul _, fun γ ↦ ?_, fun γ ↦ ?_, ?_⟩
    · rw [SL_smul_slash]
      exact (isBoundedAtImInfty_rrU_eta_slash ha hb haN hbN p m hk hcusp γ).const_smul_left _
    · rw [SL_smul_slash, rrU_eta_slash_chiEven ha hb haN hbN p hkind.2 m hk γ,
        hchi_eq γ, smul_comm]
    · rw [qExpansion_smul_of_props _ hper hhol hbdd, hq]
      simp [map_mul]
  | v =>
    dsimp only [SturmTerm.analytic, SturmTerm.formal] at *
    obtain ⟨hper, hhol, hbdd, hq⟩ := qExpansion_rrV_eta ha hb hkind.1.1 hkind.1.2 p m hv
    refine ⟨periodic_smul _ hper, hhol.const_smul _, fun γ ↦ ?_, fun γ ↦ ?_, ?_⟩
    · rw [SL_smul_slash]
      exact (isBoundedAtImInfty_rrV_eta_slash ha hb haN hbN p m hk hcusp γ).const_smul_left _
    · rw [SL_smul_slash, rrV_eta_slash_chiEven ha hb haN hbN p hkind.2 m hk γ,
        hchi_eq γ, smul_comm]
    · rw [qExpansion_smul_of_props _ hper hhol hbdd, hq]
      simp [map_mul]

private lemma list_sum_props {N k : ℕ} [NeZero N] {m_ref : ℕ → ℤ}
    (ts : List (SturmTerm N k m_ref)) :
    let F : ℍ → ℂ := (ts.map SturmTerm.analytic).sum
    Periodic (F ∘ ofComplex) 1 ∧
    MDiff F ∧
    (∀ γ : SL(2, ℤ), IsBoundedAtImInfty (F ∣[(k : ℤ)] γ)) ∧
    (∀ γ : CongruenceSubgroup.Gamma0 N,
      F ∣[(k : ℤ)] γ.1 = (chiEven N m_ref γ : ℂ) • F) ∧
    qExpansion 1 F = PowerSeries.map (Int.castRingHom ℂ) (ts.map SturmTerm.formal).sum := by
  induction ts with
  | nil =>
    refine ⟨fun _ ↦ rfl, mdifferentiable_const, fun γ ↦ ?_, fun γ ↦ ?_, ?_⟩
    · change IsBoundedAtImInfty ((0 : ℍ → ℂ) ∣[(k : ℤ)] γ)
      rw [SlashAction.zero_slash]
      exact Filter.const_boundedAtFilter atImInfty (0 : ℂ)
    · change (0 : ℍ → ℂ) ∣[(k : ℤ)] γ.1 = (chiEven N m_ref γ : ℂ) • (0 : ℍ → ℂ)
      rw [SlashAction.zero_slash, smul_zero]
    · simp only [List.map_nil, List.sum_nil, map_zero, UpperHalfPlane.qExpansion_zero]
  | cons t ts ih =>
    obtain ⟨hpt, hht, hbt, hst, hqt⟩ := t.props
    obtain ⟨hps, hhs, hbs, hss, hqs⟩ := ih
    simp only [List.map_cons, List.sum_cons]
    have hbt1 : IsBoundedAtImInfty t.analytic := by simpa using hbt 1
    have hbs1 : IsBoundedAtImInfty (ts.map SturmTerm.analytic).sum := by simpa using hbs 1
    refine ⟨periodic_add hpt hps, hht.add hhs, fun γ ↦ ?_, fun γ ↦ ?_, ?_⟩
    · rw [SlashAction.add_slash]; exact (hbt γ).add (hbs γ)
    · rw [SlashAction.add_slash, hst γ, hss γ, smul_add]
    · rw [qExpansion_add_of_props hpt hht hbt1 hps hhs hbs1, hqt, hqs, map_add]

/-- **Master Rogers–Ramanujan / `η`-Quotient Sturm Theorem**:
Given a list `ts` of verified weight-`k` level-`N` `SturmTerm`s sharing a common reference character
`chiEven N m_ref` (with `12 ∣ ∑ δ * m_ref δ`), if the formal `ℤ⟦X⟧` sum `(ts.map SturmTerm.formal).sum`
vanishes through the sharp Sturm bound `⌊k * ψ(N) / 12⌋`, then the formal `ℤ⟦X⟧` sum is identically `0`! -/
theorem powerSeries_sum_eq_zero_of_rr_sturm {N k : ℕ} [NeZero N] {m_ref : ℕ → ℤ}
    (hm_ref : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * m_ref δ)
    (ts : List (SturmTerm N k m_ref))
    (hcoeff : ∀ i ≤ (k * dedekindPsi N) / 12, (ts.map SturmTerm.formal).sum.coeff i = 0) :
    (ts.map SturmTerm.formal).sum = 0 := by
  obtain ⟨_, hhol, hbdd, hslash, hq⟩ := list_sum_props ts
  have hF0 : (ts.map SturmTerm.analytic).sum = 0 := by
    refine eq_zero_of_gamma0_char_sturm (N := N) (k := k) (d := 12) (by decide)
      (χ := chiEven N m_ref) (chiEven_pow_twelve N m_ref) (chiEven_T hm_ref)
      hhol hslash hbdd fun i hi ↦ ?_
    rw [hq, PowerSeries.coeff_map, hcoeff i hi, map_zero]
  have hq0 : qExpansion 1 ((ts.map SturmTerm.analytic).sum) = 0 := by
    rw [hF0, UpperHalfPlane.qExpansion_zero]
  rw [hq] at hq0
  exact powerSeries_eq_of_map_intCast_complex (by simpa using hq0)

/-- Computable truncated `q`-expansion of a `SturmTerm` up to degree `< M`. -/
def SturmTerm.trunc {N k : ℕ} [NeZero N] {m_ref : ℕ → ℤ} (M : ℕ) (ds : List ℕ)
    (t : SturmTerm N k m_ref) : List ℤ :=
  tScale M t.coeff (tMul M (tShift M t.v (tPow M (match t.kind with
    | .u => tFormalU M t.a t.b
    | .v => tFormalV M t.a t.b) t.p)) (tEtaList M ds (fun δ ↦ 2 * t.m δ)))

theorem SturmTerm.agrees_trunc {N k : ℕ} [NeZero N] {m_ref : ℕ → ℤ} {M : ℕ} (hM : M ≤ 65)
    {ds : List ℕ} (hnd : ds.Nodup) (hds : ds.toFinset = N.divisors)
    (t : SturmTerm N k m_ref) :
    Agrees M (t.trunc M ds) t.formal := by
  rcases t with ⟨kind, coeff, a, b, ha, hb, haN, hbN, p, m, v,
    hkind, hk, hv, hcusp, hchar_even, hchar_1, hchar_2⟩
  cases kind with
  | u =>
    exact agrees_scale (agrees_mul (agrees_shift (agrees_pow (agrees_tFormalU hM ha.ne' hb.ne') p))
      (agrees_tEtaList hM hnd hds _))
  | v =>
    exact agrees_scale (agrees_mul (agrees_shift (agrees_pow (agrees_tFormalV hM ha.ne' hb.ne') p))
      (agrees_tEtaList hM hnd hds _))

/-- Computable truncated sum of a list of `SturmTerm`s up to degree `< M`. -/
def sturmListTrunc {N k : ℕ} [NeZero N] {m_ref : ℕ → ℤ} (M : ℕ) (ds : List ℕ) :
    List (SturmTerm N k m_ref) → List ℤ
  | [] => tZero M
  | t :: ts => tAdd M (t.trunc M ds) (sturmListTrunc M ds ts)

theorem agrees_sturmListTrunc {N k : ℕ} [NeZero N] {m_ref : ℕ → ℤ} {M : ℕ} (hM : M ≤ 65)
    {ds : List ℕ} (hnd : ds.Nodup) (hds : ds.toFinset = N.divisors)
    (ts : List (SturmTerm N k m_ref)) :
    Agrees M (sturmListTrunc M ds ts) (ts.map SturmTerm.formal).sum := by
  induction ts with
  | nil => simpa [sturmListTrunc] using agrees_zero M
  | cons t ts ih =>
    simpa [sturmListTrunc] using agrees_add (t.agrees_trunc hM hnd hds) ih

/-- Kernel-decidable Sturm wrapper: checks vanishing up to `M - 1 ≥ ⌊k * ψ(N) / 12⌋` via `List ℤ`. -/
theorem powerSeries_sum_eq_zero_of_rr_sturm_trunc {N k : ℕ} [NeZero N] {m_ref : ℕ → ℤ}
    (hm_ref : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * m_ref δ)
    {M : ℕ} (hM65 : M ≤ 65) (hMB : (k * dedekindPsi N) / 12 < M)
    {ds : List ℕ} (hnd : ds.Nodup) (hds : ds.toFinset = N.divisors)
    (ts : List (SturmTerm N k m_ref))
    (hzero : sturmListTrunc M ds ts = tZero M) :
    (ts.map SturmTerm.formal).sum = 0 := by
  refine powerSeries_sum_eq_zero_of_rr_sturm hm_ref ts fun i hi ↦ ?_
  have h := agrees_sturmListTrunc hM65 hnd hds ts
  rw [hzero] at h
  have hiM : i < M := lt_of_le_of_lt hi hMB
  have h1 := h i hiM
  have h2 := agrees_zero M i hiM
  rw [← h1, h2, map_zero]

end MasterSturm

/-! ### Section 3: Formal `η`/`χ` Translation & Domain Sign-Disambiguation Helpers -/

section AlgebraHelpers

/-- Clearing denominators of `etaFormalProd R N r` by multiplying by `∏_{δ ∣ N} f(-q^δ)^{e δ}`. -/
theorem etaFormalProd_mul_prod_eulerProdPow (R : Type*) [CommRing R] {N : ℕ} [NeZero N]
    (r : ℕ → ℤ) (e : ℕ → ℕ) (hnn : ∀ δ ∈ N.divisors, 0 ≤ r δ + (e δ : ℤ)) :
    etaFormalProd R N r * (∏ δ ∈ N.divisors, eulerProdPow R δ ^ e δ) =
      ∏ δ ∈ N.divisors, eulerProdPow R δ ^ (r δ + (e δ : ℤ)).toNat := by
  rw [etaFormalProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  have hδne : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
  rw [dite_eq_right hδne]
  have h1 : ((eulerProdUnit R hδne ^ (r δ) : (R⟦X⟧)ˣ) : R⟦X⟧) * eulerProdPow R δ ^ e δ =
      ((eulerProdUnit R hδne ^ (r δ) * eulerProdUnit R hδne ^ ((e δ : ℤ)) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]
  have h2 : r δ + (e δ : ℤ) = (((r δ + (e δ : ℤ)).toNat : ℕ) : ℤ) :=
    (Int.toNat_of_nonneg (hnn δ hδ)).symm
  conv_lhs =>
    rw [h1, ← _root_.zpow_add, h2, zpow_natCast, Units.val_pow_eq_pow_val, coe_eulerProdUnit]

/-- Expanded `χ(-q^d) * f(-q^{2d}) = f(-q^d)` for every `d ≠ 0`. -/
theorem negSubst_ramanujanChi_expand_mul (R : Type*) [CommRing R] {d : ℕ} (hd : d ≠ 0) :
    (negSubst R (ramanujanChi R)).expand d hd * eulerProdPow R (2 * d) = eulerProdPow R d := by
  have h := congrArg (PowerSeries.expand d hd) (negSubst_ramanujanChi_mul_eulerProdPow_two R)
  rw [map_mul, expand_eulerProdPow R (by decide) hd, ← eulerProdPow_eq_expand R hd] at h
  exact h

/-- Expanded `χ(q^d) * f(-q^d) * f(-q^{4d}) = f(-q^{2d})²` for every `d ≠ 0`. -/
theorem ramanujanChi_expand_mul (R : Type*) [CommRing R] {d : ℕ} (hd : d ≠ 0) :
    (ramanujanChi R).expand d hd * eulerProdPow R d * eulerProdPow R (4 * d) =
      eulerProdPow R (2 * d) ^ 2 := by
  have h := congrArg (PowerSeries.expand d hd)
    (ramanujanChi_mul_eulerProd_mul_eulerProdPow_four R)
  rw [map_mul, map_mul, map_pow, ← eulerProdPow_eq_expand R hd,
    expand_eulerProdPow R (by decide) hd, expand_eulerProdPow R (by decide) hd] at h
  exact h

/-- `PowerSeries.map` of `formalU` to any `[CommRing R]`. -/
theorem map_formalU (R : Type*) [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    PowerSeries.map (Int.castRingHom R) (formalU a b ha hb) =
      (rogersG R).expand a ha * (rogersG R).expand b hb +
        (X : R⟦X⟧) ^ ((a + b) / 5) * ((rogersH R).expand a ha * (rogersH R).expand b hb) := by
  simp [formalU, map_add, map_mul, map_pow, map_rogersG, map_rogersH]

/-- `PowerSeries.map` of `formalV` to any `[CommRing R]`. -/
theorem map_formalV (R : Type*) [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    PowerSeries.map (Int.castRingHom R) (formalV a b ha hb) =
      (rogersG R).expand a ha * (rogersH R).expand b hb -
        (X : R⟦X⟧) ^ ((a - b) / 5) * ((rogersG R).expand b hb * (rogersH R).expand a ha) := by
  simp [formalV, map_sub, map_mul, map_pow, map_rogersG, map_rogersH]

/-- Sign disambiguation in the integral domain `ℤ⟦X⟧`: `A² = B²` and `coeff 0 A = coeff 0 B ≠ 0`
implies `A = B`. -/
theorem eq_of_sq_eq_of_coeff_zero {A B : ℤ⟦X⟧} (hsq : A ^ 2 = B ^ 2)
    (h0 : A.coeff 0 = B.coeff 0) (hne : A.coeff 0 ≠ 0) : A = B := by
  have hfac : (A - B) * (A + B) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have h0' := congrArg (PowerSeries.coeff 0) hadd
    simp only [map_add, map_zero] at h0'
    omega

/-- Nonvanishing witness in `ℤ⟦X⟧` from a single nonzero coefficient. -/
theorem ne_zero_of_coeff_ne_zero {F : ℤ⟦X⟧} {n : ℕ} (hn : F.coeff n ≠ 0) : F ≠ 0 := by
  intro h0; rw [h0, map_zero] at hn; exact hn rfl

/-- Quartic factor cancellation in the integral domain `ℤ⟦X⟧`. -/
theorem eq_zero_of_four_factors_eq_zero {P Q R S : ℤ⟦X⟧}
    (h : P * Q * R * S = 0) (hQ : Q ≠ 0) (hR : R ≠ 0) (hS : S ≠ 0) : P = 0 := by
  rcases mul_eq_zero.mp h with hPQR | hS0
  · rcases mul_eq_zero.mp hPQR with hPQ | hR0
    · rcases mul_eq_zero.mp hPQ with hP0 | hQ0
      · exact hP0
      · exact absurd hQ0 hQ
    · exact absurd hR0 hR
  · exact absurd hS0 hS

end AlgebraHelpers

end LostNotebook.FortyIdentities.SturmP236
