/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.OrderAtInfty

/-!
# General `Γ₀(N)` Sturm-Bound, Index, and Level-Raising Engine

This module provides a completely general Sturm-bound engine for arithmetic subgroups of
`SL(2, ℤ)`—and in particular for `CongruenceSubgroup.Gamma0 N` for every `N ≥ 1`—atop
Mathlib's `ModularForm.norm`, `UpperHalfPlane.orderAtInfty`, and
`ModularForm.sturm_bound_levelOne_nat` (zero Riemann–Roch required).

## Main definitions
* `LostNotebook.Core.ModularSturm.dedekindPsi N`: Dedekind psi function
  `ψ(N) = ∏_{p ∣ N} p^{v_p(N) - 1} (p + 1)`.
* `LostNotebook.Core.ModularSturm.restrictGamma0`: restricts a `ModularForm (Gamma0 M) k` to
  `ModularForm (Gamma0 N) k` when `M ∣ N`.
* `LostNotebook.Core.ModularSturm.restrictFromSL2`: restricts a level-1 modular form to `Γ₀(N)`.
* `LostNotebook.Core.ModularSturm.scaleLevel`: level-raising operator `(scaleLevel d f)(τ) = f(dτ)`
  sending `ModularForm (Gamma0 M) k` to `ModularForm (Gamma0 (d * M)) k`.
* `LostNotebook.Core.ModularSturm.scaleLevelSL2`: level-raising from `𝒮ℒ` to `Γ₀(d)`.

## Main results
* `index_gamma0`: `(CongruenceSubgroup.Gamma0 N).index = dedekindPsi N` for every `N ≠ 0`.
* `eq_zero_of_subgroup_sturm`: general Sturm bound for any finite-index subgroup `Γ ≤ SL(2, ℤ)`
  containing `T`.
* `eq_zero_of_gamma0_sturm`: **Master `Γ₀(N)` Sturm-Bound Theorem** for `ModularForm (Gamma0 N) k`
  with sharp bound `⌊k * ψ(N) / 12⌋`.
* `eq_zero_of_gamma0_char_sturm`: **Nebentypus Character `Γ₀(N)` Sturm-Bound Theorem** for forms
  transforming with any finite-order character `χ : Γ₀(N) →* ℂˣ` (`χ(T) = 1`), preserving the
  exact same sharp bound `⌊k * ψ(N) / 12⌋`.
* `qExpansion_scaleLevel`: `qExpansion 1 (scaleLevel d f) = (qExpansion 1 f).expand d`.
* `powerSeries_eq_of_gamma0_sturm` / `powerSeries_eq_ring_of_gamma0_sturm`: lifts formal
  `ℤ⟦X⟧` identities to `ℂ`, closes them via `Γ₀(N)` Sturm bound, and transfers to any `[CommRing R]`.
-/

@[expose] public section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup ModularForm PowerSeries
open UpperHalfPlane hiding I
open scoped CongruenceSubgroup MatrixGroups Manifold Pointwise Real Topology

namespace LostNotebook.Core.ModularSturm

/-! ### Section 1: Dedekind `ψ` Function and Multiplicative Evaluation Rules -/

section DedekindPsi

/-- The Dedekind psi function `ψ(N) = N ∏_{p ∣ N} (1 + 1/p) = ∏_{p ∣ N} p^{v_p(N) - 1} (p + 1)`
for `N ≠ 0`, and `0` for `N = 0`. -/
noncomputable def dedekindPsi (N : ℕ) : ℕ :=
  if N = 0 then 0
  else ∏ p ∈ N.primeFactors, p ^ (N.factorization p - 1) * (p + 1)

@[simp]
theorem dedekindPsi_zero : dedekindPsi 0 = 0 := by simp [dedekindPsi]

@[simp]
theorem dedekindPsi_one : dedekindPsi 1 = 1 := by simp [dedekindPsi]

theorem dedekindPsi_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    dedekindPsi N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p - 1) * (p + 1) := by
  simp [dedekindPsi, hN]

theorem dedekindPsi_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    dedekindPsi (p ^ e) = p ^ (e - 1) * (p + 1) := by
  have hne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  rw [dedekindPsi_eq_prod_primeFactors hne,
    Nat.primeFactors_pow p (by omega : e ≠ 0), hp.primeFactors, Finset.prod_singleton,
    Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]

theorem dedekindPsi_prime {p : ℕ} (hp : p.Prime) : dedekindPsi p = p + 1 := by
  simpa using dedekindPsi_prime_pow hp le_rfl

theorem dedekindPsi_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    dedekindPsi (m * n) = dedekindPsi m * dedekindPsi n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [dedekindPsi_eq_prod_primeFactors (mul_ne_zero hm hn),
    dedekindPsi_eq_prod_primeFactors hm, dedekindPsi_eq_prod_primeFactors hn,
    Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors]
  have hfac {b p : ℕ} (h : p ∉ b.primeFactors) : b.factorization p = 0 := by
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  congr 1 <;> refine Finset.prod_congr rfl fun p hp ↦ ?_
  · rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
      hfac (Finset.disjoint_left.mp hcop.disjoint_primeFactors hp), add_zero]
  · rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
      hfac (Finset.disjoint_right.mp hcop.disjoint_primeFactors hp), zero_add]

theorem dedekindPsi_pos {N : ℕ} (hN : N ≠ 0) : 0 < dedekindPsi N := by
  rw [dedekindPsi_eq_prod_primeFactors hN]
  exact Finset.prod_pos fun p hp ↦ by have := (Nat.prime_of_mem_primeFactors hp).pos; positivity

/-- Concrete evaluations of `dedekindPsi` for common prime and composite levels. -/
theorem dedekindPsi_two : dedekindPsi 2 = 3 := dedekindPsi_prime (by decide)
theorem dedekindPsi_three : dedekindPsi 3 = 4 := dedekindPsi_prime (by decide)
theorem dedekindPsi_four : dedekindPsi 4 = 6 := by
  simpa using dedekindPsi_prime_pow (p := 2) (e := 2) (by decide) (by decide)
theorem dedekindPsi_five : dedekindPsi 5 = 6 := dedekindPsi_prime (by decide)
theorem dedekindPsi_six : dedekindPsi 6 = 12 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_two, dedekindPsi_three]
theorem dedekindPsi_seven : dedekindPsi 7 = 8 := dedekindPsi_prime (by decide)
theorem dedekindPsi_eight : dedekindPsi 8 = 12 := by
  simpa using dedekindPsi_prime_pow (p := 2) (e := 3) (by decide) (by decide)
theorem dedekindPsi_nine : dedekindPsi 9 = 12 := by
  simpa using dedekindPsi_prime_pow (p := 3) (e := 2) (by decide) (by decide)
theorem dedekindPsi_ten : dedekindPsi 10 = 18 := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_two, dedekindPsi_five]
theorem dedekindPsi_eleven : dedekindPsi 11 = 12 := dedekindPsi_prime (by decide)
theorem dedekindPsi_twelve : dedekindPsi 12 = 24 := by
  rw [show (12 : ℕ) = 4 * 3 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_four, dedekindPsi_three]
theorem dedekindPsi_thirteen : dedekindPsi 13 = 14 := dedekindPsi_prime (by decide)
theorem dedekindPsi_fourteen : dedekindPsi 14 = 24 := by
  rw [show (14 : ℕ) = 2 * 7 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_two, dedekindPsi_seven]
theorem dedekindPsi_fifteen : dedekindPsi 15 = 24 := by
  rw [show (15 : ℕ) = 3 * 5 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_three, dedekindPsi_five]
theorem dedekindPsi_twentyOne : dedekindPsi 21 = 32 := by
  rw [show (21 : ℕ) = 3 * 7 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_three, dedekindPsi_seven]
theorem dedekindPsi_twentyFive : dedekindPsi 25 = 30 := by
  simpa using dedekindPsi_prime_pow (p := 5) (e := 2) (by decide) (by decide)
theorem dedekindPsi_twentySix : dedekindPsi 26 = 42 := by
  rw [show (26 : ℕ) = 2 * 13 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_two, dedekindPsi_thirteen]
theorem dedekindPsi_thirtyOne : dedekindPsi 31 = 32 := dedekindPsi_prime (by decide)
theorem dedekindPsi_thirtyFour : dedekindPsi 34 = 54 := by
  rw [show (34 : ℕ) = 2 * 17 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_two, dedekindPsi_prime (by decide)]
theorem dedekindPsi_thirtyFive : dedekindPsi 35 = 48 := by
  rw [show (35 : ℕ) = 5 * 7 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_five, dedekindPsi_seven]
theorem dedekindPsi_thirtySix : dedekindPsi 36 = 72 := by
  rw [show (36 : ℕ) = 4 * 9 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_four, dedekindPsi_nine]
theorem dedekindPsi_fortyFour : dedekindPsi 44 = 72 := by
  rw [show (44 : ℕ) = 4 * 11 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_four, dedekindPsi_eleven]
theorem dedekindPsi_fortySix : dedekindPsi 46 = 72 := by
  rw [show (46 : ℕ) = 2 * 23 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_two, dedekindPsi_prime (by decide)]
theorem dedekindPsi_fiftyFour : dedekindPsi 54 = 108 := by
  rw [show (54 : ℕ) = 2 * 3 ^ 3 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_two, dedekindPsi_prime_pow (by decide) (by decide)]
  norm_num
theorem dedekindPsi_sixtySix : dedekindPsi 66 = 144 := by
  rw [show (66 : ℕ) = 6 * 11 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_six, dedekindPsi_eleven]
theorem dedekindPsi_ninetyFour : dedekindPsi 94 = 144 := by
  rw [show (94 : ℕ) = 2 * 47 by rfl, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_two, dedekindPsi_prime (by decide)]

end DedekindPsi

/-! ### Section 2: Projective Line `ℙ¹(ℤ/Nℤ)` and Exact Index `[SL(2, ℤ) : Γ₀(N)] = ψ(N)` -/

section Gamma0Index

/-- Primitive pairs `(x, y) ∈ (ZMod N)²` (i.e., generating the unit ideal of `ZMod N`). -/
private abbrev PrimPair (N : ℕ) : Type :=
  { p : ZMod N × ZMod N // ∃ u v : ZMod N, u * p.1 + v * p.2 = 1 }

private instance instMulActionUnitsPrimPair (N : ℕ) : MulAction (ZMod N)ˣ (PrimPair N) where
  smul u p :=
    ⟨((u : ZMod N) * p.1.1, (u : ZMod N) * p.1.2), by
      obtain ⟨r, s, hrs⟩ := p.2
      exact ⟨r * (u⁻¹ : (ZMod N)ˣ), s * (u⁻¹ : (ZMod N)ˣ), by
        rw [show r * ↑u⁻¹ * (↑u * p.1.1) + s * ↑u⁻¹ * (↑u * p.1.2) =
            r * ((↑u⁻¹ : ZMod N) * ↑u) * p.1.1 + s * ((↑u⁻¹ : ZMod N) * ↑u) * p.1.2 by ring]
        simp [hrs]⟩⟩
  one_smul _ := Subtype.ext (Prod.ext (one_mul _) (one_mul _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))

/-- The projective line `ℙ¹(ℤ/Nℤ) = (ZMod N)ˣ \ PrimPair N`. -/
private abbrev P1 (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient (ZMod N)ˣ (PrimPair N)

private lemma P1_mk_eq_iff {N : ℕ} {p q : PrimPair N} :
    (Quotient.mk (MulAction.orbitRel (ZMod N)ˣ (PrimPair N)) p : P1 N) =
      Quotient.mk (MulAction.orbitRel (ZMod N)ˣ (PrimPair N)) q ↔
      ∃ u : (ZMod N)ˣ, (u : ZMod N) * q.1.1 = p.1.1 ∧ (u : ZMod N) * q.1.2 = p.1.2 := by
  rw [Quotient.eq'']
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, congrArg (·.1.1) hu, congrArg (·.1.2) hu⟩,
    fun ⟨u, h1, h2⟩ ↦ ⟨u, Subtype.ext (Prod.ext h1 h2)⟩⟩

private lemma primPair_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {x y : R}
    (h : ∃ u v, u * x + v * y = 1) : ∃ u v, u * f x + v * f y = 1 :=
  let ⟨u, v, huv⟩ := h; ⟨f u, f v, by simpa [map_add, map_mul, map_one] using congrArg f huv⟩

/-- Chinese Remainder Theorem decomposition `ℙ¹(ℤ/mnℤ) ≃ ℙ¹(ℤ/mℤ) × ℙ¹(ℤ/nℤ)` for coprime `m, n`. -/
private noncomputable def P1_equiv_prod {m n : ℕ} (hcop : m.Coprime n) :
    P1 (m * n) ≃ P1 m × P1 n := by
  let e := ZMod.chineseRemainder hcop
  let f1 : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp e.toRingHom
  let f2 : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp e.toRingHom
  let toF : P1 (m * n) → P1 m × P1 n :=
    Quotient.lift
      (fun p ↦ (Quotient.mk _ ⟨(f1 p.1.1, f1 p.1.2), primPair_map f1 p.2⟩,
        Quotient.mk _ ⟨(f2 p.1.1, f2 p.1.2), primPair_map f2 p.2⟩))
      (fun p q ⟨u, hu⟩ ↦ by
        have h1 : (u : ZMod (m * n)) * q.1.1 = p.1.1 := congrArg (·.1.1) hu
        have h2 : (u : ZMod (m * n)) * q.1.2 = p.1.2 := congrArg (·.1.2) hu
        apply Prod.ext <;> rw [P1_mk_eq_iff]
        · exact ⟨Units.map f1.toMonoidHom u,
            by simpa [map_mul] using congrArg f1 h1, by simpa [map_mul] using congrArg f1 h2⟩
        · exact ⟨Units.map f2.toMonoidHom u,
            by simpa [map_mul] using congrArg f2 h1, by simpa [map_mul] using congrArg f2 h2⟩)
  let invF : P1 m × P1 n → P1 (m * n) := fun xy ↦
    Quotient.liftOn₂ xy.1 xy.2
      (fun pm pn ↦ Quotient.mk _
        ⟨(e.symm (pm.1.1, pn.1.1), e.symm (pm.1.2, pn.1.2)), by
          obtain ⟨um, vm, hm⟩ := pm.2; obtain ⟨un, vn, hn⟩ := pn.2
          exact ⟨e.symm (um, un), e.symm (vm, vn),
            e.injective (by simp [map_add, map_mul, map_one, hm, hn])⟩⟩)
      (fun _ _ _ _ ⟨um, hum⟩ ⟨un, hun⟩ ↦ by
        rw [P1_mk_eq_iff]
        refine ⟨⟨e.symm (um, un), e.symm (↑um⁻¹, ↑un⁻¹),
            e.injective (by simp [map_mul, map_one]),
            e.injective (by simp [map_mul, map_one])⟩, ?_, ?_⟩
        · apply e.injective; simp only [map_mul, RingEquiv.apply_symm_apply, Prod.mk_mul_mk]
          exact Prod.ext (congrArg (·.1.1) hum) (congrArg (·.1.1) hun)
        · apply e.injective; simp only [map_mul, RingEquiv.apply_symm_apply, Prod.mk_mul_mk]
          exact Prod.ext (congrArg (·.1.2) hum) (congrArg (·.1.2) hun))
  refine ⟨toF, invF, fun x ↦ Quotient.inductionOn x fun p ↦ ?_,
    fun ⟨xm, xn⟩ ↦ Quotient.inductionOn₂ xm xn fun pm pn ↦ ?_⟩
  · change Quotient.mk _ _ = Quotient.mk _ _
    exact congrArg (Quotient.mk _) (Subtype.ext (by ext <;> simp [f1, f2]))
  · apply Prod.ext <;>
      (change Quotient.mk _ _ = Quotient.mk _ _;
       exact congrArg (Quotient.mk _) (Subtype.ext (by ext <;> simp [f1, f2])))

private lemma isUnit_zmod_prime_pow_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (x : ZMod (p ^ e)) :
    IsUnit x ↔ ¬ (p ∣ x.val) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
    hp.coprime_iff_not_dvd]

/-- Explicit cardinality `|ℙ¹(ℤ/p^eℤ)| = p^{e-1}(p + 1)` for a prime power `p^e` (`e ≥ 1`). -/
private lemma card_P1_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Nat.card (P1 (p ^ e)) = p ^ (e - 1) * (p + 1) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero (e - 1) hp.ne_zero⟩
  have hpe : p ^ e = p * p ^ (e - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  let S := ZMod (p ^ e) ⊕ ZMod (p ^ (e - 1))
  let toP1 : S → P1 (p ^ e) := fun
    | Sum.inl y => Quotient.mk _ ⟨(1, y), ⟨1, 0, by simp⟩⟩
    | Sum.inr z => Quotient.mk _ ⟨(((p * z.val : ℕ) : ZMod (p ^ e)), 1), ⟨0, 1, by simp⟩⟩
  have hnu : ∀ z : ZMod (p ^ (e - 1)), ¬ IsUnit (((p * z.val : ℕ) : ZMod (p ^ e))) := fun z hu ↦ by
    have hndvd := (isUnit_zmod_prime_pow_iff hp he _).mp hu
    rw [ZMod.val_natCast] at hndvd
    exact hndvd ((Nat.dvd_mod_iff (hpe ▸ dvd_mul_right p _)).mpr (dvd_mul_right p _))
  have hbij : Function.Bijective toP1 := by
    refine ⟨?_, fun q ↦ Quotient.inductionOn q fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
    · rintro (y₁ | z₁) (y₂ | z₂) h <;> dsimp only [toP1] at h <;> rw [P1_mk_eq_iff] at h <;>
        obtain ⟨u, hu1, hu2⟩ := h
      · simp only [mul_one] at hu1; rw [hu1, one_mul] at hu2; exact congrArg Sum.inl hu2.symm
      · exact absurd (IsUnit.mul_iff.mp (by rw [hu1]; exact isUnit_one :
          IsUnit ((u : ZMod (p ^ e)) * ((p * z₂.val : ℕ) : ZMod (p ^ e))))).2 (hnu z₂)
      · simp only [mul_one] at hu1; exact absurd (hu1 ▸ u.isUnit) (hnu z₁)
      · simp only [mul_one] at hu2; rw [hu2, one_mul] at hu1
        have hlt (z : ZMod (p ^ (e - 1))) : p * z.val < p ^ e :=
          hpe ▸ Nat.mul_lt_mul_of_pos_left z.val_lt hp.pos
        have hval := congrArg ZMod.val hu1
        rw [ZMod.val_natCast_of_lt (hlt z₂), ZMod.val_natCast_of_lt (hlt z₁)] at hval
        exact congrArg Sum.inr (ZMod.val_injective _ ((Nat.mul_right_inj hp.ne_zero).mp hval.symm))
    · by_cases hx : IsUnit x
      · obtain ⟨u, rfl⟩ := hx
        exact ⟨Sum.inl ((u⁻¹ : (ZMod (p ^ e))ˣ) * y), P1_mk_eq_iff.mpr ⟨u⁻¹, by simp, by simp⟩⟩
      · have hy : IsUnit y := by
          by_contra hny
          obtain ⟨r, s, hrs⟩ := hxy
          have : Fact p.Prime := ⟨hp⟩
          have hc (w : ZMod (p ^ e)) (hw : ¬ IsUnit w) :
              ZMod.castHom (hpe ▸ dvd_mul_right p _) (ZMod p) w = 0 := by
            rw [← ZMod.natCast_zmod_val w, map_natCast, ZMod.natCast_eq_zero_iff]
            exact not_not.mp ((isUnit_zmod_prime_pow_iff hp he w).not.mp hw)
          have h0 := congrArg (ZMod.castHom (hpe ▸ dvd_mul_right p _) (ZMod p)) hrs
          simp only [map_add, map_mul, map_one, hc x hx, hc y hny, mul_zero, add_zero] at h0
          exact zero_ne_one h0
        obtain ⟨v, rfl⟩ := hy
        obtain ⟨k, hk⟩ := not_not.mp ((isUnit_zmod_prime_pow_iff hp he
          ((v⁻¹ : (ZMod (p ^ e))ˣ) * x)).not.mp fun h ↦ hx (IsUnit.mul_iff.mp h).2)
        have hklt : k < p ^ (e - 1) := by
          have hlt := (((v⁻¹ : (ZMod (p ^ e))ˣ) * x)).val_lt
          rw [hk, hpe] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
        refine ⟨Sum.inr (k : ZMod (p ^ (e - 1))), P1_mk_eq_iff.mpr ⟨v⁻¹, ?_, by simp⟩⟩
        dsimp only
        rw [ZMod.val_natCast_of_lt hklt, ← hk, ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective toP1 hbij)]
  simp only [S, Nat.card_eq_fintype_card, Fintype.card_sum, ZMod.card]
  rw [hpe]; ring

private lemma card_P1_one : Nat.card (P1 1) = 1 := by
  have : Subsingleton (PrimPair 1) := ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  have : Nonempty (PrimPair 1) := ⟨⟨(0, 0), ⟨0, 0, Subsingleton.elim _ _⟩⟩⟩
  let _ : Unique (P1 1) :=
    { default := Quotient.mk _ (Classical.arbitrary _)
      uniq := fun q ↦ Quotient.inductionOn q fun _ ↦ congrArg (Quotient.mk _) (Subsingleton.elim _ _) }
  exact Nat.card_unique

private lemma card_P1_eq_dedekindPsi (N : ℕ) [NeZero N] : Nat.card (P1 N) = dedekindPsi N := by
  have hN : N ≠ 0 := NeZero.ne N
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hN
  | one => simpa using card_P1_one
  | prime_pow p e hp he => rw [card_P1_prime_pow hp he, dedekindPsi_prime_pow hp he]
  | coprime a b ha hb hcop iha ihb =>
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    rw [Nat.card_congr (P1_equiv_prod hcop), Nat.card_prod, iha (by omega), ihb (by omega),
      dedekindPsi_mul_of_coprime hcop]

/-- Strong approximation for primitive pairs: any primitive pair `(x, y) mod N` lifts to
coprime integers `(a, c)` with `a ≡ x`, `c ≡ y (mod N)`. -/
private lemma exists_coprime_lift_of_primPair {N : ℕ} [NeZero N] (p : PrimPair N) :
    ∃ a c : ℤ, (a : ZMod N) = p.1.1 ∧ (c : ZMod N) = p.1.2 ∧ IsCoprime a c := by
  let a0 : ℤ := (p.1.1.val : ℤ)
  let c0 : ℤ := (p.1.2.val : ℤ)
  let a : ℤ := if a0 = 0 then (N : ℤ) else a0
  have ha_mod : (a : ZMod N) = p.1.1 := by
    dsimp only [a, a0]
    split_ifs with h
    · rw [Int.cast_natCast, ZMod.natCast_self, ← ZMod.natCast_zmod_val p.1.1,
        Int.ofNat_eq_zero.mp h, Nat.cast_zero]
    · simp
  have ha_ne : a ≠ 0 := by
    dsimp only [a]; split_ifs with h; exacts [Nat.cast_ne_zero.mpr (NeZero.ne N), h]
  let badPrimes : Finset ℕ :=
    a.natAbs.primeFactors.filter fun q ↦ ¬ ((q : ℤ) ∣ c0) ∧ ¬ (q ∣ N)
  let m : ℕ := ∏ q ∈ badPrimes, q
  let c : ℤ := c0 + (m : ℤ) * (N : ℤ)
  refine ⟨a, c, ha_mod, by simp [c, c0], ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hqa_nat : q ∣ a.natAbs := hq_dvd.trans (Nat.gcd_dvd_left _ _)
  have hqa : (q : ℤ) ∣ a := Int.natCast_dvd.mpr hqa_nat
  have hqc : (q : ℤ) ∣ c := Int.natCast_dvd.mpr (hq_dvd.trans (Nat.gcd_dvd_right _ _))
  by_cases hqN : q ∣ N
  · obtain ⟨u, v, huv⟩ := p.2
    have : Fact q.Prime := ⟨hq_prime⟩
    have h0 := congrArg (ZMod.castHom hqN (ZMod q)) huv
    have ha0 : ZMod.castHom hqN (ZMod q) p.1.1 = 0 := by
      rwa [← ha_mod, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc0' : ZMod.castHom hqN (ZMod q) p.1.2 = 0 := by
      rwa [← show (c : ZMod N) = p.1.2 by simp [c, c0], map_intCast,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [map_add, map_mul, map_one, ha0, hc0', mul_zero, add_zero] at h0
    exact zero_ne_one h0
  · by_cases hqc0 : (q : ℤ) ∣ c0
    · have hqmN : q ∣ m * N := Int.natCast_dvd_natCast.mp (by
        simpa [Nat.cast_mul, show (m : ℤ) * N = c - c0 by ring] using dvd_sub hqc hqc0)
      have hdvd_prod : ∀ s : Finset ℕ, q ∣ ∏ r ∈ s, r → ∃ r ∈ s, q ∣ r := by
        classical
        intro s; induction s using Finset.induction_on with
        | empty => intro h; simp at h; exact absurd h hq_prime.ne_one
        | insert x s hx ih =>
          intro h; rw [Finset.prod_insert hx] at h
          rcases hq_prime.dvd_mul.mp h with h1 | h2
          · exact ⟨x, Finset.mem_insert_self _ _, h1⟩
          · obtain ⟨r, hr, hqr⟩ := ih h2; exact ⟨r, Finset.mem_insert_of_mem hr, hqr⟩
      obtain ⟨r, hr_mem, hqr⟩ := hdvd_prod badPrimes ((hq_prime.dvd_mul.mp hqmN).resolve_right hqN)
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr_mem).1
      exact (Finset.mem_filter.mp hr_mem).2.1
        ((((Nat.dvd_prime hr_p).mp hqr).resolve_left hq_prime.ne_one) ▸ hqc0)
    · have hqm : q ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hq_prime, hqa_nat, Int.natAbs_ne_zero.mpr ha_ne⟩, hqc0, hqN⟩)
      exact hqc0 (by
        simpa [show c0 = c - (m : ℤ) * N by ring] using
          dvd_sub hqc (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hqm) _))

/-- Explicit bijection `(SL(2, ℤ) ⧸ Γ₀(N)) ≃ ℙ¹(ℤ/Nℤ)` via the first column of a matrix mod `N`. -/
private noncomputable def gamma0CosetEquivP1 (N : ℕ) [NeZero N] :
    (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) ≃ P1 N := by
  let col1 (γ : SL(2, ℤ)) : PrimPair N :=
    ⟨((γ 0 0 : ZMod N), (γ 1 0 : ZMod N)),
      ⟨(γ 1 1 : ZMod N), -(γ 0 1 : ZMod N), by
        have hdet : (γ.1.det : ZMod N) = 1 := by simp [γ.2]
        rw [Matrix.det_fin_two] at hdet; push_cast at hdet; linear_combination hdet⟩⟩
  let toF : (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) → P1 N :=
    Quotient.lift (fun γ ↦ Quotient.mk _ (col1 γ)) fun γ₁ γ₂ h ↦ by
      let hmat : SL(2, ℤ) := γ₁⁻¹ * γ₂
      have hh10 : (hmat 1 0 : ZMod N) = 0 :=
        CongruenceSubgroup.Gamma0_mem.mp ((QuotientGroup.leftRel_apply).mp h)
      have hhdet : (hmat 0 0 : ZMod N) * (hmat 1 1 : ZMod N) = 1 := by
        have hd : (hmat.1.det : ZMod N) = 1 := by simp [hmat.2]
        rw [Matrix.det_fin_two] at hd; push_cast at hd; rw [hh10, mul_zero, sub_zero] at hd; exact hd
      let u : (ZMod N)ˣ :=
        ⟨(hmat 0 0 : ZMod N), (hmat 1 1 : ZMod N), hhdet, mul_comm (hmat 0 0 : ZMod N) _ ▸ hhdet⟩
      have hrow (i : Fin 2) : (u⁻¹ : (ZMod N)ˣ).val * (γ₂ i 0 : ZMod N) = (γ₁ i 0 : ZMod N) := by
        have hi := congrArg (fun g : SL(2, ℤ) ↦ (g i 0 : ZMod N)) (mul_inv_cancel_left γ₁ γ₂)
        change (((γ₁.1 * hmat.1) i 0 : ℤ) : ZMod N) = (γ₂ i 0 : ZMod N) at hi
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hmat, hh10,
          mul_zero, add_zero] at hi
        dsimp only [u]; rw [← hi]; linear_combination (γ₁ i 0 : ZMod N) * hhdet
      exact P1_mk_eq_iff.mpr ⟨u⁻¹, hrow 0, hrow 1⟩
  refine Equiv.ofBijective toF ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun γ₁ γ₂ h ↦ ?_) h,
      fun q ↦ Quotient.inductionOn q fun p ↦ ?_⟩
  · rw [QuotientGroup.eq, CongruenceSubgroup.Gamma0_mem]
    obtain ⟨u, hu1, hu2⟩ := P1_mk_eq_iff.mp h
    dsimp only [col1] at hu1 hu2
    have hinv : (γ₁⁻¹ * γ₂) 1 0 = -(γ₁ 1 0) * γ₂ 0 0 + γ₁ 0 0 * γ₂ 1 0 := by
      simp [SpecialLinearGroup.SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv]; push_cast; rw [← hu1, ← hu2]; ring
  · obtain ⟨a, c, ha, hc, d, b', hbez⟩ := exists_coprime_lift_of_primPair p
    let γ : SL(2, ℤ) := ⟨!![a, -b'; c, d], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hbez⟩
    exact ⟨Quotient.mk _ γ, congrArg (Quotient.mk _) (Subtype.ext (Prod.ext ha hc))⟩

/-- **Exact index formula**: `[SL(2, ℤ) : Γ₀(N)] = ψ(N)` for every positive integer `N`. -/
theorem index_gamma0 (N : ℕ) [NeZero N] :
    (CongruenceSubgroup.Gamma0 N).index = dedekindPsi N := by
  rw [Subgroup.index_eq_card, Nat.card_congr (gamma0CosetEquivP1 N), card_P1_eq_dedekindPsi N]

end Gamma0Index

/-! ### Section 3: General Subgroup & `Γ₀(N)` Sturm-Bound Theorems -/

section GeneralSturm

/-- The relative index of `(Γ : Subgroup (GL (Fin 2) ℝ))` inside `𝒮ℒ` equals `Γ.index`. -/
theorem card_quotient_SL_eq_index (Γ : Subgroup SL(2, ℤ)) :
    Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) = Γ.index := by
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex, MonoidHom.range_eq_map,
    Subgroup.relIndex_map_map_of_injective _ _ Matrix.SpecialLinearGroup.mapGL_injective,
    Subgroup.relIndex_top_right]

/-- The order at `i∞` of a modular form `f` for a finite-index subgroup `Γ ≤ SL(2, ℤ)` is
bounded above by the order at `i∞` of its level-1 norm `ModularForm.norm 𝒮ℒ f`. -/
theorem orderAtInfty_le_orderAtInfty_norm_SL {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) :
    UpperHalfPlane.orderAtInfty (f : ℍ → ℂ) ≤
      UpperHalfPlane.orderAtInfty (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) := by
  classical
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := Γ
  let 𝒬 := 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ
  let _ : Fintype 𝒬 := Fintype.ofFinite 𝒬
  have hnorm_coe :
      (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) = ∏ q : 𝒬, SlashInvariantForm.quotientFunc f q := by
    ext τ; rw [ModularForm.coe_norm, Finset.prod_apply]
  have hper_q : ∀ q : 𝒬, ∃ h : ℝ, 0 < h ∧
      Periodic (SlashInvariantForm.quotientFunc f q ∘ UpperHalfPlane.ofComplex) h ∧
      MDiff (SlashInvariantForm.quotientFunc f q) ∧
      IsBoundedAtImInfty (SlashInvariantForm.quotientFunc f q) := fun q ↦
    Quotient.inductionOn q fun r ↦ by
      let 𝒢r : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct r.val⁻¹⁻¹ • 𝒢
      have : 𝒢r.IsArithmetic := by
        simpa [𝒢r] using Subgroup.isArithmetic_conj_of_mem (H := 𝒮ℒ) r.2
      let fr : ModularForm 𝒢r k := ModularForm.translate f r.val⁻¹
      have : Fact (IsCusp OnePoint.infty 𝒢r) :=
        ⟨𝒢r.isCusp_of_mem_strictPeriods 𝒢r.strictWidthInfty_pos 𝒢r.strictWidthInfty_mem_strictPeriods⟩
      exact ⟨𝒢r.strictWidthInfty, 𝒢r.strictWidthInfty_pos,
        SlashInvariantFormClass.periodic_comp_ofComplex fr 𝒢r.strictWidthInfty_mem_strictPeriods,
        fr.holo', ModularFormClass.bdd_at_infty fr⟩
  choose h hh hper hhol hbdd using hper_q
  rw [hnorm_coe, UpperHalfPlane.orderAtInfty_prod_of_holo (fun q _ ↦ hh q) (fun q _ ↦ hper q)
    (fun q _ ↦ hhol q) (fun q _ ↦ hbdd q)]
  let q₁ : 𝒬 := Quotient.mk _ 1
  have hq₁ : SlashInvariantForm.quotientFunc f q₁ = (f : ℍ → ℂ) := by
    change (f : ℍ → ℂ) ∣[k] (1 : GL (Fin 2) ℝ)⁻¹ = (f : ℍ → ℂ); simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₁), hq₁]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ ↦ (hbdd q).orderAtInfty_nonneg)

/-- Helper: `(n : ℕ∞) < p.order` whenever all coefficients `i ≤ n` vanish. -/
theorem natCast_lt_order_of_forall_le {p : ℂ⟦X⟧} {n : ℕ}
    (h : ∀ i ≤ n, p.coeff i = 0) : (n : ℕ∞) < p.order :=
  lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    (PowerSeries.nat_le_order_iff.mpr fun i hi ↦ h i (Nat.lt_succ_iff.mp hi))

/-- **General Subgroup Sturm Bound (arbitrary width `h`)**:
For any finite-index subgroup `Γ ≤ SL(2, ℤ)` and any `f : ModularForm Γ k` (`k : ℕ`) with
strict period `h > 0`, if `order(qExpansion h f) / h > ⌊k * Γ.index / 12⌋`, then `f = 0`. -/
theorem eq_zero_of_subgroup_sturm_order {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℕ}
    {f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)} {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods)
    (hord : ((k * Γ.index / 12 : ℕ) : EReal) < ((qExpansion h f).order : EReal) / (h : EReal)) :
    f = 0 := by
  let N_f := ModularForm.norm 𝒮ℒ f
  have hord_f : UpperHalfPlane.orderAtInfty (f : ℍ → ℂ) =
      ((qExpansion h f).order : EReal) / (h : EReal) := by
    have : Fact (IsCusp OnePoint.infty (Γ : Subgroup (GL (Fin 2) ℝ))) :=
      ⟨(Γ : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods hh hΓ⟩
    exact UpperHalfPlane.orderAtInfty_eq_qExpansion_order hh
      (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ) f.holo'
      (ModularFormClass.bdd_at_infty f)
  have hord_Nf : UpperHalfPlane.orderAtInfty (N_f : ℍ → ℂ) = ((qExpansion 1 N_f).order : EReal) := by
    simpa using UpperHalfPlane.orderAtInfty_eq_qExpansion_order (f := (N_f : ℍ → ℂ)) one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex N_f one_mem_strictPeriods_SL)
      N_f.holo' (ModularFormClass.bdd_at_infty N_f)
  have hlt : ((k * Γ.index / 12 : ℕ) : ℕ∞) < (qExpansion 1 N_f).order := by
    have hlt_e : (((k * Γ.index / 12 : ℕ) : ℕ∞) : EReal) < ((qExpansion 1 N_f).order : EReal) := by
      simpa [← hord_Nf] using hord.trans_le (hord_f ▸ orderAtInfty_le_orderAtInfty_norm_SL f)
    exact_mod_cast hlt_e
  let N_f' : ModularForm 𝒮ℒ ((k * Γ.index : ℕ) : ℤ) :=
    ModularForm.mcast (by rw [card_quotient_SL_eq_index]; push_cast; rfl) N_f
  have hNf'_zero : N_f' = 0 :=
    ModularForm.sturm_bound_levelOne_nat (k := k * Γ.index)
      (by simpa [N_f', ModularForm.qExpansion_mcast] using hlt)
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp
    (by ext τ; exact congrFun (congrArg DFunLike.coe hNf'_zero) τ))

/-- **General Subgroup Sturm Bound (`T ∈ Γ`, width `1`)**:
If `T ∈ Γ` and `(qExpansion 1 f).coeff i = 0` for all `i ≤ (k * Γ.index) / 12`, then `f = 0`. -/
theorem eq_zero_of_subgroup_sturm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hT : ModularGroup.T ∈ Γ) {k : ℕ}
    {f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)}
    (hord : ∀ i ≤ (k * Γ.index) / 12, (qExpansion 1 f).coeff i = 0) :
    f = 0 := by
  refine eq_zero_of_subgroup_sturm_order one_pos
    (by rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]; exact AddSubgroup.mem_zmultiples 1) ?_
  have hlt := natCast_lt_order_of_forall_le hord
  simpa using (show (((k * Γ.index / 12 : ℕ) : ℕ∞) : EReal) < ((qExpansion 1 f).order : EReal)
    by exact_mod_cast hlt)

/-- `ModularGroup.T` belongs to `CongruenceSubgroup.Gamma0 N` for every `N`. -/
theorem T_mem_gamma0 (N : ℕ) : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 N := by
  simp [CongruenceSubgroup.Gamma0_mem, ModularGroup.T]

/-- `1 ∈ (Gamma0 N).strictPeriods` for every `N`. -/
theorem one_mem_strictPeriods_gamma0 (N : ℕ) :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (T_mem_gamma0 N)]
  exact AddSubgroup.mem_zmultiples 1

/-- **Master `Γ₀(N)` Sturm-Bound Theorem**:
If `f : ModularForm (CongruenceSubgroup.Gamma0 N) k` (`N ≥ 1`, `k : ℕ`) has `q`-expansion
coefficients vanishing for all `i ≤ (k * dedekindPsi N) / 12`, then `f = 0`. -/
theorem eq_zero_of_gamma0_sturm {N : ℕ} [NeZero N] {k : ℕ}
    {f : ModularForm (CongruenceSubgroup.Gamma0 N) (k : ℤ)}
    (hord : ∀ i ≤ (k * dedekindPsi N) / 12, (qExpansion 1 f).coeff i = 0) :
    f = 0 := by
  apply eq_zero_of_subgroup_sturm (T_mem_gamma0 N)
  simpa [index_gamma0 N] using hord

/-- Helper: `F ∣[k] T = F` implies `F ∘ ofComplex` is 1-periodic. -/
theorem periodic_one_of_slash_T {k : ℤ} {F : ℍ → ℂ} (hT : F ∣[k] ModularGroup.T = F) :
    Periodic (F ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
    have h1 := congrFun hT ⟨z, hz⟩
    rw [SL_slash_apply, modular_T_smul] at h1
    simpa [denom, ModularGroup.T,
      show (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) = (⟨z + 1, hz1⟩ : ℍ) by
        ext; simp [UpperHalfPlane.coe_vadd, add_comm]] using h1
  · simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp (by simpa using hz : ¬ 0 < (z + 1).im))]

/-- Helper: `(F ^ d) ∣[d * k] γ = (F ∣[k] γ) ^ d` for `γ : SL(2, ℤ)` and `d : ℕ`. -/
theorem pow_slash_SL2 (d : ℕ) (k : ℤ) (F : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (F ^ d) ∣[(d : ℤ) * k] γ = (F ∣[k] γ) ^ d := by
  induction d with
  | zero => ext τ; simp [SL_slash_apply]
  | succ d ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul, ModularForm.mul_slash_SL2, ih]

private lemma isBoundedAtImInfty_pow {F : ℍ → ℂ} (hF : IsBoundedAtImInfty F) (m : ℕ) :
    IsBoundedAtImInfty (F ^ m) := by
  induction m with
  | zero => exact Filter.const_boundedAtFilter atImInfty (1 : ℂ)
  | succ m ihm => rw [pow_succ]; exact ihm.mul hF

private lemma qExpansion_pow_of_analyticAt {F : ℍ → ℂ} (hper : Periodic (F ∘ ofComplex) 1)
    (hhol : MDiff F) (hbdd : IsBoundedAtImInfty F) (m : ℕ) :
    qExpansion 1 (F ^ m) = (qExpansion 1 F) ^ m := by
  have hanF : AnalyticAt ℂ (cuspFunction 1 F) 0 :=
    analyticAt_cuspFunction_zero one_pos hper hhol hbdd
  induction m with
  | zero =>
    have hconst : cuspFunction 1 (fun _ : ℍ ↦ (1 : ℂ)) = fun _ : ℂ ↦ (1 : ℂ) := by
      ext q
      rcases eq_or_ne q 0 with rfl | hq
      · exact (cuspFunction_apply_zero one_pos (analyticAt_cuspFunction_zero one_pos (fun _ ↦ rfl)
            mdifferentiable_const (Filter.const_boundedAtFilter atImInfty (1 : ℂ))) (fun _ ↦ rfl)).trans
          (tendsto_const_nhds (x := (1 : ℂ))).limUnder_eq
      · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq]
    ext n; change (qExpansion 1 (fun _ : ℍ ↦ (1 : ℂ))).coeff n = (1 : ℂ⟦X⟧).coeff n
    rw [qExpansion_coeff, hconst, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ n => rw [iteratedDeriv_succ']; simp [deriv_const']
  | succ m ih =>
    have hperm : Periodic ((F ^ m) ∘ ofComplex) 1 := fun z ↦ by
      simpa [Function.comp_apply, Pi.pow_apply] using congrArg (· ^ m) (hper z)
    rw [pow_succ, pow_succ, UpperHalfPlane.qExpansion_mul
      (analyticAt_cuspFunction_zero one_pos hperm (hhol.pow m) (isBoundedAtImInfty_pow hbdd m))
      hanF, ih]

/-- **Nebentypus Character `Γ₀(N)` Sturm-Bound Theorem**:
If `F : ℍ → ℂ` is holomorphic of weight `k : ℕ` on `Γ₀(N)` with a finite-order character
`χ : Γ₀(N) →* ℂˣ` (`χ γ ^ d = 1` for some `d > 0`, and `χ T = 1`), bounded at all cusps, and
`(qExpansion 1 F).coeff i = 0` for all `i ≤ (k * dedekindPsi N) / 12`, then `F = 0`.
Crucially, raising `F` to the `d`-th power preserves the **exact same sharp Sturm bound**
`⌊k * ψ(N) / 12⌋` with zero loss! -/
theorem eq_zero_of_gamma0_char_sturm {N : ℕ} [NeZero N] {k d : ℕ} (hd : 0 < d)
    {χ : CongruenceSubgroup.Gamma0 N →* ℂˣ}
    (hχd : ∀ γ, χ γ ^ d = 1) (hχT : χ ⟨ModularGroup.T, T_mem_gamma0 N⟩ = 1)
    {F : ℍ → ℂ} (hhol : MDiff F)
    (hslash : ∀ γ : CongruenceSubgroup.Gamma0 N,
      F ∣[(k : ℤ)] (γ : SL(2, ℤ)) = (χ γ : ℂ) • F)
    (hbdd : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (F ∣[(k : ℤ)] γ))
    (hord : ∀ i ≤ (k * dedekindPsi N) / 12, (qExpansion 1 F).coeff i = 0) :
    F = 0 := by
  let Fd : ModularForm (CongruenceSubgroup.Gamma0 N) ((d * k : ℕ) : ℤ) :=
    { toFun := F ^ d
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        change (F ^ d) ∣[((d * k : ℕ) : ℤ)] γ = F ^ d
        rw [Nat.cast_mul, pow_slash_SL2, hslash ⟨γ, hγ⟩, smul_pow, ← Units.val_pow_eq_pow_val,
          hχd ⟨γ, hγ⟩, Units.val_one, one_smul]
      holo' := hhol.pow d
      bdd_at_cusps' := fun {c} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _; rw [Nat.cast_mul, pow_slash_SL2]; exact isBoundedAtImInfty_pow (hbdd γ) d }
  have hqFd : qExpansion 1 (Fd : ℍ → ℂ) = (qExpansion 1 F) ^ d :=
    qExpansion_pow_of_analyticAt
      (periodic_one_of_slash_T (by simpa [hχT] using hslash ⟨ModularGroup.T, T_mem_gamma0 N⟩))
      hhol (by simpa using hbdd 1) d
  have hFd_zero : Fd = 0 := eq_zero_of_gamma0_sturm (N := N) (k := d * k) fun i hi ↦ by
    rw [hqFd]
    refine PowerSeries.coeff_of_lt_order i
      (lt_of_lt_of_le (b := ((d * ((k * dedekindPsi N) / 12 + 1) : ℕ) : ℕ∞))
        (Nat.cast_lt.mpr (lt_of_le_of_lt hi ?_)) ?_)
    · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 12)]
      have : k * dedekindPsi N < 12 * ((k * dedekindPsi N) / 12 + 1) := by omega
      nlinarith
    · have hF_ord : (((k * dedekindPsi N) / 12 + 1 : ℕ) : ℕ∞) ≤ (qExpansion 1 F).order :=
        PowerSeries.nat_le_order_iff.mpr fun j hj ↦ hord j (Nat.lt_succ_iff.mp hj)
      exact (by rw [nsmul_eq_mul, Nat.cast_mul] : ((d * ((k * dedekindPsi N) / 12 + 1) : ℕ) : ℕ∞) =
        d • (((k * dedekindPsi N) / 12 + 1 : ℕ) : ℕ∞)).le.trans
        ((nsmul_le_nsmul_right hF_ord d).trans (PowerSeries.le_order_pow _ d))
  ext τ
  exact eq_zero_of_pow_eq_zero (congrFun (congrArg DFunLike.coe hFd_zero) τ : (F τ) ^ d = 0)

/-- **Unbundled `Γ₀(N)` Sturm-Bound Theorem** (trivial character, no `ModularForm` bundling needed). -/
theorem eq_zero_of_gamma0_sturm_unbundled {N : ℕ} [NeZero N] {k : ℕ} {F : ℍ → ℂ}
    (hhol : MDiff F)
    (hslash : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → F ∣[(k : ℤ)] γ = F)
    (hbdd : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (F ∣[(k : ℤ)] γ))
    (hord : ∀ i ≤ (k * dedekindPsi N) / 12, (qExpansion 1 F).coeff i = 0) :
    F = 0 := by
  refine eq_zero_of_gamma0_char_sturm (N := N) (k := k) (d := 1) one_pos
    (χ := 1) (fun _ ↦ by simp) (by simp) hhol ?_ hbdd hord
  intro γ
  simpa using hslash γ.1 γ.2

end GeneralSturm

/-! ### Section 4: Restriction, Level-Raising (`scaleLevel`), and PowerSeries Transfer -/

section LevelRaising

/-- Inclusion `Γ₀(N) ≤ Γ₀(M)` whenever `M ∣ N`. -/
theorem gamma0_le_of_dvd {M N : ℕ} (hMN : M ∣ N) :
    CongruenceSubgroup.Gamma0 N ≤ CongruenceSubgroup.Gamma0 M := by
  intro γ hγ
  rw [CongruenceSubgroup.Gamma0_mem] at hγ ⊢
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact (Int.natCast_dvd_natCast.mpr hMN).trans hγ

/-- Restrict a modular form from `Γ₀(M)` to `Γ₀(N)` when `M ∣ N`. -/
noncomputable def restrictGamma0 {M N : ℕ} (hMN : M ∣ N) {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma0 M) k) :
    ModularForm (CongruenceSubgroup.Gamma0 N) k :=
  ModularForm.restrict (Subgroup.map_mono (gamma0_le_of_dvd hMN)) f

@[simp]
theorem coe_restrictGamma0 {M N : ℕ} (hMN : M ∣ N) {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma0 M) k) :
    (restrictGamma0 hMN f : ℍ → ℂ) = (f : ℍ → ℂ) := rfl

/-- Restrict a level-1 modular form in `ModularForm 𝒮ℒ k` to `ModularForm (Gamma0 N) k`. -/
noncomputable def restrictFromSL2 (N : ℕ) {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    ModularForm (CongruenceSubgroup.Gamma0 N) k :=
  ModularForm.restrict (by
    rintro g ⟨γ, _, rfl⟩
    exact ⟨γ, rfl⟩) f

@[simp]
theorem coe_restrictFromSL2 (N : ℕ) {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    (restrictFromSL2 N f : ℍ → ℂ) = (f : ℍ → ℂ) := rfl

/-- The diagonal matrix `diag(d, 1) ∈ GL(2, ℝ)` for `d : ℕ` (`d ≠ 0`). -/
noncomputable def scaleMatGL (d : ℕ) [NeZero d] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : ℝ), 0; 0, 1] (by
    rw [Matrix.det_fin_two]
    simp [NeZero.ne d])

theorem scaleMatGL_det (d : ℕ) [NeZero d] :
    ((scaleMatGL d).det : ℝ) = (d : ℝ) := by
  simp [scaleMatGL, Matrix.det_fin_two]

theorem scaleMatGL_sigma (d : ℕ) [NeZero d] (z : ℂ) :
    UpperHalfPlane.σ (scaleMatGL d) z = z := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [UpperHalfPlane.σ, scaleMatGL_det, ite_eq_left hd_pos]
  rfl

theorem scaleMatGL_smul (d : ℕ) [NeZero d] (τ : ℍ) :
    scaleMatGL d • τ = ⟨(d : ℂ) * (τ : ℂ), by
      have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
      simp [hd, τ.im_pos]⟩ := by
  ext
  rw [UpperHalfPlane.coe_smul, scaleMatGL_sigma, UpperHalfPlane.num, UpperHalfPlane.denom]
  simp [scaleMatGL]

theorem scaleMatGL_denom (d : ℕ) [NeZero d] (τ : ℍ) :
    UpperHalfPlane.denom (scaleMatGL d) τ = 1 := by
  simp [UpperHalfPlane.denom, scaleMatGL]

theorem gamma0_le_conj_scaleMatGL (d M : ℕ) [NeZero d] :
    (CongruenceSubgroup.Gamma0 (d * M) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (scaleMatGL d)⁻¹ •
        (CongruenceSubgroup.Gamma0 M : Subgroup (GL (Fin 2) ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct]
  rw [SetLike.mem_coe, CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨c', hc'⟩ := (dvd_mul_right (d : ℤ) (M : ℤ)).trans (by simpa using hγ)
  let γ' : SL(2, ℤ) :=
    ⟨!![γ 0 0, (d : ℤ) * γ 0 1; c', γ 1 1], by
      have hdet := γ.2; rw [Matrix.det_fin_two] at hdet ⊢
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hdet + γ 0 1 * hc'⟩
  have hM_dvd : (M : ℤ) ∣ c' :=
    (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (NeZero.ne d))).mp (by rw [← hc']; simpa using hγ)
  refine ⟨γ', CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hM_dvd), ?_⟩
  rw [_root_.eq_mul_inv_iff_mul_eq, Units.ext_iff, Units.val_mul, Units.val_mul]
  ext i j
  change (((γ'.1.map (Int.castRingHom ℝ)) * (scaleMatGL d : Matrix (Fin 2) (Fin 2) ℝ)) i j) =
    (((scaleMatGL d : Matrix (Fin 2) (Fin 2) ℝ) * (γ.1.map (Int.castRingHom ℝ))) i j)
  have hcoe : ((γ 1 0 : ℤ) : ℝ) = (d : ℝ) * (c' : ℝ) := by exact_mod_cast hc'
  fin_cases i <;> fin_cases j <;>
    simp [scaleMatGL, γ', Matrix.mul_apply, Fin.sum_univ_two, hcoe, mul_comm]

/-- **Level-raising scaling operator** `(scaleLevel d f)(τ) = f(d τ)` sending
`ModularForm (Gamma0 M) k` to `ModularForm (Gamma0 (d * M)) k`, built cleanly from
`ModularForm.translate` + `ModularForm.restrict` so holomorphy and boundedness at ALL cusps
are automatic! -/
noncomputable def scaleLevel (d : ℕ) [NeZero d] {M : ℕ} {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma0 M) k) :
    ModularForm (CongruenceSubgroup.Gamma0 (d * M)) k :=
  ((d : ℂ) ^ (1 - k)) •
    ModularForm.restrict (gamma0_le_conj_scaleMatGL d M)
      (ModularForm.translate f (scaleMatGL d))

theorem scaleLevel_apply (d : ℕ) [NeZero d] {M : ℕ} {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma0 M) k) (τ : ℍ) :
    scaleLevel d f τ = f ⟨(d : ℂ) * (τ : ℂ), by
      have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
      simp [hd, τ.im_pos]⟩ := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  change ((d : ℂ) ^ (1 - k)) * ((f : ℍ → ℂ) ∣[k] scaleMatGL d) τ = _
  rw [ModularForm.slash_def]; dsimp only
  rw [scaleMatGL_sigma, scaleMatGL_smul, scaleMatGL_denom, scaleMatGL_det,
    _root_.one_zpow, mul_one, abs_of_pos hd_pos, Complex.ofReal_natCast,
    mul_comm (f _), ← mul_assoc, ← zpow_add₀ hd_ne, show (1 - k) + (k - 1) = 0 by ring,
    zpow_zero, one_mul]

/-- Level-raising directly from `𝒮ℒ` to `Γ₀(d)`: `(scaleLevelSL2 d f)(τ) = f(d τ)`. -/
noncomputable def scaleLevelSL2 (d : ℕ) [NeZero d] {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    ModularForm (CongruenceSubgroup.Gamma0 d) k :=
  ModularForm.restrict (Subgroup.map_mono (gamma0_le_of_dvd (by rw [mul_one])))
    (scaleLevel d (restrictFromSL2 1 f))

theorem scaleLevelSL2_apply (d : ℕ) [NeZero d] {k : ℤ} (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    scaleLevelSL2 d f τ = f ⟨(d : ℂ) * (τ : ℂ), by
      have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
      simp [hd, τ.im_pos]⟩ :=
  scaleLevel_apply d (restrictFromSL2 1 f) τ

/-- The `q`-expansion of `scaleLevel d f` equals `(qExpansion 1 f).expand d`. -/
theorem qExpansion_scaleLevel (d : ℕ) [NeZero d] {M : ℕ} {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma0 M) k) :
    qExpansion 1 (scaleLevel d f : ℍ → ℂ) = (qExpansion 1 f).expand d (NeZero.ne d) := by
  have hd : d ≠ 0 := NeZero.ne d
  have han : AnalyticAt ℂ (cuspFunction 1 (scaleLevel d f : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (scaleLevel d f) one_pos
      (one_mem_strictPeriods_gamma0 (d * M))
  have : Fact (IsCusp OnePoint.infty
      (CongruenceSubgroup.Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨(CongruenceSubgroup.Gamma0 M : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods
      one_pos (one_mem_strictPeriods_gamma0 M)⟩
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ ((qExpansion 1 f).expand d hd).coeff m •
        Function.Periodic.qParam 1 τ ^ m) (scaleLevel d f τ) := fun τ ↦ by
    let τd : ℍ := ⟨(d : ℂ) * (τ : ℂ), by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      simp [hd_pos, τ.im_pos]⟩
    have h0 := UpperHalfPlane.hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_gamma0 M))
      f.holo' (ModularFormClass.bdd_at_infty f) τd
    have hqd : Function.Periodic.qParam 1 τd = (Function.Periodic.qParam 1 τ) ^ d := by
      simp only [Function.Periodic.qParam, τd, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; ring
    refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ d * n)
      (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h) fun m hm ↦ by
        rw [PowerSeries.coeff_expand_of_not_dvd d hd _ (fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩),
          zero_smul]).mp ?_
    rw [scaleLevel_apply]
    convert h0 using 1
    ext n
    simp only [Function.comp_apply, PowerSeries.coeff_expand_mul, hqd, ← pow_mul]
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (scaleLevel d f : ℍ → ℂ))
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 (scaleLevel d f : ℍ → ℂ)).coeff m)
      0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) (h2.eq_formalMultilinearSeries h1)

theorem qExpansion_scaleLevelSL2 (d : ℕ) [NeZero d] {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    qExpansion 1 (scaleLevelSL2 d f : ℍ → ℂ) = (qExpansion 1 f).expand d (NeZero.ne d) := by
  simpa [scaleLevelSL2] using qExpansion_scaleLevel d (restrictFromSL2 1 f)

/-- Pull back an identity in `ℂ⟦X⟧` along `Int.castRingHom ℂ` to `ℤ⟦X⟧`. -/
theorem powerSeries_eq_of_map_intCast_complex {P Q : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom ℂ) P = PowerSeries.map (Int.castRingHom ℂ) Q) :
    P = Q := by
  ext n; simpa using Int.cast_injective (α := ℂ) (congrArg (PowerSeries.coeff n) h)

/-- **Formal Power-Series `Γ₀(N)` Sturm-Bound Transfer**:
If `P, Q : ℤ⟦X⟧` have `PowerSeries.map (Int.castRingHom ℂ) (P - Q) = qExpansion 1 f` for some
`f : ModularForm (Gamma0 N) k`, and `P.coeff i = Q.coeff i` for all `i ≤ (k * dedekindPsi N) / 12`,
then `P = Q` in `ℤ⟦X⟧`! -/
theorem powerSeries_eq_of_gamma0_sturm {N : ℕ} [NeZero N] {k : ℕ}
    {P Q : ℤ⟦X⟧} {f : ModularForm (CongruenceSubgroup.Gamma0 N) (k : ℤ)}
    (hq : qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) (P - Q))
    (hcoeff : ∀ i ≤ (k * dedekindPsi N) / 12, P.coeff i = Q.coeff i) :
    P = Q := by
  have hf0 : f = 0 := eq_zero_of_gamma0_sturm fun i hi ↦ by
    rw [hq, PowerSeries.coeff_map, map_sub, hcoeff i hi, sub_self, map_zero]
  exact sub_eq_zero.mp (powerSeries_eq_of_map_intCast_complex (by
    simp [← hq, hf0, UpperHalfPlane.qExpansion_zero]))

/-- Transfer a formal power-series identity from `ℤ⟦X⟧` to any `[CommRing R]` via `Int.castRingHom`. -/
theorem powerSeries_map_eq_of_int {R : Type*} [CommRing R] {P Q : ℤ⟦X⟧} (h : P = Q) :
    PowerSeries.map (Int.castRingHom R) P = PowerSeries.map (Int.castRingHom R) Q :=
  congrArg (PowerSeries.map (Int.castRingHom R)) h

end LevelRaising

end LostNotebook.Core.ModularSturm
