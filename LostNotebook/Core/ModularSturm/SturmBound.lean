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
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [dedekindPsi_eq_prod_primeFactors (mul_ne_zero hm hn),
    dedekindPsi_eq_prod_primeFactors hm, dedekindPsi_eq_prod_primeFactors hn,
    Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hfn : n.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfn, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have hfm : m.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfm, zero_add]

theorem dedekindPsi_pos {N : ℕ} (hN : N ≠ 0) : 0 < dedekindPsi N := by
  rw [dedekindPsi_eq_prod_primeFactors hN]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  positivity

/-- Concrete evaluations of `dedekindPsi` for common prime and composite levels. -/
theorem dedekindPsi_two : dedekindPsi 2 = 3 := dedekindPsi_prime (by decide)
theorem dedekindPsi_three : dedekindPsi 3 = 4 := dedekindPsi_prime (by decide)
theorem dedekindPsi_four : dedekindPsi 4 = 6 := by
  simpa using dedekindPsi_prime_pow (p := 2) (e := 2) (by decide) (by decide)
theorem dedekindPsi_five : dedekindPsi 5 = 6 := dedekindPsi_prime (by decide)
theorem dedekindPsi_six : dedekindPsi 6 = 12 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_three]
theorem dedekindPsi_seven : dedekindPsi 7 = 8 := dedekindPsi_prime (by decide)
theorem dedekindPsi_eight : dedekindPsi 8 = 12 := by
  simpa using dedekindPsi_prime_pow (p := 2) (e := 3) (by decide) (by decide)
theorem dedekindPsi_nine : dedekindPsi 9 = 12 := by
  simpa using dedekindPsi_prime_pow (p := 3) (e := 2) (by decide) (by decide)
theorem dedekindPsi_ten : dedekindPsi 10 = 18 := by
  rw [show (10 : ℕ) = 2 * 5 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_five]
theorem dedekindPsi_eleven : dedekindPsi 11 = 12 := dedekindPsi_prime (by decide)
theorem dedekindPsi_twelve : dedekindPsi 12 = 24 := by
  rw [show (12 : ℕ) = 4 * 3 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_four, dedekindPsi_three]
theorem dedekindPsi_thirteen : dedekindPsi 13 = 14 := dedekindPsi_prime (by decide)
theorem dedekindPsi_fourteen : dedekindPsi 14 = 24 := by
  rw [show (14 : ℕ) = 2 * 7 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_seven]
theorem dedekindPsi_fifteen : dedekindPsi 15 = 24 := by
  rw [show (15 : ℕ) = 3 * 5 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_three, dedekindPsi_five]
theorem dedekindPsi_twentyOne : dedekindPsi 21 = 32 := by
  rw [show (21 : ℕ) = 3 * 7 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_three, dedekindPsi_seven]
theorem dedekindPsi_twentyFive : dedekindPsi 25 = 30 := by
  simpa using dedekindPsi_prime_pow (p := 5) (e := 2) (by decide) (by decide)
theorem dedekindPsi_twentySix : dedekindPsi 26 = 42 := by
  rw [show (26 : ℕ) = 2 * 13 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_thirteen]
theorem dedekindPsi_thirtyOne : dedekindPsi 31 = 32 := dedekindPsi_prime (by decide)
theorem dedekindPsi_thirtyFour : dedekindPsi 34 = 54 := by
  rw [show (34 : ℕ) = 2 * 17 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_prime (by decide)]
theorem dedekindPsi_thirtyFive : dedekindPsi 35 = 48 := by
  rw [show (35 : ℕ) = 5 * 7 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_five, dedekindPsi_seven]
theorem dedekindPsi_thirtySix : dedekindPsi 36 = 72 := by
  rw [show (36 : ℕ) = 4 * 9 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_four, dedekindPsi_nine]
theorem dedekindPsi_fortyFour : dedekindPsi 44 = 72 := by
  rw [show (44 : ℕ) = 4 * 11 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_four, dedekindPsi_eleven]
theorem dedekindPsi_fortySix : dedekindPsi 46 = 72 := by
  rw [show (46 : ℕ) = 2 * 23 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_prime (by decide)]
theorem dedekindPsi_fiftyFour : dedekindPsi 54 = 108 := by
  rw [show (54 : ℕ) = 2 * 3 ^ 3 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_prime_pow (by decide) (by decide)]
  norm_num
theorem dedekindPsi_sixtySix : dedekindPsi 66 = 144 := by
  rw [show (66 : ℕ) = 6 * 11 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_six, dedekindPsi_eleven]
theorem dedekindPsi_ninetyFour : dedekindPsi 94 = 144 := by
  rw [show (94 : ℕ) = 2 * 47 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_two, dedekindPsi_prime (by decide)]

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
      refine ⟨r * (u⁻¹ : (ZMod N)ˣ), s * (u⁻¹ : (ZMod N)ˣ), ?_⟩
      calc r * ↑u⁻¹ * (↑u * p.1.1) + s * ↑u⁻¹ * (↑u * p.1.2)
          = r * ((↑u⁻¹ : ZMod N) * ↑u) * p.1.1 + s * ((↑u⁻¹ : ZMod N) * ↑u) * p.1.2 := by ring
        _ = r * p.1.1 + s * p.1.2 := by simp
        _ = 1 := hrs⟩
  one_smul p := Subtype.ext (Prod.ext (one_mul _) (one_mul _))
  mul_smul u v p := Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))

/-- The projective line `ℙ¹(ℤ/Nℤ) = (ZMod N)ˣ \ PrimPair N`. -/
private abbrev P1 (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient (ZMod N)ˣ (PrimPair N)

private lemma P1_mk_eq_iff {N : ℕ} {p q : PrimPair N} :
    (Quotient.mk (MulAction.orbitRel (ZMod N)ˣ (PrimPair N)) p : P1 N) =
      Quotient.mk (MulAction.orbitRel (ZMod N)ˣ (PrimPair N)) q ↔
      ∃ u : (ZMod N)ˣ, (u : ZMod N) * q.1.1 = p.1.1 ∧ (u : ZMod N) * q.1.2 = p.1.2 := by
  rw [Quotient.eq'']
  change (∃ u : (ZMod N)ˣ, u • q = p) ↔ _
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, congrArg (fun x : PrimPair N ↦ x.1.1) hu, congrArg (fun x : PrimPair N ↦ x.1.2) hu⟩
  · rintro ⟨u, h1, h2⟩
    exact ⟨u, Subtype.ext (Prod.ext h1 h2)⟩

private lemma primPair_of_coprime_pair {m n : ℕ} (hcop : m.Coprime n)
    (pm : PrimPair m) (pn : PrimPair n) :
    ∃ u v : ZMod (m * n),
      u * (ZMod.chineseRemainder hcop).symm (pm.1.1, pn.1.1) +
        v * (ZMod.chineseRemainder hcop).symm (pm.1.2, pn.1.2) = 1 := by
  obtain ⟨um, vm, hm⟩ := pm.2
  obtain ⟨un, vn, hn⟩ := pn.2
  refine ⟨(ZMod.chineseRemainder hcop).symm (um, un),
    (ZMod.chineseRemainder hcop).symm (vm, vn), ?_⟩
  apply (ZMod.chineseRemainder hcop).injective
  simp [map_add, map_mul, map_one, hm, hn]

private lemma primPair_fst_of_mul {m n : ℕ} (hcop : m.Coprime n) (p : PrimPair (m * n)) :
    ∃ u v : ZMod m,
      u * (ZMod.chineseRemainder hcop p.1.1).1 + v * (ZMod.chineseRemainder hcop p.1.2).1 = 1 := by
  obtain ⟨u, v, huv⟩ := p.2
  refine ⟨(ZMod.chineseRemainder hcop u).1, (ZMod.chineseRemainder hcop v).1, ?_⟩
  have h := congrArg (fun x ↦ (ZMod.chineseRemainder hcop x).1) huv
  simpa [map_add, map_mul, map_one] using h

private lemma primPair_snd_of_mul {m n : ℕ} (hcop : m.Coprime n) (p : PrimPair (m * n)) :
    ∃ u v : ZMod n,
      u * (ZMod.chineseRemainder hcop p.1.1).2 + v * (ZMod.chineseRemainder hcop p.1.2).2 = 1 := by
  obtain ⟨u, v, huv⟩ := p.2
  refine ⟨(ZMod.chineseRemainder hcop u).2, (ZMod.chineseRemainder hcop v).2, ?_⟩
  have h := congrArg (fun x ↦ (ZMod.chineseRemainder hcop x).2) huv
  simpa [map_add, map_mul, map_one] using h

/-- Chinese Remainder Theorem decomposition `ℙ¹(ℤ/mnℤ) ≃ ℙ¹(ℤ/mℤ) × ℙ¹(ℤ/nℤ)` for coprime `m, n`. -/
private noncomputable def P1_equiv_prod {m n : ℕ} (hcop : m.Coprime n) :
    P1 (m * n) ≃ P1 m × P1 n := by
  let e := ZMod.chineseRemainder hcop
  let toF : P1 (m * n) → P1 m × P1 n :=
    Quotient.lift
      (fun p : PrimPair (m * n) ↦
        (Quotient.mk (MulAction.orbitRel (ZMod m)ˣ (PrimPair m))
            ⟨((e p.1.1).1, (e p.1.2).1), primPair_fst_of_mul hcop p⟩,
         Quotient.mk (MulAction.orbitRel (ZMod n)ˣ (PrimPair n))
            ⟨((e p.1.1).2, (e p.1.2).2), primPair_snd_of_mul hcop p⟩))
      (fun p q hpq ↦ by
        obtain ⟨u, hu⟩ := hpq
        have h1 : (u : ZMod (m * n)) * q.1.1 = p.1.1 := congrArg (fun x : PrimPair _ ↦ x.1.1) hu
        have h2 : (u : ZMod (m * n)) * q.1.2 = p.1.2 := congrArg (fun x : PrimPair _ ↦ x.1.2) hu
        have hu1 : IsUnit (e u).1 := by
          refine ⟨⟨(e u).1, (e u.inv).1, ?_, ?_⟩, rfl⟩
          · have h := congrArg (fun x ↦ (e x).1) u.val_inv
            simpa only [map_mul, map_one, Prod.fst_mul, Prod.fst_one] using h
          · have h := congrArg (fun x ↦ (e x).1) u.inv_val
            simpa only [map_mul, map_one, Prod.fst_mul, Prod.fst_one] using h
        have hu2 : IsUnit (e u).2 := by
          refine ⟨⟨(e u).2, (e u.inv).2, ?_, ?_⟩, rfl⟩
          · have h := congrArg (fun x ↦ (e x).2) u.val_inv
            simpa only [map_mul, map_one, Prod.snd_mul, Prod.snd_one] using h
          · have h := congrArg (fun x ↦ (e x).2) u.inv_val
            simpa only [map_mul, map_one, Prod.snd_mul, Prod.snd_one] using h
        apply Prod.ext
        · dsimp only
          rw [P1_mk_eq_iff]
          refine ⟨hu1.unit, ?_, ?_⟩
          · have h := congrArg (fun x ↦ (e x).1) h1
            simpa only [IsUnit.unit_spec, map_mul, Prod.fst_mul] using h
          · have h := congrArg (fun x ↦ (e x).1) h2
            simpa only [IsUnit.unit_spec, map_mul, Prod.fst_mul] using h
        · dsimp only
          rw [P1_mk_eq_iff]
          refine ⟨hu2.unit, ?_, ?_⟩
          · have h := congrArg (fun x ↦ (e x).2) h1
            simpa only [IsUnit.unit_spec, map_mul, Prod.snd_mul] using h
          · have h := congrArg (fun x ↦ (e x).2) h2
            simpa only [IsUnit.unit_spec, map_mul, Prod.snd_mul] using h)
  let invF : P1 m × P1 n → P1 (m * n) := fun xy ↦
    Quotient.liftOn₂ xy.1 xy.2
      (fun pm pn ↦ Quotient.mk (MulAction.orbitRel (ZMod (m * n))ˣ (PrimPair (m * n)))
        ⟨(e.symm (pm.1.1, pn.1.1), e.symm (pm.1.2, pn.1.2)),
          primPair_of_coprime_pair hcop pm pn⟩)
      (fun pm₁ pn₁ pm₂ pn₂ hpm hpn ↦ by
        obtain ⟨um, hum⟩ := hpm
        obtain ⟨un, hun⟩ := hpn
        have hm1 : (um : ZMod m) * pm₂.1.1 = pm₁.1.1 := congrArg (fun x : PrimPair _ ↦ x.1.1) hum
        have hm2 : (um : ZMod m) * pm₂.1.2 = pm₁.1.2 := congrArg (fun x : PrimPair _ ↦ x.1.2) hum
        have hn1 : (un : ZMod n) * pn₂.1.1 = pn₁.1.1 := congrArg (fun x : PrimPair _ ↦ x.1.1) hun
        have hn2 : (un : ZMod n) * pn₂.1.2 = pn₁.1.2 := congrArg (fun x : PrimPair _ ↦ x.1.2) hun
        let u : (ZMod (m * n))ˣ :=
          { val := e.symm (um, un)
            inv := e.symm (↑um⁻¹, ↑un⁻¹)
            val_inv := by apply e.injective; simp [map_mul, map_one]
            inv_val := by apply e.injective; simp [map_mul, map_one] }
        rw [P1_mk_eq_iff]
        refine ⟨u, ?_, ?_⟩
        · apply e.injective; simp [u, map_mul, hm1, hn1]
        · apply e.injective; simp [u, map_mul, hm2, hn2])
  refine ⟨toF, invF, ?_, ?_⟩
  · intro x
    refine Quotient.inductionOn x fun p ↦ ?_
    change Quotient.mk _ _ = Quotient.mk _ _
    congr 1
    exact Subtype.ext (by ext <;> simp)
  · rintro ⟨xm, xn⟩
    refine Quotient.inductionOn₂ xm xn fun pm pn ↦ ?_
    apply Prod.ext <;>
      (change Quotient.mk _ _ = Quotient.mk _ _; congr 1; exact Subtype.ext (by ext <;> simp))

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
  have hpe : p ^ e = p * p ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  let S := ZMod (p ^ e) ⊕ ZMod (p ^ (e - 1))
  let toP1 : S → P1 (p ^ e) := fun s ↦ match s with
    | Sum.inl y => Quotient.mk (MulAction.orbitRel (ZMod (p ^ e))ˣ (PrimPair (p ^ e)))
        ⟨(1, y), ⟨1, 0, by simp⟩⟩
    | Sum.inr z => Quotient.mk (MulAction.orbitRel (ZMod (p ^ e))ˣ (PrimPair (p ^ e)))
        ⟨(((p * z.val : ℕ) : ZMod (p ^ e)), 1), ⟨0, 1, by simp⟩⟩
  have hbij : Function.Bijective toP1 := by
    constructor
    · rintro (y₁ | z₁) (y₂ | z₂) h
      · dsimp only [toP1] at h
        rw [P1_mk_eq_iff] at h
        obtain ⟨u, hu1, hu2⟩ := h
        simp only [mul_one] at hu1
        rw [hu1, one_mul] at hu2
        exact congrArg Sum.inl hu2.symm
      · dsimp only [toP1] at h
        rw [P1_mk_eq_iff] at h
        obtain ⟨u, hu1, _⟩ := h
        have hunit : IsUnit ((u : ZMod (p ^ e)) * ((p * z₂.val : ℕ) : ZMod (p ^ e))) := by
          rw [hu1]; exact isUnit_one
        have hunit2 : IsUnit (((p * z₂.val : ℕ) : ZMod (p ^ e))) :=
          (IsUnit.mul_iff.mp hunit).2
        have hndvd : ¬ p ∣ (((p * z₂.val : ℕ) : ZMod (p ^ e))).val :=
          (isUnit_zmod_prime_pow_iff hp he _).mp hunit2
        rw [ZMod.val_natCast] at hndvd
        have hdvd : p ∣ (p * z₂.val) % (p ^ e) := by
          rw [Nat.dvd_mod_iff (hpe ▸ dvd_mul_right p _)]
          exact dvd_mul_right p _
        exact absurd hdvd hndvd
      · dsimp only [toP1] at h
        rw [P1_mk_eq_iff] at h
        obtain ⟨u, hu1, _⟩ := h
        simp only [mul_one] at hu1
        have hunit : IsUnit (((p * z₁.val : ℕ) : ZMod (p ^ e))) := hu1 ▸ u.isUnit
        have hndvd : ¬ p ∣ (((p * z₁.val : ℕ) : ZMod (p ^ e))).val :=
          (isUnit_zmod_prime_pow_iff hp he _).mp hunit
        rw [ZMod.val_natCast] at hndvd
        have hdvd : p ∣ (p * z₁.val) % (p ^ e) := by
          rw [Nat.dvd_mod_iff (hpe ▸ dvd_mul_right p _)]
          exact dvd_mul_right p _
        exact absurd hdvd hndvd
      · dsimp only [toP1] at h
        rw [P1_mk_eq_iff] at h
        obtain ⟨u, hu1, hu2⟩ := h
        simp only [mul_one] at hu2
        rw [hu2, one_mul] at hu1
        have hval := congrArg ZMod.val hu1
        have hlt1 : p * z₁.val < p ^ e := by
          rw [hpe]; exact Nat.mul_lt_mul_of_pos_left z₁.val_lt hp.pos
        have hlt2 : p * z₂.val < p ^ e := by
          rw [hpe]; exact Nat.mul_lt_mul_of_pos_left z₂.val_lt hp.pos
        rw [ZMod.val_natCast_of_lt hlt2, ZMod.val_natCast_of_lt hlt1] at hval
        have hz : z₁.val = z₂.val := (Nat.mul_right_inj hp.ne_zero).mp hval.symm
        exact congrArg Sum.inr (ZMod.val_injective _ hz)
    · intro q
      refine Quotient.inductionOn q fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_
      by_cases hx : IsUnit x
      · obtain ⟨u, rfl⟩ := hx
        refine ⟨Sum.inl ((u⁻¹ : (ZMod (p ^ e))ˣ) * y), ?_⟩
        dsimp only [toP1]
        rw [P1_mk_eq_iff]
        exact ⟨u⁻¹, by simp, by simp⟩
      · have hy : IsUnit y := by
          by_contra hny
          have hdx : p ∣ x.val := not_not.mp ((isUnit_zmod_prime_pow_iff hp he x).not.mp hx)
          have hdy : p ∣ y.val := not_not.mp ((isUnit_zmod_prime_pow_iff hp he y).not.mp hny)
          obtain ⟨r, s, hrs⟩ := hxy
          have hcast := congrArg (ZMod.castHom (hpe ▸ dvd_mul_right p _) (ZMod p)) hrs
          have hcx : ZMod.castHom (hpe ▸ dvd_mul_right p _) (ZMod p) x = 0 := by
            rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
            exact hdx
          have hcy : ZMod.castHom (hpe ▸ dvd_mul_right p _) (ZMod p) y = 0 := by
            rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff]
            exact hdy
          have : Fact p.Prime := ⟨hp⟩
          rw [map_add, map_mul, map_mul, map_one, hcx, hcy, mul_zero, mul_zero, add_zero] at hcast
          exact zero_ne_one hcast
        obtain ⟨v, rfl⟩ := hy
        have hprod_nonunit : ¬ IsUnit ((v⁻¹ : (ZMod (p ^ e))ˣ) * x) := by
          intro h
          exact hx ((IsUnit.mul_iff.mp h).2)
        have hdvd : p ∣ (((v⁻¹ : (ZMod (p ^ e))ˣ) * x)).val :=
          not_not.mp ((isUnit_zmod_prime_pow_iff hp he _).not.mp hprod_nonunit)
        obtain ⟨k, hk⟩ := hdvd
        have hklt : k < p ^ (e - 1) := by
          have hlt := (((v⁻¹ : (ZMod (p ^ e))ˣ) * x)).val_lt
          rw [hk, hpe] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        refine ⟨Sum.inr (k : ZMod (p ^ (e - 1))), ?_⟩
        dsimp only [toP1]
        rw [P1_mk_eq_iff]
        refine ⟨v⁻¹, ?_, by simp⟩
        dsimp only
        rw [ZMod.val_natCast_of_lt hklt, ← hk, ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective toP1 hbij)]
  simp only [S, Nat.card_eq_fintype_card, Fintype.card_sum, ZMod.card]
  rw [hpe]
  ring

private lemma card_P1_one : Nat.card (P1 1) = 1 := by
  have : Subsingleton (PrimPair 1) := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  have : Nonempty (PrimPair 1) := ⟨⟨(0, 0), ⟨0, 0, Subsingleton.elim _ _⟩⟩⟩
  let _ : Unique (P1 1) :=
    { default := Quotient.mk _ (Classical.arbitrary _)
      uniq := fun q ↦ Quotient.inductionOn q fun p ↦ congrArg (Quotient.mk _) (Subsingleton.elim _ _) }
  exact Nat.card_unique

private lemma card_P1_eq_dedekindPsi (N : ℕ) [NeZero N] : Nat.card (P1 N) = dedekindPsi N := by
  have hN : N ≠ 0 := NeZero.ne N
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hN
  | one => simpa using card_P1_one
  | prime_pow p e hp he =>
    rw [card_P1_prime_pow hp he, dedekindPsi_prime_pow hp he]
  | coprime a b ha hb hcop iha ihb =>
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    rw [Nat.card_congr (P1_equiv_prod hcop), Nat.card_prod, iha (by omega), ihb (by omega),
      dedekindPsi_mul_of_coprime hcop]

private lemma prime_dvd_finset_prod {q : ℕ} (hq : q.Prime) (s : Finset ℕ)
    (h : q ∣ ∏ r ∈ s, r) : ∃ r ∈ s, q ∣ r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp at h
    exact absurd h hq.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hq.dvd_mul.mp h with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · obtain ⟨r, hrs, hqr⟩ := ih hqs
      exact ⟨r, Finset.mem_insert_of_mem hrs, hqr⟩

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
    · have h0 : p.1.1.val = 0 := Int.ofNat_eq_zero.mp h
      rw [Int.cast_natCast, ZMod.natCast_self, ← ZMod.natCast_zmod_val p.1.1, h0, Nat.cast_zero]
    · simp
  have ha_ne : a ≠ 0 := by
    dsimp only [a]
    split_ifs with h
    · exact Nat.cast_ne_zero.mpr (NeZero.ne N)
    · exact h
  let badPrimes : Finset ℕ :=
    a.natAbs.primeFactors.filter fun q ↦ ¬ ((q : ℤ) ∣ c0) ∧ ¬ (q ∣ N)
  let m : ℕ := ∏ q ∈ badPrimes, q
  let c : ℤ := c0 + (m : ℤ) * (N : ℤ)
  have hc_mod : (c : ZMod N) = p.1.2 := by
    simp [c, c0]
  refine ⟨a, c, ha_mod, hc_mod, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hqa : (q : ℤ) ∣ a := Int.natCast_dvd.mpr (hq_dvd.trans (Nat.gcd_dvd_left _ _))
  have hqc : (q : ℤ) ∣ c := Int.natCast_dvd.mpr (hq_dvd.trans (Nat.gcd_dvd_right _ _))
  have hqa_nat : q ∣ a.natAbs := hq_dvd.trans (Nat.gcd_dvd_left _ _)
  by_cases hqN : q ∣ N
  · obtain ⟨u, v, huv⟩ := p.2
    have hcast := congrArg (ZMod.castHom hqN (ZMod q)) huv
    have ha0 : ZMod.castHom hqN (ZMod q) p.1.1 = 0 := by
      rw [← ha_mod, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hqa
    have hc0' : ZMod.castHom hqN (ZMod q) p.1.2 = 0 := by
      rw [← hc_mod, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hqc
    have : Fact q.Prime := ⟨hq_prime⟩
    rw [map_add, map_mul, map_mul, map_one, ha0, hc0', mul_zero, mul_zero, add_zero] at hcast
    exact zero_ne_one hcast
  · by_cases hqc0 : (q : ℤ) ∣ c0
    · have hqmN : (q : ℤ) ∣ (m : ℤ) * (N : ℤ) := by
        have : (m : ℤ) * (N : ℤ) = c - c0 := by ring
        rw [this]
        exact dvd_sub hqc hqc0
      have hqmN' : q ∣ m * N := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_mul]
        exact hqmN
      have hqm : q ∣ m := (hq_prime.dvd_mul.mp hqmN').resolve_right hqN
      obtain ⟨r, hr_mem, hqr⟩ := prime_dvd_finset_prod hq_prime badPrimes hqm
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr_mem).1
      have heq : q = r := ((Nat.dvd_prime hr_prime).mp hqr).resolve_left hq_prime.ne_one
      exact (Finset.mem_filter.mp hr_mem).2.1 (heq ▸ hqc0)
    · have hq_mem : q ∈ badPrimes :=
        Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hq_prime, hqa_nat, Int.natAbs_ne_zero.mpr ha_ne⟩,
            hqc0, hqN⟩
      have hqm : q ∣ m := Finset.dvd_prod_of_mem _ hq_mem
      have hqmN : (q : ℤ) ∣ (m : ℤ) * (N : ℤ) :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hqm) _
      have : (q : ℤ) ∣ c0 := by
        have hc0eq : c0 = c - (m : ℤ) * (N : ℤ) := by ring
        rw [hc0eq]
        exact dvd_sub hqc hqmN
      exact hqc0 this

/-- Explicit bijection `(SL(2, ℤ) ⧸ Γ₀(N)) ≃ ℙ¹(ℤ/Nℤ)` via the first column of a matrix mod `N`. -/
private noncomputable def gamma0CosetEquivP1 (N : ℕ) [NeZero N] :
    (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) ≃ P1 N := by
  let col1 (γ : SL(2, ℤ)) : PrimPair N :=
    ⟨((γ 0 0 : ZMod N), (γ 1 0 : ZMod N)),
      ⟨(γ 1 1 : ZMod N), -(γ 0 1 : ZMod N), by
        have hdet : (γ.1.det : ZMod N) = 1 := by simp [γ.2]
        rw [Matrix.det_fin_two] at hdet
        push_cast at hdet
        linear_combination hdet⟩⟩
  let toF : (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) → P1 N :=
    Quotient.lift
      (fun γ ↦ Quotient.mk (MulAction.orbitRel (ZMod N)ˣ (PrimPair N)) (col1 γ))
      fun γ₁ γ₂ h ↦ by
        have hmem : γ₁⁻¹ * γ₂ ∈ CongruenceSubgroup.Gamma0 N :=
          (QuotientGroup.leftRel_apply (s := CongruenceSubgroup.Gamma0 N)).mp h
        rw [CongruenceSubgroup.Gamma0_mem] at hmem
        let hmat : SL(2, ℤ) := γ₁⁻¹ * γ₂
        have hh10 : (hmat 1 0 : ZMod N) = 0 := hmem
        have hhdet : (hmat 0 0 : ZMod N) * (hmat 1 1 : ZMod N) = 1 := by
          have hd : (hmat.1.det : ZMod N) = 1 := by simp [hmat.2]
          rw [Matrix.det_fin_two] at hd
          push_cast at hd
          rw [hh10, mul_zero, sub_zero] at hd
          exact hd
        let u : (ZMod N)ˣ :=
          { val := (hmat 0 0 : ZMod N)
            inv := (hmat 1 1 : ZMod N)
            val_inv := hhdet
            inv_val := mul_comm (hmat 0 0 : ZMod N) _ ▸ hhdet }
        have hmul : γ₁ * hmat = γ₂ := mul_inv_cancel_left γ₁ γ₂
        rw [P1_mk_eq_iff]
        refine ⟨u⁻¹, ?_, ?_⟩
        · have h00 := congrArg (fun g : SL(2, ℤ) ↦ (g 0 0 : ZMod N)) hmul
          change (((γ₁.1 * hmat.1) 0 0 : ℤ) : ZMod N) = (γ₂ 0 0 : ZMod N) at h00
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hh10,
            mul_zero, add_zero] at h00
          dsimp only [col1, u]
          rw [← h00]
          calc (hmat 1 1 : ZMod N) * ((γ₁ 0 0 : ZMod N) * (hmat 0 0 : ZMod N))
              = (γ₁ 0 0 : ZMod N) * ((hmat 0 0 : ZMod N) * (hmat 1 1 : ZMod N)) := by ring
            _ = (γ₁ 0 0 : ZMod N) := by rw [hhdet, mul_one]
        · have h10 := congrArg (fun g : SL(2, ℤ) ↦ (g 1 0 : ZMod N)) hmul
          change (((γ₁.1 * hmat.1) 1 0 : ℤ) : ZMod N) = (γ₂ 1 0 : ZMod N) at h10
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hh10,
            mul_zero, add_zero] at h10
          dsimp only [col1, u]
          rw [← h10]
          calc (hmat 1 1 : ZMod N) * ((γ₁ 1 0 : ZMod N) * (hmat 0 0 : ZMod N))
              = (γ₁ 1 0 : ZMod N) * ((hmat 0 0 : ZMod N) * (hmat 1 1 : ZMod N)) := by ring
            _ = (γ₁ 1 0 : ZMod N) := by rw [hhdet, mul_one]
  refine Equiv.ofBijective toF ⟨?_, ?_⟩
  · intro q₁ q₂ h
    refine Quotient.inductionOn₂ q₁ q₂ (fun γ₁ γ₂ h ↦ ?_) h
    rw [QuotientGroup.eq, CongruenceSubgroup.Gamma0_mem]
    change Quotient.mk (MulAction.orbitRel (ZMod N)ˣ (PrimPair N)) (col1 γ₁) =
      Quotient.mk (MulAction.orbitRel (ZMod N)ˣ (PrimPair N)) (col1 γ₂) at h
    rw [P1_mk_eq_iff] at h
    obtain ⟨u, hu1, hu2⟩ := h
    dsimp only [col1] at hu1 hu2
    have hinv : (γ₁⁻¹ * γ₂) 1 0 = -(γ₁ 1 0) * γ₂ 0 0 + γ₁ 0 0 * γ₂ 1 0 := by
      simp [SpecialLinearGroup.SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv]
    push_cast
    rw [← hu1, ← hu2]
    ring
  · intro q
    refine Quotient.inductionOn q fun p ↦ ?_
    obtain ⟨a, c, ha, hc, hcop⟩ := exists_coprime_lift_of_primPair p
    obtain ⟨d, b', hbez⟩ := hcop
    let γ : SL(2, ℤ) :=
      ⟨!![a, -b'; c, d], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination hbez⟩
    refine ⟨Quotient.mk _ γ, ?_⟩
    change Quotient.mk _ (col1 γ) = Quotient.mk _ p
    congr 1
    exact Subtype.ext (Prod.ext ha hc)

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
    ext τ
    rw [ModularForm.coe_norm, Finset.prod_apply]
  have hper_q : ∀ q : 𝒬, ∃ h : ℝ, 0 < h ∧
      Periodic (SlashInvariantForm.quotientFunc f q ∘ UpperHalfPlane.ofComplex) h ∧
      MDiff (SlashInvariantForm.quotientFunc f q) ∧
      IsBoundedAtImInfty (SlashInvariantForm.quotientFunc f q) := by
    intro q
    refine Quotient.inductionOn q fun r ↦ ?_
    let 𝒢r : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct r.val⁻¹⁻¹ • 𝒢
    have h𝒢r_eq : 𝒢r = ConjAct.toConjAct r.val • 𝒢 := by simp [𝒢r]
    have hArith : 𝒢r.IsArithmetic := by
      rw [h𝒢r_eq]
      exact Subgroup.isArithmetic_conj_of_mem (H := 𝒮ℒ) r.2
    let fr : ModularForm 𝒢r k := ModularForm.translate f r.val⁻¹
    have hfr_coe : (fr : ℍ → ℂ) = SlashInvariantForm.quotientFunc f (Quotient.mk _ r) := rfl
    have : Fact (IsCusp OnePoint.infty 𝒢r) :=
      ⟨𝒢r.isCusp_of_mem_strictPeriods 𝒢r.strictWidthInfty_pos 𝒢r.strictWidthInfty_mem_strictPeriods⟩
    refine ⟨𝒢r.strictWidthInfty, 𝒢r.strictWidthInfty_pos, ?_, ?_, ?_⟩
    · rw [← hfr_coe]
      exact SlashInvariantFormClass.periodic_comp_ofComplex fr 𝒢r.strictWidthInfty_mem_strictPeriods
    · rw [← hfr_coe]
      exact fr.holo'
    · rw [← hfr_coe]
      exact ModularFormClass.bdd_at_infty fr
  choose h hh hper hhol hbdd using hper_q
  rw [hnorm_coe, UpperHalfPlane.orderAtInfty_prod_of_holo (fun q _ ↦ hh q) (fun q _ ↦ hper q)
    (fun q _ ↦ hhol q) (fun q _ ↦ hbdd q)]
  let q₁ : 𝒬 := Quotient.mk _ 1
  have hq₁ : SlashInvariantForm.quotientFunc f q₁ = (f : ℍ → ℂ) := by
    change (f : ℍ → ℂ) ∣[k] (1 : GL (Fin 2) ℝ)⁻¹ = (f : ℍ → ℂ)
    simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₁), hq₁]
  have hnonneg : (0 : EReal) ≤ ∑ q ∈ Finset.univ.erase q₁,
      UpperHalfPlane.orderAtInfty (SlashInvariantForm.quotientFunc f q) :=
    Finset.sum_nonneg fun q _ ↦ (hbdd q).orderAtInfty_nonneg
  calc UpperHalfPlane.orderAtInfty (f : ℍ → ℂ)
      = UpperHalfPlane.orderAtInfty (f : ℍ → ℂ) + 0 := (add_zero _).symm
    _ ≤ UpperHalfPlane.orderAtInfty (f : ℍ → ℂ) +
        ∑ q ∈ Finset.univ.erase q₁,
          UpperHalfPlane.orderAtInfty (SlashInvariantForm.quotientFunc f q) :=
        add_le_add_right hnonneg _

/-- Helper: `(n : ℕ∞) < p.order` whenever all coefficients `i ≤ n` vanish. -/
theorem natCast_lt_order_of_forall_le {p : ℂ⟦X⟧} {n : ℕ}
    (h : ∀ i ≤ n, p.coeff i = 0) : (n : ℕ∞) < p.order := by
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ p.order := by
    rw [PowerSeries.nat_le_order_iff]
    intro i hi
    exact h i (Nat.lt_succ_iff.mp hi)
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hle

private lemma enat_lt_of_ereal_lt {a : ℕ} {b : ℕ∞}
    (h : ((a : ℕ∞) : EReal) < (b : EReal)) : (a : ℕ∞) < b := by
  exact_mod_cast h

/-- **General Subgroup Sturm Bound (arbitrary width `h`)**:
For any finite-index subgroup `Γ ≤ SL(2, ℤ)` and any `f : ModularForm Γ k` (`k : ℕ`) with
strict period `h > 0`, if `order(qExpansion h f) / h > ⌊k * Γ.index / 12⌋`, then `f = 0`. -/
theorem eq_zero_of_subgroup_sturm_order {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℕ}
    {f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)} {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods)
    (hord : ((k * Γ.index / 12 : ℕ) : EReal) < ((qExpansion h f).order : EReal) / (h : EReal)) :
    f = 0 := by
  let N_f := ModularForm.norm 𝒮ℒ f
  have hcard : Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) = Γ.index :=
    card_quotient_SL_eq_index Γ
  have hord_f : UpperHalfPlane.orderAtInfty (f : ℍ → ℂ) =
      ((qExpansion h f).order : EReal) / (h : EReal) := by
    have : Fact (IsCusp OnePoint.infty (Γ : Subgroup (GL (Fin 2) ℝ))) :=
      ⟨(Γ : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods hh hΓ⟩
    exact UpperHalfPlane.orderAtInfty_eq_qExpansion_order hh
      (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ) f.holo'
      (ModularFormClass.bdd_at_infty f)
  have hord_Nf : UpperHalfPlane.orderAtInfty (N_f : ℍ → ℂ) = ((qExpansion 1 N_f).order : EReal) := by
    have h1 := UpperHalfPlane.orderAtInfty_eq_qExpansion_order (f := (N_f : ℍ → ℂ)) one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex N_f one_mem_strictPeriods_SL)
      N_f.holo' (ModularFormClass.bdd_at_infty N_f)
    simpa using h1
  have hlt_ereal : ((k * Γ.index / 12 : ℕ) : EReal) < ((qExpansion 1 N_f).order : EReal) := by
    rw [← hord_Nf]
    exact hord.trans_le (hord_f ▸ orderAtInfty_le_orderAtInfty_norm_SL f)
  have hlt : ((k * Γ.index / 12 : ℕ) : ℕ∞) < (qExpansion 1 N_f).order :=
    enat_lt_of_ereal_lt (by simpa using hlt_ereal)
  let N_f' : ModularForm 𝒮ℒ ((k * Γ.index : ℕ) : ℤ) :=
    ModularForm.mcast (by rw [hcard]; push_cast; rfl) N_f
  have hNf'_zero : N_f' = 0 := by
    apply ModularForm.sturm_bound_levelOne_nat (k := k * Γ.index)
    simpa [N_f', ModularForm.qExpansion_mcast] using hlt
  have hNf_zero : N_f = 0 := by
    ext τ
    exact congrFun (congrArg DFunLike.coe hNf'_zero) τ
  have hcoe : (f : ℍ → ℂ) = 0 := (ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp hNf_zero
  exact DFunLike.coe_injective hcoe

/-- **General Subgroup Sturm Bound (`T ∈ Γ`, width `1`)**:
If `T ∈ Γ` and `(qExpansion 1 f).coeff i = 0` for all `i ≤ (k * Γ.index) / 12`, then `f = 0`. -/
theorem eq_zero_of_subgroup_sturm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hT : ModularGroup.T ∈ Γ) {k : ℕ}
    {f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)}
    (hord : ∀ i ≤ (k * Γ.index) / 12, (qExpansion 1 f).coeff i = 0) :
    f = 0 := by
  have h1mem : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
    exact AddSubgroup.mem_zmultiples 1
  apply eq_zero_of_subgroup_sturm_order one_pos h1mem
  have hlt : ((k * Γ.index / 12 : ℕ) : ℕ∞) < (qExpansion 1 f).order :=
    natCast_lt_order_of_forall_le hord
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
    have hden : denom (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) ((⟨z, hz⟩ : ℍ) : ℂ) =
        1 := by
      simp [denom, ModularGroup.T]
    rw [hden, _root_.one_zpow, mul_one] at h1
    have hEq : (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) = (⟨z + 1, hz1⟩ : ℍ) := by
      ext; simp [UpperHalfPlane.coe_vadd, add_comm]
    rwa [hEq] at h1
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]

/-- Helper: `(F ^ d) ∣[d * k] γ = (F ∣[k] γ) ^ d` for `γ : SL(2, ℤ)` and `d : ℕ`. -/
theorem pow_slash_SL2 (d : ℕ) (k : ℤ) (F : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (F ^ d) ∣[(d : ℤ) * k] γ = (F ∣[k] γ) ^ d := by
  induction d with
  | zero =>
    ext τ
    simp [SL_slash_apply]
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
    change qExpansion 1 (fun _ : ℍ ↦ (1 : ℂ)) = 1
    have hconst : cuspFunction 1 (fun _ : ℍ ↦ (1 : ℂ)) = fun _ : ℂ ↦ (1 : ℂ) := by
      ext q
      by_cases hq : q = 0
      · subst hq
        have h0 : cuspFunction 1 (fun _ : ℍ ↦ (1 : ℂ)) 0 =
            valueAtInfty (fun _ : ℍ ↦ (1 : ℂ)) :=
          cuspFunction_apply_zero one_pos
            (analyticAt_cuspFunction_zero one_pos (fun _ ↦ rfl) mdifferentiable_const
              (Filter.const_boundedAtFilter atImInfty (1 : ℂ)))
            (fun _ ↦ rfl)
        rw [h0]
        exact (tendsto_const_nhds (x := (1 : ℂ))).limUnder_eq
      · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq]
    ext n
    rw [qExpansion_coeff, hconst, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ n =>
      rw [iteratedDeriv_succ']
      simp [deriv_const']
  | succ m ih =>
    have hperm : Periodic ((F ^ m) ∘ ofComplex) 1 := by
      intro z
      simp only [Function.comp_apply, Pi.pow_apply]
      exact congrArg (· ^ m) (hper z)
    have hanFm : AnalyticAt ℂ (cuspFunction 1 (F ^ m)) 0 :=
      analyticAt_cuspFunction_zero one_pos hperm (hhol.pow m) (isBoundedAtImInfty_pow hbdd m)
    rw [pow_succ, pow_succ, UpperHalfPlane.qExpansion_mul hanFm hanF, ih]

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
        intro γ _
        rw [Nat.cast_mul, pow_slash_SL2]
        exact isBoundedAtImInfty_pow (hbdd γ) d }
  have hT_F : F ∣[(k : ℤ)] ModularGroup.T = F := by
    simpa [hχT] using hslash ⟨ModularGroup.T, T_mem_gamma0 N⟩
  have hbF : IsBoundedAtImInfty F := by simpa using hbdd 1
  have hqFd : qExpansion 1 (Fd : ℍ → ℂ) = (qExpansion 1 F) ^ d :=
    qExpansion_pow_of_analyticAt (periodic_one_of_slash_T hT_F) hhol hbF d
  have hFd_zero : Fd = 0 := by
    apply eq_zero_of_gamma0_sturm (N := N) (k := d * k)
    intro i hi
    rw [hqFd]
    apply PowerSeries.coeff_of_lt_order
    have hF_ord : (((k * dedekindPsi N) / 12 + 1 : ℕ) : ℕ∞) ≤ (qExpansion 1 F).order := by
      rw [PowerSeries.nat_le_order_iff]
      intro j hj
      exact hord j (Nat.lt_succ_iff.mp hj)
    have hpow_ord : ((d * ((k * dedekindPsi N) / 12 + 1) : ℕ) : ℕ∞) ≤ ((qExpansion 1 F) ^ d).order :=
      calc ((d * ((k * dedekindPsi N) / 12 + 1) : ℕ) : ℕ∞)
          = d • (((k * dedekindPsi N) / 12 + 1 : ℕ) : ℕ∞) := by
            rw [nsmul_eq_mul, Nat.cast_mul]
        _ ≤ d • (qExpansion 1 F).order := nsmul_le_nsmul_right hF_ord d
        _ ≤ ((qExpansion 1 F) ^ d).order := PowerSeries.le_order_pow _ d
    have hlt_nat : (d * k * dedekindPsi N) / 12 < d * ((k * dedekindPsi N) / 12 + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 12)]
      have hdiv : k * dedekindPsi N < 12 * ((k * dedekindPsi N) / 12 + 1) := by omega
      calc d * k * dedekindPsi N
          = d * (k * dedekindPsi N) := by ring
        _ < d * (12 * ((k * dedekindPsi N) / 12 + 1)) := Nat.mul_lt_mul_of_pos_left hdiv hd
        _ = d * ((k * dedekindPsi N) / 12 + 1) * 12 := by ring
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (lt_of_le_of_lt hi hlt_nat)) hpow_ord
  ext τ
  have hτ : (F τ) ^ d = 0 := congrFun (congrArg DFunLike.coe hFd_zero) τ
  exact eq_zero_of_pow_eq_zero hτ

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
  have hd_dvd : (d : ℤ) ∣ γ 1 0 :=
    (dvd_mul_right (d : ℤ) (M : ℤ)).trans (by simpa using hγ)
  obtain ⟨c', hc'⟩ := hd_dvd
  have hM_dvd : (M : ℤ) ∣ c' := by
    have h1 : (d : ℤ) * (M : ℤ) ∣ (d : ℤ) * c' := by
      rw [← hc']; simpa using hγ
    exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (NeZero.ne d))).mp h1
  let γ' : SL(2, ℤ) :=
    ⟨!![γ 0 0, (d : ℤ) * γ 0 1; c', γ 1 1], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdet := γ.2
      rw [Matrix.det_fin_two] at hdet
      rw [hc'] at hdet
      linear_combination hdet⟩
  have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma0 M := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hM_dvd
  refine ⟨γ', hγ'_mem, ?_⟩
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
  have hcoe : scaleLevel d f τ = ((d : ℂ) ^ (1 - k)) * ((f : ℍ → ℂ) ∣[k] scaleMatGL d) τ := rfl
  rw [hcoe, ModularForm.slash_def]
  dsimp only
  rw [scaleMatGL_sigma, scaleMatGL_smul, scaleMatGL_denom, scaleMatGL_det,
    _root_.one_zpow, mul_one, abs_of_pos hd_pos, Complex.ofReal_natCast]
  have hexp : (d : ℂ) ^ (1 - k) * (d : ℂ) ^ (k - 1) = 1 := by
    rw [← zpow_add₀ hd_ne, show (1 - k) + (k - 1) = 0 by ring, zpow_zero]
  rw [mul_comm (f _), ← mul_assoc, hexp, one_mul]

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
        Function.Periodic.qParam 1 τ ^ m) (scaleLevel d f τ) := by
    intro τ
    let τd : ℍ := ⟨(d : ℂ) * (τ : ℂ), by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      simp [hd_pos, τ.im_pos]⟩
    have h0 := UpperHalfPlane.hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_gamma0 M))
      f.holo' (ModularFormClass.bdd_at_infty f) τd
    have hqd : Function.Periodic.qParam 1 τd = (Function.Periodic.qParam 1 τ) ^ d := by
      simp only [Function.Periodic.qParam, τd, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1; ring
    have h0' : HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff n •
        Function.Periodic.qParam 1 τ ^ (d * n)) (scaleLevel d f τ) := by
      rw [scaleLevel_apply]
      convert h0 using 1
      ext n
      rw [hqd, ← pow_mul]
    refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ d * n)
      (fun a b h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h) ?_).mp ?_
    · intro m hm
      have hndvd : ¬ d ∣ m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
      rw [PowerSeries.coeff_expand_of_not_dvd d hd _ hndvd, zero_smul]
    · convert h0' using 1
      ext n
      rw [Function.comp_apply, PowerSeries.coeff_expand_mul]
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (scaleLevel d f : ℍ → ℂ))
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 (scaleLevel d f : ℍ → ℂ)).coeff m)
      0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  have heq := h2.eq_formalMultilinearSeries h1
  ext m
  have hm := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) heq
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hm

theorem qExpansion_scaleLevelSL2 (d : ℕ) [NeZero d] {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    qExpansion 1 (scaleLevelSL2 d f : ℍ → ℂ) = (qExpansion 1 f).expand d (NeZero.ne d) := by
  simpa [scaleLevelSL2] using qExpansion_scaleLevel d (restrictFromSL2 1 f)

/-- Pull back an identity in `ℂ⟦X⟧` along `Int.castRingHom ℂ` to `ℤ⟦X⟧`. -/
theorem powerSeries_eq_of_map_intCast_complex {P Q : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom ℂ) P = PowerSeries.map (Int.castRingHom ℂ) Q) :
    P = Q := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simpa using Int.cast_injective (α := ℂ) hn

/-- **Formal Power-Series `Γ₀(N)` Sturm-Bound Transfer**:
If `P, Q : ℤ⟦X⟧` have `PowerSeries.map (Int.castRingHom ℂ) (P - Q) = qExpansion 1 f` for some
`f : ModularForm (Gamma0 N) k`, and `P.coeff i = Q.coeff i` for all `i ≤ (k * dedekindPsi N) / 12`,
then `P = Q` in `ℤ⟦X⟧`! -/
theorem powerSeries_eq_of_gamma0_sturm {N : ℕ} [NeZero N] {k : ℕ}
    {P Q : ℤ⟦X⟧} {f : ModularForm (CongruenceSubgroup.Gamma0 N) (k : ℤ)}
    (hq : qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) (P - Q))
    (hcoeff : ∀ i ≤ (k * dedekindPsi N) / 12, P.coeff i = Q.coeff i) :
    P = Q := by
  have hf0 : f = 0 := by
    refine eq_zero_of_gamma0_sturm fun i hi ↦ ?_
    rw [hq, PowerSeries.coeff_map, map_sub, hcoeff i hi, sub_self, map_zero]
  have hq0 : qExpansion 1 (f : ℍ → ℂ) = 0 := by
    rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  rw [hq] at hq0
  have hsub : P - Q = 0 :=
    powerSeries_eq_of_map_intCast_complex (by simpa using hq0)
  exact sub_eq_zero.mp hsub

/-- Transfer a formal power-series identity from `ℤ⟦X⟧` to any `[CommRing R]` via `Int.castRingHom`. -/
theorem powerSeries_map_eq_of_int {R : Type*} [CommRing R] {P Q : ℤ⟦X⟧} (h : P = Q) :
    PowerSeries.map (Int.castRingHom R) P = PowerSeries.map (Int.castRingHom R) Q :=
  congrArg (PowerSeries.map (Int.castRingHom R)) h

end LevelRaising

end LostNotebook.Core.ModularSturm
