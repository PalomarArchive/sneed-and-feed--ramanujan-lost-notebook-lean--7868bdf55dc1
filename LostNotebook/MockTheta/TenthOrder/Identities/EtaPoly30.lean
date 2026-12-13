/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Gamma30Full

/-!
# Fast Factored `Γ₀(30)` `η`-Polynomial Engine (`EtaPoly30`)

Provides an algebraic polynomial representation `Poly8 = List Term8` over `E30` monomials
`(c, X^s, ∏_{δ∣30} J_δ^{a_δ})` with:
1. O(1) pure-integer validity checker `Term8.validB` (no `Finset` / `Nat.divisors` in kernel).
2. Automatic polynomial operations `p8Add`, `p8Scale`, `p8Mul`, `p8Collect` with exact
   evaluation homomorphisms `evalPoly8_*`.
3. Factored Sturm theorem `poly8_eq_zero_of_pAllZero`: checks `validB` on the collected
   weight-`k` list while verifying `pAllZero (6 * k)` on the **factored** `pMul` tree!
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular

namespace LostNotebook.MockTheta.TenthOrder

/-- Explicit 8-tuple of exponents `(a₁, a₂, a₃, a₅, a₆, a₁₀, a₁₅, a₃₀)` for `Γ₀(30)`. -/
structure E8 where
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a5 : ℤ
  a6 : ℤ
  a10 : ℤ
  a15 : ℤ
  a30 : ℤ
  deriving DecidableEq

/-- Exponent function `ℕ → ℤ` associated to `e : E8`. -/
def E8.toFn (e : E8) : ℕ → ℤ := e30 e.a1 e.a2 e.a3 e.a5 e.a6 e.a10 e.a15 e.a30

/-- Componentwise addition of `E8` exponent vectors. -/
def E8.add (x y : E8) : E8 :=
  ⟨x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3, x.a5 + y.a5,
   x.a6 + y.a6, x.a10 + y.a10, x.a15 + y.a15, x.a30 + y.a30⟩

/-- Pure-integer cusp valuation `24 * 30 * ord_c` for each `c ∣ 30` (zero `Finset`/`gcd`!). -/
def E8.cuspsNonneg (e : E8) : Bool :=
  -- c = 1: ∑ (30/d) * a_d
  (0 ≤ 30*e.a1 + 15*e.a2 + 10*e.a3 + 6*e.a5 + 5*e.a6 + 3*e.a10 + 2*e.a15 + e.a30) &&
  -- c = 2: ∑ gcd(d,2)^2 * (30/d) * a_d
  (0 ≤ 30*e.a1 + 60*e.a2 + 10*e.a3 + 6*e.a5 + 20*e.a6 + 12*e.a10 + 2*e.a15 + 4*e.a30) &&
  -- c = 3: ∑ gcd(d,3)^2 * (30/d) * a_d
  (0 ≤ 30*e.a1 + 15*e.a2 + 90*e.a3 + 6*e.a5 + 45*e.a6 + 3*e.a10 + 18*e.a15 + 9*e.a30) &&
  -- c = 5: ∑ gcd(d,5)^2 * (30/d) * a_d
  (0 ≤ 30*e.a1 + 15*e.a2 + 10*e.a3 + 150*e.a5 + 5*e.a6 + 75*e.a10 + 50*e.a15 + 25*e.a30) &&
  -- c = 6: ∑ gcd(d,6)^2 * (30/d) * a_d
  (0 ≤ 30*e.a1 + 60*e.a2 + 90*e.a3 + 6*e.a5 + 180*e.a6 + 12*e.a10 + 18*e.a15 + 36*e.a30) &&
  -- c = 10: ∑ gcd(d,10)^2 * (30/d) * a_d
  (0 ≤ 30*e.a1 + 60*e.a2 + 10*e.a3 + 150*e.a5 + 20*e.a6 + 300*e.a10 + 50*e.a15 + 100*e.a30) &&
  -- c = 15: ∑ gcd(d,15)^2 * (30/d) * a_d
  (0 ≤ 30*e.a1 + 15*e.a2 + 90*e.a3 + 150*e.a5 + 45*e.a6 + 75*e.a10 + 450*e.a15 + 225*e.a30) &&
  -- c = 30: ∑ d * a_d
  (0 ≤ e.a1 + 2*e.a2 + 3*e.a3 + 5*e.a5 + 6*e.a6 + 10*e.a10 + 15*e.a15 + 30*e.a30)

/-- Single term `c * X^s * E30(exp)` in `ℤ⟦X⟧`. -/
structure Term8 where
  coeff : ℤ
  exp : E8
  shift : ℕ

/-- Fast `Bool` validity check for `Term8` as a weight-`k` modular form on `Γ₀(30)`. -/
def Term8.validB (k : ℕ) (t : Term8) : Bool :=
  let e := t.exp
  let s1 := e.a1 + 2*e.a2 + 3*e.a3 + 5*e.a5 + 6*e.a6 + 10*e.a10 + 15*e.a15 + 30*e.a30
  let s2 := 30*e.a1 + 15*e.a2 + 10*e.a3 + 6*e.a5 + 5*e.a6 + 3*e.a10 + 2*e.a15 + e.a30
  let w  := e.a1 + e.a2 + e.a3 + e.a5 + e.a6 + e.a10 + e.a15 + e.a30
  (s1 == 24 * (t.shift : ℤ)) &&
  (s2 % 24 == 0) &&
  (w == 2 * (k : ℤ)) &&
  ((e.a2 + e.a6 + e.a10 + e.a30) % 2 == 0) &&
  ((e.a3 + e.a6 + e.a15 + e.a30) % 2 == 0) &&
  ((e.a5 + e.a10 + e.a15 + e.a30) % 2 == 0) &&
  e.cuspsNonneg

/-- Convert `Term8` to `EtaTerm30Full`. -/
def Term8.toFull (t : Term8) : EtaTerm30Full := ⟨t.coeff, t.exp.toFn, t.shift⟩

private lemma sum_div30 (f : ℕ → ℤ) :
    ∑ δ ∈ (30 : ℕ).divisors, f δ = f 1 + f 2 + f 3 + f 5 + f 6 + f 10 + f 15 + f 30 := by
  rw [show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  ring

private lemma etaCuspVal24N_30 (e : E8) :
    (etaCuspVal24N 30 e.toFn 1 = 30*e.a1 + 15*e.a2 + 10*e.a3 + 6*e.a5 + 5*e.a6 + 3*e.a10 + 2*e.a15 + e.a30) ∧
    (etaCuspVal24N 30 e.toFn 2 = 30*e.a1 + 60*e.a2 + 10*e.a3 + 6*e.a5 + 20*e.a6 + 12*e.a10 + 2*e.a15 + 4*e.a30) ∧
    (etaCuspVal24N 30 e.toFn 3 = 30*e.a1 + 15*e.a2 + 90*e.a3 + 6*e.a5 + 45*e.a6 + 3*e.a10 + 18*e.a15 + 9*e.a30) ∧
    (etaCuspVal24N 30 e.toFn 5 = 30*e.a1 + 15*e.a2 + 10*e.a3 + 150*e.a5 + 5*e.a6 + 75*e.a10 + 50*e.a15 + 25*e.a30) ∧
    (etaCuspVal24N 30 e.toFn 6 = 30*e.a1 + 60*e.a2 + 90*e.a3 + 6*e.a5 + 180*e.a6 + 12*e.a10 + 18*e.a15 + 36*e.a30) ∧
    (etaCuspVal24N 30 e.toFn 10 = 30*e.a1 + 60*e.a2 + 10*e.a3 + 150*e.a5 + 20*e.a6 + 300*e.a10 + 50*e.a15 + 100*e.a30) ∧
    (etaCuspVal24N 30 e.toFn 15 = 30*e.a1 + 15*e.a2 + 90*e.a3 + 150*e.a5 + 45*e.a6 + 75*e.a10 + 450*e.a15 + 225*e.a30) ∧
    (etaCuspVal24N 30 e.toFn 30 = 30*(e.a1 + 2*e.a2 + 3*e.a3 + 5*e.a5 + 6*e.a6 + 10*e.a10 + 15*e.a15 + 30*e.a30)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold etaCuspVal24N
    rw [sum_div30]
    simp only [E8.toFn, e30, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceDiv, Nat.reduceGcd]
    push_cast
    ring

private lemma mod2_offset_all (a1 a2 a3 a5 a6 a10 a15 a30 : ℤ)
    (hw : (a1 + a2 + a3 + a5 + a6 + a10 + a15 + a30) % 2 = 0)
    (hp2 : (a2 + a6 + a10 + a30) % 2 = 0)
    (hp3 : (a3 + a6 + a15 + a30) % 2 = 0)
    (hp5 : (a5 + a10 + a15 + a30) % 2 = 0) :
    let b1 := a5 % 2
    let b2 := a10 % 2
    let b3 := (a30 + a10) % 2
    let b4 := (a6 + a30) % 2
    (a1 - (b1 - 2 * b3 - b4)) % 2 = 0 ∧
    (a2 - (b2 + 4 * b3 - b4)) % 2 = 0 ∧
    (a3 - (b1 - b3 + 3 * b4)) % 2 = 0 ∧
    (a5 - b1) % 2 = 0 ∧
    (a6 - (b2 + b3 + 3 * b4)) % 2 = 0 ∧
    (a10 - b2) % 2 = 0 ∧
    (a15 - (b1 + 3 * b3)) % 2 = 0 ∧
    (a30 - (b2 - b3)) % 2 = 0 := by
  intro b1 b2 b3 b4
  have h1 : b1 = a5 % 2 := rfl
  have h2 : b2 = a10 % 2 := rfl
  have h3 : b3 = (a30 + a10) % 2 := rfl
  have h4 : b4 = (a6 + a30) % 2 := rfl
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma Term8.valid_of_validB (k : ℕ) (t : Term8) (hk : Even k) (h : t.validB k = true) :
    t.toFull.Valid k := by
  unfold Term8.validB E8.cuspsNonneg at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hw⟩, hp2⟩, hp3⟩, hp5⟩,
    ⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc5⟩, hc6⟩, hc10⟩, hc15⟩, hc30⟩⟩
  set e := t.exp
  have hcusp_eq := etaCuspVal24N_30 e
  have hfn : ∀ d, e.toFn d = e30 e.a1 e.a2 e.a3 e.a5 e.a6 e.a10 e.a15 e.a30 d := fun _ ↦ rfl
  unfold EtaTerm30Full.Valid Term8.toFull
  dsimp only
  have hsum1 : ∑ δ ∈ (30 : ℕ).divisors, (δ : ℤ) * e.toFn δ = 24 * (t.shift : ℤ) := by
    rw [sum_div30]
    simp only [hfn, e30, ↓reduceIte, Nat.reduceEqDiff, Nat.cast_one, Nat.cast_ofNat]
    linarith
  have hcusps : ∀ c ∈ (30 : ℕ).divisors, 0 ≤ etaCuspVal24N 30 e.toFn c := by
    intro c hc
    rw [show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.2.2.2.1]
    rcases Finset.mem_singleton.mp hc with rfl; · linarith [hcusp_eq.2.2.2.2.2.2.2]
  have hval_eval : e.toFn 1 = e.a1 ∧ e.toFn 2 = e.a2 ∧ e.toFn 3 = e.a3 ∧ e.toFn 5 = e.a5 ∧
      e.toFn 6 = e.a6 ∧ e.toFn 10 = e.a10 ∧ e.toFn 15 = e.a15 ∧ e.toFn 30 = e.a30 := by
    simp [hfn, e30]
  have hflag : ∀ (x : ℤ), (if x % 2 ≠ 0 then (1 : ℤ) else 0) = x % 2 := fun x ↦ by
    by_cases hx : x % 2 = 0
    · simp [hx]
    · have hx1 : x % 2 = 1 := by omega
      simp [hx1]
  have hif_mul : ∀ (P : Prop) [Decidable P] (v : ℤ),
      (if P then v else 0) = (if P then (1 : ℤ) else 0) * v := fun P _ v ↦ by
    by_cases hP : P <;> simp [hP]
  let b1 : ℤ := e.a5 % 2
  let b2 : ℤ := e.a10 % 2
  let b3 : ℤ := (e.a30 + e.a10) % 2
  let b4 : ℤ := (e.a6 + e.a30) % 2
  have hoff_gen : ∀ δ, fullOffset30 e.toFn δ =
      b1 * r15_30 δ + b2 * r30_30 δ + b3 * r36_gen δ + b4 * r6_30 δ := fun δ ↦ by
    unfold fullOffset30
    rw [hval_eval.2.2.2.1, hval_eval.2.2.2.2.1, hval_eval.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2,
      hif_mul _ (r15_30 δ), hif_mul _ (r30_30 δ), hif_mul _ (r36_gen δ), hif_mul _ (r6_30 δ),
      hflag, hflag, hflag, hflag]
  have hoff :
      fullOffset30 e.toFn 1 = b1 - 2 * b3 - b4 ∧
      fullOffset30 e.toFn 2 = b2 + 4 * b3 - b4 ∧
      fullOffset30 e.toFn 3 = b1 - b3 + 3 * b4 ∧
      fullOffset30 e.toFn 5 = b1 ∧
      fullOffset30 e.toFn 6 = b2 + b3 + 3 * b4 ∧
      fullOffset30 e.toFn 10 = b2 ∧
      fullOffset30 e.toFn 15 = b1 + 3 * b3 ∧
      fullOffset30 e.toFn 30 = b2 - b3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hoff_gen]
      simp only [r15_30, r30_30, r36_gen, r6_30, e30, ↓reduceIte, Nat.reduceEqDiff]
      ring
  have hfw : fullWeight30 e.toFn = 2 * b1 + 2 * b2 + 2 * b3 + 2 * b4 := by
    unfold fullWeight30
    rw [hval_eval.2.2.2.1, hval_eval.2.2.2.2.1, hval_eval.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2,
      hif_mul _ 2, hif_mul _ 2, hif_mul _ 2, hif_mul _ 2, hflag, hflag, hflag, hflag]
    ring
  clear hcusp_eq hc1 hc2 hc3 hc5 hc6 hc10 hc15 hc30 hoff_gen hflag hif_mul
  have hev_all :
      (e.a1 - fullOffset30 e.toFn 1) % 2 = 0 ∧
      (e.a2 - fullOffset30 e.toFn 2) % 2 = 0 ∧
      (e.a3 - fullOffset30 e.toFn 3) % 2 = 0 ∧
      (e.a5 - fullOffset30 e.toFn 5) % 2 = 0 ∧
      (e.a6 - fullOffset30 e.toFn 6) % 2 = 0 ∧
      (e.a10 - fullOffset30 e.toFn 10) % 2 = 0 ∧
      (e.a15 - fullOffset30 e.toFn 15) % 2 = 0 ∧
      (e.a30 - fullOffset30 e.toFn 30) % 2 = 0 := by
    rw [hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2]
    exact mod2_offset_all e.a1 e.a2 e.a3 e.a5 e.a6 e.a10 e.a15 e.a30
      (by rw [hw]; omega) hp2 hp3 hp5
  have hdiv2 : ∀ x : ℤ, x % 2 = 0 → x = 2 * (x / 2) := fun x hx ↦
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx)).symm
  have h12 : ∀ x : ℤ, x % 2 = 0 → 2 * (x / 2) = x := fun x hx ↦
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx)
  obtain ⟨k2, rfl⟩ := hk
  refine ⟨hsum1, hcusps, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    rw [show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide] at hδ
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.1]; exact hdiv2 _ hev_all.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.1]; exact hdiv2 _ hev_all.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.1]; exact hdiv2 _ hev_all.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.2.2.2.1
    rcases Finset.mem_singleton.mp hδ with rfl; · rw [hval_eval.2.2.2.2.2.2.2]; exact hdiv2 _ hev_all.2.2.2.2.2.2.2
  · rw [sum_div30, hval_eval.1, hval_eval.2.1, hval_eval.2.2.1, hval_eval.2.2.2.1,
      hval_eval.2.2.2.2.1, hval_eval.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2,
      hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2, hfw]
    have ha1 := h12 _ (hoff.1 ▸ hev_all.1)
    have ha2 := h12 _ (hoff.2.1 ▸ hev_all.2.1)
    have ha3 := h12 _ (hoff.2.2.1 ▸ hev_all.2.2.1)
    have ha5 := h12 _ (hoff.2.2.2.1 ▸ hev_all.2.2.2.1)
    have ha6 := h12 _ (hoff.2.2.2.2.1 ▸ hev_all.2.2.2.2.1)
    have ha10 := h12 _ (hoff.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.1)
    have ha15 := h12 _ (hoff.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.1)
    have ha30 := h12 _ (hoff.2.2.2.2.2.2.2 ▸ hev_all.2.2.2.2.2.2.2)
    push_cast at hw ⊢
    linarith
  · rw [hfw]; refine ⟨(k2 : ℤ) - b1 - b2 - b3 - b4, ?_⟩; push_cast; ring
  · rw [sum_div30, hval_eval.1, hval_eval.2.1, hval_eval.2.2.1, hval_eval.2.2.2.1,
      hval_eval.2.2.2.2.1, hval_eval.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2,
      hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2]
    have ha1 := h12 _ (hoff.1 ▸ hev_all.1)
    have ha2 := h12 _ (hoff.2.1 ▸ hev_all.2.1)
    have ha3 := h12 _ (hoff.2.2.1 ▸ hev_all.2.2.1)
    have ha5 := h12 _ (hoff.2.2.2.1 ▸ hev_all.2.2.2.1)
    have ha6 := h12 _ (hoff.2.2.2.2.1 ▸ hev_all.2.2.2.2.1)
    have ha10 := h12 _ (hoff.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.1)
    have ha15 := h12 _ (hoff.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.1)
    have ha30 := h12 _ (hoff.2.2.2.2.2.2.2 ▸ hev_all.2.2.2.2.2.2.2)
    refine ⟨(t.shift : ℤ) - b1 - 2 * b2 - b3 - b4, ?_⟩
    norm_num; linarith
  · rw [sum_div30, hval_eval.1, hval_eval.2.1, hval_eval.2.2.1, hval_eval.2.2.2.1,
      hval_eval.2.2.2.2.1, hval_eval.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2,
      hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2]
    obtain ⟨m2, hm2⟩ : ∃ m2 : ℤ, 30 * e.a1 + 15 * e.a2 + 10 * e.a3 + 6 * e.a5 + 5 * e.a6 +
        3 * e.a10 + 2 * e.a15 + e.a30 = 24 * m2 := Int.dvd_of_emod_eq_zero hs2
    have ha1 := h12 _ (hoff.1 ▸ hev_all.1)
    have ha2 := h12 _ (hoff.2.1 ▸ hev_all.2.1)
    have ha3 := h12 _ (hoff.2.2.1 ▸ hev_all.2.2.1)
    have ha5 := h12 _ (hoff.2.2.2.1 ▸ hev_all.2.2.2.1)
    have ha6 := h12 _ (hoff.2.2.2.2.1 ▸ hev_all.2.2.2.2.1)
    have ha10 := h12 _ (hoff.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.1)
    have ha15 := h12 _ (hoff.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.1)
    have ha30 := h12 _ (hoff.2.2.2.2.2.2.2 ▸ hev_all.2.2.2.2.2.2.2)
    refine ⟨m2 - 2 * b1 - b2, ?_⟩
    norm_num; linarith

/-! ### `Poly8` Operations and Evaluation Homomorphisms -/

abbrev Poly8 := List Term8

noncomputable def evalTerm8 (t : Term8) : ℤ⟦X⟧ :=
  (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * E30 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a5
    t.exp.a6 t.exp.a10 t.exp.a15 t.exp.a30)

noncomputable def evalPoly8 (l : Poly8) : ℤ⟦X⟧ := (l.map evalTerm8).sum

def p8Add (l1 l2 : Poly8) : Poly8 := l1 ++ l2

def p8Scale (c : ℤ) (l : Poly8) : Poly8 :=
  if c = 0 then [] else l.map fun t ↦ ⟨c * t.coeff, t.exp, t.shift⟩

def p8MulTerm (t : Term8) (l : Poly8) : Poly8 :=
  l.map fun u ↦ ⟨t.coeff * u.coeff, t.exp.add u.exp, t.shift + u.shift⟩

def p8Mul (l1 l2 : Poly8) : Poly8 :=
  l1.flatMap fun t ↦ p8MulTerm t l2

def p8Insert (t : Term8) : Poly8 → Poly8
  | [] => if t.coeff = 0 then [] else [t]
  | u :: us =>
      if t.exp == u.exp && t.shift == u.shift then
        let c := t.coeff + u.coeff
        if c = 0 then us else ⟨c, u.exp, u.shift⟩ :: us
      else u :: p8Insert t us

def p8Collect (l : Poly8) : Poly8 := l.foldl (fun acc t ↦ p8Insert t acc) []

lemma evalPoly8_p8Add (l1 l2 : Poly8) :
    evalPoly8 (p8Add l1 l2) = evalPoly8 l1 + evalPoly8 l2 := by
  simp [evalPoly8, p8Add]

lemma evalPoly8_p8Scale (c : ℤ) (l : Poly8) :
    evalPoly8 (p8Scale c l) = (c : ℤ⟦X⟧) * evalPoly8 l := by
  unfold p8Scale
  split_ifs with hc
  · subst hc; simp [evalPoly8]
  · induction l with
    | nil => simp [evalPoly8]
    | cons t ts ih =>
      simp only [evalPoly8, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, mul_add]
      congr 1
      simp only [evalTerm8, Int.cast_mul]; ring

private lemma evalTerm8_mul (t u : Term8) :
    evalTerm8 ⟨t.coeff * u.coeff, t.exp.add u.exp, t.shift + u.shift⟩ =
      evalTerm8 t * evalTerm8 u := by
  simp only [evalTerm8, E8.add, Int.cast_mul, pow_add, ← E30_mul]
  ring

lemma evalPoly8_p8MulTerm (t : Term8) (l : Poly8) :
    evalPoly8 (p8MulTerm t l) = evalTerm8 t * evalPoly8 l := by
  induction l with
  | nil => simp [evalPoly8, p8MulTerm]
  | cons u us ih =>
    simp only [evalPoly8, p8MulTerm, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalTerm8_mul, ih]; ring

lemma evalPoly8_p8Mul (l1 l2 : Poly8) :
    evalPoly8 (p8Mul l1 l2) = evalPoly8 l1 * evalPoly8 l2 := by
  induction l1 with
  | nil => simp [evalPoly8, p8Mul]
  | cons t ts ih =>
    simp only [evalPoly8, p8Mul, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [show (List.map evalTerm8 (p8MulTerm t l2)).sum = evalPoly8 (p8MulTerm t l2) from rfl,
      evalPoly8_p8MulTerm, ih]
    unfold evalPoly8; ring

private lemma evalPoly8_p8Insert (t : Term8) (l : Poly8) :
    evalPoly8 (p8Insert t l) = evalTerm8 t + evalPoly8 l := by
  induction l with
  | nil =>
    unfold p8Insert
    split_ifs with hc
    · simp [evalPoly8, evalTerm8, hc]
    · simp [evalPoly8]
  | cons u us ih =>
    unfold p8Insert
    by_cases hmatch : (t.exp == u.exp && t.shift == u.shift) = true
    · rw [ite_eq_left hmatch]
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨he, hs⟩
      by_cases hzero : t.coeff + u.coeff = 0
      · rw [ite_eq_left hzero]
        have htu : evalTerm8 t + evalTerm8 u = 0 := by
          simp only [evalTerm8, he, hs]
          set M : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ u.shift * E30 u.exp.a1 u.exp.a2 u.exp.a3 u.exp.a5
            u.exp.a6 u.exp.a10 u.exp.a15 u.exp.a30
          calc (t.coeff : ℤ⟦X⟧) * M + (u.coeff : ℤ⟦X⟧) * M
              = ((t.coeff + u.coeff : ℤ) : ℤ⟦X⟧) * M := by push_cast; ring
            _ = 0 := by rw [hzero]; simp
        simp only [evalPoly8, List.map_cons, List.sum_cons]
        linear_combination -htu
      · rw [ite_eq_right hzero]
        simp only [evalPoly8, List.map_cons, List.sum_cons, evalTerm8, he, hs, Int.cast_add]
        ring
    · rw [ite_eq_right hmatch]
      simp only [evalPoly8, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

lemma evalPoly8_p8Collect (l : Poly8) : evalPoly8 (p8Collect l) = evalPoly8 l := by
  have hgen : ∀ (xs acc : Poly8), evalPoly8 (xs.foldl (fun a t ↦ p8Insert t a) acc) =
      evalPoly8 acc + evalPoly8 xs := by
    intro xs
    induction xs with
    | nil => intro acc; simp [evalPoly8]
    | cons t ts ih =>
      intro acc
      rw [List.foldl_cons, ih, evalPoly8_p8Insert]
      simp only [evalPoly8, List.map_cons, List.sum_cons]; ring
  simpa [p8Collect, evalPoly8] using hgen l []

/-! ### Factored `pMul` Evaluator & Master `Poly8` Sturm Theorem -/

/-- Fast sparse `O(B^2)` evaluator for a small `Poly8` using the `B ≤ 60` partition certificate. -/
def pEvalPoly8 (B : ℕ) (l : Poly8) : List ℤ :=
  pEtaCombo30 B (l.map Term8.toFull)

lemma matchesUpTo_pEvalPoly8 {B : ℕ} (hB : B ≤ 60) (l : Poly8) :
    MatchesUpTo B (evalPoly8 l) (pEvalPoly8 B l) := by
  have h := matchesUpTo_pEtaCombo30 hB (l.map Term8.toFull)
  have heq : ((l.map Term8.toFull).map fun t ↦ (t.coeff : ℤ⟦X⟧) *
      ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum = evalPoly8 l := by
    simp only [List.map_map, Function.comp_def]; rfl
  rwa [heq] at h

/-- **Factored `Γ₀(30)` Master Sturm Theorem**: proves `evalPoly8 l = 0` from:
1. `hval : l.all (Term8.validB k) = true` (pure 8-tuple integer check — 0.02s!)
2. `hp : MatchesUpTo (6 * k) (evalPoly8 l) p` (evaluated on a **factored** `pMul` tree!)
3. `hz : pAllZero (6 * k) p = true` (single kernel pass on the factored tree — ~1s!) -/
theorem poly8_eq_zero_of_pAllZero (k : ℕ) (hk_even : Even k) (l : Poly8) (p : List ℤ)
    (hval : l.all (Term8.validB k) = true)
    (hp : MatchesUpTo (6 * k) (evalPoly8 l) p)
    (hz : pAllZero (6 * k) p = true) :
    evalPoly8 l = 0 := by
  let ts := l.map Term8.toFull
  have heq : (ts.map fun t ↦ (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 30 t.exp)).sum =
      evalPoly8 l := by
    simp only [ts, List.map_map, Function.comp_def]; rfl
  rw [← heq]
  refine etaSum30Full_of_coeff_zero k ts ?_ ?_
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact u.valid_of_validB k hk_even (List.all_eq_true.mp hval u hu)
  · intro i hi
    rw [heq, hp i hi]
    exact ztCoeff_eq_zero_of_pAllZero hz i hi

end LostNotebook.MockTheta.TenthOrder
