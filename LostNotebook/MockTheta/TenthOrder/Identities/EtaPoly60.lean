/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Identities.Gamma60Full
public import LostNotebook.MockTheta.TenthOrder.Identities.Theta34Certs

/-!
# Fast Factored `Γ₀(60)` `η`-Polynomial & Sparse-Euler `B = 96` Sturm Engine (`EtaPoly60`)

Provides:
1. `E12` exponent 12-tuple `(a₁, a₂, a₃, a₄, a₅, a₆, a₁₀, a₁₂, a₁₅, a₂₀, a₃₀, a₆₀)` and `Term12`
   with O(1) pure-integer validity checker `Term12.validB` (zero `Finset`/`gcd` in kernel).
2. Automatic polynomial algebra `p12Add`, `p12Scale`, `p12Mul`, `p12Collect`, `p12ShiftExp` with
   exact evaluation homomorphisms `evalPoly12_*`.
3. Zero-multiplication sparse-Euler `B = 96` evaluator `pEvalPosPoly12` (`sJ1_96..sJ60_96`) and
   denominator-clearing leaf certificate `matchesUpTo_of_clear_pos60`.
4. Cached-leaf factored AST `P12Expr` and master Sturm theorem `P12Expr.eval_eq_zero` up to
   weight `k ≤ 8` (`B = 12 * k ≤ 96`) on `Γ₀(60)`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook LostNotebook.Core.ModularSturm LostNotebook.Wave3.SturmModular

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 1: `E12`, `Term12`, and O(1) Pure-Integer `Γ₀(60)` Validity Checker -/

/-- Explicit 12-tuple of exponents `(a₁, a₂, a₃, a₄, a₅, a₆, a₁₀, a₁₂, a₁₅, a₂₀, a₃₀, a₆₀)`. -/
structure E12 where
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a10 : ℤ
  a12 : ℤ
  a15 : ℤ
  a20 : ℤ
  a30 : ℤ
  a60 : ℤ
  deriving DecidableEq

/-- Exponent function `ℕ → ℤ` associated to `e : E12`. -/
def E12.toFn (e : E12) : ℕ → ℤ :=
  e60 e.a1 e.a2 e.a3 e.a4 e.a5 e.a6 e.a10 e.a12 e.a15 e.a20 e.a30 e.a60

/-- Componentwise addition of `E12` exponent vectors. -/
def E12.add (x y : E12) : E12 :=
  ⟨x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3, x.a4 + y.a4, x.a5 + y.a5, x.a6 + y.a6,
   x.a10 + y.a10, x.a12 + y.a12, x.a15 + y.a15, x.a20 + y.a20, x.a30 + y.a30, x.a60 + y.a60⟩

/-- Checks all 12 exponents of `e : E12` are nonnegative. -/
def E12.allNonneg (e : E12) : Bool :=
  (0 ≤ e.a1) && (0 ≤ e.a2) && (0 ≤ e.a3) && (0 ≤ e.a4) && (0 ≤ e.a5) && (0 ≤ e.a6) &&
  (0 ≤ e.a10) && (0 ≤ e.a12) && (0 ≤ e.a15) && (0 ≤ e.a20) && (0 ≤ e.a30) && (0 ≤ e.a60)

/-- Pure-integer cusp valuation `∑ gcd(c, d)^2 * (60/d) * a_d ≥ 0` for each `c ∣ 60`. -/
def E12.cuspsNonneg (e : E12) : Bool :=
  (0 ≤ 60*e.a1 + 30*e.a2 + 20*e.a3 + 15*e.a4 + 12*e.a5 + 10*e.a6 + 6*e.a10 + 5*e.a12 + 4*e.a15 + 3*e.a20 + 2*e.a30 + e.a60) &&
  (0 ≤ 60*e.a1 + 120*e.a2 + 20*e.a3 + 60*e.a4 + 12*e.a5 + 40*e.a6 + 24*e.a10 + 20*e.a12 + 4*e.a15 + 12*e.a20 + 8*e.a30 + 4*e.a60) &&
  (0 ≤ 60*e.a1 + 30*e.a2 + 180*e.a3 + 15*e.a4 + 12*e.a5 + 90*e.a6 + 6*e.a10 + 45*e.a12 + 36*e.a15 + 3*e.a20 + 18*e.a30 + 9*e.a60) &&
  (0 ≤ 60*e.a1 + 120*e.a2 + 20*e.a3 + 240*e.a4 + 12*e.a5 + 40*e.a6 + 24*e.a10 + 80*e.a12 + 4*e.a15 + 48*e.a20 + 8*e.a30 + 16*e.a60) &&
  (0 ≤ 60*e.a1 + 30*e.a2 + 20*e.a3 + 15*e.a4 + 300*e.a5 + 10*e.a6 + 150*e.a10 + 5*e.a12 + 100*e.a15 + 75*e.a20 + 50*e.a30 + 25*e.a60) &&
  (0 ≤ 60*e.a1 + 120*e.a2 + 180*e.a3 + 60*e.a4 + 12*e.a5 + 360*e.a6 + 24*e.a10 + 180*e.a12 + 36*e.a15 + 12*e.a20 + 72*e.a30 + 36*e.a60) &&
  (0 ≤ 60*e.a1 + 120*e.a2 + 20*e.a3 + 60*e.a4 + 300*e.a5 + 40*e.a6 + 600*e.a10 + 20*e.a12 + 100*e.a15 + 300*e.a20 + 200*e.a30 + 100*e.a60) &&
  (0 ≤ 60*e.a1 + 120*e.a2 + 180*e.a3 + 240*e.a4 + 12*e.a5 + 360*e.a6 + 24*e.a10 + 720*e.a12 + 36*e.a15 + 48*e.a20 + 72*e.a30 + 144*e.a60) &&
  (0 ≤ 60*e.a1 + 30*e.a2 + 180*e.a3 + 15*e.a4 + 300*e.a5 + 90*e.a6 + 150*e.a10 + 45*e.a12 + 900*e.a15 + 75*e.a20 + 450*e.a30 + 225*e.a60) &&
  (0 ≤ 60*e.a1 + 120*e.a2 + 20*e.a3 + 240*e.a4 + 300*e.a5 + 40*e.a6 + 600*e.a10 + 80*e.a12 + 100*e.a15 + 1200*e.a20 + 200*e.a30 + 400*e.a60) &&
  (0 ≤ 60*e.a1 + 120*e.a2 + 180*e.a3 + 60*e.a4 + 300*e.a5 + 360*e.a6 + 600*e.a10 + 180*e.a12 + 900*e.a15 + 300*e.a20 + 1800*e.a30 + 900*e.a60) &&
  (0 ≤ e.a1 + 2*e.a2 + 3*e.a3 + 4*e.a4 + 5*e.a5 + 6*e.a6 + 10*e.a10 + 12*e.a12 + 15*e.a15 + 20*e.a20 + 30*e.a30 + 60*e.a60)

/-- Single term `c * X^s * E60(exp)` in `ℤ⟦X⟧`. -/
structure Term12 where
  coeff : ℤ
  exp : E12
  shift : ℕ

/-- Fast `Bool` validity check for `Term12` as a weight-`k` modular form on `Γ₀(60)`. -/
def Term12.validB (k : ℕ) (t : Term12) : Bool :=
  let e := t.exp
  let s1 := e.a1 + 2*e.a2 + 3*e.a3 + 4*e.a4 + 5*e.a5 + 6*e.a6 +
            10*e.a10 + 12*e.a12 + 15*e.a15 + 20*e.a20 + 30*e.a30 + 60*e.a60
  let s2 := 60*e.a1 + 30*e.a2 + 20*e.a3 + 15*e.a4 + 12*e.a5 + 10*e.a6 +
            6*e.a10 + 5*e.a12 + 4*e.a15 + 3*e.a20 + 2*e.a30 + e.a60
  let w  := e.a1 + e.a2 + e.a3 + e.a4 + e.a5 + e.a6 +
            e.a10 + e.a12 + e.a15 + e.a20 + e.a30 + e.a60
  (s1 == 24 * (t.shift : ℤ)) &&
  (s2 % 24 == 0) &&
  (w == 2 * (k : ℤ)) &&
  ((e.a2 + e.a6 + e.a10 + e.a30) % 2 == 0) &&
  ((e.a3 + e.a6 + e.a12 + e.a15 + e.a30 + e.a60) % 2 == 0) &&
  ((e.a5 + e.a10 + e.a15 + e.a20 + e.a30 + e.a60) % 2 == 0) &&
  e.cuspsNonneg

/-- Convert `Term12` to `EtaTerm60Full`. -/
def Term12.toFull (t : Term12) : EtaTerm60Full := ⟨t.coeff, t.exp.toFn, t.shift⟩

private lemma sum_div60 (f : ℕ → ℤ) :
    ∑ δ ∈ (60 : ℕ).divisors, f δ =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 10 + f 12 + f 15 + f 20 + f 30 + f 60 := by
  rw [show (60 : ℕ).divisors = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  ring

private lemma etaCuspVal24N_60 (e : E12) :
    (etaCuspVal24N 60 e.toFn 1 = 60*e.a1 + 30*e.a2 + 20*e.a3 + 15*e.a4 + 12*e.a5 + 10*e.a6 + 6*e.a10 + 5*e.a12 + 4*e.a15 + 3*e.a20 + 2*e.a30 + e.a60) ∧
    (etaCuspVal24N 60 e.toFn 2 = 60*e.a1 + 120*e.a2 + 20*e.a3 + 60*e.a4 + 12*e.a5 + 40*e.a6 + 24*e.a10 + 20*e.a12 + 4*e.a15 + 12*e.a20 + 8*e.a30 + 4*e.a60) ∧
    (etaCuspVal24N 60 e.toFn 3 = 60*e.a1 + 30*e.a2 + 180*e.a3 + 15*e.a4 + 12*e.a5 + 90*e.a6 + 6*e.a10 + 45*e.a12 + 36*e.a15 + 3*e.a20 + 18*e.a30 + 9*e.a60) ∧
    (etaCuspVal24N 60 e.toFn 4 = 60*e.a1 + 120*e.a2 + 20*e.a3 + 240*e.a4 + 12*e.a5 + 40*e.a6 + 24*e.a10 + 80*e.a12 + 4*e.a15 + 48*e.a20 + 8*e.a30 + 16*e.a60) ∧
    (etaCuspVal24N 60 e.toFn 5 = 60*e.a1 + 30*e.a2 + 20*e.a3 + 15*e.a4 + 300*e.a5 + 10*e.a6 + 150*e.a10 + 5*e.a12 + 100*e.a15 + 75*e.a20 + 50*e.a30 + 25*e.a60) ∧
    (etaCuspVal24N 60 e.toFn 6 = 60*e.a1 + 120*e.a2 + 180*e.a3 + 60*e.a4 + 12*e.a5 + 360*e.a6 + 24*e.a10 + 180*e.a12 + 36*e.a15 + 12*e.a20 + 72*e.a30 + 36*e.a60) ∧
    (etaCuspVal24N 60 e.toFn 10 = 60*e.a1 + 120*e.a2 + 20*e.a3 + 60*e.a4 + 300*e.a5 + 40*e.a6 + 600*e.a10 + 20*e.a12 + 100*e.a15 + 300*e.a20 + 200*e.a30 + 100*e.a60) ∧
    (etaCuspVal24N 60 e.toFn 12 = 60*e.a1 + 120*e.a2 + 180*e.a3 + 240*e.a4 + 12*e.a5 + 360*e.a6 + 24*e.a10 + 720*e.a12 + 36*e.a15 + 48*e.a20 + 72*e.a30 + 144*e.a60) ∧
    (etaCuspVal24N 60 e.toFn 15 = 60*e.a1 + 30*e.a2 + 180*e.a3 + 15*e.a4 + 300*e.a5 + 90*e.a6 + 150*e.a10 + 45*e.a12 + 900*e.a15 + 75*e.a20 + 450*e.a30 + 225*e.a60) ∧
    (etaCuspVal24N 60 e.toFn 20 = 60*e.a1 + 120*e.a2 + 20*e.a3 + 240*e.a4 + 300*e.a5 + 40*e.a6 + 600*e.a10 + 80*e.a12 + 100*e.a15 + 1200*e.a20 + 200*e.a30 + 400*e.a60) ∧
    (etaCuspVal24N 60 e.toFn 30 = 60*e.a1 + 120*e.a2 + 180*e.a3 + 60*e.a4 + 300*e.a5 + 360*e.a6 + 600*e.a10 + 180*e.a12 + 900*e.a15 + 300*e.a20 + 1800*e.a30 + 900*e.a60) ∧
    (etaCuspVal24N 60 e.toFn 60 = 60*(e.a1 + 2*e.a2 + 3*e.a3 + 4*e.a4 + 5*e.a5 + 6*e.a6 + 10*e.a10 + 12*e.a12 + 15*e.a15 + 20*e.a20 + 30*e.a30 + 60*e.a60)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold etaCuspVal24N
    rw [sum_div60]
    simp only [E12.toFn, e60, Nat.reduceDiv, Nat.reduceGcd]
    push_cast
    ring

private lemma mod2_offset_all60 (a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 : ℤ)
    (hs1 : (a1 + a3 + a5 + a15) % 2 = 0)
    (hs2 : (a4 + a12 + a20 + a60) % 2 = 0)
    (hp2 : (a2 + a6 + a10 + a30) % 2 = 0)
    (hp3 : (a3 + a6 + a12 + a15 + a30 + a60) % 2 = 0)
    (hp5 : (a5 + a10 + a15 + a20 + a30 + a60) % 2 = 0) :
    let b1 := a5 % 2
    let b2 := a20 % 2
    let b3 := a10 % 2
    let b4 := (a15 + a5) % 2
    let b5 := (a60 + a20) % 2
    let b6 := (a3 + a15) % 2
    let b7 := (a12 + a60) % 2
    (a1 - (b1 - 2 * b4 - b6)) % 2 = 0 ∧
    (a2 - (b3 + 4 * b4 - 2 * b5 - b6 - b7)) % 2 = 0 ∧
    (a3 - (b1 - b4 + 3 * b6)) % 2 = 0 ∧
    (a4 - (b2 + 4 * b5 - b7)) % 2 = 0 ∧
    (a5 - b1) % 2 = 0 ∧
    (a6 - (b3 + b4 - b5 + 3 * b6 + 3 * b7)) % 2 = 0 ∧
    (a10 - b3) % 2 = 0 ∧
    (a12 - (b2 + b5 + 3 * b7)) % 2 = 0 ∧
    (a15 - (b1 + 3 * b4)) % 2 = 0 ∧
    (a20 - b2) % 2 = 0 ∧
    (a30 - (b3 - b4 + 3 * b5)) % 2 = 0 ∧
    (a60 - (b2 - b5)) % 2 = 0 := by
  intro b1 b2 b3 b4 b5 b6 b7
  have e5 : (a5 - b1) % 2 = 0 := by dsimp [b1]; omega
  have e20 : (a20 - b2) % 2 = 0 := by dsimp [b2]; omega
  have e10 : (a10 - b3) % 2 = 0 := by dsimp [b3]; omega
  have e15 : (a15 - (b1 + 3 * b4)) % 2 = 0 := by dsimp [b1, b4]; omega
  have e60 : (a60 - (b2 - b5)) % 2 = 0 := by dsimp [b2, b5]; omega
  have e3 : (a3 - (b1 - b4 + 3 * b6)) % 2 = 0 := by dsimp [b1, b4, b6]; omega
  have e12 : (a12 - (b2 + b5 + 3 * b7)) % 2 = 0 := by dsimp [b2, b5, b7]; omega
  have e1 : (a1 - (b1 - 2 * b4 - b6)) % 2 = 0 := by omega
  have e4 : (a4 - (b2 + 4 * b5 - b7)) % 2 = 0 := by omega
  have e30 : (a30 - (b3 - b4 + 3 * b5)) % 2 = 0 := by omega
  have e6 : (a6 - (b3 + b4 - b5 + 3 * b6 + 3 * b7)) % 2 = 0 := by omega
  have e2 : (a2 - (b3 + 4 * b4 - 2 * b5 - b6 - b7)) % 2 = 0 := by omega
  exact ⟨e1, e2, e3, e4, e5, e6, e10, e12, e15, e20, e30, e60⟩

private lemma mod2_of_s1 (a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 : ℤ) (s : ℕ)
    (h : a1 + 2*a2 + 3*a3 + 4*a4 + 5*a5 + 6*a6 +
      10*a10 + 12*a12 + 15*a15 + 20*a20 + 30*a30 + 60*a60 = 24 * (s : ℤ)) :
    (a1 + a3 + a5 + a15) % 2 = 0 := by omega

private lemma mod2_of_s2 (a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 : ℤ)
    (h : (60*a1 + 30*a2 + 20*a3 + 15*a4 + 12*a5 + 10*a6 +
      6*a10 + 5*a12 + 4*a15 + 3*a20 + 2*a30 + a60) % 24 = 0) :
    (a4 + a12 + a20 + a60) % 2 = 0 := by omega

lemma Term12.valid_of_validB (k : ℕ) (t : Term12) (hk : Even k) (h : t.validB k = true) :
    t.toFull.Valid k := by
  unfold Term12.validB E12.cuspsNonneg at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hw⟩, hp2⟩, hp3⟩, hp5⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc10⟩, hc12⟩, hc15⟩, hc20⟩, hc30⟩, hc60⟩⟩
  set e := t.exp
  have hcusp_eq := etaCuspVal24N_60 e
  have hfn : ∀ d, e.toFn d = e60 e.a1 e.a2 e.a3 e.a4 e.a5 e.a6 e.a10 e.a12 e.a15 e.a20 e.a30 e.a60 d := fun _ ↦ rfl
  unfold EtaTerm60Full.Valid Term12.toFull
  dsimp only
  have hsum1 : ∑ δ ∈ (60 : ℕ).divisors, (δ : ℤ) * e.toFn δ = 24 * (t.shift : ℤ) := by
    rw [sum_div60]
    simp only [hfn, e60, Nat.cast_one, Nat.cast_ofNat]
    linarith
  have hcusps : ∀ c ∈ (60 : ℕ).divisors, 0 ≤ etaCuspVal24N 60 e.toFn c := by
    intro c hc
    rw [show (60 : ℕ).divisors = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} by decide] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.2.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.2.2.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.2.2.2.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.2.2.2.2.2.2.1]
    rcases Finset.mem_insert.mp hc with rfl | hc; · linarith [hcusp_eq.2.2.2.2.2.2.2.2.2.2.1]
    rcases Finset.mem_singleton.mp hc with rfl; · linarith [hcusp_eq.2.2.2.2.2.2.2.2.2.2.2]
  have hval_eval : e.toFn 1 = e.a1 ∧ e.toFn 2 = e.a2 ∧ e.toFn 3 = e.a3 ∧ e.toFn 4 = e.a4 ∧
      e.toFn 5 = e.a5 ∧ e.toFn 6 = e.a6 ∧ e.toFn 10 = e.a10 ∧ e.toFn 12 = e.a12 ∧
      e.toFn 15 = e.a15 ∧ e.toFn 20 = e.a20 ∧ e.toFn 30 = e.a30 ∧ e.toFn 60 = e.a60 := by
    simp [hfn, e60]
  have hflag : ∀ (x : ℤ), (if x % 2 ≠ 0 then (1 : ℤ) else 0) = x % 2 := fun x ↦ by
    by_cases hx : x % 2 = 0
    · simp [hx]
    · have hx1 : x % 2 = 1 := by omega
      simp [hx1]
  have hif_mul : ∀ (P : Prop) [Decidable P] (v : ℤ),
      (if P then v else 0) = (if P then (1 : ℤ) else 0) * v := fun P _ v ↦ by
    by_cases hP : P <;> simp [hP]
  let b1 : ℤ := e.a5 % 2
  let b2 : ℤ := e.a20 % 2
  let b3 : ℤ := e.a10 % 2
  let b4 : ℤ := (e.a15 + e.a5) % 2
  let b5 : ℤ := (e.a60 + e.a20) % 2
  let b6 : ℤ := (e.a3 + e.a15) % 2
  let b7 : ℤ := (e.a12 + e.a60) % 2
  have hoff_gen : ∀ δ, fullOffset60 e.toFn δ =
      b1 * r15_60 δ + b2 * r60_60 δ + b3 * r30_60 δ + b4 * r36_60 δ +
      b5 * r72_60 δ + b6 * r6_60 δ + b7 * r12_60 δ := fun δ ↦ by
    unfold fullOffset60
    rw [hval_eval.2.2.1, hval_eval.2.2.2.2.1, hval_eval.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.1,
      hval_eval.2.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.2.2.2,
      hif_mul _ (r15_60 δ), hif_mul _ (r60_60 δ), hif_mul _ (r30_60 δ), hif_mul _ (r36_60 δ),
      hif_mul _ (r72_60 δ), hif_mul _ (r6_60 δ), hif_mul _ (r12_60 δ),
      hflag, hflag, hflag, hflag, hflag, hflag, hflag]
  have hoff :
      fullOffset60 e.toFn 1 = b1 - 2 * b4 - b6 ∧
      fullOffset60 e.toFn 2 = b3 + 4 * b4 - 2 * b5 - b6 - b7 ∧
      fullOffset60 e.toFn 3 = b1 - b4 + 3 * b6 ∧
      fullOffset60 e.toFn 4 = b2 + 4 * b5 - b7 ∧
      fullOffset60 e.toFn 5 = b1 ∧
      fullOffset60 e.toFn 6 = b3 + b4 - b5 + 3 * b6 + 3 * b7 ∧
      fullOffset60 e.toFn 10 = b3 ∧
      fullOffset60 e.toFn 12 = b2 + b5 + 3 * b7 ∧
      fullOffset60 e.toFn 15 = b1 + 3 * b4 ∧
      fullOffset60 e.toFn 20 = b2 ∧
      fullOffset60 e.toFn 30 = b3 - b4 + 3 * b5 ∧
      fullOffset60 e.toFn 60 = b2 - b5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hoff_gen]
      simp only [r15_60, r60_60, r30_60, r36_60, r72_60, r6_60, r12_60, e60]
      ring
  have hfw : fullWeight60 e.toFn = 2 * (b1 + b2 + b3 + b4 + b5 + b6 + b7) := by
    unfold fullWeight60
    rw [hval_eval.2.2.1, hval_eval.2.2.2.2.1, hval_eval.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.1,
      hval_eval.2.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.2.2.2,
      hif_mul _ 2, hif_mul _ 2, hif_mul _ 2, hif_mul _ 2, hif_mul _ 2, hif_mul _ 2, hif_mul _ 2,
      hflag, hflag, hflag, hflag, hflag, hflag, hflag]
    ring
  clear hcusp_eq hc1 hc2 hc3 hc4 hc5 hc6 hc10 hc12 hc15 hc20 hc30 hc60 hoff_gen hflag hif_mul
  have hev_all :
      (e.a1 - fullOffset60 e.toFn 1) % 2 = 0 ∧ (e.a2 - fullOffset60 e.toFn 2) % 2 = 0 ∧
      (e.a3 - fullOffset60 e.toFn 3) % 2 = 0 ∧ (e.a4 - fullOffset60 e.toFn 4) % 2 = 0 ∧
      (e.a5 - fullOffset60 e.toFn 5) % 2 = 0 ∧ (e.a6 - fullOffset60 e.toFn 6) % 2 = 0 ∧
      (e.a10 - fullOffset60 e.toFn 10) % 2 = 0 ∧ (e.a12 - fullOffset60 e.toFn 12) % 2 = 0 ∧
      (e.a15 - fullOffset60 e.toFn 15) % 2 = 0 ∧ (e.a20 - fullOffset60 e.toFn 20) % 2 = 0 ∧
      (e.a30 - fullOffset60 e.toFn 30) % 2 = 0 ∧ (e.a60 - fullOffset60 e.toFn 60) % 2 = 0 := by
    rw [hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.2.2.2]
    exact mod2_offset_all60 e.a1 e.a2 e.a3 e.a4 e.a5 e.a6 e.a10 e.a12 e.a15 e.a20 e.a30 e.a60
      (mod2_of_s1 _ _ _ _ _ _ _ _ _ _ _ _ _ hs1)
      (mod2_of_s2 _ _ _ _ _ _ _ _ _ _ _ _ hs2) hp2 hp3 hp5
  have hdiv2 : ∀ x : ℤ, x % 2 = 0 → x = 2 * (x / 2) := fun x hx ↦
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx)).symm
  have h12 : ∀ x : ℤ, x % 2 = 0 → 2 * (x / 2) = x := fun x hx ↦
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx)
  obtain ⟨k2, rfl⟩ := hk
  refine ⟨hsum1, hcusps, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    rw [show (60 : ℕ).divisors = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} by decide] at hδ
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.1]; exact hdiv2 _ hev_all.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.1]; exact hdiv2 _ hev_all.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.1]; exact hdiv2 _ hev_all.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.2.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.2.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.2.2.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.2.2.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.2.2.2.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.2.2.2.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.2.2.2.2.2.2.1
    rcases Finset.mem_insert.mp hδ with rfl | hδ; · rw [hval_eval.2.2.2.2.2.2.2.2.2.2.1]; exact hdiv2 _ hev_all.2.2.2.2.2.2.2.2.2.2.1
    rcases Finset.mem_singleton.mp hδ with rfl; · rw [hval_eval.2.2.2.2.2.2.2.2.2.2.2]; exact hdiv2 _ hev_all.2.2.2.2.2.2.2.2.2.2.2
  · rw [sum_div60, hval_eval.1, hval_eval.2.1, hval_eval.2.2.1, hval_eval.2.2.2.1,
      hval_eval.2.2.2.2.1, hval_eval.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.1,
      hval_eval.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.2.1,
      hval_eval.2.2.2.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.2.2.2,
      hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.2.2.2, hfw]
    have ha1 := h12 _ (hoff.1 ▸ hev_all.1)
    have ha2 := h12 _ (hoff.2.1 ▸ hev_all.2.1)
    have ha3 := h12 _ (hoff.2.2.1 ▸ hev_all.2.2.1)
    have ha4 := h12 _ (hoff.2.2.2.1 ▸ hev_all.2.2.2.1)
    have ha5 := h12 _ (hoff.2.2.2.2.1 ▸ hev_all.2.2.2.2.1)
    have ha6 := h12 _ (hoff.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.1)
    have ha10 := h12 _ (hoff.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.1)
    have ha12 := h12 _ (hoff.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.1)
    have ha15 := h12 _ (hoff.2.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.2.1)
    have ha20 := h12 _ (hoff.2.2.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.2.2.1)
    have ha30 := h12 _ (hoff.2.2.2.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.2.2.2.1)
    have ha60 := h12 _ (hoff.2.2.2.2.2.2.2.2.2.2.2 ▸ hev_all.2.2.2.2.2.2.2.2.2.2.2)
    push_cast at hw ⊢
    linarith
  · rw [hfw]; refine ⟨(k2 : ℤ) - b1 - b2 - b3 - b4 - b5 - b6 - b7, ?_⟩; push_cast; ring
  · rw [sum_div60, hval_eval.1, hval_eval.2.1, hval_eval.2.2.1, hval_eval.2.2.2.1,
      hval_eval.2.2.2.2.1, hval_eval.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.1,
      hval_eval.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.2.1,
      hval_eval.2.2.2.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.2.2.2,
      hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.2.2.2]
    have ha1 := h12 _ (hoff.1 ▸ hev_all.1)
    have ha2 := h12 _ (hoff.2.1 ▸ hev_all.2.1)
    have ha3 := h12 _ (hoff.2.2.1 ▸ hev_all.2.2.1)
    have ha4 := h12 _ (hoff.2.2.2.1 ▸ hev_all.2.2.2.1)
    have ha5 := h12 _ (hoff.2.2.2.2.1 ▸ hev_all.2.2.2.2.1)
    have ha6 := h12 _ (hoff.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.1)
    have ha10 := h12 _ (hoff.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.1)
    have ha12 := h12 _ (hoff.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.1)
    have ha15 := h12 _ (hoff.2.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.2.1)
    have ha20 := h12 _ (hoff.2.2.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.2.2.1)
    have ha30 := h12 _ (hoff.2.2.2.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.2.2.2.1)
    have ha60 := h12 _ (hoff.2.2.2.2.2.2.2.2.2.2.2 ▸ hev_all.2.2.2.2.2.2.2.2.2.2.2)
    refine ⟨(t.shift : ℤ) - b1 - 4 * b2 - 2 * b3 - b4 - 2 * b5 - b6 - 2 * b7, ?_⟩
    norm_num; linarith
  · rw [sum_div60, hval_eval.1, hval_eval.2.1, hval_eval.2.2.1, hval_eval.2.2.2.1,
      hval_eval.2.2.2.2.1, hval_eval.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.1,
      hval_eval.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.2.1,
      hval_eval.2.2.2.2.2.2.2.2.2.2.1, hval_eval.2.2.2.2.2.2.2.2.2.2.2,
      hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.2.2.1, hoff.2.2.2.2.2.2.2.2.2.2.2]
    have ha1 := h12 _ (hoff.1 ▸ hev_all.1)
    have ha2 := h12 _ (hoff.2.1 ▸ hev_all.2.1)
    have ha3 := h12 _ (hoff.2.2.1 ▸ hev_all.2.2.1)
    have ha4 := h12 _ (hoff.2.2.2.1 ▸ hev_all.2.2.2.1)
    have ha5 := h12 _ (hoff.2.2.2.2.1 ▸ hev_all.2.2.2.2.1)
    have ha6 := h12 _ (hoff.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.1)
    have ha10 := h12 _ (hoff.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.1)
    have ha12 := h12 _ (hoff.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.1)
    have ha15 := h12 _ (hoff.2.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.2.1)
    have ha20 := h12 _ (hoff.2.2.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.2.2.1)
    have ha30 := h12 _ (hoff.2.2.2.2.2.2.2.2.2.2.1 ▸ hev_all.2.2.2.2.2.2.2.2.2.2.1)
    have ha60 := h12 _ (hoff.2.2.2.2.2.2.2.2.2.2.2 ▸ hev_all.2.2.2.2.2.2.2.2.2.2.2)
    have hq2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hs2)
    refine ⟨(60*e.a1 + 30*e.a2 + 20*e.a3 + 15*e.a4 + 12*e.a5 + 10*e.a6 +
      6*e.a10 + 5*e.a12 + 4*e.a15 + 3*e.a20 + 2*e.a30 + e.a60) / 24 - 4 * b1 - b2 - 2 * b3, ?_⟩
    norm_num; linarith

/-! ### Section 2: `Poly12` Algebra & Exact Evaluation Homomorphisms -/

abbrev Poly12 := List Term12

def mkT12 (c a1 a2 a3 a4 a5 a6 a10 a12 a15 a20 a30 a60 : ℤ) (s : ℕ) : Term12 :=
  ⟨c, ⟨a1, a2, a3, a4, a5, a6, a10, a12, a15, a20, a30, a60⟩, s⟩

noncomputable def evalTerm12 (t : Term12) : ℤ⟦X⟧ :=
  (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift *
    E60 t.exp.a1 t.exp.a2 t.exp.a3 t.exp.a4 t.exp.a5 t.exp.a6
        t.exp.a10 t.exp.a12 t.exp.a15 t.exp.a20 t.exp.a30 t.exp.a60)

noncomputable def evalPoly12 (l : Poly12) : ℤ⟦X⟧ := (l.map evalTerm12).sum

def p12Add (a b : Poly12) : Poly12 := a ++ b
def p12Scale (c : ℤ) (a : Poly12) : Poly12 :=
  if c = 0 then [] else a.map fun t ↦ ⟨c * t.coeff, t.exp, t.shift⟩
def p12Mul (a b : Poly12) : Poly12 :=
  a.flatMap fun t₁ ↦ b.map fun t₂ ↦
    ⟨t₁.coeff * t₂.coeff, t₁.exp.add t₂.exp, t₁.shift + t₂.shift⟩
def p12Insert (t : Term12) : Poly12 → Poly12
  | [] => if t.coeff = 0 then [] else [t]
  | x :: xs =>
      if t.exp == x.exp && t.shift == x.shift then
        let c := t.coeff + x.coeff
        if c = 0 then xs else ⟨c, x.exp, x.shift⟩ :: xs
      else x :: p12Insert t xs
def p12Collect : Poly12 → Poly12
  | [] => []
  | t :: ts => p12Insert t (p12Collect ts)
def p12ShiftExp (D : E12) (l : Poly12) : Poly12 :=
  l.map fun t ↦ ⟨t.coeff, D.add t.exp, t.shift⟩

lemma evalPoly12_p12Add (a b : Poly12) : evalPoly12 (p12Add a b) = evalPoly12 a + evalPoly12 b := by
  simp [evalPoly12, p12Add, List.map_append, List.sum_append]

lemma evalPoly12_p12Scale (c : ℤ) (a : Poly12) :
    evalPoly12 (p12Scale c a) = (c : ℤ⟦X⟧) * evalPoly12 a := by
  unfold p12Scale
  split_ifs with hc
  · subst hc; simp [evalPoly12]
  · induction a with
    | nil => simp [evalPoly12]
    | cons x xs ih =>
      simp only [evalPoly12, List.map_cons, List.sum_cons, mul_add] at ih ⊢
      rw [ih]; congr 1; simp [evalTerm12]; ring

private lemma evalTerm12_mul (t₁ t₂ : Term12) :
    evalTerm12 ⟨t₁.coeff * t₂.coeff, t₁.exp.add t₂.exp, t₁.shift + t₂.shift⟩ =
      evalTerm12 t₁ * evalTerm12 t₂ := by
  simp only [evalTerm12, E12.add, Int.cast_mul, pow_add, ← E60_mul]; ring

lemma evalPoly12_p12Mul (a b : Poly12) :
    evalPoly12 (p12Mul a b) = evalPoly12 a * evalPoly12 b := by
  induction a with
  | nil => simp [evalPoly12, p12Mul]
  | cons x xs ih =>
    simp only [evalPoly12, p12Mul, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, add_mul] at ih ⊢
    rw [ih]; congr 1
    clear ih
    induction b with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons, mul_add] at ihy ⊢
      rw [ihy, evalTerm12_mul]

private lemma evalPoly12_p12Insert (t : Term12) (l : Poly12) :
    evalPoly12 (p12Insert t l) = evalTerm12 t + evalPoly12 l := by
  induction l with
  | nil =>
    unfold p12Insert
    split_ifs with hc
    · simp [evalPoly12, evalTerm12, hc]
    · simp [evalPoly12]
  | cons x xs ih =>
    unfold p12Insert
    by_cases hmatch : (t.exp == x.exp && t.shift == x.shift) = true
    · simp only [hmatch, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨hexp, hsh⟩
      by_cases hc : t.coeff + x.coeff = 0
      · simp only [hc, ↓reduceIte, evalPoly12, List.map_cons, List.sum_cons]
        have htx : evalTerm12 t + evalTerm12 x = 0 := by
          simp only [evalTerm12, hexp, hsh]
          have : (t.coeff : ℤ⟦X⟧) + (x.coeff : ℤ⟦X⟧) = 0 := by rw [← Int.cast_add, hc, Int.cast_zero]
          linear_combination this * ((X : ℤ⟦X⟧) ^ x.shift *
            E60 x.exp.a1 x.exp.a2 x.exp.a3 x.exp.a4 x.exp.a5 x.exp.a6
                x.exp.a10 x.exp.a12 x.exp.a15 x.exp.a20 x.exp.a30 x.exp.a60)
        linear_combination -htx
      · simp only [hc, ↓reduceIte, evalPoly12, List.map_cons, List.sum_cons, evalTerm12, hexp, hsh, Int.cast_add]
        ring
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte, evalPoly12, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

lemma evalPoly12_p12Collect (l : Poly12) : evalPoly12 (p12Collect l) = evalPoly12 l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    rw [p12Collect, evalPoly12_p12Insert, ih]; rfl

lemma evalPoly12_p12ShiftExp (D : E12) (l : Poly12) :
    evalPoly12 (p12ShiftExp D l) =
      E60 D.a1 D.a2 D.a3 D.a4 D.a5 D.a6 D.a10 D.a12 D.a15 D.a20 D.a30 D.a60 * evalPoly12 l := by
  induction l with
  | nil => simp [evalPoly12, p12ShiftExp]
  | cons t ts ih =>
    simp only [evalPoly12, p12ShiftExp, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih]; congr 1; simp only [evalTerm12, E12.add, ← E60_mul]; ring

/-! ### Section 3: Zero-Multiplication Sparse-Euler `B = 96` Evaluator & Leaf Certificates -/

def pJ1_96 : List ℤ :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
   0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   1, 0, 0, 0, 0]

lemma matchesUpTo_pJ1_96 : MatchesUpTo 96 (eulerProdPow ℤ 1) pJ1_96 := by
  have heq : ztEulerProdPow 96 1 = pJ1_96 := by decide +kernel
  rw [← heq]; exact matchesUpTo_eulerProdPow 96 (by decide)

def sJ1_96  : List (ℕ × Bool) := [(0,false),(1,true),(2,true),(5,false),(7,false),(12,true),(15,true),(22,false),(26,false),(35,true),(40,true),(51,false),(57,false),(70,true),(77,true),(92,false)]
def sJ2_96  : List (ℕ × Bool) := [(0,false),(2,true),(4,true),(10,false),(14,false),(24,true),(30,true),(44,false),(52,false),(70,true),(80,true)]
def sJ3_96  : List (ℕ × Bool) := [(0,false),(3,true),(6,true),(15,false),(21,false),(36,true),(45,true),(66,false),(78,false)]
def sJ4_96  : List (ℕ × Bool) := [(0,false),(4,true),(8,true),(20,false),(28,false),(48,true),(60,true),(88,false)]
def sJ5_96  : List (ℕ × Bool) := [(0,false),(5,true),(10,true),(25,false),(35,false),(60,true),(75,true)]
def sJ6_96  : List (ℕ × Bool) := [(0,false),(6,true),(12,true),(30,false),(42,false),(72,true),(90,true)]
def sJ10_96 : List (ℕ × Bool) := [(0,false),(10,true),(20,true),(50,false),(70,false)]
def sJ12_96 : List (ℕ × Bool) := [(0,false),(12,true),(24,true),(60,false),(84,false)]
def sJ15_96 : List (ℕ × Bool) := [(0,false),(15,true),(30,true),(75,false)]
def sJ20_96 : List (ℕ × Bool) := [(0,false),(20,true),(40,true)]
def sJ30_96 : List (ℕ × Bool) := [(0,false),(30,true),(60,true)]
def sJ60_96 : List (ℕ × Bool) := [(0,false),(60,true)]

private lemma matchesUpTo_mul_of_coeff_eq96 {B : ℕ} {u v f : ℤ⟦X⟧} {p : List ℤ}
    (huv : ∀ i ≤ B, u.coeff i = v.coeff i) (hv : MatchesUpTo B (v * f) p) :
    MatchesUpTo B (u * f) p := fun i hi ↦ by
  rw [← hv i hi, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have h1 : pq.1 ≤ B := by
    have : pq.1 + pq.2 = i := by simpa using hpq
    omega
  rw [huv pq.1 h1]

private lemma matchesUpTo_sJ96_of_cert {d : ℕ} (hd : d ≠ 0) (sp : List (ℕ × Bool))
    (hcert : pEq 96 (pMulSparse 96 sp [1]) (pExpand 96 d pJ1_96) = true)
    {B : ℕ} (hB : B ≤ 96) {f : ℤ⟦X⟧} {ys : List ℤ} (hf : MatchesUpTo B f ys) :
    MatchesUpTo B (eulerProdPow ℤ d * f) (pMulSparse B sp ys) := by
  have h1 : MatchesUpTo 96 (1 : ℤ⟦X⟧) [1] := fun i _ ↦ by
    rw [PowerSeries.coeff_one]; cases i <;> simp [ztCoeff]
  have hsp : MatchesUpTo 96 (evalSparse sp) (pMulSparse 96 sp [1]) := by
    simpa only [mul_one] using matchesUpTo_pMulSparse h1 sp
  have hJ : MatchesUpTo 96 (eulerProdPow ℤ d) (pExpand 96 d pJ1_96) := by
    rw [eulerProdPow_eq_expand ℤ hd, ← eulerProdPow_one]
    exact matchesUpTo_pExpand hd matchesUpTo_pJ1_96
  refine matchesUpTo_mul_of_coeff_eq96 (fun i hi ↦ ?_) (matchesUpTo_pMulSparse hf sp)
  rw [hJ i (by omega), hsp i (by omega)]
  exact (ztCoeff_eq_of_pEq hcert i (by omega)).symm

private lemma matchesUpTo_pMulSparsePow_J96 {d : ℕ} (hd : d ≠ 0) (sp : List (ℕ × Bool))
    (hcert : pEq 96 (pMulSparse 96 sp [1]) (pExpand 96 d pJ1_96) = true)
    {B : ℕ} (hB : B ≤ 96) (n : ℕ) {f : ℤ⟦X⟧} {ys : List ℤ} (hf : MatchesUpTo B f ys) :
    MatchesUpTo B (eulerProdPow ℤ d ^ n * f) (pMulSparsePow B sp n ys) := by
  induction n generalizing f ys with
  | zero => simpa [pMulSparsePow] using hf
  | succ n ih =>
    have hstep := matchesUpTo_sJ96_of_cert hd sp hcert hB hf
    simpa [pMulSparsePow, pow_succ, mul_assoc] using ih hstep

private lemma cert_sJ1_96  : pEq 96 (pMulSparse 96 sJ1_96  [1]) (pExpand 96 1  pJ1_96) = true := by decide +kernel
private lemma cert_sJ2_96  : pEq 96 (pMulSparse 96 sJ2_96  [1]) (pExpand 96 2  pJ1_96) = true := by decide +kernel
private lemma cert_sJ3_96  : pEq 96 (pMulSparse 96 sJ3_96  [1]) (pExpand 96 3  pJ1_96) = true := by decide +kernel
private lemma cert_sJ4_96  : pEq 96 (pMulSparse 96 sJ4_96  [1]) (pExpand 96 4  pJ1_96) = true := by decide +kernel
private lemma cert_sJ5_96  : pEq 96 (pMulSparse 96 sJ5_96  [1]) (pExpand 96 5  pJ1_96) = true := by decide +kernel
private lemma cert_sJ6_96  : pEq 96 (pMulSparse 96 sJ6_96  [1]) (pExpand 96 6  pJ1_96) = true := by decide +kernel
private lemma cert_sJ10_96 : pEq 96 (pMulSparse 96 sJ10_96 [1]) (pExpand 96 10 pJ1_96) = true := by decide +kernel
private lemma cert_sJ12_96 : pEq 96 (pMulSparse 96 sJ12_96 [1]) (pExpand 96 12 pJ1_96) = true := by decide +kernel
private lemma cert_sJ15_96 : pEq 96 (pMulSparse 96 sJ15_96 [1]) (pExpand 96 15 pJ1_96) = true := by decide +kernel
private lemma cert_sJ20_96 : pEq 96 (pMulSparse 96 sJ20_96 [1]) (pExpand 96 20 pJ1_96) = true := by decide +kernel
private lemma cert_sJ30_96 : pEq 96 (pMulSparse 96 sJ30_96 [1]) (pExpand 96 30 pJ1_96) = true := by decide +kernel
private lemma cert_sJ60_96 : pEq 96 (pMulSparse 96 sJ60_96 [1]) (pExpand 96 60 pJ1_96) = true := by decide +kernel

/-- Zero-multiplication sparse convolution of `ys` by `E60(e)` for nonnegative `e : E12`. -/
def pMulPosE12 (B : ℕ) (e : E12) (ys : List ℤ) : List ℤ :=
  let a := pMulSparsePow B sJ60_96 e.a60.toNat ys
  let a := pMulSparsePow B sJ30_96 e.a30.toNat a
  let a := pMulSparsePow B sJ20_96 e.a20.toNat a
  let a := pMulSparsePow B sJ15_96 e.a15.toNat a
  let a := pMulSparsePow B sJ12_96 e.a12.toNat a
  let a := pMulSparsePow B sJ10_96 e.a10.toNat a
  let a := pMulSparsePow B sJ6_96  e.a6.toNat a
  let a := pMulSparsePow B sJ5_96  e.a5.toNat a
  let a := pMulSparsePow B sJ4_96  e.a4.toNat a
  let a := pMulSparsePow B sJ3_96  e.a3.toNat a
  let a := pMulSparsePow B sJ2_96  e.a2.toNat a
  pMulSparsePow B sJ1_96 e.a1.toNat a

/-- Zero-multiplication sparse evaluator for nonnegative-exponent `Poly12`. -/
def pEvalPosPoly12 (B : ℕ) (l : Poly12) : List ℤ :=
  l.foldl (fun acc t ↦ pAdd acc (pSmul t.coeff (pShift t.shift (pMulPosE12 B t.exp [1])))) []

lemma matchesUpTo_pMulPosE12 {B : ℕ} (hB : B ≤ 96) (e : E12) (he : e.allNonneg = true)
    {f : ℤ⟦X⟧} {ys : List ℤ} (hf : MatchesUpTo B f ys) :
    MatchesUpTo B (E60 e.a1 e.a2 e.a3 e.a4 e.a5 e.a6 e.a10 e.a12 e.a15 e.a20 e.a30 e.a60 * f)
      (pMulPosE12 B e ys) := by
  unfold E12.allNonneg at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h10⟩, h12⟩, h15⟩, h20⟩, h30⟩, h60⟩
  rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2, ← Int.toNat_of_nonneg h3,
      ← Int.toNat_of_nonneg h4, ← Int.toNat_of_nonneg h5, ← Int.toNat_of_nonneg h6,
      ← Int.toNat_of_nonneg h10, ← Int.toNat_of_nonneg h12, ← Int.toNat_of_nonneg h15,
      ← Int.toNat_of_nonneg h20, ← Int.toNat_of_nonneg h30, ← Int.toNat_of_nonneg h60,
      E60_eq_eulerProdPow_nonneg]
  have s60 := matchesUpTo_pMulSparsePow_J96 (by decide) sJ60_96 cert_sJ60_96 hB e.a60.toNat hf
  have s30 := matchesUpTo_pMulSparsePow_J96 (by decide) sJ30_96 cert_sJ30_96 hB e.a30.toNat s60
  have s20 := matchesUpTo_pMulSparsePow_J96 (by decide) sJ20_96 cert_sJ20_96 hB e.a20.toNat s30
  have s15 := matchesUpTo_pMulSparsePow_J96 (by decide) sJ15_96 cert_sJ15_96 hB e.a15.toNat s20
  have s12 := matchesUpTo_pMulSparsePow_J96 (by decide) sJ12_96 cert_sJ12_96 hB e.a12.toNat s15
  have s10 := matchesUpTo_pMulSparsePow_J96 (by decide) sJ10_96 cert_sJ10_96 hB e.a10.toNat s12
  have s6  := matchesUpTo_pMulSparsePow_J96 (by decide) sJ6_96  cert_sJ6_96  hB e.a6.toNat  s10
  have s5  := matchesUpTo_pMulSparsePow_J96 (by decide) sJ5_96  cert_sJ5_96  hB e.a5.toNat  s6
  have s4  := matchesUpTo_pMulSparsePow_J96 (by decide) sJ4_96  cert_sJ4_96  hB e.a4.toNat  s5
  have s3  := matchesUpTo_pMulSparsePow_J96 (by decide) sJ3_96  cert_sJ3_96  hB e.a3.toNat  s4
  have s2  := matchesUpTo_pMulSparsePow_J96 (by decide) sJ2_96  cert_sJ2_96  hB e.a2.toNat  s3
  have s1  := matchesUpTo_pMulSparsePow_J96 (by decide) sJ1_96  cert_sJ1_96  hB e.a1.toNat  s2
  simpa only [pMulPosE12, mul_assoc] using s1

lemma matchesUpTo_pEvalPosPoly12 {B : ℕ} (hB : B ≤ 96) (l : Poly12)
    (hnn : l.all (fun t ↦ t.exp.allNonneg) = true) :
    MatchesUpTo B (evalPoly12 l) (pEvalPosPoly12 B l) := by
  have h1 : MatchesUpTo B (1 : ℤ⟦X⟧) [1] := fun i _ ↦ by
    rw [PowerSeries.coeff_one]; cases i <;> simp [ztCoeff]
  have h0 : MatchesUpTo B (0 : ℤ⟦X⟧) [] := fun i _ ↦ by simp [ztCoeff]
  have hgen : ∀ (ts : Poly12) (hts : ts.all (fun t ↦ t.exp.allNonneg) = true)
      (init : ℤ⟦X⟧) (zinit : List ℤ), MatchesUpTo B init zinit →
      MatchesUpTo B (init + evalPoly12 ts)
        (ts.foldl (fun acc t ↦ pAdd acc (pSmul t.coeff (pShift t.shift (pMulPosE12 B t.exp [1])))) zinit) := by
    intro ts
    induction ts with
    | nil => intro _ init zinit hinit; simpa [evalPoly12] using hinit
    | cons t ts ih =>
      intro hts init zinit hinit
      simp only [List.all_cons, Bool.and_eq_true] at hts
      have ht : MatchesUpTo B (evalTerm12 t) (pSmul t.coeff (pShift t.shift (pMulPosE12 B t.exp [1]))) := by
        have hm := matchesUpTo_pMulPosE12 hB t.exp hts.1 h1
        rw [mul_one] at hm
        exact matchesUpTo_pSmul t.coeff (matchesUpTo_pShift hm)
      simpa only [evalPoly12, List.map_cons, List.sum_cons, List.foldl_cons, add_assoc] using
        ih hts.2 _ _ (matchesUpTo_pAdd hinit ht)
  simpa [pEvalPosPoly12, zero_add] using hgen l hnn 0 [] h0

private lemma constantCoeff_E60_nonneg (D : E12) (hD : D.allNonneg = true) :
    (E60 D.a1 D.a2 D.a3 D.a4 D.a5 D.a6 D.a10 D.a12 D.a15 D.a20 D.a30 D.a60).constantCoeff = 1 := by
  unfold E12.allNonneg at hD
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
  rcases hD with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h10⟩, h12⟩, h15⟩, h20⟩, h30⟩, h60⟩
  rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2, ← Int.toNat_of_nonneg h3,
      ← Int.toNat_of_nonneg h4, ← Int.toNat_of_nonneg h5, ← Int.toNat_of_nonneg h6,
      ← Int.toNat_of_nonneg h10, ← Int.toNat_of_nonneg h12, ← Int.toNat_of_nonneg h15,
      ← Int.toNat_of_nonneg h20, ← Int.toNat_of_nonneg h30, ← Int.toNat_of_nonneg h60,
      E60_eq_eulerProdPow_nonneg]
  simp only [map_mul, map_pow,
    constantCoeff_eulerProdPow ℤ (by decide : (1 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (2 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (3 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (4 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (5 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (6 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (10 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (12 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (15 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (20 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (30 : ℕ) ≠ 0),
    constantCoeff_eulerProdPow ℤ (by decide : (60 : ℕ) ≠ 0), one_pow, mul_one]

/-- **Sparse Denominator-Clearing Certificate Lemma (`Γ₀(60)`, `B ≤ 96`)**. -/
theorem matchesUpTo_of_clear_pos60 {B : ℕ} (hB : B ≤ 96) (D : E12) (l : Poly12) (q : List ℤ)
    (hD : D.allNonneg = true)
    (hnn : (p12ShiftExp D l).all (fun t ↦ t.exp.allNonneg) = true)
    (hcert : pEq B (pMulPosE12 B D q) (pEvalPosPoly12 B (p12ShiftExp D l)) = true) :
    MatchesUpTo B (evalPoly12 l) q := by
  let dSer : ℤ⟦X⟧ := E60 D.a1 D.a2 D.a3 D.a4 D.a5 D.a6 D.a10 D.a12 D.a15 D.a20 D.a30 D.a60
  let qSer : ℤ⟦X⟧ := PowerSeries.mk (fun n ↦ ztCoeff q n)
  have hq : MatchesUpTo B qSer q := fun i _ ↦ by simp [qSer]
  have hL : MatchesUpTo B (dSer * qSer) (pMulPosE12 B D q) :=
    matchesUpTo_pMulPosE12 hB D hD hq
  have hR : MatchesUpTo B (dSer * evalPoly12 l) (pEvalPosPoly12 B (p12ShiftExp D l)) := by
    rw [← evalPoly12_p12ShiftExp D l]
    exact matchesUpTo_pEvalPosPoly12 hB (p12ShiftExp D l) hnn
  have hprod : ∀ i ≤ B, (dSer * (evalPoly12 l - qSer)).coeff i = 0 := fun i hi ↦ by
    rw [mul_sub, map_sub, hR i hi, hL i hi, ztCoeff_eq_of_pEq hcert i hi, sub_self]
  have hcc : dSer.constantCoeff = 1 := constantCoeff_E60_nonneg D hD
  have hdiff0 : ∀ n ≤ B, (evalPoly12 l - qSer).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have h0 := hprod n hn
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ dSer.coeff a * (evalPoly12 l - qSer).coeff b),
        Finset.sum_range_succ'] at h0
      have htail : ∑ k ∈ Finset.range n, dSer.coeff (k + 1) * (evalPoly12 l - qSer).coeff (n - (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' : k < n := Finset.mem_range.mp hk
          rw [ih (n - (k + 1)) (by omega) (by omega), mul_zero]
      rw [htail, zero_add, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hcc, one_mul] at h0
      exact h0
  intro i hi
  have := hdiff0 i hi
  rw [map_sub, sub_eq_zero] at this
  simpa [qSer] using this

/-! ### Section 4: Cached-Leaf `P12Expr` AST & Master `Γ₀(60)` Sturm Theorem -/

/-- Precomputed `B = 96` certificate for a `Poly12` building block. -/
structure P12Leaf where
  poly : Poly12
  lit : List ℤ
  ok : MatchesUpTo 96 (evalPoly12 poly) lit

/-- Factored algebraic expression tree over cached `B = 96` `P12Leaf` nodes. -/
inductive P12Expr where
  | zero
  | leaf (x : P12Leaf)
  | add (a b : P12Expr)
  | scale (c : ℤ) (a : P12Expr)
  | mul (a b : P12Expr)

def P12Expr.sub (a b : P12Expr) : P12Expr := .add a (.scale (-1) b)

def P12Expr.toPoly12 : P12Expr → Poly12
  | .zero => []
  | .leaf x => x.poly
  | .add a b => p12Collect (p12Add a.toPoly12 b.toPoly12)
  | .scale c a => p12Scale c a.toPoly12
  | .mul a b => p12Collect (p12Mul a.toPoly12 b.toPoly12)

noncomputable def P12Expr.eval : P12Expr → ℤ⟦X⟧
  | .zero => 0
  | .leaf x => evalPoly12 x.poly
  | .add a b => a.eval + b.eval
  | .scale c a => (c : ℤ⟦X⟧) * a.eval
  | .mul a b => a.eval * b.eval

def P12Expr.toP (B : ℕ) : P12Expr → List ℤ
  | .zero => []
  | .leaf x => x.lit.take (B + 1)
  | .add a b => pAdd (a.toP B) (b.toP B)
  | .scale c a => pSmul c (a.toP B)
  | .mul a b => pMul B (a.toP B) (b.toP B)

lemma P12Expr.evalPoly12_toPoly12 (e : P12Expr) : evalPoly12 e.toPoly12 = e.eval := by
  induction e with
  | zero => rfl
  | leaf _ => rfl
  | add a b iha ihb => simp only [toPoly12, eval, evalPoly12_p12Collect, evalPoly12_p12Add, iha, ihb]
  | scale c a iha => simp only [toPoly12, eval, evalPoly12_p12Scale, iha]
  | mul a b iha ihb => simp only [toPoly12, eval, evalPoly12_p12Collect, evalPoly12_p12Mul, iha, ihb]

lemma P12Expr.matchesUpTo_toP {B : ℕ} (hB : B ≤ 96) (e : P12Expr) :
    MatchesUpTo B e.eval (e.toP B) := by
  induction e with
  | zero => intro i _; simp [eval, toP, ztCoeff]
  | leaf x =>
    intro i hi
    simp only [eval, toP]
    rw [ztCoeff_take_of_le x.lit (by omega)]
    exact x.ok i (by omega)
  | add a b iha ihb => exact matchesUpTo_pAdd iha ihb
  | scale c a iha => exact matchesUpTo_pSmul c iha
  | mul a b iha ihb => exact matchesUpTo_pMul iha ihb

private lemma evalPoly12_eq_sum_toFull (l : Poly12) :
    evalPoly12 l = ((l.map Term12.toFull).map fun t ↦
      (t.coeff : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ t.shift * etaFormalProd ℤ 60 t.exp)).sum := by
  unfold evalPoly12
  rw [List.map_map]
  rfl

/-- **Cached-Leaf `P12Expr` Master `Γ₀(60)` Sturm Theorem**: proves `e.eval = 0` from
`Term12.validB k` on `p12Collect e.toPoly12` and `pAllZero (12 * k)` on the factored tree `e.toP`. -/
theorem P12Expr.eval_eq_zero (k : ℕ) (hk : Even k) (hkB : 12 * k ≤ 96) (e : P12Expr)
    (hval : (p12Collect e.toPoly12).all (Term12.validB k) = true)
    (hzero : pAllZero (12 * k) (e.toP (12 * k)) = true) :
    e.eval = 0 := by
  have heq : e.eval = evalPoly12 (p12Collect e.toPoly12) := by
    rw [evalPoly12_p12Collect, e.evalPoly12_toPoly12]
  rw [heq, evalPoly12_eq_sum_toFull]
  apply etaSum60Full_of_coeff_zero k ((p12Collect e.toPoly12).map Term12.toFull)
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact t'.valid_of_validB k hk (List.all_eq_true.mp hval t' ht')
  · intro i hi
    rw [← evalPoly12_eq_sum_toFull, ← heq, e.matchesUpTo_toP hkB i hi]
    exact ztCoeff_eq_zero_of_pAllZero hzero i hi

end LostNotebook.MockTheta.TenthOrder
