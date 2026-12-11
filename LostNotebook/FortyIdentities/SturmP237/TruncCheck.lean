/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.Basic

/-!
# Fast Kernel-Verified Truncated Power Series Engine (`ℤ⟦X⟧`)

Provides a purely kernel-checked (zero `native_decide`) truncated formal power series engine
`Matches B f a` (`∀ i ≤ B, f.coeff i = a.getD i 0`) over `ℤ⟦X⟧`, using structural `List ℤ`
convolution that skips zero entries.

Supports:
* Exact arithmetic: `zero`, `one`, `C`, `add`, `sub`, `neg`, `smul`, `mul`, `pow`, `shift` (`X^k * f`),
  `expand` (`f(X^k)`), `negSubst` (`f(-X)`).
* Unit division verification: `Matches.of_unit_mul` proves `Matches B g b` from `f * g = h`,
  `f.coeff 0 = 1`, and a single `rfl` check `lEq B (lMul B a b) c = true` — avoiding any formal
  power series inversion proofs!
* Canonical `theta1D` series (`eulerProd ℤ`, `rogersG ℤ * eulerProd ℤ`, `rogersH ℤ * eulerProd ℤ`),
  hence immediate `Matches B (rogersG ℤ)`, `Matches B (rogersH ℤ)`, `Matches B (eulerProd ℤ)`,
  and `Matches B (ramanujanChi ℤ)`.
* Sign resolution `eq_of_sq_eq_of_coeff_zero` (`P^2 = Q^2` + nonzero matching constant term ⇒ `P = Q`).
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook

namespace LostNotebook.FortyIdentities.SturmP237

/-! ### Section 1: Structural `List ℤ` Truncated Polynomial Operations -/

section ListOps

/-- `lTrunc B a` extracts the first `B + 1` entries of `a` padded with `0`. -/
def lTruncAux : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | n + 1, [] => 0 :: lTruncAux n []
  | n + 1, x :: xs => x :: lTruncAux n xs

def lTrunc (B : ℕ) (a : List ℤ) : List ℤ := lTruncAux (B + 1) a

/-- Boolean equality of two `List ℤ` up to index `B` (inclusive). -/
def lEqAux : ℕ → List ℤ → List ℤ → Bool
  | 0, _, _ => true
  | _ + 1, [], [] => true
  | n + 1, x :: xs, [] => decide (x = 0) && lEqAux n xs []
  | n + 1, [], y :: ys => decide (0 = y) && lEqAux n [] ys
  | n + 1, x :: xs, y :: ys => decide (x = y) && lEqAux n xs ys

def lEq (B : ℕ) (a b : List ℤ) : Bool := lEqAux (B + 1) a b

/-- `lZero B`: all-zero list of length `B + 1`. -/
def lZero (B : ℕ) : List ℤ := List.replicate (B + 1) 0

/-- `lConst B c`: constant power series `c` truncated to `B + 1` entries. -/
def lConst (B : ℕ) (c : ℤ) : List ℤ := c :: List.replicate B 0

/-- `lOne B`: constant `1` truncated to `B + 1` entries. -/
def lOne (B : ℕ) : List ℤ := lConst B 1

def lAddAux : ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, _ => []
  | n + 1, [], [] => 0 :: lAddAux n [] []
  | n + 1, x :: xs, [] => x :: lAddAux n xs []
  | n + 1, [], y :: ys => y :: lAddAux n [] ys
  | n + 1, x :: xs, y :: ys => (x + y) :: lAddAux n xs ys

def lAdd (B : ℕ) (a b : List ℤ) : List ℤ := lAddAux (B + 1) a b

def lSubAux : ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, _ => []
  | n + 1, [], [] => 0 :: lSubAux n [] []
  | n + 1, x :: xs, [] => x :: lSubAux n xs []
  | n + 1, [], y :: ys => (-y) :: lSubAux n [] ys
  | n + 1, x :: xs, y :: ys => (x - y) :: lSubAux n xs ys

def lSub (B : ℕ) (a b : List ℤ) : List ℤ := lSubAux (B + 1) a b

def lScale (c : ℤ) (a : List ℤ) : List ℤ := a.map (fun x ↦ c * x)

/-- Adds `c * xs` into `ys`, preserving length of `ys`. -/
def lScaleAdd (c : ℤ) : List ℤ → List ℤ → List ℤ
  | _, [] => []
  | [], ys => ys
  | x :: xs, y :: ys => (y + c * x) :: lScaleAdd c xs ys

/-- Structural convolution skipping zero entries of the first operand. -/
def lMulAux : List ℤ → List ℤ → List ℤ → List ℤ
  | [], _, acc => acc
  | _, _, [] => []
  | a :: as, b, y :: ys =>
    let acc' := if a = 0 then y :: ys else lScaleAdd a b (y :: ys)
    match acc' with
    | [] => []
    | z :: zs => z :: lMulAux as b zs

def lMul (B : ℕ) (a b : List ℤ) : List ℤ := lMulAux a b (List.replicate (B + 1) 0)

def lPow (B : ℕ) (a : List ℤ) : ℕ → List ℤ
  | 0 => lOne B
  | 1 => lTrunc B a
  | n + 1 => lMul B (lPow B a n) a

/-- Multiplies by `X^k`, truncated to `B + 1` entries. -/
def lShift (B k : ℕ) (a : List ℤ) : List ℤ :=
  lTrunc B (List.replicate k 0 ++ a)

/-- Substitutes `X ↦ X^k` (`k ≥ 1`), truncated to `B + 1` entries. -/
def lExpand (B k : ℕ) (a : List ℤ) : List ℤ :=
  (List.range (B + 1)).map fun i ↦ if i % k = 0 then a.getD (i / k) 0 else 0

/-- Substitutes `X ↦ -X`, truncated to `B + 1` entries. -/
def lNegSubstAux : Bool → ℕ → List ℤ → List ℤ
  | _, 0, _ => []
  | neg, n + 1, [] => 0 :: lNegSubstAux (!neg) n []
  | neg, n + 1, x :: xs => (if neg then -x else x) :: lNegSubstAux (!neg) n xs

def lNegSubst (B : ℕ) (a : List ℤ) : List ℤ := lNegSubstAux false (B + 1) a

/-- Computes candidate quotient `c / a` (up to index `B`) when `a.getD 0 0 = 1`. -/
def lDivUnitLoop : ℕ → List ℤ → List ℤ → List ℤ → List ℤ
  | 0, _, _, revOut => revOut.reverse
  | n + 1, _, [], revOut => lDivUnitLoop n [] [] (0 :: revOut)
  | n + 1, aTail, remHead :: remTail, revOut =>
    let remNext := if remHead = 0 then remTail else lScaleAdd (-remHead) aTail remTail
    lDivUnitLoop n aTail remNext (remHead :: revOut)

def lDivUnit (B : ℕ) (c a : List ℤ) : List ℤ :=
  lDivUnitLoop (B + 1) a.tail (lTrunc B c) []

/-- Computes truncated `List ℤ` for a 1D theta series `∑_{m = -K}^{K} s(m) X^{q(m)}`. -/
def lTheta1D (B K : ℕ) (q : ℤ → ℕ) (s : ℤ → ℤ) : List ℤ :=
  let ms : List ℤ := (List.range (2 * K + 1)).map (fun j : ℕ ↦ (j : ℤ) - (K : ℤ))
  (List.range (B + 1)).map fun d ↦
    ms.foldl (fun acc m ↦ if q m = d then acc + s m else acc) 0

end ListOps

/-! ### Section 2: Correctness Proofs (`Matches B f a`) -/

section MatchesCore

/-- `Matches B f a` means `f.coeff i = a.getD i 0` for all `i ≤ B`. -/
def Matches (B : ℕ) (f : ℤ⟦X⟧) (a : List ℤ) : Prop :=
  ∀ i ≤ B, f.coeff i = a.getD i 0

private lemma getD_lEqAux {n : ℕ} {a b : List ℤ} (h : lEqAux n a b = true) :
    ∀ i < n, a.getD i 0 = b.getD i 0 := by
  induction n generalizing a b with
  | zero => intro i hi; omega
  | succ n ih =>
    cases a with
    | nil =>
      cases b with
      | nil => intro i _; simp
      | cons y ys =>
        simp only [lEqAux, Bool.and_eq_true, decide_eq_true_eq] at h
        intro i hi
        cases i with
        | zero => simpa using h.1
        | succ i => simpa using ih h.2 i (by omega)
    | cons x xs =>
      cases b with
      | nil =>
        simp only [lEqAux, Bool.and_eq_true, decide_eq_true_eq] at h
        intro i hi
        cases i with
        | zero => simpa using h.1
        | succ i => simpa using ih h.2 i (by omega)
      | cons y ys =>
        simp only [lEqAux, Bool.and_eq_true, decide_eq_true_eq] at h
        intro i hi
        cases i with
        | zero => simpa using h.1
        | succ i => simpa using ih h.2 i (by omega)

theorem Matches.of_lEq {B : ℕ} {f : ℤ⟦X⟧} {a b : List ℤ}
    (hf : Matches B f a) (heq : lEq B a b = true) : Matches B f b := fun i hi ↦
  (hf i hi).trans (getD_lEqAux heq i (by omega))

theorem Matches.coeff_eq_zero_of_lEq_zero {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ}
    (hf : Matches B f a) (heq : lEq B a [] = true) : ∀ i ≤ B, f.coeff i = 0 := fun i hi ↦ by
  have h := (hf.of_lEq heq) i hi
  simpa using h

private lemma getD_lTruncAux (n : ℕ) (a : List ℤ) (i : ℕ) (hi : i < n) :
    (lTruncAux n a).getD i 0 = a.getD i 0 := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases a with
    | nil =>
      cases i with
      | zero => simp [lTruncAux]
      | succ i => simpa [lTruncAux] using ih [] i (by omega)
    | cons x xs =>
      cases i with
      | zero => simp [lTruncAux]
      | succ i => simpa [lTruncAux] using ih xs i (by omega)

theorem Matches.trunc {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} (hf : Matches B f a) :
    Matches B f (lTrunc B a) := fun i hi ↦
  (hf i hi).trans (getD_lTruncAux (B + 1) a i (by omega)).symm

theorem matches_zero (B : ℕ) : Matches B 0 (lZero B) := fun i hi ↦ by
  simp [lZero, List.getD_eq_getElem?_getD, show i < B + 1 by omega]

theorem matches_C (B : ℕ) (c : ℤ) : Matches B (PowerSeries.C c) (lConst B c) := fun i hi ↦ by
  cases i with
  | zero => simp [lConst]
  | succ i =>
    rw [PowerSeries.coeff_succ_C]
    simp [lConst, List.getD_eq_getElem?_getD, show i < B by omega]

theorem matches_one (B : ℕ) : Matches B 1 (lOne B) := by
  simpa [lOne, map_one] using matches_C B 1

private lemma getD_lAddAux (n : ℕ) (a b : List ℤ) (i : ℕ) (hi : i < n) :
    (lAddAux n a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction n generalizing a b i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => cases a <;> cases b <;> simp [lAddAux]
    | succ i =>
      cases a with
      | nil =>
        cases b with
        | nil => simpa [lAddAux] using ih [] [] i (by omega)
        | cons y ys => simpa [lAddAux] using ih [] ys i (by omega)
      | cons x xs =>
        cases b with
        | nil => simpa [lAddAux] using ih xs [] i (by omega)
        | cons y ys => simpa [lAddAux] using ih xs ys i (by omega)

theorem Matches.add {B : ℕ} {f g : ℤ⟦X⟧} {a b : List ℤ}
    (hf : Matches B f a) (hg : Matches B g b) : Matches B (f + g) (lAdd B a b) := fun i hi ↦ by
  rw [map_add, hf i hi, hg i hi, lAdd, getD_lAddAux (B + 1) a b i (by omega)]

private lemma getD_lSubAux (n : ℕ) (a b : List ℤ) (i : ℕ) (hi : i < n) :
    (lSubAux n a b).getD i 0 = a.getD i 0 - b.getD i 0 := by
  induction n generalizing a b i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => cases a <;> cases b <;> simp [lSubAux]
    | succ i =>
      cases a with
      | nil =>
        cases b with
        | nil => simpa [lSubAux] using ih [] [] i (by omega)
        | cons y ys => simpa [lSubAux] using ih [] ys i (by omega)
      | cons x xs =>
        cases b with
        | nil => simpa [lSubAux] using ih xs [] i (by omega)
        | cons y ys => simpa [lSubAux] using ih xs ys i (by omega)

theorem Matches.sub {B : ℕ} {f g : ℤ⟦X⟧} {a b : List ℤ}
    (hf : Matches B f a) (hg : Matches B g b) : Matches B (f - g) (lSub B a b) := fun i hi ↦ by
  rw [map_sub, hf i hi, hg i hi, lSub, getD_lSubAux (B + 1) a b i (by omega)]

theorem Matches.C_mul {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} (c : ℤ)
    (hf : Matches B f a) : Matches B (PowerSeries.C c * f) (lScale c a) := fun i hi ↦ by
  rw [PowerSeries.coeff_C_mul, hf i hi, lScale]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[i]? <;> simp

private lemma length_lScaleAdd (c : ℤ) (xs ys : List ℤ) :
    (lScaleAdd c xs ys).length = ys.length := by
  induction ys generalizing xs with
  | nil => simp [lScaleAdd]
  | cons y ys ih =>
    cases xs with
    | nil => simp [lScaleAdd]
    | cons x xs => simp [lScaleAdd, ih]

private lemma getD_lScaleAdd (c : ℤ) (xs ys : List ℤ) (i : ℕ) (hi : i < ys.length) :
    (lScaleAdd c xs ys).getD i 0 = ys.getD i 0 + c * xs.getD i 0 := by
  induction ys generalizing xs i with
  | nil => simp at hi
  | cons y ys ih =>
    cases xs with
    | nil =>
      cases i <;> simp [lScaleAdd]
    | cons x xs =>
      cases i with
      | zero => simp [lScaleAdd]
      | succ i =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        simpa [lScaleAdd] using ih xs i hi

private lemma getD_lMulAux (a b acc : List ℤ) (i : ℕ) (hi : i < acc.length) :
    (lMulAux a b acc).getD i 0 =
      acc.getD i 0 + ∑ j ∈ Finset.range (i + 1), a.getD j 0 * b.getD (i - j) 0 := by
  induction a generalizing acc i with
  | nil =>
    simp [lMulAux]
  | cons x xs ih =>
    cases acc with
    | nil => simp at hi
    | cons y ys =>
      have hlen : (if x = 0 then y :: ys else lScaleAdd x b (y :: ys)).length = ys.length + 1 := by
        split_ifs
        · simp
        · simp [length_lScaleAdd]
      have hcons : ∃ z zs, (if x = 0 then y :: ys else lScaleAdd x b (y :: ys)) = z :: zs ∧
          zs.length = ys.length ∧
          (∀ k < ys.length + 1, (z :: zs).getD k 0 = (y :: ys).getD k 0 + x * b.getD k 0) := by
        split_ifs with hx
        · refine ⟨y, ys, rfl, rfl, fun k _ ↦ by simp [hx]⟩
        · cases b with
          | nil => refine ⟨y, ys, rfl, rfl, fun k _ ↦ by simp⟩
          | cons b0 bs =>
            refine ⟨y + x * b0, lScaleAdd x bs ys, rfl, length_lScaleAdd x bs ys, fun k hk ↦ ?_⟩
            simpa [lScaleAdd] using getD_lScaleAdd x (b0 :: bs) (y :: ys) k (by simpa using hk)
      obtain ⟨z, zs, hacc', hzs_len, hget⟩ := hcons
      rw [lMulAux, hacc']
      cases i with
      | zero =>
        have h0 := hget 0 (by omega)
        simp only [List.getD_cons_zero] at h0 ⊢
        rw [h0]
        simp
      | succ i =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        rw [List.getD_cons_succ, ih zs i (by omega)]
        have h1 := hget (i + 1) (by omega)
        simp only [List.getD_cons_succ] at h1
        rw [h1]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        ring

theorem Matches.mul {B : ℕ} {f g : ℤ⟦X⟧} {a b : List ℤ}
    (hf : Matches B f a) (hg : Matches B g b) : Matches B (f * g) (lMul B a b) := fun i hi ↦ by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ f.coeff j * g.coeff k)]
  rw [lMul, getD_lMulAux a b (List.replicate (B + 1) 0) i (by simp; omega)]
  have hrep : (List.replicate (B + 1) (0 : ℤ)).getD i 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, show i < B + 1 by omega]
  rw [hrep, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hf j (hjle.trans hi), hg (i - j) (by omega)]

theorem Matches.pow {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} (hf : Matches B f a) (n : ℕ) :
    Matches B (f ^ n) (lPow B a n) := by
  induction n with
  | zero => simpa [lPow] using matches_one B
  | succ n ih =>
    cases n with
    | zero => simpa [lPow] using hf.trunc
    | succ n =>
      rw [pow_succ]
      exact ih.mul hf

theorem Matches.X_pow_mul {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} (k : ℕ) (hf : Matches B f a) :
    Matches B ((X : ℤ⟦X⟧) ^ k * f) (lShift B k a) := fun i hi ↦ by
  rw [lShift, lTrunc, getD_lTruncAux (B + 1) _ i (by omega)]
  by_cases hik : k ≤ i
  · rw [PowerSeries.coeff_X_pow_mul']
    simp only [hik, ↓reduceIte]
    rw [hf (i - k) (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp; omega), List.length_replicate]
  · rw [PowerSeries.coeff_X_pow_mul']
    simp only [hik, ↓reduceIte]
    have hlt : i < (List.replicate k (0 : ℤ)).length := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, show i < k by omega]

theorem Matches.expand {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} {k : ℕ} (hk : k ≠ 0)
    (hf : Matches B f a) : Matches B (f.expand k hk) (lExpand B k a) := fun i hi ↦ by
  have hi' : i < B + 1 := by omega
  rw [lExpand]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
    Option.map_some, Option.getD_some]
  by_cases hdiv : k ∣ i
  · obtain ⟨m, rfl⟩ := hdiv
    have hmod : k * m % k = 0 := Nat.mul_mod_right k m
    have hq : k * m / k = m := Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hk)
    rw [ite_eq_left hmod, hq, PowerSeries.coeff_expand_mul,
      hf m (by nlinarith [Nat.pos_of_ne_zero hk])]
    simp [List.getD_eq_getElem?_getD]
  · have hmod : ¬ (i % k = 0) := fun hm ↦ hdiv (Nat.dvd_of_mod_eq_zero hm)
    rw [ite_eq_right hmod, PowerSeries.coeff_expand_of_not_dvd k hk f hdiv]

private lemma getD_lNegSubstAux (neg : Bool) (n : ℕ) (a : List ℤ) (i : ℕ) (hi : i < n) :
    (lNegSubstAux neg n a).getD i 0 =
      (if neg then (-1 : ℤ) else 1) * (-1 : ℤ) ^ i * a.getD i 0 := by
  induction n generalizing neg a i with
  | zero => omega
  | succ n ih =>
    cases a with
    | nil =>
      cases i with
      | zero => simp [lNegSubstAux]
      | succ i =>
        simp only [lNegSubstAux, List.getD_cons_succ, List.getD_nil, mul_zero]
        rw [ih (!neg) [] i (by omega)]
        simp
    | cons x xs =>
      cases i with
      | zero =>
        cases neg <;> simp [lNegSubstAux]
      | succ i =>
        simp only [lNegSubstAux, List.getD_cons_succ]
        rw [ih (!neg) xs i (by omega)]
        cases neg <;> simp [pow_succ]

theorem Matches.negSubst {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} (hf : Matches B f a) :
    Matches B (LostNotebook.negSubst ℤ f) (lNegSubst B a) := fun i hi ↦ by
  rw [coeff_negSubst, hf i hi, lNegSubst, getD_lNegSubstAux false (B + 1) a i (by omega)]
  simp

/-- **Unit-Division Verification**: if `f * g = h`, `f.coeff 0 = 1`, `Matches B f a`,
`Matches B h c`, and `lEq B (lMul B a b) c = true`, then `Matches B g b`! -/
theorem Matches.of_unit_mul {B : ℕ} {f g h : ℤ⟦X⟧} {a b c : List ℤ}
    (hf0 : f.coeff 0 = 1) (hf : Matches B f a) (hh : Matches B h c)
    (hfg : f * g = h) (hcheck : lEq B (lMul B a b) c = true) :
    Matches B g b := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hmul_c : (f * g).coeff i = c.getD i 0 := by rw [hfg, hh i hi]
    have hmul_ab : (lMul B a b).getD i 0 = c.getD i 0 := getD_lEqAux hcheck i (by omega)
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ f.coeff j * g.coeff k)] at hmul_c
    rw [lMul, getD_lMulAux a b (List.replicate (B + 1) 0) i (by simp; omega)] at hmul_ab
    have hrep : (List.replicate (B + 1) (0 : ℤ)).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, show i < B + 1 by omega]
    rw [hrep, zero_add] at hmul_ab
    have heq_sum : ∑ j ∈ Finset.range (i + 1), f.coeff j * g.coeff (i - j) =
        ∑ j ∈ Finset.range (i + 1), a.getD j 0 * b.getD (i - j) 0 := hmul_c.trans hmul_ab.symm
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq_sum
    have htail : ∑ j ∈ Finset.range i, f.coeff (j + 1) * g.coeff (i - (j + 1)) =
        ∑ j ∈ Finset.range i, a.getD (j + 1) 0 * b.getD (i - (j + 1)) 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < i := Finset.mem_range.mp hj
      rw [hf (j + 1) (by omega), ih (i - (j + 1)) (by omega) (by omega)]
    have ha0 : a.getD 0 0 = 1 := by rw [← hf 0 (Nat.zero_le B), hf0]
    simp only [Nat.sub_zero, hf0, ha0, one_mul] at heq_sum
    linarith

/-! ### Section 3: Canonical `theta1D` and Rogers–Ramanujan `Matches` Lemmas -/

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

theorem matches_theta1D {B K : ℕ} {q : ℤ → ℕ} {s : ℤ → ℤ}
    (hq : ∀ m : ℤ, m.natAbs ≤ q m + 1)
    (hK : ∀ m : ℤ, (K : ℤ) < m.natAbs → B < q m) :
    Matches B (theta1D q s) (lTheta1D B K q s) := fun d hd ↦ by
  have hd' : d < B + 1 := by omega
  rw [lTheta1D]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd',
    Option.map_some, Option.getD_some]
  have hfold : ((List.range (2 * K + 1)).map (fun j : ℕ ↦ (j : ℤ) - (K : ℤ))).foldl
      (fun acc m ↦ if q m = d then acc + s m else acc) 0 =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), if q m = d then s m else 0 := by
    have hstep : (fun acc (m : ℤ) ↦ if q m = d then acc + s m else acc) =
        fun acc m ↦ acc + (if q m = d then s m else 0) := by
      ext acc m; split_ifs <;> ring
    rw [hstep, foldl_add_eq_sum, zero_add]
    have hnodup : ((List.range (2 * K + 1)).map (fun j : ℕ ↦ (j : ℤ) - (K : ℤ))).Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a _ b _ hab; omega
    have htoFinset : ((List.range (2 * K + 1)).map (fun j : ℕ ↦ (j : ℤ) - (K : ℤ))).toFinset =
        Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      ext m
      simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro ⟨h1, h2⟩
        refine ⟨(m + K).toNat, ?_, ?_⟩ <;> omega
    rw [← List.sum_toFinset _ hnodup, htoFinset]
  rw [hfold, coeff_theta1D_eq_finsum hq]
  have hsub : (Function.support fun m : ℤ ↦ if q m = d then s m else 0) ⊆
      ↑(Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
    intro m hm
    simp only [Function.mem_support, ne_eq] at hm
    have hqm : q m = d := by by_contra hne; exact hm (ite_eq_right hne)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hnot
    have hgt : (K : ℤ) < m.natAbs := by omega
    have := hK m hgt
    omega
  exact finsum_eq_sum_of_support_subset _ hsub

theorem matches_eulerProd (B K : ℕ) (hK : 2 * B + K < 3 * K * K) :
    Matches B (eulerProd ℤ) (lTheta1D B K qPent sAlt) := by
  rw [eulerProd_eq_theta1D]
  refine matches_theta1D bound_qPent fun m hm ↦ ?_
  have h2 := two_mul_qPent m
  have hK' : (2 * B + K : ℤ) < 3 * (K : ℤ) * K := by exact_mod_cast hK
  rcases le_or_gt 0 m with h0 | h0
  · have hm' : (K + 1 : ℤ) ≤ m := by omega
    nlinarith
  · have hm' : m ≤ -(K + 1 : ℤ) := by omega
    nlinarith

theorem matches_rogersG_mul_eulerProd (B K : ℕ) (hK : 2 * B + K < 5 * K * K) :
    Matches B (rogersG ℤ * eulerProd ℤ) (lTheta1D B K qA sAlt) := by
  rw [rogersG_mul_eulerProd_eq_theta1D]
  refine matches_theta1D bound_qA fun m hm ↦ ?_
  have h2 := two_mul_qA m
  have hK' : (2 * B + K : ℤ) < 5 * (K : ℤ) * K := by exact_mod_cast hK
  rcases le_or_gt 0 m with h0 | h0
  · have hm' : (K + 1 : ℤ) ≤ m := by omega
    nlinarith
  · have hm' : m ≤ -(K + 1 : ℤ) := by omega
    nlinarith

theorem matches_rogersH_mul_eulerProd (B K : ℕ) (hK : 2 * B + 3 * K < 5 * K * K) :
    Matches B (rogersH ℤ * eulerProd ℤ) (lTheta1D B K qB sAlt) := by
  rw [rogersH_mul_eulerProd_eq_theta1D]
  refine matches_theta1D bound_qB fun m hm ↦ ?_
  have h2 := two_mul_qB m
  have hK' : (2 * B + 3 * K : ℤ) < 5 * (K : ℤ) * K := by exact_mod_cast hK
  rcases le_or_gt 0 m with h0 | h0
  · have hm' : (K + 1 : ℤ) ≤ m := by omega
    nlinarith
  · have hm' : m ≤ -(K + 1 : ℤ) := by omega
    nlinarith

/-! ### Section 4: Sign-Resolution Helper in `ℤ⟦X⟧` -/

/-- If `P^2 = Q^2` in `ℤ⟦X⟧` and `P.coeff 0 = Q.coeff 0 ≠ 0`, then `P = Q`. -/
theorem eq_of_sq_eq_of_coeff_zero {P Q : ℤ⟦X⟧} (hsq : P ^ 2 = Q ^ 2)
    (h0 : P.coeff 0 = Q.coeff 0) (hne : P.coeff 0 ≠ 0) : P = Q := by
  have hfac : (P - Q) * (P + Q) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hc : (P + Q).coeff 0 = 0 := by rw [hadd]; simp
    rw [map_add, ← h0] at hc
    omega

end MatchesCore

end LostNotebook.FortyIdentities.SturmP237
