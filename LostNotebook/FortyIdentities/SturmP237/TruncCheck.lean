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
  | zero => intro _ hi; omega
  | succ n ih =>
    intro i hi
    cases a <;> cases b <;> simp only [lEqAux, Bool.and_eq_true, decide_eq_true_eq] at h
    · simp
    · cases i with | zero => simpa using h.1 | succ i => simpa using ih h.2 i (by omega)
    · cases i with | zero => simpa using h.1 | succ i => simpa using ih h.2 i (by omega)
    · cases i with | zero => simpa using h.1 | succ i => simpa using ih h.2 i (by omega)

theorem Matches.of_lEq {B : ℕ} {f : ℤ⟦X⟧} {a b : List ℤ}
    (hf : Matches B f a) (heq : lEq B a b = true) : Matches B f b := fun i hi ↦
  (hf i hi).trans (getD_lEqAux heq i (by omega))

theorem Matches.coeff_eq_zero_of_lEq_zero {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ}
    (hf : Matches B f a) (heq : lEq B a [] = true) : ∀ i ≤ B, f.coeff i = 0 := fun i hi ↦ by
  simpa using (hf.of_lEq heq) i hi

private lemma getD_lTruncAux (n : ℕ) (a : List ℤ) (i : ℕ) (hi : i < n) :
    (lTruncAux n a).getD i 0 = a.getD i 0 := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i <;> cases a <;> simp [lTruncAux]
    · exact ih [] _ (by omega)
    · exact ih _ _ (by omega)

theorem Matches.trunc {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} (hf : Matches B f a) :
    Matches B f (lTrunc B a) := fun i hi ↦
  (hf i hi).trans (getD_lTruncAux (B + 1) a i (by omega)).symm

theorem matches_zero (B : ℕ) : Matches B 0 (lZero B) := fun i hi ↦ by
  simp [lZero, List.getD_eq_getElem?_getD, show i < B + 1 by omega]

theorem matches_C (B : ℕ) (c : ℤ) : Matches B (PowerSeries.C c) (lConst B c) := fun i hi ↦ by
  cases i with
  | zero => simp [lConst]
  | succ i =>
    rw [PowerSeries.coeff_succ_C]; simp [lConst, List.getD_eq_getElem?_getD, show i < B by omega]

theorem matches_one (B : ℕ) : Matches B 1 (lOne B) := by
  simpa [lOne, map_one] using matches_C B 1

private lemma getD_lAddAux (n : ℕ) (a b : List ℤ) (i : ℕ) (hi : i < n) :
    (lAddAux n a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction n generalizing a b i with
  | zero => omega
  | succ n ih =>
    cases i <;> cases a <;> cases b <;> simp [lAddAux]
    · exact ih [] [] _ (by omega)
    · simpa using ih [] _ _ (by omega)
    · simpa using ih _ [] _ (by omega)
    · exact ih _ _ _ (by omega)

theorem Matches.add {B : ℕ} {f g : ℤ⟦X⟧} {a b : List ℤ}
    (hf : Matches B f a) (hg : Matches B g b) : Matches B (f + g) (lAdd B a b) := fun i hi ↦ by
  rw [map_add, hf i hi, hg i hi, lAdd, getD_lAddAux (B + 1) a b i (by omega)]

private lemma getD_lSubAux (n : ℕ) (a b : List ℤ) (i : ℕ) (hi : i < n) :
    (lSubAux n a b).getD i 0 = a.getD i 0 - b.getD i 0 := by
  induction n generalizing a b i with
  | zero => omega
  | succ n ih =>
    cases i <;> cases a <;> cases b <;> simp [lSubAux]
    · exact ih [] [] _ (by omega)
    · simpa using ih [] _ _ (by omega)
    · simpa using ih _ [] _ (by omega)
    · exact ih _ _ _ (by omega)

theorem Matches.sub {B : ℕ} {f g : ℤ⟦X⟧} {a b : List ℤ}
    (hf : Matches B f a) (hg : Matches B g b) : Matches B (f - g) (lSub B a b) := fun i hi ↦ by
  rw [map_sub, hf i hi, hg i hi, lSub, getD_lSubAux (B + 1) a b i (by omega)]

theorem Matches.C_mul {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} (c : ℤ)
    (hf : Matches B f a) : Matches B (PowerSeries.C c * f) (lScale c a) := fun i hi ↦ by
  rw [PowerSeries.coeff_C_mul, hf i hi, lScale]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases a[i]? <;> simp

private lemma length_lScaleAdd (c : ℤ) (xs ys : List ℤ) :
    (lScaleAdd c xs ys).length = ys.length := by
  induction ys generalizing xs with
  | nil => simp [lScaleAdd]
  | cons _ _ ih => cases xs <;> simp [lScaleAdd, ih]

private lemma getD_lScaleAdd (c : ℤ) (xs ys : List ℤ) (i : ℕ) (hi : i < ys.length) :
    (lScaleAdd c xs ys).getD i 0 = ys.getD i 0 + c * xs.getD i 0 := by
  induction ys generalizing xs i with
  | nil => simp at hi
  | cons _ _ ih =>
    cases xs <;> cases i <;> simp [lScaleAdd]
    exact ih _ _ (by simpa using hi)

private lemma getD_lMulAux (a b acc : List ℤ) (i : ℕ) (hi : i < acc.length) :
    (lMulAux a b acc).getD i 0 =
      acc.getD i 0 + ∑ j ∈ Finset.range (i + 1), a.getD j 0 * b.getD (i - j) 0 := by
  induction a generalizing acc i with
  | nil => simp [lMulAux]
  | cons x xs ih =>
    cases acc with
    | nil => simp at hi
    | cons y ys =>
      have hcons : ∃ z zs, (if x = 0 then y :: ys else lScaleAdd x b (y :: ys)) = z :: zs ∧
          zs.length = ys.length ∧
          (∀ k < ys.length + 1, (z :: zs).getD k 0 = (y :: ys).getD k 0 + x * b.getD k 0) := by
        split_ifs with hx
        · exact ⟨y, ys, rfl, rfl, fun k _ ↦ by simp [hx]⟩
        · cases b with
          | nil => exact ⟨y, ys, rfl, rfl, fun k _ ↦ by simp⟩
          | cons b0 bs =>
            exact ⟨y + x * b0, lScaleAdd x bs ys, rfl, length_lScaleAdd x bs ys, fun k hk ↦ by
              simpa [lScaleAdd] using getD_lScaleAdd x (b0 :: bs) (y :: ys) k (by simpa using hk)⟩
      obtain ⟨z, zs, hacc', hzs_len, hget⟩ := hcons
      rw [lMulAux, hacc']
      cases i with
      | zero =>
        have h0 := hget 0 (by omega); simp only [List.getD_cons_zero] at h0 ⊢; rw [h0]; simp
      | succ i =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        rw [List.getD_cons_succ, ih zs i (by omega)]
        have h1 := hget (i + 1) (by omega); simp only [List.getD_cons_succ] at h1; rw [h1]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        ring

theorem Matches.mul {B : ℕ} {f g : ℤ⟦X⟧} {a b : List ℤ}
    (hf : Matches B f a) (hg : Matches B g b) : Matches B (f * g) (lMul B a b) := fun i hi ↦ by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ f.coeff j * g.coeff k),
    lMul, getD_lMulAux a b (List.replicate (B + 1) 0) i (by simp; omega),
    show (List.replicate (B + 1) (0 : ℤ)).getD i 0 = 0 by
      simp [List.getD_eq_getElem?_getD, show i < B + 1 by omega], zero_add]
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
    | succ n => rw [pow_succ]; exact ih.mul hf

theorem Matches.X_pow_mul {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} (k : ℕ) (hf : Matches B f a) :
    Matches B ((X : ℤ⟦X⟧) ^ k * f) (lShift B k a) := fun i hi ↦ by
  rw [lShift, lTrunc, getD_lTruncAux (B + 1) _ i (by omega), PowerSeries.coeff_X_pow_mul']
  split_ifs with hik
  · rw [hf (i - k) (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp; omega), List.length_replicate]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < (List.replicate k (0 : ℤ)).length by simp; omega),
      show i < k by omega]

theorem Matches.expand {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} {k : ℕ} (hk : k ≠ 0)
    (hf : Matches B f a) : Matches B (f.expand k hk) (lExpand B k a) := fun i hi ↦ by
  rw [lExpand]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i < B + 1 by omega),
    Option.map_some, Option.getD_some]
  by_cases hdiv : k ∣ i
  · obtain ⟨m, rfl⟩ := hdiv
    rw [ite_eq_left (Nat.mul_mod_right k m), Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hk),
      PowerSeries.coeff_expand_mul, hf m (by nlinarith [Nat.pos_of_ne_zero hk])]
    simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right fun hm ↦ hdiv (Nat.dvd_of_mod_eq_zero hm),
      PowerSeries.coeff_expand_of_not_dvd k hk f hdiv]

private lemma getD_lNegSubstAux (neg : Bool) (n : ℕ) (a : List ℤ) (i : ℕ) (hi : i < n) :
    (lNegSubstAux neg n a).getD i 0 =
      (if neg then (-1 : ℤ) else 1) * (-1 : ℤ) ^ i * a.getD i 0 := by
  induction n generalizing neg a i with
  | zero => omega
  | succ n ih =>
    cases a <;> cases i
    · simp [lNegSubstAux]
    · simp only [lNegSubstAux, List.getD_cons_succ, List.getD_nil, mul_zero]
      rw [ih (!neg) [] _ (by omega)]; simp
    · cases neg <;> simp [lNegSubstAux]
    · simp only [lNegSubstAux, List.getD_cons_succ]; rw [ih (!neg) _ _ (by omega)]
      cases neg <;> simp [pow_succ]

theorem Matches.negSubst {B : ℕ} {f : ℤ⟦X⟧} {a : List ℤ} (hf : Matches B f a) :
    Matches B (LostNotebook.negSubst ℤ f) (lNegSubst B a) := fun i hi ↦ by
  rw [coeff_negSubst, hf i hi, lNegSubst, getD_lNegSubstAux false (B + 1) a i (by omega)]; simp

/-- **Unit-Division Verification**: if `f * g = h`, `f.coeff 0 = 1`, `Matches B f a`,
`Matches B h c`, and `lEq B (lMul B a b) c = true`, then `Matches B g b`! -/
theorem Matches.of_unit_mul {B : ℕ} {f g h : ℤ⟦X⟧} {a b c : List ℤ}
    (hf0 : f.coeff 0 = 1) (hf : Matches B f a) (hh : Matches B h c)
    (hfg : f * g = h) (hcheck : lEq B (lMul B a b) c = true) :
    Matches B g b := fun i hi ↦ by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hmul_c : (f * g).coeff i = c.getD i 0 := by rw [hfg, hh i hi]
    have hmul_ab : (lMul B a b).getD i 0 = c.getD i 0 := getD_lEqAux hcheck i (by omega)
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ f.coeff j * g.coeff k)] at hmul_c
    rw [lMul, getD_lMulAux a b (List.replicate (B + 1) 0) i (by simp; omega),
      show (List.replicate (B + 1) (0 : ℤ)).getD i 0 = 0 by
        simp [List.getD_eq_getElem?_getD, show i < B + 1 by omega], zero_add] at hmul_ab
    have heq_sum := hmul_c.trans hmul_ab.symm
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq_sum
    have htail : ∑ j ∈ Finset.range i, f.coeff (j + 1) * g.coeff (i - (j + 1)) =
        ∑ j ∈ Finset.range i, a.getD (j + 1) 0 * b.getD (i - (j + 1)) 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [hf (j + 1) (by omega), ih (i - (j + 1)) (by omega) (by omega)]
    have ha0 : a.getD 0 0 = 1 := by rw [← hf 0 (Nat.zero_le B), hf0]
    simp only [Nat.sub_zero, hf0, ha0, one_mul] at heq_sum
    linarith

/-! ### Section 3: Canonical `theta1D` and Rogers–Ramanujan `Matches` Lemmas -/

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons _ _ ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

theorem matches_theta1D {B K : ℕ} {q : ℤ → ℕ} {s : ℤ → ℤ}
    (hq : ∀ m : ℤ, m.natAbs ≤ q m + 1)
    (hK : ∀ m : ℤ, (K : ℤ) < m.natAbs → B < q m) :
    Matches B (theta1D q s) (lTheta1D B K q s) := fun d hd ↦ by
  rw [lTheta1D]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show d < B + 1 by omega), Option.map_some, Option.getD_some]
  have hfold : ((List.range (2 * K + 1)).map (fun j : ℕ ↦ (j : ℤ) - (K : ℤ))).foldl
      (fun acc m ↦ if q m = d then acc + s m else acc) 0 =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), if q m = d then s m else 0 := by
    rw [show (fun acc (m : ℤ) ↦ if q m = d then acc + s m else acc) =
        fun acc m ↦ acc + (if q m = d then s m else 0) by ext _ _; split_ifs <;> ring,
      foldl_add_eq_sum, zero_add]
    have hnodup : ((List.range (2 * K + 1)).map (fun j : ℕ ↦ (j : ℤ) - (K : ℤ))).Nodup :=
      (List.nodup_map_iff_inj_on List.nodup_range).mpr fun _ _ _ _ h ↦ by omega
    have htoFinset : ((List.range (2 * K + 1)).map (fun j : ℕ ↦ (j : ℤ) - (K : ℤ))).toFinset =
        Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      ext m; simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨_, _, h⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨(m + K).toNat, by omega, by omega⟩⟩
    rw [← List.sum_toFinset _ hnodup, htoFinset]
  rw [hfold, coeff_theta1D_eq_finsum hq]
  refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
  simp only [Function.mem_support, ne_eq] at hm
  have hqm : q m = d := by by_contra hne; exact hm (ite_eq_right hne)
  simp only [Finset.coe_Icc, Set.mem_Icc]
  by_contra hnot; have := hK m (by omega); omega

private lemma matches_theta_quad {B K a c : ℕ} {b : ℤ} {q : ℤ → ℕ}
    (hq : ∀ m : ℤ, m.natAbs ≤ q m + 1) (h2 : ∀ m : ℤ, 2 * (q m : ℤ) = m * ((a : ℤ) * m + b))
    (hbc : |b| ≤ c) (hK : 2 * B + c * K < a * K * K) :
    Matches B (theta1D q sAlt) (lTheta1D B K q sAlt) := by
  refine matches_theta1D hq fun m hm ↦ ?_
  have h2m := h2 m
  have hK' : (2 * B + c * K : ℤ) < (a : ℤ) * (K : ℤ) * K := by exact_mod_cast hK
  have hba : (c : ℤ) ≤ (a : ℤ) * (K : ℤ) := by nlinarith [Nat.cast_nonneg (α := ℤ) B, Nat.cast_nonneg (α := ℤ) K]
  have hbm : -(c : ℤ) * (m.natAbs : ℤ) ≤ b * m := by
    rcases le_or_gt 0 m with h | h
    · rw [show (m.natAbs : ℤ) = m by omega]; nlinarith [(abs_le.mp hbc).1]
    · rw [show (m.natAbs : ℤ) = -m by omega]; nlinarith [(abs_le.mp hbc).2]
  have hsq : m * m = (m.natAbs : ℤ) * m.natAbs := by
    rcases le_or_gt 0 m with h | h <;> rw [show (m.natAbs : ℤ) = if 0 ≤ m then m else -m by omega] <;>
      simp [h, not_le.mpr]
  have hmono : (a : ℤ) * (K : ℤ) * K - (c : ℤ) * K ≤
      (a : ℤ) * (m.natAbs : ℤ) * m.natAbs - (c : ℤ) * m.natAbs := by
    have hdiff : ((a : ℤ) * (m.natAbs : ℤ) * m.natAbs - (c : ℤ) * m.natAbs) -
        ((a : ℤ) * (K : ℤ) * K - (c : ℤ) * K) =
        ((m.natAbs : ℤ) - K) * ((a : ℤ) * ((m.natAbs : ℤ) + K) - c) := by ring
    have hprod : 0 ≤ ((m.natAbs : ℤ) - K) * ((a : ℤ) * ((m.natAbs : ℤ) + K) - c) :=
      mul_nonneg (by omega) (by nlinarith [Nat.cast_nonneg (α := ℤ) a])
    linarith
  have : (2 * B : ℤ) < 2 * (q m : ℤ) := by nlinarith [Nat.cast_nonneg (α := ℤ) a]
  omega

theorem matches_eulerProd (B K : ℕ) (hK : 2 * B + K < 3 * K * K) :
    Matches B (eulerProd ℤ) (lTheta1D B K qPent sAlt) :=
  eulerProd_eq_theta1D ▸ matches_theta_quad (a := 3) (b := -1) (c := 1) bound_qPent
    (fun m ↦ by simpa [sub_eq_add_neg] using two_mul_qPent m) (by decide) (by simpa using hK)

theorem matches_rogersG_mul_eulerProd (B K : ℕ) (hK : 2 * B + K < 5 * K * K) :
    Matches B (rogersG ℤ * eulerProd ℤ) (lTheta1D B K qA sAlt) :=
  rogersG_mul_eulerProd_eq_theta1D ▸ matches_theta_quad (a := 5) (b := 1) (c := 1) bound_qA
    (fun m ↦ by simpa using two_mul_qA m) (by decide) (by simpa using hK)

theorem matches_rogersH_mul_eulerProd (B K : ℕ) (hK : 2 * B + 3 * K < 5 * K * K) :
    Matches B (rogersH ℤ * eulerProd ℤ) (lTheta1D B K qB sAlt) :=
  rogersH_mul_eulerProd_eq_theta1D ▸ matches_theta_quad (a := 5) (b := 3) (c := 3) bound_qB
    (fun m ↦ by simpa using two_mul_qB m) (by decide) hK

/-! ### Section 4: Sign-Resolution Helper in `ℤ⟦X⟧` -/

/-- If `P^2 = Q^2` in `ℤ⟦X⟧` and `P.coeff 0 = Q.coeff 0 ≠ 0`, then `P = Q`. -/
theorem eq_of_sq_eq_of_coeff_zero {P Q : ℤ⟦X⟧} (hsq : P ^ 2 = Q ^ 2)
    (h0 : P.coeff 0 = Q.coeff 0) (hne : P.coeff 0 ≠ 0) : P = Q := by
  rcases mul_eq_zero.mp (by linear_combination hsq : (P - Q) * (P + Q) = 0) with h | h
  · exact sub_eq_zero.mp h
  · exfalso; have hc : (P + Q).coeff 0 = 0 := by rw [h]; simp
    rw [map_add, ← h0] at hc; omega

end MatchesCore

end LostNotebook.FortyIdentities.SturmP237
