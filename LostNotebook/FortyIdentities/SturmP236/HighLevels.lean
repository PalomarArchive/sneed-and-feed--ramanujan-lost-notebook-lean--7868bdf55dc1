/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.SturmP236.LowLevels

/-!
# Book p. 236 Forty Identities: High Levels (`SturmP236`)

Proves the remaining 3 high-level Book p. 236 identities using the `SturmP236` modular-Sturm engine:
* `LN_p236_id22` (level 39): `(G(x) G(x³⁹) + x⁸ H(x) H(x³⁹)) f(-x) f(-x³⁹) = (G(x¹³) H(x³) - x² G(x³) H(x¹³)) f(-x³) f(-x¹³)`
* `LN_p236_id17` (level 84, `x = q²`): `2 q (G(q⁶) G(q¹⁴) + q⁴ H(q⁶) H(q¹⁴)) = χ(q) χ(-q³) χ(q⁷) χ(-q²¹) - χ(-q) χ(q³) χ(-q⁷) χ(q²¹)`
* `LN_p236_id21` (level 124): `2 x (G(x³¹) H(x) - x⁶ G(x) H(x³¹)) = χ(x) χ(x³¹) - χ(-x) χ(-x³¹) + 2 x⁴ / (χ(-x²) χ(-x⁶²))`
-/

@[expose] public section

open Finset PowerSeries LostNotebook LostNotebook.Core.ModularSturm

namespace LostNotebook.FortyIdentities.SturmP236

/-! ### Common Helpers for High Levels -/

lemma dedekindPsi_39 : dedekindPsi 39 = 56 := by
  rw [show (39 : ℕ) = 3 * 13 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_three, dedekindPsi_thirteen]

lemma dedekindPsi_84 : dedekindPsi 84 = 192 := by
  rw [show (84 : ℕ) = 12 * 7 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_twelve, dedekindPsi_seven]

lemma dedekindPsi_124 : dedekindPsi 124 = 192 := by
  rw [show (124 : ℕ) = 4 * 31 by decide, dedekindPsi_mul_of_coprime (by decide),
    dedekindPsi_four, dedekindPsi_prime (by decide)]

lemma coeff_one_mul (f g : ℤ⟦X⟧) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b)]
  simp [Finset.sum_range_succ]

lemma coeff_one_pow_two (f : ℤ⟦X⟧) :
    (f ^ 2).coeff 1 = 2 * f.coeff 0 * f.coeff 1 := by
  rw [sq, coeff_one_mul]; ring

lemma constantCoeff_eulerProdPow (d : ℕ) (hd : d ≠ 0) :
    PowerSeries.constantCoeff (eulerProdPow ℤ d) = 1 := by
  rw [eulerProdPow_eq_expand ℤ hd, PowerSeries.constantCoeff_expand, constantCoeff_eulerProd]

lemma coeff_zero_eulerProdPow (d : ℕ) (hd : d ≠ 0) :
    (eulerProdPow ℤ d).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProdPow d hd]

lemma coeff_one_X_mul (f : ℤ⟦X⟧) : (X * f).coeff 1 = f.coeff 0 := by
  rw [coeff_one_mul, PowerSeries.coeff_zero_X, PowerSeries.coeff_one_X]
  ring

lemma coeff_one_eulerProdPow_one : (eulerProdPow ℤ 1).coeff 1 = -1 := by
  rw [eulerProdPow_one]
  exact (agrees_tEuler65 1 (by decide)).symm

lemma coeff_one_eulerProdPow_of_ge_two {d : ℕ} (hd : 2 ≤ d) :
    (eulerProdPow ℤ d).coeff 1 = 0 := by
  have hd0 : d ≠ 0 := by omega
  rw [eulerProdPow_eq_expand ℤ hd0]
  exact PowerSeries.coeff_expand_of_not_dvd d hd0 (eulerProd ℤ)
    (fun h ↦ by have := Nat.dvd_one.mp h; omega)

lemma coeff_one_pow_of_coeff_one_zero {f : ℤ⟦X⟧} (h1 : f.coeff 1 = 0) :
    ∀ n : ℕ, (f ^ n).coeff 1 = 0
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, coeff_one_mul, coeff_one_pow_of_coeff_one_zero h1 n, h1]
    ring

lemma agrees_eulerProdPow65 (d : ℕ) (hd : d ≠ 0) :
    Agrees 65 (tExpand 65 d tEuler65) (eulerProdPow ℤ d) := by
  rw [eulerProdPow_eq_expand ℤ hd]
  exact agrees_expand hd agrees_tEuler65

lemma agrees_mul_eulerProdPow65_of_ge {L : List ℤ} {f : ℤ⟦X⟧} {d : ℕ} (hd : 65 ≤ d)
    (hf : Agrees 65 L f) : Agrees 65 L (f * eulerProdPow ℤ d) := by
  have hd0 : d ≠ 0 := by omega
  intro i hi
  rw [hf i hi, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * (eulerProdPow ℤ d).coeff b),
    Finset.sum_range_succ]
  have htail : ∑ j ∈ Finset.range i, f.coeff j * (eulerProdPow ℤ d).coeff (i - j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j < i := Finset.mem_range.mp hj
    have hndvd : ¬ d ∣ (i - j) := fun h ↦ by
      have := Nat.le_of_dvd (by omega) h; omega
    rw [eulerProdPow_eq_expand ℤ hd0,
      PowerSeries.coeff_expand_of_not_dvd d hd0 (eulerProd ℤ) hndvd, mul_zero]
  rw [htail, zero_add, Nat.sub_self, coeff_zero_eulerProdPow d hd0, mul_one]

/-- Sparse-multiplier truncated product `L * S` up to degree `< M`. -/
def tMulSparse (M : ℕ) (L : List ℤ) (S : List (ℕ × ℤ)) : List ℤ :=
  (List.range M).map (fun i ↦
    S.foldl (fun acc p ↦ if p.1 ≤ i then acc + p.2 * L.getD (i - p.1) 0 else acc) 0)

/-- Dense `List ℤ` expansion of a sparse list `S : List (ℕ × ℤ)` up to degree `< M`. -/
def tFromSparse (M : ℕ) (S : List (ℕ × ℤ)) : List ℤ :=
  (List.range M).map (fun i ↦
    S.foldl (fun acc p ↦ if p.1 = i then acc + p.2 else acc) 0)

private lemma foldl_add_ite {α : Type*} (S : List α) (P : α → Prop) [DecidablePred P]
    (g : α → ℤ) (init : ℤ) :
    S.foldl (fun acc p ↦ if P p then acc + g p else acc) init =
      init + (S.map (fun p ↦ if P p then g p else 0)).sum := by
  induction S generalizing init with
  | nil => simp
  | cons a S ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs <;> rw [ih] <;> ring

private lemma sparse_sum_eq_antidiag (L : List ℤ) (S : List (ℕ × ℤ)) (i : ℕ) :
    (S.map (fun p ↦ if p.1 ≤ i then p.2 * L.getD (i - p.1) 0 else 0)).sum =
      ∑ j ∈ Finset.range (i + 1),
        (S.map (fun p ↦ if p.1 = j then p.2 else 0)).sum * L.getD (i - j) 0 := by
  induction S with
  | nil => simp
  | cons p S ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    by_cases hle : p.1 ≤ i
    · rw [ite_eq_left hle]
      have hmem : p.1 ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hmem h
    · rw [ite_eq_right hle]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : p.1 ≠ j := by omega
      simp [hne]

theorem agrees_tMulSparse {M : ℕ} {L : List ℤ} {S : List (ℕ × ℤ)} {f g : ℤ⟦X⟧}
    (hf : Agrees M L f) (hg : Agrees M (tFromSparse M S) g) :
    Agrees M (tMulSparse M L S) (f * g) := by
  intro i hi
  rw [tMulSparse, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  rw [foldl_add_ite, zero_add, sparse_sum_eq_antidiag, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ g.coeff a * f.coeff b)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjM : j < M := lt_of_le_of_lt hjle hi
  have hijM : i - j < M := lt_of_le_of_lt (Nat.sub_le i j) hi
  rw [hf (i - j) hijM, ← hg j hjM, tFromSparse, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.getElem?_range hjM, Option.map_some, Option.getD_some,
    foldl_add_ite, zero_add]

private lemma agrees_mul_sparse_lit {L1 L2 : List ℤ} {S : List (ℕ × ℤ)} {f g : ℤ⟦X⟧}
    (h1 : Agrees 65 L1 f) (h2 : Agrees 65 (tFromSparse 65 S) g)
    (heq : tMulSparse 65 L1 S = L2) :
    Agrees 65 L2 (f * g) :=
  heq ▸ agrees_tMulSparse h1 h2

private lemma agrees_euler_sparse (d : ℕ) (hd : d ≠ 0) (S : List (ℕ × ℤ))
    (heq : tFromSparse 65 S = tExpand 65 d tEuler65) :
    Agrees 65 (tFromSparse 65 S) (eulerProdPow ℤ d) :=
  heq.symm ▸ agrees_eulerProdPow65 d hd

private def sE1 : List (ℕ × ℤ) := [(0, 1), (1, -1), (2, -1), (5, 1), (7, 1), (12, -1), (15, -1), (22, 1), (26, 1), (35, -1), (40, -1), (51, 1), (57, 1)]
private def sE2 : List (ℕ × ℤ) := [(0, 1), (2, -1), (4, -1), (10, 1), (14, 1), (24, -1), (30, -1), (44, 1), (52, 1)]
private def sE3 : List (ℕ × ℤ) := [(0, 1), (3, -1), (6, -1), (15, 1), (21, 1), (36, -1), (45, -1)]
private def sE4 : List (ℕ × ℤ) := [(0, 1), (4, -1), (8, -1), (20, 1), (28, 1), (48, -1), (60, -1)]
private def sE6 : List (ℕ × ℤ) := [(0, 1), (6, -1), (12, -1), (30, 1), (42, 1)]
private def sE7 : List (ℕ × ℤ) := [(0, 1), (7, -1), (14, -1), (35, 1), (49, 1)]
private def sE12 : List (ℕ × ℤ) := [(0, 1), (12, -1), (24, -1), (60, 1)]
private def sE14 : List (ℕ × ℤ) := [(0, 1), (14, -1), (28, -1)]
private def sE21 : List (ℕ × ℤ) := [(0, 1), (21, -1), (42, -1)]
private def sE28 : List (ℕ × ℤ) := [(0, 1), (28, -1), (56, -1)]
private def sE31 : List (ℕ × ℤ) := [(0, 1), (31, -1), (62, -1)]
private def sE42 : List (ℕ × ℤ) := [(0, 1), (42, -1)]
private def sE62 : List (ℕ × ℤ) := [(0, 1), (62, -1)]
private def sG14 : List (ℕ × ℤ) := [(0, 1), (14, 1), (28, 1), (42, 1), (56, 2)]
private def sH14 : List (ℕ × ℤ) := [(0, 1), (28, 1), (42, 1), (56, 1)]
private def sTA31 : List (ℕ × ℤ) := [(0, 1), (62, -1)]
private def sTB31 : List (ℕ × ℤ) := [(0, 1), (31, -1)]
private def sU17 : List (ℕ × ℤ) := [(0, 1), (4, 1), (6, 1), (12, 1), (14, 1), (16, 1), (18, 1), (20, 1), (22, 1), (24, 2), (26, 1), (28, 2), (30, 2), (32, 2), (34, 2), (36, 3), (38, 2), (40, 3), (42, 4), (44, 3), (46, 4), (48, 5), (50, 4), (52, 5), (54, 6), (56, 6), (58, 6), (60, 8), (62, 7), (64, 8)]
private def lE2 : List ℤ :=
  [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def lG6 : List ℤ :=
  [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]
private def lH6 : List ℤ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]

lemma coeff_mul_eq_zero_of_left_lt {M : ℕ} {f g : ℤ⟦X⟧}
    (hf : ∀ i < M, f.coeff i = 0) :
    ∀ i < M, (f * g).coeff i = 0 := by
  intro i hi
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hf j (lt_of_le_of_lt hji hi), zero_mul]

lemma coeff_eq_zero_of_mul_eq_zero_lt {M : ℕ} {f g : ℤ⟦X⟧}
    (hg0 : g.coeff 0 = 1) (hfg : ∀ i < M, (f * g).coeff i = 0) :
    ∀ i < M, f.coeff i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have h1 := hfg i hi
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b),
      Finset.sum_range_succ] at h1
    have htail : ∑ j ∈ Finset.range i, f.coeff j * g.coeff (i - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j < i := Finset.mem_range.mp hj
      rw [ih j hji (lt_trans hji hi), zero_mul]
    rw [htail, zero_add, Nat.sub_self, hg0, mul_one] at h1
    exact h1

lemma coeff_zero_of_agrees_zero {M : ℕ} {L : List ℤ} {f : ℤ⟦X⟧}
    (hf : Agrees M L f) (hzero : L = tZero M) :
    ∀ i < M, f.coeff i = 0 := by
  intro i hi
  have h1 := hf i hi
  rw [hzero] at h1
  have h2 := agrees_zero M i hi
  rw [← h1, h2, map_zero]

private lemma quartic_three (A B C : ℤ⟦X⟧) :
    (A - B + C) * (A + B - C) * (A - B - C) * (A + B + C) =
      A ^ 4 - 2 * A ^ 2 * B ^ 2 - 2 * A ^ 2 * C ^ 2 + B ^ 4 + C ^ 4 - 2 * B ^ 2 * C ^ 2 := by
  ring

private lemma quartic_four (A B C E : ℤ⟦X⟧) :
    (A - B + C - E) * (A + B - C - E) * (A - B - C + E) * (A + B + C + E) =
      A ^ 4 - 2 * A ^ 2 * B ^ 2 - 2 * A ^ 2 * C ^ 2 - 2 * A ^ 2 * E ^ 2 + 8 * A * B * C * E +
        B ^ 4 + C ^ 4 + E ^ 4 - 2 * B ^ 2 * C ^ 2 - 2 * B ^ 2 * E ^ 2 - 2 * C ^ 2 * E ^ 2 := by
  ring

private lemma etaFormalProd_mul_eq_prod_pow₁ {N : ℕ} [NeZero N] (r : ℕ → ℤ) (e f1 : ℕ → ℕ) (k1 : ℕ)
    (hnn : ∀ δ ∈ N.divisors, 0 ≤ r δ + (e δ : ℤ))
    (heq : ∀ δ ∈ N.divisors, (r δ + (e δ : ℤ)).toNat = k1 * f1 δ) :
    etaFormalProd ℤ N r * (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ e δ) =
      (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ f1 δ) ^ k1 := by
  rw [etaFormalProd_mul_prod_eulerProdPow ℤ r e hnn, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  rw [heq δ hδ, pow_mul']

private lemma etaFormalProd_mul_eq_prod_pow₂ {N : ℕ} [NeZero N] (r : ℕ → ℤ) (e f1 f2 : ℕ → ℕ)
    (k1 k2 : ℕ)
    (hnn : ∀ δ ∈ N.divisors, 0 ≤ r δ + (e δ : ℤ))
    (heq : ∀ δ ∈ N.divisors, (r δ + (e δ : ℤ)).toNat = k1 * f1 δ + k2 * f2 δ) :
    etaFormalProd ℤ N r * (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ e δ) =
      (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ f1 δ) ^ k1 *
      (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ f2 δ) ^ k2 := by
  rw [etaFormalProd_mul_prod_eulerProdPow ℤ r e hnn,
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  rw [heq δ hδ, pow_add, pow_mul', pow_mul']

private lemma coeff_zero_prod_eulerProdPow {N : ℕ} (f : ℕ → ℕ) :
    (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ f δ).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  refine Finset.prod_eq_one fun δ hδ ↦ ?_
  rw [map_pow, constantCoeff_eulerProdPow δ (Nat.pos_of_mem_divisors hδ).ne', one_pow]

private lemma isUnit_prod_eulerProdPow {N : ℕ} (f : ℕ → ℕ) :
    IsUnit (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ f δ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_zero_prod_eulerProdPow]
  exact isUnit_one

/-! ### `LN_p236_id22` (Level 39) -/

section ID22

private def m22_0 : ℕ → ℤ
  | 1 => 1
  | 39 => 1
  | _ => 0

private def m22_1 : ℕ → ℤ
  | 3 => 1
  | 13 => 1
  | _ => 0

private def mRef22 : ℕ → ℤ
  | 1 => -9
  | 39 => -9
  | _ => 0

private def t22_0 : SturmTerm 39 2 mRef22 where
  kind := .u; coeff := 1; a := 1; b := 39
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m22_0; v := 2
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private def t22_1 : SturmTerm 39 2 mRef22 where
  kind := .v; coeff := -1; a := 13; b := 3
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m22_1; v := 2
  hkind := (by decide); hk := (by decide); hv := (by decide); hcusp := (by decide)
  hchar_even := (by decide); hchar_1 := (by decide); hchar_2 := (by decide)

private lemma id22_int :
    formalU 1 39 (by decide) (by decide) * eulerProd ℤ * eulerProdPow ℤ 39 =
    formalV 13 3 (by decide) (by decide) * eulerProdPow ℤ 3 * eulerProdPow ℤ 13 := by
  have hsum := powerSeries_sum_eq_zero_of_rr_sturm_trunc (N := 39) (k := 2) (m_ref := mRef22)
    (by decide) (M := 10) (by decide)
    (by rw [dedekindPsi_39]; decide)
    (ds := [1, 3, 13, 39]) (by decide) (by decide)
    [t22_0, t22_1] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    SturmTerm.formal, t22_0, t22_1, map_one, one_mul, map_neg] at hsum
  have heta0 : etaFormalProd ℤ 39 (fun δ ↦ 2 * m22_0 δ) =
      eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 39 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (39 : ℕ).divisors = {1, 3, 13, 39} by decide]
    simp [m22_0]
  have heta1 : etaFormalProd ℤ 39 (fun δ ↦ 2 * m22_1 δ) =
      eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 13 ^ 2 := by
    rw [etaFormalProd_of_nonneg _ (by decide), show (39 : ℕ).divisors = {1, 3, 13, 39} by decide]
    simp [m22_1]
  rw [heta0, heta1, eulerProdPow_one] at hsum
  have hsq :
      (formalU 1 39 (by decide) (by decide) * eulerProd ℤ * eulerProdPow ℤ 39) ^ 2 =
      (formalV 13 3 (by decide) (by decide) * eulerProdPow ℤ 3 * eulerProdPow ℤ 13) ^ 2 := by
    have hX : (X : ℤ⟦X⟧) ^ 2 *
        ((formalU 1 39 (by decide) (by decide) * eulerProd ℤ * eulerProdPow ℤ 39) ^ 2 -
          (formalV 13 3 (by decide) (by decide) * eulerProdPow ℤ 3 * eulerProdPow ℤ 13) ^ 2) = 0 := by
      linear_combination hsum
    exact sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left (pow_ne_zero 2 X_ne_zero))
  refine eq_of_sq_eq_of_coeff_zero hsq ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_formalU 1 39 _ _ (by decide), constantCoeff_formalV 13 3 _ _ (by decide),
      constantCoeff_eulerProd, eulerProdPow_eq_expand ℤ (by decide : (39 : ℕ) ≠ 0),
      eulerProdPow_eq_expand ℤ (by decide : (3 : ℕ) ≠ 0),
      eulerProdPow_eq_expand ℤ (by decide : (13 : ℕ) ≠ 0),
      PowerSeries.constantCoeff_expand, mul_one]
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_formalU 1 39 _ _ (by decide), constantCoeff_eulerProd,
      eulerProdPow_eq_expand ℤ (by decide : (39 : ℕ) ≠ 0),
      PowerSeries.constantCoeff_expand]
    decide

/-- Catalog ID: LN_p236_id22
`{G(x) G(x³⁹) + x⁸ H(x) H(x³⁹)} f(-x) f(-x³⁹) = {G(x¹³) H(x³) - x² G(x³) H(x¹³)} f(-x³) f(-x¹³)`
over any commutative ring `R`. -/
theorem LN_p236_id22 (R : Type*) [CommRing R] :
    (rogersG R * (rogersG R).expand 39 (by decide) +
        X ^ 8 * (rogersH R * (rogersH R).expand 39 (by decide))) *
        eulerProd R * eulerProdPow R 39 =
    ((rogersG R).expand 13 (by decide) * (rogersH R).expand 3 (by decide) -
        X ^ 2 * ((rogersG R).expand 3 (by decide) * (rogersH R).expand 13 (by decide))) *
        eulerProdPow R 3 * eulerProdPow R 13 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id22_int
  rw [map_mul, map_mul, map_mul, map_mul, map_formalU, map_formalV] at h
  simpa [PowerSeries.expand_one, map_eulerProd, map_eulerProdPow] using h

end ID22

/-! ### `LN_p236_id17` (Level 84, `x = q²`) -/

section ID17

private def m17_0 : ℕ → ℤ
  | 2 => 1 | 6 => 1 | 14 => 1 | 42 => 1 | _ => 0

private def m17_1 : ℕ → ℤ
  | 1 => -1 | 2 => 3 | 3 => 1 | 4 => -1 | 7 => -1 | 14 => 3 | 21 => 1 | 28 => -1 | _ => 0

private def m17_2 : ℕ → ℤ
  | 1 => 1 | 3 => -1 | 6 => 3 | 7 => 1 | 12 => -1 | 21 => -1 | 42 => 3 | 84 => -1 | _ => 0

private def m17_3 : ℕ → ℤ
  | 1 => -2 | 2 => 5 | 3 => 2 | 4 => -2 | 6 => -1 | 7 => -2 | 14 => 5 | 21 => 2 | 28 => -2 | 42 => -1 | _ => 0

private def m17_4 : ℕ → ℤ
  | 1 => 2 | 2 => -1 | 3 => -2 | 6 => 5 | 7 => 2 | 12 => -2 | 14 => -1 | 21 => -2 | 42 => 5 | 84 => -2 | _ => 0

private def m17_5 : ℕ → ℤ
  | 2 => 2 | 4 => -1 | 6 => 2 | 12 => -1 | 14 => 2 | 28 => -1 | 42 => 2 | 84 => -1 | _ => 0

private def mRef17 : ℕ → ℤ
  | 2 => 1 | 6 => -19 | 14 => -19 | 42 => 1 | _ => 0

private def e17 : ℕ → ℕ
  | 1 => 4 | 2 => 2 | 3 => 4 | 4 => 4 | 6 => 2 | 7 => 4
  | 12 => 4 | 14 => 2 | 21 => 4 | 28 => 4 | 42 => 2 | 84 => 4 | _ => 0

private lemma hdiv84 : (84 : ℕ).divisors = {1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84} := by
  decide +kernel

private def expP17 : ℕ → ℕ | _ => 1
private def expB17 : ℕ → ℕ | 2 => 3 | 3 => 2 | 12 => 1 | 14 => 3 | 21 => 2 | 84 => 1 | _ => 0
private def expC17 : ℕ → ℕ | 1 => 2 | 4 => 1 | 6 => 3 | 7 => 2 | 28 => 1 | 42 => 3 | _ => 0

private def t17_0 : SturmTerm 84 4 mRef17 where
  kind := .u; coeff := 16; a := 6; b := 14
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 4; m := m17_0; v := 4
  hkind := (by decide); hk := (by rw [hdiv84]; decide); hv := (by rw [hdiv84]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv84]; decide)
  hchar_even := (by rw [hdiv84]; decide); hchar_1 := (by rw [hdiv84]; decide); hchar_2 := (by rw [hdiv84]; decide)

private def t17_1 : SturmTerm 84 4 mRef17 where
  kind := .u; coeff := -8; a := 6; b := 14
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m17_1; v := 2
  hkind := (by decide); hk := (by rw [hdiv84]; decide); hv := (by rw [hdiv84]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv84]; decide)
  hchar_even := (by rw [hdiv84]; decide); hchar_1 := (by rw [hdiv84]; decide); hchar_2 := (by rw [hdiv84]; decide)

private def t17_2 : SturmTerm 84 4 mRef17 where
  kind := .u; coeff := -8; a := 6; b := 14
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m17_2; v := 2
  hkind := (by decide); hk := (by rw [hdiv84]; decide); hv := (by rw [hdiv84]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv84]; decide)
  hchar_even := (by rw [hdiv84]; decide); hchar_1 := (by rw [hdiv84]; decide); hchar_2 := (by rw [hdiv84]; decide)

private def t17_3 : SturmTerm 84 4 mRef17 where
  kind := .u; coeff := 1; a := 6; b := 14
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m17_3; v := 0
  hkind := (by decide); hk := (by rw [hdiv84]; decide); hv := (by rw [hdiv84]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv84]; decide)
  hchar_even := (by rw [hdiv84]; decide); hchar_1 := (by rw [hdiv84]; decide); hchar_2 := (by rw [hdiv84]; decide)

private def t17_4 : SturmTerm 84 4 mRef17 where
  kind := .u; coeff := 1; a := 6; b := 14
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m17_4; v := 0
  hkind := (by decide); hk := (by rw [hdiv84]; decide); hv := (by rw [hdiv84]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv84]; decide)
  hchar_even := (by rw [hdiv84]; decide); hchar_1 := (by rw [hdiv84]; decide); hchar_2 := (by rw [hdiv84]; decide)

private def t17_5 : SturmTerm 84 4 mRef17 where
  kind := .u; coeff := -2; a := 6; b := 14
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m17_5; v := 0
  hkind := (by decide); hk := (by rw [hdiv84]; decide); hv := (by rw [hdiv84]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv84]; decide)
  hchar_even := (by rw [hdiv84]; decide); hchar_1 := (by rw [hdiv84]; decide); hchar_2 := (by rw [hdiv84]; decide)

private def l17_GG : List ℤ :=
  [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 5, 0, 3, 0, 2, 0, 6, 0, 5, 0, 2, 0, 7, 0, 6, 0, 3]
private def l17_HH : List ℤ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 3, 0, 0, 0, 1, 0, 3, 0, 0, 0, 1, 0, 4, 0, 1, 0, 1, 0, 5, 0, 0, 0, 2]
private def l17_UP : List ℤ :=
  [1, -1, -2, 0, 1, 4, -1, 0, -1, 0, 4, -4, -8, -5, 10, 0, -1, -10, 5, 16, 12, 9, -14, 0, 4, 1, -40, 0, -34, 24, 20, -16, 13, -36, 39, -20, 37, 25, 32, 0, 88, -10, -65, -40, -70, 0, -88, 64, -129, 44, 24, 36, -19, -4, 119, 0, 93, 45, 41, 4, 106, -215, -15, 0, -88]
private def l17_p1 : List ℤ :=
  [1, -1, -2, 1, 0, 2, 1, 0, 0, -2, 1, -2, -2, 0, 2, -1, 0, 2, 0, 2, 0, 1, 0, 0, -2, 0, 0, 0, -1, -2, -2, 0, 2, 0, 0, -2, 3, 0, 0, 2, 0, 0, 2, 0, 2, -1, -2, 0, 0, 0, -2, 2, 0, -2, -2, -1, -2, 2, 0, 0, 0, 0, 0, 0, 0]
private def l17_p2 : List ℤ :=
  [1, -1, -2, 0, 1, 4, -1, 1, 0, -4, 1, -4, -1, -1, 4, 4, -2, 0, 4, 2, -2, 4, -3, -4, -4, -1, 0, 0, -1, 0, -3, 2, 4, 0, 3, 0, 4, 1, 4, -4, 2, 0, -3, -1, 0, -8, -2, 4, 0, 1, -12, 4, 2, 0, 0, -4, 2, 8, 1, 4, 4, -1, 0, 0, -1]
private def l17_p3 : List ℤ :=
  [1, -1, -2, 0, 0, 5, 1, 1, -2, -7, 4, -5, -2, -1, 4, 7, -1, 5, -1, 2, 2, 4, -13, -10, 1, -1, -2, 3, 6, -8, -1, 2, 9, 4, 9, 3, -1, -3, 9, -8, -9, 2, -9, 3, -12, -10, 1, 11, -6, 14, -11, -1, 1, 2, 18, -13, 3, 12, 13, 6, 6, -7, -3, -5, -2]
private def l17_p4 : List ℤ :=
  [1, -1, -2, 0, 0, 5, 0, 2, 0, -7, 4, -10, -4, -1, 8, 14, -5, 5, 0, 2, 0, 4, -16, -10, 4, -2, -8, -8, 20, -3, 0, 0, 7, -3, 16, 26, 0, -3, 0, -22, -20, 2, -8, 2, -28, 1, 0, 16, 4, 17, -8, 14, 0, -26, 32, -32, 28, 33, 16, -10, -8, -4, 16, -8, -20]
private def l17_p5 : List ℤ :=
  [1, -1, -2, 0, 0, 5, 0, 1, 1, -5, 4, -10, -9, -1, 5, 15, 4, 1, 10, 1, 1, -6, -30, 2, -5, 8, -6, -7, 8, -1, 15, -9, 9, 3, 24, 3, 18, 5, -4, -27, -4, -6, -52, 5, -32, 5, 5, 35, -15, 8, 3, 38, 4, -4, 43, -38, 25, 23, 13, -3, 6, -64, 35, -25, -34]
private def l17_p6 : List ℤ :=
  [1, -1, -2, 0, 0, 5, 0, 1, 1, -5, 4, -10, -10, 0, 7, 15, 4, -4, 10, 0, 0, -1, -34, 12, 3, 10, -9, -22, 4, -7, 5, -11, 7, 14, 50, 11, 32, -2, -3, -35, -16, -6, -77, 13, -42, 8, 11, 30, -28, -5, 13, 72, 0, 3, 80, -34, 48, 15, -16, -41, 4, -78, 34, -36, -34]
private def l17_p7 : List ℤ :=
  [1, -1, -2, 0, 0, 5, 0, 1, 1, -5, 4, -10, -10, 0, 6, 16, 6, -4, 10, -5, 0, -2, -35, 17, -1, 20, 1, -22, -4, -21, 3, -7, -3, 9, 50, 11, 65, -9, -10, -35, 3, 16, -88, 5, -51, 23, -6, 16, -78, -15, 15, 62, 0, 28, 105, -6, 121, 9, 21, -38, -14, -122, 12, -42, -79]
private def l17_p8 : List ℤ :=
  [1, -1, -2, 0, 0, 5, 0, 1, 1, -5, 4, -10, -10, 0, 6, 16, 6, -4, 10, -5, 0, -3, -34, 19, -1, 20, -4, -22, -5, -22, 8, -11, 7, 19, 50, 5, 49, -15, -6, -45, 8, 16, -87, 41, -66, 24, -26, 10, -56, -12, 35, 64, 3, 41, 106, -56, 104, -72, 24, -24, 11, -120, -4, 48, -49]
private def l17_p9 : List ℤ :=
  [1, -1, -2, 0, 0, 5, 0, 1, 1, -5, 4, -10, -10, 0, 6, 16, 6, -4, 10, -5, 0, -3, -34, 19, -1, 20, -4, -22, -6, -21, 10, -11, 7, 14, 50, 4, 48, -10, -10, -35, 18, 16, -93, 25, -72, 28, -36, 15, -56, -9, 69, 45, 4, 21, 110, -34, 108, -49, 18, -13, 4, -144, -54, 42, -99]
private def l17_p10 : List ℤ :=
  [1, -1, -2, 0, 0, 5, 0, 1, 1, -5, 4, -10, -10, 0, 6, 16, 6, -4, 10, -5, 0, -3, -34, 19, -1, 20, -4, -22, -6, -21, 10, -11, 7, 14, 50, 4, 48, -10, -10, -35, 18, 16, -94, 26, -70, 28, -36, 10, -56, -10, 68, 50, 0, 31, 120, -34, 102, -65, 12, -9, -6, -139, -54, 45, -65]
private def l17_A : List ℤ :=
  [0, 2, -2, -4, 0, 2, 8, -2, 0, -2, 0, 8, -8, -16, -10, 20, 0, -2, -20, 10, 32, 24, 18, -28, 0, 8, 2, -80, 0, -68, 48, 40, -32, 26, -72, 78, -40, 74, 50, 64, 0, 176, -20, -130, -80, -140, 0, -176, 128, -258, 88, 48, 72, -38, -8, 238, 0, 186, 90, 82, 8, 212, -430, -30, 0]
private def l17_b1 : List ℤ :=
  [1, 0, -2, 0, -1, 0, 2, 0, 1, 0, 2, 0, -2, 0, 0, 0, -2, 0, -2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, -2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, -2, 0, -1, 0, 0, 0, 2, 0, 2, 0, -2, 0, 2, 0, 1, 0, 2, 0, 0]
private def l17_b2 : List ℤ :=
  [1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0, 0, 0, 0, 0]
private def l17_b3 : List ℤ :=
  [1, 0, -3, -1, 0, 3, 4, 0, 3, -5, 0, 0, -12, 0, 0, 8, 0, -3, 7, 0, 9, 6, 0, -12, 0, 0, -9, -2, 0, 0, -11, 0, 0, 4, 0, 9, 10, 0, 3, 0, 0, 9, 8, 0, 0, -25, 0, 3, -6, 0, 0, -16, 0, 0, 0, 0, -24, 20, 0, 15, 0, 0, 15, 13, 0]
private def l17_b4 : List ℤ :=
  [1, 0, -3, -2, 0, 6, 4, 0, 3, -8, 0, -6, -11, 0, -3, 26, 0, -6, 10, 0, 15, -4, 0, -18, -19, 0, -3, -16, 0, 24, -6, 0, 6, 12, 0, 18, 30, 0, -18, -6, 0, -6, -2, 0, -27, -40, 0, -12, 26, 0, 3, 2, 0, 0, 24, 0, -15, 60, 0, 54, -53, 0, 48, -10, 0]
private def l17_b5 : List ℤ :=
  [1, 0, -3, -2, 0, 6, 4, 0, 3, -8, 0, -6, -12, 0, 0, 28, 0, -12, 6, 0, 12, 4, 0, -12, -9, 0, 3, -40, 0, 24, -20, 0, -12, 24, 0, 42, 60, 0, -12, -16, 0, -24, -6, 0, -48, -48, 0, -12, 15, 0, 24, 24, 0, -18, 32, 0, 6, 88, 0, 48, -108, 0, 60, -8, 0]
private def l17_b6 : List ℤ :=
  [1, 0, -3, -2, 0, 6, 4, 0, 3, -8, 0, -6, -12, 0, -1, 28, 3, -10, 6, -6, 8, 4, -3, -4, -9, 6, 15, -40, -1, -4, -17, 14, -18, 18, -16, 38, 57, 20, -3, -10, 9, 16, -6, -52, -28, -36, 6, -36, 3, -46, -36, 36, 21, -2, 29, 64, 12, 64, 68, 96, -96, -12, 45, -50, -84]
private def l17_b7 : List ℤ :=
  [1, 0, -3, -2, 0, 6, 4, 0, 3, -8, 0, -6, -12, 0, -2, 28, 6, -8, 6, -12, 4, 4, -6, 4, -9, 12, 27, -40, -1, -32, -17, 26, -24, 18, -28, 34, 57, 32, 6, -10, 6, 56, -4, -76, -14, -40, 18, -48, 11, -88, -90, 20, 33, 2, 5, 88, 19, 120, 113, 118, -84, 6, 58, -42, -105]
private def l17_b8 : List ℤ :=
  [1, 0, -3, -2, 0, 6, 4, 0, 3, -8, 0, -6, -12, 0, -3, 28, 9, -6, 6, -18, 0, 4, -9, 12, -9, 18, 39, -40, 0, -60, -20, 36, -30, 24, -36, 30, 60, 36, 15, -16, -9, 96, -1, -72, -3, -58, 36, -54, 35, -126, -141, -16, 36, 0, -28, 72, 24, 228, 144, 132, -78, 36, 75, 12, -72]
private def l17_b9 : List ℤ :=
  [1, 0, -3, -2, 0, 6, 4, 0, 3, -8, 0, -6, -12, 0, -3, 28, 9, -6, 6, -18, 0, 3, -9, 15, -7, 18, 33, -44, 0, -63, -12, 36, -24, 36, -36, 33, 32, 27, 21, -22, 9, 96, -6, -63, -12, -47, 18, -99, 71, -126, -84, 12, 0, 36, -40, 108, -3, 140, 99, 123, -68, 63, -21, 9, 9]
private def l17_B : List ℤ :=
  [1, 0, -3, -2, 0, 6, 4, 0, 3, -8, 0, -6, -12, 0, -3, 28, 9, -6, 6, -18, 0, 2, -9, 18, -5, 18, 27, -48, 0, -66, -4, 36, -18, 48, -36, 36, 4, 18, 27, -28, 27, 96, -10, -54, -24, -38, 0, -138, 111, -126, -24, 32, -36, 66, -64, 144, -33, 80, 63, 108, -52, 72, -117, 12, 81]
private def l17_c1 : List ℤ :=
  [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2, 0, 0, -2, -2, 0, 0, -2, -1, 0, 2, 2, -2, 2, 1, 2, 0, 2, -2, -2, 2, 0, -2, 0, -4, 0, 0, 0, 1, -2, 0, 0, 2, 0, 2, 2, 1, -2, 0, 2, 2, 0, 0, -2, 0, -2, 0, -2, 2]
private def l17_c2 : List ℤ :=
  [1, -2, -1, 2, 0, 4, -1, -2, -4, -2, 4, -2, 1, 2, 4, -2, 4, 0, -4, 0, -3, -4, -4, 4, 0, 2, 0, 6, 0, -2, -1, 4, 4, 4, -4, -8, 4, -6, 0, -2, -8, 0, 7, -2, 4, -2, 4, 0, 0, 6, 4, 0, -4, 0, 0, 0, 1, 6, -4, -4, -8, 2, -4, -4, 0]
private def l17_c3 : List ℤ :=
  [1, -2, -1, 2, 0, 4, -2, 0, -3, -4, 4, -6, 1, 6, 9, -2, 0, -2, -4, 0, -3, 0, -12, 6, 3, 0, -1, 12, 0, -6, 4, 0, 6, 4, 0, -6, 4, -14, -8, -14, 0, 8, 6, 0, 3, -4, 20, 12, -16, 12, -7, -2, 0, 2, -6, 0, -3, 12, 0, -6, -13, 0, -8, -10, 0]
private def l17_c4 : List ℤ :=
  [1, -2, -1, 2, 0, 4, -3, 2, -2, -6, 4, -10, 2, 8, 13, 0, -4, 0, -3, -6, -9, 6, -16, 14, 6, -6, -7, 14, 12, -10, 6, -2, 9, -6, 12, -2, -5, -14, -16, -34, 4, 14, 0, 18, 13, 6, 20, 12, -32, 26, -8, 12, -28, -18, 8, -6, 9, 28, -20, -28, 9, -12, 5, -16, -12]
private def l17_c5 : List ℤ :=
  [1, -2, -1, 2, 0, 4, -4, 4, -1, -8, 4, -14, 4, 8, 16, 4, -8, 6, -2, -16, -20, 12, -16, 24, 7, -8, -11, 8, 32, -24, 4, 8, 24, -24, 16, -2, -20, -4, -20, -48, -16, 16, 2, 40, 32, 48, 0, 4, -33, 18, -16, 40, -64, -40, 48, -48, 10, 24, -4, -32, 36, -40, 4, -56, 32]
private def l17_c6 : List ℤ :=
  [1, -2, -1, 2, 0, 4, -4, 3, 1, -7, 2, -14, 0, 12, 11, 7, 1, 0, 12, -24, -24, -8, -19, 40, -3, 8, 1, 20, 4, -12, -12, -5, 34, 3, 28, -45, 18, -33, -33, -64, 23, -12, -24, 83, 24, 64, 10, 48, -57, 35, -34, 3, -84, 6, 48, -55, 6, -17, -60, -5, 54, -99, 101, -36, 4]
private def l17_c7 : List ℤ :=
  [1, -2, -1, 2, 0, 4, -4, 2, 3, -6, 0, -14, -4, 16, 7, 8, 9, -4, 26, -28, -32, -22, -27, 46, -5, 10, 25, 32, 1, 0, -53, -2, 14, 26, 32, -40, 47, -62, -23, -106, 23, -64, 20, 78, 62, 104, 26, 22, -61, 116, -130, 12, -113, 72, -43, -14, -10, -84, -54, 14, 32, -194, 245, -62, 50]
private def l17_c8 : List ℤ :=
  [1, -2, -1, 2, 0, 4, -4, 2, 3, -6, 0, -14, -4, 16, 7, 8, 9, -4, 26, -28, -32, -22, -27, 46, -5, 10, 25, 32, 0, 2, -52, -4, 14, 22, 36, -42, 44, -56, -23, -92, 27, -80, 13, 70, 53, 108, 0, 50, -29, 138, -103, -34, -108, 62, -68, -46, -12, -82, 0, 14, 18, -224, 217, -24, 0]
private def l17_c9 : List ℤ :=
  [1, -2, -1, 2, 0, 4, -4, 2, 3, -6, 0, -14, -4, 16, 7, 8, 9, -4, 26, -28, -32, -22, -27, 46, -5, 10, 25, 32, 0, 2, -52, -4, 14, 22, 36, -42, 44, -56, -23, -92, 27, -80, 12, 72, 54, 106, 0, 46, -25, 136, -106, -28, -108, 76, -64, -62, -19, -90, -9, 18, -8, -196, 249, -2, 27]
private def l17_c10 : List ℤ :=
  [1, -2, -1, 2, 0, 4, -4, 2, 3, -6, 0, -14, -4, 16, 7, 8, 9, -4, 26, -28, -32, -22, -27, 46, -5, 10, 25, 32, 0, 2, -52, -4, 14, 22, 36, -42, 44, -56, -23, -92, 27, -80, 11, 74, 55, 104, 0, 42, -21, 134, -109, -22, -108, 90, -60, -78, -26, -98, -18, 22, -34, -168, 281, 20, 54]
private def l17_C : List ℤ :=
  [1, -2, -1, 2, 0, 4, -4, 2, 3, -6, 0, -14, -4, 16, 7, 8, 9, -4, 26, -28, -32, -22, -27, 46, -5, 10, 25, 32, 0, 2, -52, -4, 14, 22, 36, -42, 44, -56, -23, -92, 27, -80, 10, 76, 56, 102, 0, 38, -17, 132, -112, -16, -108, 104, -56, -94, -33, -106, -27, 26, -60, -140, 313, 42, 81]

set_option maxHeartbeats 800000 in
private lemma id17_int :
    2 * X * formalU 6 14 (by decide) (by decide) =
    ramanujanChi ℤ * (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
      (ramanujanChi ℤ).expand 7 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 21 (by decide) -
    negSubst ℤ (ramanujanChi ℤ) * (ramanujanChi ℤ).expand 3 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) *
      (ramanujanChi ℤ).expand 21 (by decide) := by
  set ts : List (SturmTerm 84 4 mRef17) := [t17_0, t17_1, t17_2, t17_3, t17_4, t17_5]
  set F : ℤ⟦X⟧ := (ts.map SturmTerm.formal).sum
  set D : ℤ⟦X⟧ := ∏ δ ∈ (84 : ℕ).divisors, eulerProdPow ℤ δ ^ e17 δ
  set P : ℤ⟦X⟧ := ∏ δ ∈ (84 : ℕ).divisors, eulerProdPow ℤ δ ^ expP17 δ
  set A : ℤ⟦X⟧ := 2 * X * formalU 6 14 (by decide) (by decide) * P
  set B : ℤ⟦X⟧ := ∏ δ ∈ (84 : ℕ).divisors, eulerProdPow ℤ δ ^ expB17 δ
  set C : ℤ⟦X⟧ := ∏ δ ∈ (84 : ℕ).divisors, eulerProdPow ℤ δ ^ expC17 δ
  have hP_def : P = eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
      eulerProdPow ℤ 4 * eulerProdPow ℤ 6 * eulerProdPow ℤ 7 *
      eulerProdPow ℤ 12 * eulerProdPow ℤ 14 * eulerProdPow ℤ 21 *
      eulerProdPow ℤ 28 * eulerProdPow ℤ 42 * eulerProdPow ℤ 84 := by
    simp only [P, hdiv84]; simp [expP17, mul_assoc]
  have hB_def : B = eulerProdPow ℤ 2 ^ 3 * eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 12 *
      eulerProdPow ℤ 14 ^ 3 * eulerProdPow ℤ 21 ^ 2 * eulerProdPow ℤ 84 := by
    simp only [B, hdiv84]; simp [expB17, mul_assoc]
  have hC_def : C = eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 4 * eulerProdPow ℤ 6 ^ 3 *
      eulerProdPow ℤ 7 ^ 2 * eulerProdPow ℤ 28 * eulerProdPow ℤ 42 ^ 3 := by
    simp only [C, hdiv84]; simp [expC17, mul_assoc]
  -- Step 1: Algebraic identity F * D = (A - B + C) * (A + B - C) * (A - B - C) * (A + B + C)
  have hc0 : etaFormalProd ℤ 84 (fun δ ↦ 2 * m17_0 δ) * D = P ^ 4 :=
    etaFormalProd_mul_eq_prod_pow₁ _ e17 expP17 4 (by rw [hdiv84]; decide) (by rw [hdiv84]; decide)
  have hc1 : etaFormalProd ℤ 84 (fun δ ↦ 2 * m17_1 δ) * D = P ^ 2 * B ^ 2 :=
    etaFormalProd_mul_eq_prod_pow₂ _ e17 expP17 expB17 2 2 (by rw [hdiv84]; decide) (by rw [hdiv84]; decide)
  have hc2 : etaFormalProd ℤ 84 (fun δ ↦ 2 * m17_2 δ) * D = P ^ 2 * C ^ 2 :=
    etaFormalProd_mul_eq_prod_pow₂ _ e17 expP17 expC17 2 2 (by rw [hdiv84]; decide) (by rw [hdiv84]; decide)
  have hc3 : etaFormalProd ℤ 84 (fun δ ↦ 2 * m17_3 δ) * D = B ^ 4 :=
    etaFormalProd_mul_eq_prod_pow₁ _ e17 expB17 4 (by rw [hdiv84]; decide) (by rw [hdiv84]; decide)
  have hc4 : etaFormalProd ℤ 84 (fun δ ↦ 2 * m17_4 δ) * D = C ^ 4 :=
    etaFormalProd_mul_eq_prod_pow₁ _ e17 expC17 4 (by rw [hdiv84]; decide) (by rw [hdiv84]; decide)
  have hc5 : etaFormalProd ℤ 84 (fun δ ↦ 2 * m17_5 δ) * D = B ^ 2 * C ^ 2 :=
    etaFormalProd_mul_eq_prod_pow₂ _ e17 expB17 expC17 2 2 (by rw [hdiv84]; decide) (by rw [hdiv84]; decide)
  have hFD : F * D = (A - B + C) * (A + B - C) * (A - B - C) * (A + B + C) := by
    rw [quartic_three]
    simp only [F, ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      SturmTerm.formal, t17_0, t17_1, t17_2, t17_3, t17_4, t17_5,
      pow_zero, mul_one, one_mul, map_one, map_neg, map_ofNat, add_mul, mul_assoc, neg_mul]
    rw [hc0, hc1, hc2, hc3, hc4, hc5]
    simp only [A]
    ring
  -- Step 2: Check linear factor A - B + C vanishes up to degree < 65 via sparse kernel `decide`
  have hf1_0 : Agrees 65 tEuler65 (eulerProdPow ℤ 1) := by
    rw [eulerProdPow_one]; exact agrees_tEuler65
  have hf1 := agrees_euler_sparse 1 (by decide) sE1 (by decide +kernel)
  have hf2 := agrees_euler_sparse 2 (by decide) sE2 (by decide +kernel)
  have hf3 := agrees_euler_sparse 3 (by decide) sE3 (by decide +kernel)
  have hf4 := agrees_euler_sparse 4 (by decide) sE4 (by decide +kernel)
  have hf6 := agrees_euler_sparse 6 (by decide) sE6 (by decide +kernel)
  have hf7 := agrees_euler_sparse 7 (by decide) sE7 (by decide +kernel)
  have hf12 := agrees_euler_sparse 12 (by decide) sE12 (by decide +kernel)
  have hf14 := agrees_euler_sparse 14 (by decide) sE14 (by decide +kernel)
  have hf21 := agrees_euler_sparse 21 (by decide) sE21 (by decide +kernel)
  have hf28 := agrees_euler_sparse 28 (by decide) sE28 (by decide +kernel)
  have hf42 := agrees_euler_sparse 42 (by decide) sE42 (by decide +kernel)
  have hU_ag : Agrees 65 (tFromSparse 65 sU17) (formalU 6 14 (by decide) (by decide)) := by
    have hG14 : Agrees 65 (tFromSparse 65 sG14) ((rogersG ℤ).expand 14 (by decide)) :=
      (show tFromSparse 65 sG14 = tExpand 65 14 tRogersG65 by decide +kernel).symm ▸
        agrees_expand (by decide) agrees_tRogersG65
    have hH14 : Agrees 65 (tFromSparse 65 sH14) ((rogersH ℤ).expand 14 (by decide)) :=
      (show tFromSparse 65 sH14 = tExpand 65 14 tRogersH65 by decide +kernel).symm ▸
        agrees_expand (by decide) agrees_tRogersH65
    have hG6 : Agrees 65 lG6 ((rogersG ℤ).expand 6 (by decide)) :=
      (show tExpand 65 6 tRogersG65 = lG6 by decide +kernel) ▸
        agrees_expand (d := 6) (by decide) agrees_tRogersG65
    have hH6 : Agrees 65 lH6 ((rogersH ℤ).expand 6 (by decide)) :=
      (show tExpand 65 6 tRogersH65 = lH6 by decide +kernel) ▸
        agrees_expand (d := 6) (by decide) agrees_tRogersH65
    have hGG := agrees_mul_sparse_lit hG6 hG14 (L2 := l17_GG) (by decide +kernel)
    have hHH := agrees_mul_sparse_lit hH6 hH14 (L2 := l17_HH) (by decide +kernel)
    have hUraw := agrees_add hGG (agrees_shift (v := (6 + 14) / 5) hHH)
    exact (show tAdd 65 l17_GG (tShift 65 4 l17_HH) = tFromSparse 65 sU17 by decide +kernel) ▸ hUraw
  have hP_ag : Agrees 65 l17_p10 P := by
    have hp1 := agrees_mul_sparse_lit hf1_0 hf2 (L2 := l17_p1) (by decide +kernel)
    have hp2 := agrees_mul_sparse_lit hp1 hf3 (L2 := l17_p2) (by decide +kernel)
    have hp3 := agrees_mul_sparse_lit hp2 hf4 (L2 := l17_p3) (by decide +kernel)
    have hp4 := agrees_mul_sparse_lit hp3 hf6 (L2 := l17_p4) (by decide +kernel)
    have hp5 := agrees_mul_sparse_lit hp4 hf7 (L2 := l17_p5) (by decide +kernel)
    have hp6 := agrees_mul_sparse_lit hp5 hf12 (L2 := l17_p6) (by decide +kernel)
    have hp7 := agrees_mul_sparse_lit hp6 hf14 (L2 := l17_p7) (by decide +kernel)
    have hp8 := agrees_mul_sparse_lit hp7 hf21 (L2 := l17_p8) (by decide +kernel)
    have hp9 := agrees_mul_sparse_lit hp8 hf28 (L2 := l17_p9) (by decide +kernel)
    have hp10 := agrees_mul_sparse_lit hp9 hf42 (L2 := l17_p10) (by decide +kernel)
    rw [hP_def]
    exact agrees_mul_eulerProdPow65_of_ge (d := 84) (by decide) hp10
  have hA_ag : Agrees 65 l17_A A := by
    have hUP := agrees_mul_sparse_lit hP_ag hU_ag (L2 := l17_UP) (by decide +kernel)
    have hAeq : A = PowerSeries.C (2 : ℤ) * ((X : ℤ⟦X⟧) ^ 1 *
        (P * formalU 6 14 (by decide) (by decide))) := by
      simp only [A, map_ofNat, pow_one]; ring
    rw [hAeq]
    exact (show tScale 65 2 (tShift 65 1 l17_UP) = l17_A by decide +kernel) ▸
      agrees_scale (agrees_shift hUP)
  have hB_ag : Agrees 65 l17_B B := by
    have hf2_0 : Agrees 65 lE2 (eulerProdPow ℤ 2) :=
      (show tExpand 65 2 tEuler65 = lE2 by decide +kernel) ▸ agrees_eulerProdPow65 2 (by decide)
    have hb1 := agrees_mul_sparse_lit hf2_0 hf2 (L2 := l17_b1) (by decide +kernel)
    have hb2 := agrees_mul_sparse_lit hb1 hf2 (L2 := l17_b2) (by decide +kernel)
    have hb3 := agrees_mul_sparse_lit hb2 hf3 (L2 := l17_b3) (by decide +kernel)
    have hb4 := agrees_mul_sparse_lit hb3 hf3 (L2 := l17_b4) (by decide +kernel)
    have hb5 := agrees_mul_sparse_lit hb4 hf12 (L2 := l17_b5) (by decide +kernel)
    have hb6 := agrees_mul_sparse_lit hb5 hf14 (L2 := l17_b6) (by decide +kernel)
    have hb7 := agrees_mul_sparse_lit hb6 hf14 (L2 := l17_b7) (by decide +kernel)
    have hb8 := agrees_mul_sparse_lit hb7 hf14 (L2 := l17_b8) (by decide +kernel)
    have hb9 := agrees_mul_sparse_lit hb8 hf21 (L2 := l17_b9) (by decide +kernel)
    have hb10 := agrees_mul_sparse_lit hb9 hf21 (L2 := l17_B) (by decide +kernel)
    have hb11 := agrees_mul_eulerProdPow65_of_ge (d := 84) (by decide) hb10
    have hBeq : eulerProdPow ℤ 2 * eulerProdPow ℤ 2 * eulerProdPow ℤ 2 *
        eulerProdPow ℤ 3 * eulerProdPow ℤ 3 * eulerProdPow ℤ 12 *
        eulerProdPow ℤ 14 * eulerProdPow ℤ 14 * eulerProdPow ℤ 14 *
        eulerProdPow ℤ 21 * eulerProdPow ℤ 21 * eulerProdPow ℤ 84 = B := by rw [hB_def]; ring
    exact hBeq ▸ hb11
  have hC_ag : Agrees 65 l17_C C := by
    have hc1' := agrees_mul_sparse_lit hf1_0 hf1 (L2 := l17_c1) (by decide +kernel)
    have hc2' := agrees_mul_sparse_lit hc1' hf4 (L2 := l17_c2) (by decide +kernel)
    have hc3' := agrees_mul_sparse_lit hc2' hf6 (L2 := l17_c3) (by decide +kernel)
    have hc4' := agrees_mul_sparse_lit hc3' hf6 (L2 := l17_c4) (by decide +kernel)
    have hc5' := agrees_mul_sparse_lit hc4' hf6 (L2 := l17_c5) (by decide +kernel)
    have hc6' := agrees_mul_sparse_lit hc5' hf7 (L2 := l17_c6) (by decide +kernel)
    have hc7' := agrees_mul_sparse_lit hc6' hf7 (L2 := l17_c7) (by decide +kernel)
    have hc8' := agrees_mul_sparse_lit hc7' hf28 (L2 := l17_c8) (by decide +kernel)
    have hc9' := agrees_mul_sparse_lit hc8' hf42 (L2 := l17_c9) (by decide +kernel)
    have hc10' := agrees_mul_sparse_lit hc9' hf42 (L2 := l17_c10) (by decide +kernel)
    have hc11' := agrees_mul_sparse_lit hc10' hf42 (L2 := l17_C) (by decide +kernel)
    have hCeq : eulerProdPow ℤ 1 * eulerProdPow ℤ 1 * eulerProdPow ℤ 4 *
        eulerProdPow ℤ 6 * eulerProdPow ℤ 6 * eulerProdPow ℤ 6 *
        eulerProdPow ℤ 7 * eulerProdPow ℤ 7 * eulerProdPow ℤ 28 *
        eulerProdPow ℤ 42 * eulerProdPow ℤ 42 * eulerProdPow ℤ 42 = C := by rw [hC_def]; ring
    exact hCeq ▸ hc11'
  have hlin_zero : ∀ i < 65, (A - B + C).coeff i = 0 :=
    coeff_zero_of_agrees_zero (agrees_add (agrees_sub hA_ag hB_ag) hC_ag) (by decide +kernel)
  -- Step 3: Lift to F * D, cancel D at each coeff i < 65, apply Master Sturm theorem -> F = 0
  have hD0 : D.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [D, map_prod, map_pow]
    refine Finset.prod_eq_one fun δ hδ ↦ ?_
    have hδ0 : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
    have h0 : PowerSeries.constantCoeff (eulerProdPow ℤ δ) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_eulerProdPow δ hδ0
    rw [h0, one_pow]
  have hFD_lt : ∀ i < 65, (F * D).coeff i = 0 := by
    have hassoc : F * D = (A - B + C) * ((A + B - C) * (A - B - C) * (A + B + C)) := by
      rw [hFD]; ring
    rw [hassoc]
    exact coeff_mul_eq_zero_of_left_lt hlin_zero
  have hF_lt : ∀ i < 65, F.coeff i = 0 := coeff_eq_zero_of_mul_eq_zero_lt hD0 hFD_lt
  have hF0 : F = 0 := powerSeries_sum_eq_zero_of_rr_sturm (N := 84) (k := 4) (m_ref := mRef17)
    (by rw [hdiv84]; decide) ts fun i hi ↦ hF_lt i (by rw [dedekindPsi_84] at hi; omega)
  have hquartic : (A - B + C) * (A + B - C) * (A - B - C) * (A + B + C) = 0 := by
    rw [← hFD, hF0, zero_mul]
  -- Step 4: Rule out the 3 spurious factors via coeff 0 and coeff 1
  have hP0 : P.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expP17
  have hA0 : A.coeff 0 = 0 := by
    have : A = X * (2 * formalU 6 14 (by decide) (by decide) * P) := by ring
    rw [this, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hA1 : A.coeff 1 = 2 := by
    have : A = X * (2 * formalU 6 14 (by decide) (by decide) * P) := by ring
    rw [this, coeff_one_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_mul, map_ofNat, constantCoeff_formalU 6 14 _ _ (by decide),
      ← PowerSeries.coeff_zero_eq_constantCoeff, hP0]
    decide
  have hB0 : B.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expB17
  have hC0 : C.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expC17
  have hB1 : B.coeff 1 = 0 := by
    rw [hB_def]
    simp only [coeff_one_mul,
      coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 2)),
      coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 3)),
      coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 12),
      coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 14)),
      coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 21)),
      coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 84)]
    ring
  have hC1 : C.coeff 1 = -2 := by
    have hrest0 : (eulerProdPow ℤ 4 * eulerProdPow ℤ 6 ^ 3 * eulerProdPow ℤ 7 ^ 2 *
        eulerProdPow ℤ 28 * eulerProdPow ℤ 42 ^ 3).coeff 0 = 1 := by
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
        constantCoeff_eulerProdPow 4 (by decide), constantCoeff_eulerProdPow 6 (by decide),
        constantCoeff_eulerProdPow 7 (by decide), constantCoeff_eulerProdPow 28 (by decide),
        constantCoeff_eulerProdPow 42 (by decide), one_pow, mul_one]
    have hrest1 : (eulerProdPow ℤ 4 * eulerProdPow ℤ 6 ^ 3 * eulerProdPow ℤ 7 ^ 2 *
        eulerProdPow ℤ 28 * eulerProdPow ℤ 42 ^ 3).coeff 1 = 0 := by
      simp only [coeff_one_mul,
        coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 4),
        coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 6)),
        coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 7)),
        coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 28),
        coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 42))]
      ring
    have hCeq : C = eulerProdPow ℤ 1 ^ 2 * (eulerProdPow ℤ 4 * eulerProdPow ℤ 6 ^ 3 *
        eulerProdPow ℤ 7 ^ 2 * eulerProdPow ℤ 28 * eulerProdPow ℤ 42 ^ 3) := by rw [hC_def]; ring
    rw [hCeq, coeff_one_mul, hrest0, hrest1, coeff_one_pow_two,
      coeff_zero_eulerProdPow 1 (by decide), coeff_one_eulerProdPow_one]
    ring
  have hABC : A - B + C = 0 :=
    eq_zero_of_four_factors_eq_zero hquartic
      (ne_zero_of_coeff_ne_zero (n := 1) (by simp only [map_sub, map_add, hA1, hB1, hC1]; decide))
      (ne_zero_of_coeff_ne_zero (n := 0) (by simp only [map_sub, hA0, hB0, hC0]; decide))
      (ne_zero_of_coeff_ne_zero (n := 0) (by simp only [map_add, hA0, hB0, hC0]; decide))
  -- Step 5: Translate B = T1 * P and C = T2 * P and cancel unit P
  have hchi1 : ramanujanChi ℤ * eulerProdPow ℤ 1 * eulerProdPow ℤ 4 = eulerProdPow ℤ 2 ^ 2 := by
    simpa [eulerProdPow_one] using ramanujanChi_mul_eulerProd_mul_eulerProdPow_four ℤ
  have hchi7 : (ramanujanChi ℤ).expand 7 (by decide) * eulerProdPow ℤ 7 * eulerProdPow ℤ 28 =
      eulerProdPow ℤ 14 ^ 2 := ramanujanChi_expand_mul ℤ (d := 7) (by decide)
  have hchi3 : (ramanujanChi ℤ).expand 3 (by decide) * eulerProdPow ℤ 3 * eulerProdPow ℤ 12 =
      eulerProdPow ℤ 6 ^ 2 := ramanujanChi_expand_mul ℤ (d := 3) (by decide)
  have hchi21 : (ramanujanChi ℤ).expand 21 (by decide) * eulerProdPow ℤ 21 * eulerProdPow ℤ 84 =
      eulerProdPow ℤ 42 ^ 2 := ramanujanChi_expand_mul ℤ (d := 21) (by decide)
  have hnchi1 : negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2 = eulerProdPow ℤ 1 := by
    simpa [eulerProdPow_one] using negSubst_ramanujanChi_mul_eulerProdPow_two ℤ
  have hnchi3 : (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6 =
      eulerProdPow ℤ 3 := negSubst_ramanujanChi_expand_mul ℤ (d := 3) (by decide)
  have hnchi7 : (negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) * eulerProdPow ℤ 14 =
      eulerProdPow ℤ 7 := negSubst_ramanujanChi_expand_mul ℤ (d := 7) (by decide)
  have hnchi21 : (negSubst ℤ (ramanujanChi ℤ)).expand 21 (by decide) * eulerProdPow ℤ 42 =
      eulerProdPow ℤ 21 := negSubst_ramanujanChi_expand_mul ℤ (d := 21) (by decide)
  have hBP : (ramanujanChi ℤ * (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
      (ramanujanChi ℤ).expand 7 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 21 (by decide)) * P = B := by
    rw [hP_def, hB_def]
    calc (ramanujanChi ℤ * (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
            (ramanujanChi ℤ).expand 7 (by decide) *
            (negSubst ℤ (ramanujanChi ℤ)).expand 21 (by decide)) *
            (eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
              eulerProdPow ℤ 4 * eulerProdPow ℤ 6 * eulerProdPow ℤ 7 *
              eulerProdPow ℤ 12 * eulerProdPow ℤ 14 * eulerProdPow ℤ 21 *
              eulerProdPow ℤ 28 * eulerProdPow ℤ 42 * eulerProdPow ℤ 84)
        = (ramanujanChi ℤ * eulerProdPow ℤ 1 * eulerProdPow ℤ 4) *
          ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
          ((ramanujanChi ℤ).expand 7 (by decide) * eulerProdPow ℤ 7 * eulerProdPow ℤ 28) *
          ((negSubst ℤ (ramanujanChi ℤ)).expand 21 (by decide) * eulerProdPow ℤ 42) *
          (eulerProdPow ℤ 2 * eulerProdPow ℤ 3 * eulerProdPow ℤ 12 *
            eulerProdPow ℤ 14 * eulerProdPow ℤ 21 * eulerProdPow ℤ 84) := by ring
      _ = eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 3 * eulerProdPow ℤ 14 ^ 2 * eulerProdPow ℤ 21 *
          (eulerProdPow ℤ 2 * eulerProdPow ℤ 3 * eulerProdPow ℤ 12 *
            eulerProdPow ℤ 14 * eulerProdPow ℤ 21 * eulerProdPow ℤ 84) := by
          rw [hchi1, hnchi3, hchi7, hnchi21]
      _ = eulerProdPow ℤ 2 ^ 3 * eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 12 *
          eulerProdPow ℤ 14 ^ 3 * eulerProdPow ℤ 21 ^ 2 * eulerProdPow ℤ 84 := by ring
  have hCP : (negSubst ℤ (ramanujanChi ℤ) * (ramanujanChi ℤ).expand 3 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) *
      (ramanujanChi ℤ).expand 21 (by decide)) * P = C := by
    rw [hP_def, hC_def]
    calc (negSubst ℤ (ramanujanChi ℤ) * (ramanujanChi ℤ).expand 3 (by decide) *
            (negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) *
            (ramanujanChi ℤ).expand 21 (by decide)) *
            (eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
              eulerProdPow ℤ 4 * eulerProdPow ℤ 6 * eulerProdPow ℤ 7 *
              eulerProdPow ℤ 12 * eulerProdPow ℤ 14 * eulerProdPow ℤ 21 *
              eulerProdPow ℤ 28 * eulerProdPow ℤ 42 * eulerProdPow ℤ 84)
        = (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) *
          ((ramanujanChi ℤ).expand 3 (by decide) * eulerProdPow ℤ 3 * eulerProdPow ℤ 12) *
          ((negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) * eulerProdPow ℤ 14) *
          ((ramanujanChi ℤ).expand 21 (by decide) * eulerProdPow ℤ 21 * eulerProdPow ℤ 84) *
          (eulerProdPow ℤ 1 * eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
            eulerProdPow ℤ 7 * eulerProdPow ℤ 28 * eulerProdPow ℤ 42) := by ring
      _ = eulerProdPow ℤ 1 * eulerProdPow ℤ 6 ^ 2 * eulerProdPow ℤ 7 * eulerProdPow ℤ 42 ^ 2 *
          (eulerProdPow ℤ 1 * eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
            eulerProdPow ℤ 7 * eulerProdPow ℤ 28 * eulerProdPow ℤ 42) := by
          rw [hnchi1, hchi3, hnchi7, hchi21]
      _ = eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 4 * eulerProdPow ℤ 6 ^ 3 *
          eulerProdPow ℤ 7 ^ 2 * eulerProdPow ℤ 28 * eulerProdPow ℤ 42 ^ 3 := by ring
  have hPunit : IsUnit P := isUnit_prod_eulerProdPow expP17
  apply hPunit.mul_right_cancel
  rw [sub_mul, hBP, hCP]
  linear_combination hABC

/-- Catalog ID: LN_p236_id17
**Ramanujan's Level-21 Chi-Product Identity** (Book p. 236, lines 18–19; Berndt et al. Entry 3.15,
second equality), expressed faithfully in `R⟦X⟧` over any commutative ring `R` via `x = q²`
(clearing `2 q`):
$$2 q \big(G(q^6) G(q^{14}) + q^4 H(q^6) H(q^{14})\big)
  = \chi(q) \chi(-q^3) \chi(q^7) \chi(-q^{21}) - \chi(-q) \chi(q^3) \chi(-q^7) \chi(q^{21}).$$ -/
theorem LN_p236_id17 (R : Type*) [CommRing R] :
    2 * X * ((rogersG R).expand 6 (by decide) * (rogersG R).expand 14 (by decide) +
        X ^ 4 * ((rogersH R).expand 6 (by decide) * (rogersH R).expand 14 (by decide))) =
    ramanujanChi R * (negSubst R (ramanujanChi R)).expand 3 (by decide) *
      (ramanujanChi R).expand 7 (by decide) *
      (negSubst R (ramanujanChi R)).expand 21 (by decide) -
    negSubst R (ramanujanChi R) * (ramanujanChi R).expand 3 (by decide) *
      (negSubst R (ramanujanChi R)).expand 7 (by decide) *
      (ramanujanChi R).expand 21 (by decide) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id17_int
  rw [map_mul, map_mul, map_ofNat, PowerSeries.map_X, map_formalU, map_sub] at h
  simpa [map_mul, map_expand, map_negSubst, map_ramanujanChi] using h

end ID17

/-! ### `LN_p236_id21` (Level 124) -/

section ID21

private def m21_0 : ℕ → ℤ
  | 1 => 2 | 31 => 2 | _ => 0

private def m21_1 : ℕ → ℤ
  | 1 => 1 | 2 => 2 | 4 => -1 | 31 => 1 | 62 => 2 | 124 => -1 | _ => 0

private def m21_2 : ℕ → ℤ
  | 1 => 3 | 2 => -1 | 31 => 3 | 62 => -1 | _ => 0

private def m21_3 : ℕ → ℤ
  | 1 => 2 | 2 => -1 | 4 => 1 | 31 => 2 | 62 => -1 | 124 => 1 | _ => 0

private def m21_5 : ℕ → ℤ
  | 2 => 4 | 4 => -2 | 62 => 4 | 124 => -2 | _ => 0

private def m21_6 : ℕ → ℤ
  | 1 => 4 | 2 => -2 | 31 => 4 | 62 => -2 | _ => 0

private def m21_7 : ℕ → ℤ
  | 1 => 2 | 2 => -2 | 4 => 2 | 31 => 2 | 62 => -2 | 124 => 2 | _ => 0

private def m21_8 : ℕ → ℤ
  | 1 => 2 | 2 => 1 | 4 => -1 | 31 => 2 | 62 => 1 | 124 => -1 | _ => 0

private def m21_9 : ℕ → ℤ
  | 1 => 1 | 2 => 1 | 31 => 1 | 62 => 1 | _ => 0

private def m21_10 : ℕ → ℤ
  | 1 => 3 | 2 => -2 | 4 => 1 | 31 => 3 | 62 => -2 | 124 => 1 | _ => 0

private def mRef21 : ℕ → ℤ
  | 1 => -18 | 31 => -18 | _ => 0

private def e21 : ℕ → ℕ
  | 2 => 4 | 4 => 4 | 62 => 4 | 124 => 4 | _ => 0

private lemma hdiv124 : (124 : ℕ).divisors = {1, 2, 4, 31, 62, 124} := by
  decide +kernel

private def expQ21 : ℕ → ℕ | _ => 1
private def expB21 : ℕ → ℕ | 2 => 3 | 62 => 3 | _ => 0
private def expC21 : ℕ → ℕ | 1 => 2 | 4 => 1 | 31 => 2 | 124 => 1 | _ => 0
private def expE21 : ℕ → ℕ | 1 => 1 | 4 => 2 | 31 => 1 | 124 => 2 | _ => 0

private def t21_0 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := 16; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 4; m := m21_0; v := 4
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def t21_1 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := -8; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m21_1; v := 2
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def t21_2 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := -8; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m21_2; v := 2
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def t21_3 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := -32; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 2; m := m21_3; v := 10
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def t21_4 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := 32; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 1; m := m21_0; v := 5
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def t21_5 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := 1; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m21_5; v := 0
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def t21_6 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := 1; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m21_6; v := 0
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def t21_7 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := 16; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m21_7; v := 16
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def t21_8 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := -2; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m21_8; v := 0
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def t21_9 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := -8; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m21_9; v := 8
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def t21_10 : SturmTerm 124 4 mRef21 where
  kind := .v; coeff := -8; a := 31; b := 1
  ha := (by decide); hb := (by decide); haN := (by decide); hbN := (by decide)
  p := 0; m := m21_10; v := 8
  hkind := (by decide); hk := (by rw [hdiv124]; decide); hv := (by rw [hdiv124]; decide)
  hcusp := (by simp only [etaCuspVal24N, hdiv124]; decide)
  hchar_even := (by rw [hdiv124]; decide); hchar_1 := (by rw [hdiv124]; decide); hchar_2 := (by rw [hdiv124]; decide)

private def l21_vf : List ℤ :=
  [1, -1, 0, 0, -1, 0, -1, 1, 1, 1, 0, 0, 0, 1, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, -1, -1, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, -1, -1, 1, 0]
private def l21_v1 : List ℤ :=
  [1, -1, -1, 1, -2, 1, 0, 1, 3, 0, 1, -3, -1, 0, 0, -3, -1, 0, -1, 3, 0, 2, 2, 2, -1, 0, 0, 0, 0, -1, 1, -1, -3, -1, 1, 0, 0, -1, -2, -2, 0, 1, 2, 0, 3, 0, 3, 2, 0, -1, -4, 2, 2, -1, -3, -1, 1, 2, -4, 1, 3, -2, -1, 3, 1]
private def l21_v2 : List ℤ :=
  [1, -1, -1, 1, -3, 2, 1, 0, 4, 0, 2, -5, -2, -1, -1, -1, -3, 0, -2, 9, 3, 1, 2, 3, -2, -1, -1, -4, 5, -4, -1, -5, -5, 1, 0, -1, 5, 1, -4, -1, 2, 5, 5, 1, 1, 0, 2, 7, -4, 0, -5, 0, -3, -2, -1, -6, -4, 2, 1, 0, -3, -2, 10, 5, 3]
private def l21_VQ : List ℤ :=
  [1, -1, -1, 1, -3, 2, 1, 0, 4, 0, 2, -5, -2, -1, -1, -1, -3, 0, -2, 9, 3, 1, 2, 3, -2, -1, -1, -4, 5, -4, -1, -5, -5, 1, 0, -1, 5, 1, -4, -1, 2, 5, 5, 1, 1, 0, 2, 7, -4, 0, -5, 0, -3, -2, -1, -6, -4, 2, 1, 0, -3, -2, 9, 6, 4]
private def l21_A : List ℤ :=
  [0, 2, -2, -2, 2, -6, 4, 2, 0, 8, 0, 4, -10, -4, -2, -2, -2, -6, 0, -4, 18, 6, 2, 4, 6, -4, -2, -2, -8, 10, -8, -2, -10, -10, 2, 0, -2, 10, 2, -8, -2, 4, 10, 10, 2, 2, 0, 4, 14, -8, 0, -10, 0, -6, -4, -2, -12, -8, 4, 2, 0, -6, -4, 18, 12]
private def l21_b3 : List ℤ :=
  [1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0, 0, -1, 0, 3]
private def l21_b4 : List ℤ :=
  [1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0, 0, -2, 0, 6]
private def l21_B : List ℤ :=
  [1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0, 0, -3, 0, 9]
private def l21_c3 : List ℤ :=
  [1, -2, -1, 2, 0, 4, -1, -2, -4, -2, 4, -2, 1, 2, 4, -2, 4, 0, -4, 0, -3, -4, -4, 4, 0, 2, 0, 6, 0, -2, -1, 3, 6, 5, -6, -8, 0, -5, 2, 2, -6, -4, 9, -3, 2, -6, 6, -4, 0, 10, 4, 3, 0, 4, -4, 0, -1, 6, -10, -4, -6, 3, -9, -6, -3]
private def l21_C : List ℤ :=
  [1, -2, -1, 2, 0, 4, -1, -2, -4, -2, 4, -2, 1, 2, 4, -2, 4, 0, -4, 0, -3, -4, -4, 4, 0, 2, 0, 6, 0, -2, -1, 2, 8, 6, -8, -8, -4, -4, 4, 6, -4, -8, 11, -4, 0, -10, 8, -8, 0, 14, 4, 6, 4, 8, -8, 0, -3, 6, -16, -4, -4, 4, -13, -10, -7]
private def l21_e1 : List ℤ :=
  [1, -1, -1, 0, -1, 2, 1, 1, -1, 0, 1, -1, -1, -1, 0, -2, 1, 0, 0, 1, 2, -1, 0, 1, 0, 1, 0, 1, 1, -1, -3, 0, -1, 1, -1, -1, 0, 0, 0, 1, -2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 2, 1, 0, -1, 1, -3, 0, 1, 0, -1, -1, 0, 1, 0, 0]
private def l21_e2 : List ℤ :=
  [1, -1, -1, 0, -2, 3, 2, 1, -1, -1, 1, -2, 1, -3, -2, -2, 3, 1, -1, 4, 3, -1, -1, 2, -4, 4, 1, 0, -1, -2, -3, -3, -4, 2, 3, -3, 0, 0, 5, 2, 0, -3, 2, -1, 4, 1, 0, 1, 3, 0, -2, 2, -1, -2, -4, -5, 2, 0, -7, 3, -4, 3, 1, 5, 2]
private def l21_e3 : List ℤ :=
  [1, -1, -1, 0, -2, 3, 2, 1, -1, -1, 1, -2, 1, -3, -2, -2, 3, 1, -1, 4, 3, -1, -1, 2, -4, 4, 1, 0, -1, -2, -3, -4, -3, 3, 3, -1, -3, -2, 4, 3, 1, -4, 4, -2, 7, 3, 2, -2, 2, 1, -6, -1, 0, -1, -6, -1, -2, -1, -7, 4, -2, 6, 3, 10, 1]
private def l21_E : List ℤ :=
  [0, 0, 0, 0, 2, -2, -2, 0, -4, 6, 4, 2, -2, -2, 2, -4, 2, -6, -4, -4, 6, 2, -2, 8, 6, -2, -2, 4, -8, 8, 2, 0, -2, -4, -6, -8, -6, 6, 6, -2, -6, -4, 8, 6, 2, -8, 8, -4, 14, 6, 4, -4, 4, 2, -12, -2, 0, -2, -12, -2, -4, -2, -14, 8, -4]

set_option maxHeartbeats 800000 in
private lemma id21_cleared_int :
    2 * X * formalV 31 1 (by decide) (by decide) *
      ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) *
        (negSubst ℤ (ramanujanChi ℤ)).expand 62 (by decide)) =
    (ramanujanChi ℤ * (ramanujanChi ℤ).expand 31 (by decide) -
      negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 31 (by decide)) *
      ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) *
        (negSubst ℤ (ramanujanChi ℤ)).expand 62 (by decide)) +
    2 * X ^ 4 := by
  set ts : List (SturmTerm 124 4 mRef21) :=
    [t21_0, t21_1, t21_2, t21_3, t21_4, t21_5, t21_6, t21_7, t21_8, t21_9, t21_10]
  set F : ℤ⟦X⟧ := (ts.map SturmTerm.formal).sum
  set D : ℤ⟦X⟧ := ∏ δ ∈ (124 : ℕ).divisors, eulerProdPow ℤ δ ^ e21 δ
  set Q : ℤ⟦X⟧ := ∏ δ ∈ (124 : ℕ).divisors, eulerProdPow ℤ δ ^ expQ21 δ
  set A : ℤ⟦X⟧ := 2 * X * formalV 31 1 (by decide) (by decide) * Q
  set B : ℤ⟦X⟧ := ∏ δ ∈ (124 : ℕ).divisors, eulerProdPow ℤ δ ^ expB21 δ
  set C : ℤ⟦X⟧ := ∏ δ ∈ (124 : ℕ).divisors, eulerProdPow ℤ δ ^ expC21 δ
  set E0 : ℤ⟦X⟧ := ∏ δ ∈ (124 : ℕ).divisors, eulerProdPow ℤ δ ^ expE21 δ
  set E : ℤ⟦X⟧ := 2 * X ^ 4 * E0
  have hQ_def : Q = eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 4 *
      eulerProdPow ℤ 31 * eulerProdPow ℤ 62 * eulerProdPow ℤ 124 := by
    simp only [Q, hdiv124]; simp [expQ21, mul_assoc]
  have hB_def : B = eulerProdPow ℤ 2 ^ 3 * eulerProdPow ℤ 62 ^ 3 := by
    simp only [B, hdiv124]; simp [expB21]
  have hC_def : C = eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 4 * eulerProdPow ℤ 31 ^ 2 *
      eulerProdPow ℤ 124 := by
    simp only [C, hdiv124]; simp [expC21, mul_assoc]
  have hE0_def : E0 = eulerProdPow ℤ 1 * eulerProdPow ℤ 4 ^ 2 * eulerProdPow ℤ 31 *
      eulerProdPow ℤ 124 ^ 2 := by
    simp only [E0, hdiv124]; simp [expE21, mul_assoc]
  -- Step 1: Algebraic identity F * D = (A - B + C - E) * (A + B - C - E) * (A - B - C + E) * (A + B + C + E)
  have hc0 : etaFormalProd ℤ 124 (fun δ ↦ 2 * m21_0 δ) * D = Q ^ 4 :=
    etaFormalProd_mul_eq_prod_pow₁ _ e21 expQ21 4 (by rw [hdiv124]; decide) (by rw [hdiv124]; decide)
  have hc1 : etaFormalProd ℤ 124 (fun δ ↦ 2 * m21_1 δ) * D = Q ^ 2 * B ^ 2 :=
    etaFormalProd_mul_eq_prod_pow₂ _ e21 expQ21 expB21 2 2 (by rw [hdiv124]; decide) (by rw [hdiv124]; decide)
  have hc2 : etaFormalProd ℤ 124 (fun δ ↦ 2 * m21_2 δ) * D = Q ^ 2 * C ^ 2 :=
    etaFormalProd_mul_eq_prod_pow₂ _ e21 expQ21 expC21 2 2 (by rw [hdiv124]; decide) (by rw [hdiv124]; decide)
  have hc3 : etaFormalProd ℤ 124 (fun δ ↦ 2 * m21_3 δ) * D = Q ^ 2 * E0 ^ 2 :=
    etaFormalProd_mul_eq_prod_pow₂ _ e21 expQ21 expE21 2 2 (by rw [hdiv124]; decide) (by rw [hdiv124]; decide)
  have hc5 : etaFormalProd ℤ 124 (fun δ ↦ 2 * m21_5 δ) * D = B ^ 4 :=
    etaFormalProd_mul_eq_prod_pow₁ _ e21 expB21 4 (by rw [hdiv124]; decide) (by rw [hdiv124]; decide)
  have hc6 : etaFormalProd ℤ 124 (fun δ ↦ 2 * m21_6 δ) * D = C ^ 4 :=
    etaFormalProd_mul_eq_prod_pow₁ _ e21 expC21 4 (by rw [hdiv124]; decide) (by rw [hdiv124]; decide)
  have hc7 : etaFormalProd ℤ 124 (fun δ ↦ 2 * m21_7 δ) * D = E0 ^ 4 :=
    etaFormalProd_mul_eq_prod_pow₁ _ e21 expE21 4 (by rw [hdiv124]; decide) (by rw [hdiv124]; decide)
  have hc8 : etaFormalProd ℤ 124 (fun δ ↦ 2 * m21_8 δ) * D = B ^ 2 * C ^ 2 :=
    etaFormalProd_mul_eq_prod_pow₂ _ e21 expB21 expC21 2 2 (by rw [hdiv124]; decide) (by rw [hdiv124]; decide)
  have hc9 : etaFormalProd ℤ 124 (fun δ ↦ 2 * m21_9 δ) * D = B ^ 2 * E0 ^ 2 :=
    etaFormalProd_mul_eq_prod_pow₂ _ e21 expB21 expE21 2 2 (by rw [hdiv124]; decide) (by rw [hdiv124]; decide)
  have hc10 : etaFormalProd ℤ 124 (fun δ ↦ 2 * m21_10 δ) * D = C ^ 2 * E0 ^ 2 :=
    etaFormalProd_mul_eq_prod_pow₂ _ e21 expC21 expE21 2 2 (by rw [hdiv124]; decide) (by rw [hdiv124]; decide)
  have hBCE0 : B * C * E0 = Q ^ 3 := by
    simp only [B, C, E0, Q, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    rw [← pow_add, ← pow_add, ← pow_mul']
    congr 1
    have : ∀ d ∈ (124 : ℕ).divisors, expB21 d + expC21 d + expE21 d = 3 * expQ21 d := by
      rw [hdiv124]; decide
    exact this δ hδ
  have hFD : F * D = (A - B + C - E) * (A + B - C - E) * (A - B - C + E) * (A + B + C + E) := by
    rw [quartic_four]
    simp only [F, ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      SturmTerm.formal, t21_0, t21_1, t21_2, t21_3, t21_4, t21_5, t21_6, t21_7, t21_8, t21_9, t21_10,
      pow_zero, pow_one, mul_one, one_mul, map_one, map_neg, map_ofNat, add_mul, mul_assoc, neg_mul]
    rw [hc0, hc1, hc2, hc3, hc5, hc6, hc7, hc8, hc9, hc10]
    have hABCE_term : 8 * (A * (B * (C * E))) =
        32 * (X : ℤ⟦X⟧) ^ 5 * formalV 31 1 (by decide) (by decide) * Q ^ 4 := by
      calc 8 * (A * (B * (C * E)))
          = 32 * (X : ℤ⟦X⟧) ^ 5 * formalV 31 1 (by decide) (by decide) * Q * (B * C * E0) := by
            simp only [A, E]; ring
        _ = 32 * (X : ℤ⟦X⟧) ^ 5 * formalV 31 1 (by decide) (by decide) * Q * Q ^ 3 := by rw [hBCE0]
        _ = 32 * (X : ℤ⟦X⟧) ^ 5 * formalV 31 1 (by decide) (by decide) * Q ^ 4 := by ring
    rw [hABCE_term]
    simp only [A, E]
    ring
  -- Step 2: Check linear factor A - B + C - E vanishes up to degree < 65 via sparse kernel `decide`
  have hf1_0 : Agrees 65 tEuler65 (eulerProdPow ℤ 1) := by
    rw [eulerProdPow_one]; exact agrees_tEuler65
  have hf1 := agrees_euler_sparse 1 (by decide) sE1 (by decide +kernel)
  have hf2 := agrees_euler_sparse 2 (by decide) sE2 (by decide +kernel)
  have hf4 := agrees_euler_sparse 4 (by decide) sE4 (by decide +kernel)
  have hf31 := agrees_euler_sparse 31 (by decide) sE31 (by decide +kernel)
  have hf62 := agrees_euler_sparse 62 (by decide) sE62 (by decide +kernel)
  have hA_ag : Agrees 65 l21_A A := by
    have hTA31 : Agrees 65 (tFromSparse 65 sTA31) ((rogersG ℤ * eulerProd ℤ).expand 31 (by decide)) :=
      (show tFromSparse 65 sTA31 = tExpand 65 31 tThetaA65 by decide +kernel).symm ▸
        agrees_expand (by decide) agrees_tThetaA65
    have hTB31 : Agrees 65 (tFromSparse 65 sTB31) ((rogersH ℤ * eulerProd ℤ).expand 31 (by decide)) :=
      (show tFromSparse 65 sTB31 = tExpand 65 31 tThetaB65 by decide +kernel).symm ▸
        agrees_expand (by decide) agrees_tThetaB65
    have hvf_raw : Agrees 65 l21_vf
        ((rogersH ℤ * eulerProd ℤ) * (rogersG ℤ * eulerProd ℤ).expand 31 (by decide) -
          (X : ℤ⟦X⟧) ^ 6 * ((rogersG ℤ * eulerProd ℤ) * (rogersH ℤ * eulerProd ℤ).expand 31 (by decide))) :=
      (show tSub 65 (tMulSparse 65 tThetaB65 sTA31)
          (tShift 65 6 (tMulSparse 65 tThetaA65 sTB31)) = l21_vf by decide +kernel) ▸
        agrees_sub (agrees_tMulSparse agrees_tThetaB65 hTA31)
          (agrees_shift (agrees_tMulSparse agrees_tThetaA65 hTB31))
    have hvf_eq : (rogersH ℤ * eulerProd ℤ) * (rogersG ℤ * eulerProd ℤ).expand 31 (by decide) -
          (X : ℤ⟦X⟧) ^ 6 * ((rogersG ℤ * eulerProd ℤ) * (rogersH ℤ * eulerProd ℤ).expand 31 (by decide)) =
        formalV 31 1 (by decide) (by decide) * eulerProdPow ℤ 1 * eulerProdPow ℤ 31 := by
      simp only [formalV, map_mul, PowerSeries.expand_one, AlgHom.id_apply, eulerProdPow_one,
        eulerProdPow_eq_expand ℤ (by decide : (31 : ℕ) ≠ 0)]
      ring
    have hvf : Agrees 65 l21_vf (formalV 31 1 (by decide) (by decide) * eulerProdPow ℤ 1 * eulerProdPow ℤ 31) :=
      hvf_eq ▸ hvf_raw
    have hv1 := agrees_mul_sparse_lit hvf hf2 (L2 := l21_v1) (by decide +kernel)
    have hv2 := agrees_mul_sparse_lit hv1 hf4 (L2 := l21_v2) (by decide +kernel)
    have hv3 := agrees_mul_sparse_lit hv2 hf62 (L2 := l21_VQ) (by decide +kernel)
    have hv4 := agrees_mul_eulerProdPow65_of_ge (d := 124) (by decide) hv3
    have hVQeq : formalV 31 1 (by decide) (by decide) * eulerProdPow ℤ 1 * eulerProdPow ℤ 31 *
        eulerProdPow ℤ 2 * eulerProdPow ℤ 4 * eulerProdPow ℤ 62 * eulerProdPow ℤ 124 =
        formalV 31 1 (by decide) (by decide) * Q := by rw [hQ_def]; ring
    have hAeq : A = PowerSeries.C (2 : ℤ) * ((X : ℤ⟦X⟧) ^ 1 *
        (formalV 31 1 (by decide) (by decide) * Q)) := by
      simp only [A, map_ofNat, pow_one]; ring
    rw [hAeq]
    exact (show tScale 65 2 (tShift 65 1 l21_VQ) = l21_A by decide +kernel) ▸
      agrees_scale (agrees_shift (hVQeq ▸ hv4))
  have hB_ag : Agrees 65 l21_B B := by
    have hf2_0 : Agrees 65 lE2 (eulerProdPow ℤ 2) :=
      (show tExpand 65 2 tEuler65 = lE2 by decide +kernel) ▸ agrees_eulerProdPow65 2 (by decide)
    have hb1 := agrees_mul_sparse_lit hf2_0 hf2 (L2 := l17_b1) (by decide +kernel)
    have hb2 := agrees_mul_sparse_lit hb1 hf2 (L2 := l17_b2) (by decide +kernel)
    have hb3 := agrees_mul_sparse_lit hb2 hf62 (L2 := l21_b3) (by decide +kernel)
    have hb4 := agrees_mul_sparse_lit hb3 hf62 (L2 := l21_b4) (by decide +kernel)
    have hb5 := agrees_mul_sparse_lit hb4 hf62 (L2 := l21_B) (by decide +kernel)
    have hBeq : eulerProdPow ℤ 2 * eulerProdPow ℤ 2 * eulerProdPow ℤ 2 *
        eulerProdPow ℤ 62 * eulerProdPow ℤ 62 * eulerProdPow ℤ 62 = B := by rw [hB_def]; ring
    exact hBeq ▸ hb5
  have hC_ag : Agrees 65 l21_C C := by
    have hc1' := agrees_mul_sparse_lit hf1_0 hf1 (L2 := l17_c1) (by decide +kernel)
    have hc2' := agrees_mul_sparse_lit hc1' hf4 (L2 := l17_c2) (by decide +kernel)
    have hc3' := agrees_mul_sparse_lit hc2' hf31 (L2 := l21_c3) (by decide +kernel)
    have hc4' := agrees_mul_sparse_lit hc3' hf31 (L2 := l21_C) (by decide +kernel)
    have hc5' := agrees_mul_eulerProdPow65_of_ge (d := 124) (by decide) hc4'
    have hCeq : eulerProdPow ℤ 1 * eulerProdPow ℤ 1 * eulerProdPow ℤ 4 *
        eulerProdPow ℤ 31 * eulerProdPow ℤ 31 * eulerProdPow ℤ 124 = C := by rw [hC_def]; ring
    exact hCeq ▸ hc5'
  have hE_ag : Agrees 65 l21_E E := by
    have he1 := agrees_mul_sparse_lit hf1_0 hf4 (L2 := l21_e1) (by decide +kernel)
    have he2 := agrees_mul_sparse_lit he1 hf4 (L2 := l21_e2) (by decide +kernel)
    have he3 := agrees_mul_sparse_lit he2 hf31 (L2 := l21_e3) (by decide +kernel)
    have he4 := agrees_mul_eulerProdPow65_of_ge (d := 124) (by decide) he3
    have he5 := agrees_mul_eulerProdPow65_of_ge (d := 124) (by decide) he4
    have hE0eq : eulerProdPow ℤ 1 * eulerProdPow ℤ 4 * eulerProdPow ℤ 4 *
        eulerProdPow ℤ 31 * eulerProdPow ℤ 124 * eulerProdPow ℤ 124 = E0 := by rw [hE0_def]; ring
    have hEeq : E = PowerSeries.C (2 : ℤ) * ((X : ℤ⟦X⟧) ^ 4 * E0) := by
      simp only [E, map_ofNat]; ring
    rw [hEeq]
    exact (show tScale 65 2 (tShift 65 4 l21_e3) = l21_E by decide +kernel) ▸
      agrees_scale (agrees_shift (hE0eq ▸ he5))
  have hlin_zero : ∀ i < 65, (A - B + C - E).coeff i = 0 :=
    coeff_zero_of_agrees_zero (agrees_sub (agrees_add (agrees_sub hA_ag hB_ag) hC_ag) hE_ag)
      (by decide +kernel)
  -- Step 3: Lift to F * D, cancel D at each coeff i < 65, apply Master Sturm theorem -> F = 0
  have hD0 : D.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [D, map_prod, map_pow]
    refine Finset.prod_eq_one fun δ hδ ↦ ?_
    have hδ0 : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
    have h0 : PowerSeries.constantCoeff (eulerProdPow ℤ δ) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_eulerProdPow δ hδ0
    rw [h0, one_pow]
  have hFD_lt : ∀ i < 65, (F * D).coeff i = 0 := by
    have hassoc : F * D = (A - B + C - E) * ((A + B - C - E) * (A - B - C + E) * (A + B + C + E)) := by
      rw [hFD]; ring
    rw [hassoc]
    exact coeff_mul_eq_zero_of_left_lt hlin_zero
  have hF_lt : ∀ i < 65, F.coeff i = 0 := coeff_eq_zero_of_mul_eq_zero_lt hD0 hFD_lt
  have hF0 : F = 0 := powerSeries_sum_eq_zero_of_rr_sturm (N := 124) (k := 4) (m_ref := mRef21)
    (by rw [hdiv124]; decide) ts fun i hi ↦ hF_lt i (by rw [dedekindPsi_124] at hi; omega)
  have hquartic : (A - B + C - E) * (A + B - C - E) * (A - B - C + E) * (A + B + C + E) = 0 := by
    rw [← hFD, hF0, zero_mul]
  -- Step 4: Rule out the 3 spurious factors via coeff 0 and coeff 1
  have hQ0 : Q.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expQ21
  have hA0 : A.coeff 0 = 0 := by
    have : A = X * (2 * formalV 31 1 (by decide) (by decide) * Q) := by ring
    rw [this, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hA1 : A.coeff 1 = 2 := by
    have : A = X * (2 * formalV 31 1 (by decide) (by decide) * Q) := by ring
    rw [this, coeff_one_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_mul, map_ofNat, constantCoeff_formalV 31 1 _ _ (by decide),
      ← PowerSeries.coeff_zero_eq_constantCoeff, hQ0]
    decide
  have hB0 : B.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expB21
  have hC0 : C.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expC21
  have hE0 : E.coeff 0 = 0 := by
    have : E = X ^ 4 * (2 * E0) := by simp only [E]; ring
    rw [this, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (by decide), zero_mul]
  have hE1 : E.coeff 1 = 0 := by
    have : E = X ^ 4 * (2 * E0) := by simp only [E]; ring
    rw [this, PowerSeries.coeff_X_pow_mul']
    simp
  have hB1 : B.coeff 1 = 0 := by
    rw [hB_def]
    simp only [coeff_one_mul,
      coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 2)),
      coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 62))]
    ring
  have hC1 : C.coeff 1 = -2 := by
    have hrest0 : (eulerProdPow ℤ 4 * eulerProdPow ℤ 31 ^ 2 * eulerProdPow ℤ 124).coeff 0 = 1 := by
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
        constantCoeff_eulerProdPow 4 (by decide), constantCoeff_eulerProdPow 31 (by decide),
        constantCoeff_eulerProdPow 124 (by decide), one_pow, mul_one]
    have hrest1 : (eulerProdPow ℤ 4 * eulerProdPow ℤ 31 ^ 2 * eulerProdPow ℤ 124).coeff 1 = 0 := by
      simp only [coeff_one_mul,
        coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 4),
        coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 31)),
        coeff_one_eulerProdPow_of_ge_two (by decide : 2 ≤ 124)]
      ring
    have hCeq : C = eulerProdPow ℤ 1 ^ 2 *
        (eulerProdPow ℤ 4 * eulerProdPow ℤ 31 ^ 2 * eulerProdPow ℤ 124) := by rw [hC_def]; ring
    rw [hCeq, coeff_one_mul, hrest0, hrest1, coeff_one_pow_two,
      coeff_zero_eulerProdPow 1 (by decide), coeff_one_eulerProdPow_one]
    ring
  have hABCE : A - B + C - E = 0 :=
    eq_zero_of_four_factors_eq_zero hquartic
      (ne_zero_of_coeff_ne_zero (n := 1) (by simp only [map_sub, map_add, hA1, hB1, hC1, hE1]; decide))
      (ne_zero_of_coeff_ne_zero (n := 0) (by simp only [map_sub, map_add, hA0, hB0, hC0, hE0]; decide))
      (ne_zero_of_coeff_ne_zero (n := 0) (by simp only [map_add, hA0, hB0, hC0, hE0]; decide))
  -- Step 5: Translate B, C, E to chi-products and cancel unit Q
  have hchi1 : ramanujanChi ℤ * eulerProdPow ℤ 1 * eulerProdPow ℤ 4 = eulerProdPow ℤ 2 ^ 2 := by
    simpa [eulerProdPow_one] using ramanujanChi_mul_eulerProd_mul_eulerProdPow_four ℤ
  have hchi31 : (ramanujanChi ℤ).expand 31 (by decide) * eulerProdPow ℤ 31 * eulerProdPow ℤ 124 =
      eulerProdPow ℤ 62 ^ 2 := ramanujanChi_expand_mul ℤ (d := 31) (by decide)
  have hnchi1 : negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2 = eulerProdPow ℤ 1 := by
    simpa [eulerProdPow_one] using negSubst_ramanujanChi_mul_eulerProdPow_two ℤ
  have hnchi31 : (negSubst ℤ (ramanujanChi ℤ)).expand 31 (by decide) * eulerProdPow ℤ 62 =
      eulerProdPow ℤ 31 := negSubst_ramanujanChi_expand_mul ℤ (d := 31) (by decide)
  have hnchi2 : (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4 =
      eulerProdPow ℤ 2 := negSubst_ramanujanChi_expand_mul ℤ (d := 2) (by decide)
  have hnchi62 : (negSubst ℤ (ramanujanChi ℤ)).expand 62 (by decide) * eulerProdPow ℤ 124 =
      eulerProdPow ℤ 62 := negSubst_ramanujanChi_expand_mul ℤ (d := 62) (by decide)
  have hBQ : (ramanujanChi ℤ * (ramanujanChi ℤ).expand 31 (by decide)) * Q = B := by
    rw [hQ_def, hB_def]
    calc (ramanujanChi ℤ * (ramanujanChi ℤ).expand 31 (by decide)) *
            (eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 4 *
              eulerProdPow ℤ 31 * eulerProdPow ℤ 62 * eulerProdPow ℤ 124)
        = (ramanujanChi ℤ * eulerProdPow ℤ 1 * eulerProdPow ℤ 4) *
          ((ramanujanChi ℤ).expand 31 (by decide) * eulerProdPow ℤ 31 * eulerProdPow ℤ 124) *
          (eulerProdPow ℤ 2 * eulerProdPow ℤ 62) := by ring
      _ = eulerProdPow ℤ 2 ^ 2 * eulerProdPow ℤ 62 ^ 2 *
          (eulerProdPow ℤ 2 * eulerProdPow ℤ 62) := by rw [hchi1, hchi31]
      _ = eulerProdPow ℤ 2 ^ 3 * eulerProdPow ℤ 62 ^ 3 := by ring
  have hCQ : (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 31 (by decide)) * Q = C := by
    rw [hQ_def, hC_def]
    calc (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 31 (by decide)) *
            (eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 4 *
              eulerProdPow ℤ 31 * eulerProdPow ℤ 62 * eulerProdPow ℤ 124)
        = (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) *
          ((negSubst ℤ (ramanujanChi ℤ)).expand 31 (by decide) * eulerProdPow ℤ 62) *
          (eulerProdPow ℤ 1 * eulerProdPow ℤ 4 * eulerProdPow ℤ 31 * eulerProdPow ℤ 124) := by ring
      _ = eulerProdPow ℤ 1 * eulerProdPow ℤ 31 *
          (eulerProdPow ℤ 1 * eulerProdPow ℤ 4 * eulerProdPow ℤ 31 * eulerProdPow ℤ 124) := by
          rw [hnchi1, hnchi31]
      _ = eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 4 * eulerProdPow ℤ 31 ^ 2 *
          eulerProdPow ℤ 124 := by ring
  have hEQ : E * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 62 (by decide)) = 2 * X ^ 4 * Q := by
    rw [hQ_def]
    calc E * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) *
            (negSubst ℤ (ramanujanChi ℤ)).expand 62 (by decide))
        = 2 * X ^ 4 * (eulerProdPow ℤ 1 *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4) *
            eulerProdPow ℤ 4 * eulerProdPow ℤ 31 *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 62 (by decide) * eulerProdPow ℤ 124) *
            eulerProdPow ℤ 124) := by simp only [E, hE0_def]; ring
      _ = 2 * X ^ 4 * (eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 4 *
            eulerProdPow ℤ 31 * eulerProdPow ℤ 62 * eulerProdPow ℤ 124) := by rw [hnchi2, hnchi62]
  have hQunit : IsUnit Q := isUnit_prod_eulerProdPow expQ21
  apply hQunit.mul_right_cancel
  set c262 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) *
    (negSubst ℤ (ramanujanChi ℤ)).expand 62 (by decide)
  have hmul_c262 : (A - B + C - E) * c262 = 0 := by rw [hABCE, zero_mul]
  calc (2 * X * formalV 31 1 (by decide) (by decide) * c262) * Q
      = A * c262 := by ring
    _ = (B - C + E) * c262 := by linear_combination hmul_c262
    _ = (B * c262 - C * c262) + E * c262 := by ring
    _ = ((ramanujanChi ℤ * (ramanujanChi ℤ).expand 31 (by decide)) * Q * c262 -
          (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 31 (by decide)) * Q * c262) +
          2 * X ^ 4 * Q := by rw [hBQ, hCQ, hEQ]
    _ = ((ramanujanChi ℤ * (ramanujanChi ℤ).expand 31 (by decide) -
          negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 31 (by decide)) * c262 +
          2 * X ^ 4) * Q := by ring

/-- Catalog ID: LN_p236_id21
**Ramanujan's Level-31 Identity** (Book p. 236, line 23; Berndt et al. Entry 3.18), cleared-denominator
form over any commutative ring `R`:
$$2 x \big(G(x^{31}) H(x) - x^6 G(x) H(x^{31})\big) \chi(-x^2) \chi(-x^{62})
  = \big(\chi(x) \chi(x^{31}) - \chi(-x) \chi(-x^{31})\big) \chi(-x^2) \chi(-x^{62}) + 2 x^4.$$ -/
theorem LN_p236_id21_cleared (R : Type*) [CommRing R] :
    2 * X * ((rogersG R).expand 31 (by decide) * rogersH R -
        X ^ 6 * (rogersG R * (rogersH R).expand 31 (by decide))) *
      ((negSubst R (ramanujanChi R)).expand 2 (by decide) *
        (negSubst R (ramanujanChi R)).expand 62 (by decide)) =
    (ramanujanChi R * (ramanujanChi R).expand 31 (by decide) -
      negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 31 (by decide)) *
      ((negSubst R (ramanujanChi R)).expand 2 (by decide) *
        (negSubst R (ramanujanChi R)).expand 62 (by decide)) +
    2 * X ^ 4 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) id21_cleared_int
  simpa [PowerSeries.expand_one, map_add, map_sub, map_mul, map_pow, map_ofNat,
    PowerSeries.map_X, map_formalV, map_expand, map_negSubst, map_ramanujanChi] using h

/-- Catalog ID: LN_p236_id21
**Ramanujan's Level-31 Identity** (Book p. 236, line 23; Berndt et al. Entry 3.18) over any field `K`
(clearing `2 x`):
$$2 x \big(G(x^{31}) H(x) - x^6 G(x) H(x^{31})\big)
  = \chi(x) \chi(x^{31}) - \chi(-x) \chi(-x^{31}) + \frac{2 x^4}{\chi(-x^2) \chi(-x^{62})}.$$ -/
theorem LN_p236_id21 {K : Type*} [Field K] :
    2 * X * ((rogersG K).expand 31 (by decide) * rogersH K -
        X ^ 6 * (rogersG K * (rogersH K).expand 31 (by decide))) =
    ramanujanChi K * (ramanujanChi K).expand 31 (by decide) -
    negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 31 (by decide) +
    2 * X ^ 4 * ((negSubst K (ramanujanChi K)).expand 2 (by decide) *
      (negSubst K (ramanujanChi K)).expand 62 (by decide))⁻¹ := by
  set c262 : K⟦X⟧ := (negSubst K (ramanujanChi K)).expand 2 (by decide) *
    (negSubst K (ramanujanChi K)).expand 62 (by decide)
  have hc262 : IsUnit c262 :=
    ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))).mul
      ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)))
  apply hc262.mul_right_cancel
  have h1 : c262⁻¹ * c262 = 1 := by
    rw [mul_comm]; exact (eq_mul_inv_of_mul_eq hc262 (one_mul c262)).symm
  calc 2 * X * ((rogersG K).expand 31 (by decide) * rogersH K -
          X ^ 6 * (rogersG K * (rogersH K).expand 31 (by decide))) * c262
      = (ramanujanChi K * (ramanujanChi K).expand 31 (by decide) -
          negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 31 (by decide)) * c262 +
          2 * X ^ 4 := LN_p236_id21_cleared K
    _ = (ramanujanChi K * (ramanujanChi K).expand 31 (by decide) -
          negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 31 (by decide)) * c262 +
          2 * X ^ 4 * (c262⁻¹ * c262) := by rw [h1, mul_one]
    _ = (ramanujanChi K * (ramanujanChi K).expand 31 (by decide) -
          negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 31 (by decide) +
          2 * X ^ 4 * c262⁻¹) * c262 := by ring

end ID21

end LostNotebook.FortyIdentities.SturmP236
