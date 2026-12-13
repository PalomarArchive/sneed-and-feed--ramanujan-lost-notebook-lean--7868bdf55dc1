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

lemma dedekindPsi_39 : dedekindPsi 39 = 56 := dedekindPsi_thirtyNine
lemma dedekindPsi_84 : dedekindPsi 84 = 192 := dedekindPsi_eightyFour
lemma dedekindPsi_124 : dedekindPsi 124 = 192 := dedekindPsi_oneHundredTwentyFour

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
  rw [coeff_one_mul, PowerSeries.coeff_zero_X, PowerSeries.coeff_one_X]; ring

lemma coeff_one_eulerProdPow_one : (eulerProdPow ℤ 1).coeff 1 = -1 := by
  rw [eulerProdPow_one]; exact (agrees_tEuler65 1 (by decide)).symm

lemma coeff_one_eulerProdPow_of_ge_two {d : ℕ} (hd : 2 ≤ d) :
    (eulerProdPow ℤ d).coeff 1 = 0 := by
  rw [eulerProdPow_eq_expand ℤ (by omega)]
  exact PowerSeries.coeff_expand_of_not_dvd d (by omega) (eulerProd ℤ)
    (fun h ↦ by have := Nat.dvd_one.mp h; omega)

lemma coeff_one_pow_of_coeff_one_zero {f : ℤ⟦X⟧} (h1 : f.coeff 1 = 0) :
    ∀ n : ℕ, (f ^ n).coeff 1 = 0
  | 0 => by simp
  | n + 1 => by rw [pow_succ, coeff_one_mul, coeff_one_pow_of_coeff_one_zero h1 n, h1]; ring

lemma agrees_eulerProdPow65 (d : ℕ) (hd : d ≠ 0) :
    Agrees 65 (tExpand 65 d tEuler65) (eulerProdPow ℤ d) :=
  eulerProdPow_eq_expand ℤ hd ▸ agrees_expand hd agrees_tEuler65

lemma agrees_mul_eulerProdPow65_of_ge {L : List ℤ} {f : ℤ⟦X⟧} {d : ℕ} (hd : 65 ≤ d)
    (hf : Agrees 65 L f) : Agrees 65 L (f * eulerProdPow ℤ d) := fun i hi ↦ by
  have hd0 : d ≠ 0 := by omega
  rw [hf i hi, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * (eulerProdPow ℤ d).coeff b),
    Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [eulerProdPow_eq_expand ℤ hd0,
        PowerSeries.coeff_expand_of_not_dvd d hd0 (eulerProd ℤ)
          (fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega), mul_zero],
    zero_add, Nat.sub_self, coeff_zero_eulerProdPow d hd0, mul_one]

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
  | cons a S ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons]; split_ifs <;> rw [ih] <;> ring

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
    · rw [ite_eq_left hle, Finset.sum_eq_single p.1 (fun _ _ hne ↦ by simp [Ne.symm hne])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h)]; simp
    · rw [ite_eq_right hle, eq_comm]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; simp [show p.1 ≠ j by omega]

theorem agrees_tMulSparse {M : ℕ} {L : List ℤ} {S : List (ℕ × ℤ)} {f g : ℤ⟦X⟧}
    (hf : Agrees M L f) (hg : Agrees M (tFromSparse M S) g) :
    Agrees M (tMulSparse M L S) (f * g) := fun i hi ↦ by
  rw [tMulSparse, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  rw [foldl_add_ite, zero_add, sparse_sum_eq_antidiag, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ g.coeff a * f.coeff b)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [hf (i - j) (by omega), ← hg j (by omega), tFromSparse, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.getElem?_range (by omega : j < M), Option.map_some,
    Option.getD_some, foldl_add_ite, zero_add]

private lemma agrees_mul_sparse_lit {L1 L2 : List ℤ} {S : List (ℕ × ℤ)} {f g : ℤ⟦X⟧}
    (h1 : Agrees 65 L1 f) (h2 : Agrees 65 (tFromSparse 65 S) g)
    (heq : tMulSparse 65 L1 S = L2) :
    Agrees 65 L2 (f * g) :=
  heq ▸ agrees_tMulSparse h1 h2

private lemma agrees_euler_sparse (d : ℕ) (hd : d ≠ 0) (S : List (ℕ × ℤ))
    (heq : tFromSparse 65 S = tExpand 65 d tEuler65) :
    Agrees 65 (tFromSparse 65 S) (eulerProdPow ℤ d) :=
  heq.symm ▸ agrees_eulerProdPow65 d hd

private lemma agrees_tMulSparse_fold {L L' : List ℤ} {f : ℤ⟦X⟧} (hf : Agrees 65 L f)
    (fs : List (List (ℕ × ℤ) × ℤ⟦X⟧)) (hfs : ∀ p ∈ fs, Agrees 65 (tFromSparse 65 p.1) p.2)
    (heq : fs.foldl (fun acc p ↦ tMulSparse 65 acc p.1) L = L') :
    Agrees 65 L' (f * (fs.map Prod.snd).prod) := by
  subst heq
  induction fs generalizing L f with
  | nil => simpa using hf
  | cons p fs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih (agrees_tMulSparse hf (hfs p (List.mem_cons_self ..)))
      fun q hq ↦ hfs q (List.mem_cons_of_mem p hq)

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
    ∀ i < M, (f * g).coeff i = 0 := fun i hi ↦ by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b)]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [Finset.mem_range] at hj; rw [hf j (by omega), zero_mul]

lemma coeff_eq_zero_of_mul_eq_zero_lt {M : ℕ} {f g : ℤ⟦X⟧}
    (hg0 : g.coeff 0 = 1) (hfg : ∀ i < M, (f * g).coeff i = 0) :
    ∀ i < M, f.coeff i = 0 := fun i ↦ by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have h1 := hfg i hi
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b),
      Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [ih j hj (by omega), zero_mul],
      zero_add, Nat.sub_self, hg0, mul_one] at h1
    exact h1

lemma coeff_zero_of_agrees_zero {M : ℕ} {L : List ℤ} {f : ℤ⟦X⟧}
    (hf : Agrees M L f) (hzero : L = tZero M) :
    ∀ i < M, f.coeff i = 0 := fun i hi ↦ by
  have h1 := hzero ▸ hf i hi
  rw [← h1, agrees_zero M i hi, map_zero]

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
  exact Finset.prod_congr rfl fun δ hδ ↦ by rw [heq δ hδ, pow_mul']

private lemma etaFormalProd_mul_eq_prod_pow₂ {N : ℕ} [NeZero N] (r : ℕ → ℤ) (e f1 f2 : ℕ → ℕ)
    (k1 k2 : ℕ)
    (hnn : ∀ δ ∈ N.divisors, 0 ≤ r δ + (e δ : ℤ))
    (heq : ∀ δ ∈ N.divisors, (r δ + (e δ : ℤ)).toNat = k1 * f1 δ + k2 * f2 δ) :
    etaFormalProd ℤ N r * (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ e δ) =
      (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ f1 δ) ^ k1 *
      (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ f2 δ) ^ k2 := by
  rw [etaFormalProd_mul_prod_eulerProdPow ℤ r e hnn,
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun δ hδ ↦ by rw [heq δ hδ, pow_add, pow_mul', pow_mul']

private lemma coeff_zero_prod_eulerProdPow {N : ℕ} (f : ℕ → ℕ) :
    (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ f δ).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  exact Finset.prod_eq_one fun δ hδ ↦ by
    rw [map_pow, constantCoeff_eulerProdPow δ (Nat.pos_of_mem_divisors hδ).ne', one_pow]

private lemma coeff_one_prod_eulerProdPow {N : ℕ} [NeZero N] (f : ℕ → ℕ) :
    (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ f δ).coeff 1 = -(f 1 : ℤ) := by
  have h1mem : 1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨one_dvd N, NeZero.ne N⟩
  rw [← Finset.mul_prod_erase _ _ h1mem, coeff_one_mul]
  have hrest0 : (∏ δ ∈ N.divisors.erase 1, eulerProdPow ℤ δ ^ f δ).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
    exact Finset.prod_eq_one fun δ hδ ↦ by
      rw [map_pow, constantCoeff_eulerProdPow δ (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hδ)).ne', one_pow]
  have hrest1 : ∀ s : Finset ℕ, (∀ δ ∈ s, 2 ≤ δ) →
      (∏ δ ∈ s, eulerProdPow ℤ δ ^ f δ).coeff 1 = 0 := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha, coeff_one_mul,
        coeff_one_pow_of_coeff_one_zero (coeff_one_eulerProdPow_of_ge_two (hs a (Finset.mem_insert_self ..))),
        ih fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)]
      ring
  have h1pow : ∀ n : ℕ, (eulerProdPow ℤ 1 ^ n).coeff 1 = -(n : ℤ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, coeff_one_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        constantCoeff_eulerProdPow 1 (by decide), one_pow, coeff_one_eulerProdPow_one, ih]
      push_cast; ring
  rw [hrest0, hrest1 _ fun δ hδ ↦ by
      have hne := (Finset.mem_erase.mp hδ).1
      have hpos := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hδ).2; omega,
    h1pow]
  ring

private lemma isUnit_prod_eulerProdPow {N : ℕ} (f : ℕ → ℕ) :
    IsUnit (∏ δ ∈ N.divisors, eulerProdPow ℤ δ ^ f δ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_zero_prod_eulerProdPow]
  exact isUnit_one

private def mkTermH (N k : ℕ) [NeZero N] (m_ref : ℕ → ℤ)
    (kind : SturmKind) (coeff : ℤ) (a b p v : ℕ) (m : ℕ → ℤ)
    (ha : 0 < a := by decide) (hb : 0 < b := by decide)
    (haN : a ∣ N := by decide) (hbN : b ∣ N := by decide)
    (hkind : match kind with
      | .u => 5 ∣ (a + b) ∧ (p = 0 ∨ ((b : ZMod 5) = -(a : ZMod 5) ∧ ((N / b : ℕ) : ZMod 5) = -((N / a : ℕ) : ZMod 5)))
      | .v => (b ≤ a ∧ 5 ∣ (a - b)) ∧ (p = 0 ∨ ((a : ZMod 5) = (b : ZMod 5) ∧ ((N / a : ℕ) : ZMod 5) = ((N / b : ℕ) : ZMod 5))) := by decide)
    (hk : ∑ δ ∈ N.divisors, m δ = (k : ℤ))
    (hv : match kind with
      | .u => 5 * (∑ δ ∈ N.divisors, (δ : ℤ) * m δ) - (p : ℤ) * ((a + b : ℕ) : ℤ) = 60 * (v : ℤ)
      | .v => 5 * (∑ δ ∈ N.divisors, (δ : ℤ) * m δ) + (p : ℤ) * (11 * (b : ℤ) - (a : ℤ)) = 60 * (v : ℤ))
    (hcusp : ∀ c ∈ N.divisors,
      2 * (p : ℤ) * (((Nat.gcd a c) ^ 2 * (N / a) + (Nat.gcd b c) ^ 2 * (N / b) : ℕ) : ℤ) ≤
        5 * etaCuspVal24N N (fun δ ↦ 2 * m δ) c)
    (hchar_even : (2 : ℤ) ∣ ∑ δ ∈ N.divisors,
      (m δ - (if δ = a then 5 * (p : ℤ) else 0) - (if δ = b then 5 * (p : ℤ) else 0) - m_ref δ))
    (hchar_1 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) *
      (m δ - (if δ = a then 5 * (p : ℤ) else 0) - (if δ = b then 5 * (p : ℤ) else 0) - m_ref δ))
    (hchar_2 : (12 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) *
      (m δ - (if δ = a then 5 * (p : ℤ) else 0) - (if δ = b then 5 * (p : ℤ) else 0) - m_ref δ)) :
    SturmTerm N k m_ref :=
  ⟨kind, coeff, a, b, ha, hb, haN, hbN, p, m, v, hkind, hk, hv, hcusp, hchar_even, hchar_1, hchar_2⟩

/-! ### `LN_p236_id22` (Level 39) -/

section ID22

private def m22_0 : ℕ → ℤ | 1 => 1 | 39 => 1 | _ => 0
private def m22_1 : ℕ → ℤ | 3 => 1 | 13 => 1 | _ => 0
private def mRef22 : ℕ → ℤ | 1 => -9 | 39 => -9 | _ => 0
private def t22_0 := mkTermH 39 2 mRef22 .u 1 1 39 2 2 m22_0
  (hk := by decide) (hv := by decide) (hcusp := by decide) (hchar_even := by decide) (hchar_1 := by decide) (hchar_2 := by decide)
private def t22_1 := mkTermH 39 2 mRef22 .v (-1) 13 3 2 2 m22_1
  (hk := by decide) (hv := by decide) (hcusp := by decide) (hchar_even := by decide) (hchar_1 := by decide) (hchar_2 := by decide)

private lemma id22_int :
    formalU 1 39 (by decide) (by decide) * eulerProd ℤ * eulerProdPow ℤ 39 =
    formalV 13 3 (by decide) (by decide) * eulerProdPow ℤ 3 * eulerProdPow ℤ 13 := by
  have hsum := powerSeries_sum_eq_zero_of_rr_sturm_trunc (N := 39) (k := 2) (m_ref := mRef22)
    (by decide) (M := 10) (by decide) (by rw [dedekindPsi_39]; decide)
    (ds := [1, 3, 13, 39]) (by decide) (by decide) [t22_0, t22_1] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    SturmTerm.formal, t22_0, t22_1, mkTermH, map_one, one_mul, map_neg] at hsum
  have hdiv : (39 : ℕ).divisors = {1, 3, 13, 39} := by decide
  rw [etaFormalProd_of_nonneg _ (by decide), etaFormalProd_of_nonneg _ (by decide), hdiv] at hsum
  simp [m22_0, m22_1] at hsum
  have hsq : (formalU 1 39 (by decide) (by decide) * eulerProd ℤ * eulerProdPow ℤ 39) ^ 2 =
      (formalV 13 3 (by decide) (by decide) * eulerProdPow ℤ 3 * eulerProdPow ℤ 13) ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hsum :
      (X : ℤ⟦X⟧) ^ 2 * ((formalU 1 39 (by decide) (by decide) * eulerProd ℤ * eulerProdPow ℤ 39) ^ 2 -
        (formalV 13 3 (by decide) (by decide) * eulerProdPow ℤ 3 * eulerProdPow ℤ 13) ^ 2) = 0)).resolve_left
      (pow_ne_zero 2 X_ne_zero))
  refine eq_of_sq_eq_of_coeff_zero hsq ?_ ?_
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_formalU 1 39 _ _ (by decide),
      constantCoeff_formalV 13 3 _ _ (by decide)]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_formalU 1 39 _ _ (by decide)]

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

private def m17_0 : ℕ → ℤ | 2 => 1 | 6 => 1 | 14 => 1 | 42 => 1 | _ => 0
private def m17_1 : ℕ → ℤ | 1 => -1 | 2 => 3 | 3 => 1 | 4 => -1 | 7 => -1 | 14 => 3 | 21 => 1 | 28 => -1 | _ => 0
private def m17_2 : ℕ → ℤ | 1 => 1 | 3 => -1 | 6 => 3 | 7 => 1 | 12 => -1 | 21 => -1 | 42 => 3 | 84 => -1 | _ => 0
private def m17_3 : ℕ → ℤ | 1 => -2 | 2 => 5 | 3 => 2 | 4 => -2 | 6 => -1 | 7 => -2 | 14 => 5 | 21 => 2 | 28 => -2 | 42 => -1 | _ => 0
private def m17_4 : ℕ → ℤ | 1 => 2 | 2 => -1 | 3 => -2 | 6 => 5 | 7 => 2 | 12 => -2 | 14 => -1 | 21 => -2 | 42 => 5 | 84 => -2 | _ => 0
private def m17_5 : ℕ → ℤ | 2 => 2 | 4 => -1 | 6 => 2 | 12 => -1 | 14 => 2 | 28 => -1 | 42 => 2 | 84 => -1 | _ => 0
private def mRef17 : ℕ → ℤ | 2 => 1 | 6 => -19 | 14 => -19 | 42 => 1 | _ => 0
private def e17 : ℕ → ℕ
  | 1 => 4 | 2 => 2 | 3 => 4 | 4 => 4 | 6 => 2 | 7 => 4
  | 12 => 4 | 14 => 2 | 21 => 4 | 28 => 4 | 42 => 2 | 84 => 4 | _ => 0

private lemma hdiv84 : (84 : ℕ).divisors = {1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84} := by decide +kernel

private def expP17 : ℕ → ℕ | _ => 1
private def expB17 : ℕ → ℕ | 2 => 3 | 3 => 2 | 12 => 1 | 14 => 3 | 21 => 2 | 84 => 1 | _ => 0
private def expC17 : ℕ → ℕ | 1 => 2 | 4 => 1 | 6 => 3 | 7 => 2 | 28 => 1 | 42 => 3 | _ => 0

private def mkTerm84 (coeff : ℤ) (p v : ℕ) (m : ℕ → ℤ)
    (hk : ∑ δ ∈ (84 : ℕ).divisors, m δ = (4 : ℤ) := by rw [hdiv84]; decide)
    (hv : 5 * (∑ δ ∈ (84 : ℕ).divisors, (δ : ℤ) * m δ) - (p : ℤ) * ((6 + 14 : ℕ) : ℤ) = 60 * (v : ℤ) := by rw [hdiv84]; decide)
    (hcusp : ∀ c ∈ (84 : ℕ).divisors,
      2 * (p : ℤ) * (((Nat.gcd 6 c) ^ 2 * (84 / 6) + (Nat.gcd 14 c) ^ 2 * (84 / 14) : ℕ) : ℤ) ≤
        5 * etaCuspVal24N 84 (fun δ ↦ 2 * m δ) c := by simp only [etaCuspVal24N, hdiv84]; decide)
    (hchar_even : (2 : ℤ) ∣ ∑ δ ∈ (84 : ℕ).divisors,
      (m δ - (if δ = 6 then 5 * (p : ℤ) else 0) - (if δ = 14 then 5 * (p : ℤ) else 0) - mRef17 δ) := by rw [hdiv84]; decide)
    (hchar_1 : (12 : ℤ) ∣ ∑ δ ∈ (84 : ℕ).divisors, (δ : ℤ) *
      (m δ - (if δ = 6 then 5 * (p : ℤ) else 0) - (if δ = 14 then 5 * (p : ℤ) else 0) - mRef17 δ) := by rw [hdiv84]; decide)
    (hchar_2 : (12 : ℤ) ∣ ∑ δ ∈ (84 : ℕ).divisors, ((84 / δ : ℕ) : ℤ) *
      (m δ - (if δ = 6 then 5 * (p : ℤ) else 0) - (if δ = 14 then 5 * (p : ℤ) else 0) - mRef17 δ) := by rw [hdiv84]; decide) :
    SturmTerm 84 4 mRef17 :=
  mkTermH 84 4 mRef17 .u coeff 6 14 p v m (hkind := ⟨by decide, Or.inr (by decide)⟩)
    (hk := hk) (hv := hv) (hcusp := hcusp)
    (hchar_even := hchar_even) (hchar_1 := hchar_1) (hchar_2 := hchar_2)

private def t17_0 := mkTerm84 16 4 4 m17_0
private def t17_1 := mkTerm84 (-8) 2 2 m17_1
private def t17_2 := mkTerm84 (-8) 2 2 m17_2
private def t17_3 := mkTerm84 1 0 0 m17_3
private def t17_4 := mkTerm84 1 0 0 m17_4
private def t17_5 := mkTerm84 (-2) 0 0 m17_5

private def l17_GG : List ℤ :=
  [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 5, 0, 3, 0, 2, 0, 6, 0, 5, 0, 2, 0, 7, 0, 6, 0, 3]
private def l17_HH : List ℤ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 3, 0, 0, 0, 1, 0, 3, 0, 0, 0, 1, 0, 4, 0, 1, 0, 1, 0, 5, 0, 0, 0, 2]
private def l17_UP : List ℤ :=
  [1, -1, -2, 0, 1, 4, -1, 0, -1, 0, 4, -4, -8, -5, 10, 0, -1, -10, 5, 16, 12, 9, -14, 0, 4, 1, -40, 0, -34, 24, 20, -16, 13, -36, 39, -20, 37, 25, 32, 0, 88, -10, -65, -40, -70, 0, -88, 64, -129, 44, 24, 36, -19, -4, 119, 0, 93, 45, 41, 4, 106, -215, -15, 0, -88]
private def l17_p10 : List ℤ :=
  [1, -1, -2, 0, 0, 5, 0, 1, 1, -5, 4, -10, -10, 0, 6, 16, 6, -4, 10, -5, 0, -3, -34, 19, -1, 20, -4, -22, -6, -21, 10, -11, 7, 14, 50, 4, 48, -10, -10, -35, 18, 16, -94, 26, -70, 28, -36, 10, -56, -10, 68, 50, 0, 31, 120, -34, 102, -65, 12, -9, -6, -139, -54, 45, -65]
private def l17_A : List ℤ :=
  [0, 2, -2, -4, 0, 2, 8, -2, 0, -2, 0, 8, -8, -16, -10, 20, 0, -2, -20, 10, 32, 24, 18, -28, 0, 8, 2, -80, 0, -68, 48, 40, -32, 26, -72, 78, -40, 74, 50, 64, 0, 176, -20, -130, -80, -140, 0, -176, 128, -258, 88, 48, 72, -38, -8, 238, 0, 186, 90, 82, 8, 212, -430, -30, 0]
private def l17_B : List ℤ :=
  [1, 0, -3, -2, 0, 6, 4, 0, 3, -8, 0, -6, -12, 0, -3, 28, 9, -6, 6, -18, 0, 2, -9, 18, -5, 18, 27, -48, 0, -66, -4, 36, -18, 48, -36, 36, 4, 18, 27, -28, 27, 96, -10, -54, -24, -38, 0, -138, 111, -126, -24, 32, -36, 66, -64, 144, -33, 80, 63, 108, -52, 72, -117, 12, 81]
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
  have hP_def : P = eulerProdPow ℤ 1 * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 * eulerProdPow ℤ 4 *
      eulerProdPow ℤ 6 * eulerProdPow ℤ 7 * eulerProdPow ℤ 12 * eulerProdPow ℤ 14 *
      eulerProdPow ℤ 21 * eulerProdPow ℤ 28 * eulerProdPow ℤ 42 * eulerProdPow ℤ 84 := by
    simp only [P, hdiv84]; simp [expP17, mul_assoc]
  have hB_def : B = eulerProdPow ℤ 2 ^ 3 * eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 12 *
      eulerProdPow ℤ 14 ^ 3 * eulerProdPow ℤ 21 ^ 2 * eulerProdPow ℤ 84 := by
    simp only [B, hdiv84]; simp [expB17, mul_assoc]
  have hC_def : C = eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 4 * eulerProdPow ℤ 6 ^ 3 *
      eulerProdPow ℤ 7 ^ 2 * eulerProdPow ℤ 28 * eulerProdPow ℤ 42 ^ 3 := by
    simp only [C, hdiv84]; simp [expC17, mul_assoc]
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
      SturmTerm.formal, t17_0, t17_1, t17_2, t17_3, t17_4, t17_5, mkTerm84, mkTermH,
      pow_zero, mul_one, one_mul, map_one, map_neg, map_ofNat, add_mul, mul_assoc, neg_mul]
    rw [hc0, hc1, hc2, hc3, hc4, hc5]; simp only [A]; ring
  have hf1_0 : Agrees 65 tEuler65 (eulerProdPow ℤ 1) := eulerProdPow_one ℤ ▸ agrees_tEuler65
  have hf2_0 : Agrees 65 lE2 (eulerProdPow ℤ 2) :=
    (show tExpand 65 2 tEuler65 = lE2 by decide +kernel) ▸ agrees_eulerProdPow65 2 (by decide)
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
      (show tExpand 65 6 tRogersG65 = lG6 by decide +kernel) ▸ agrees_expand (d := 6) (by decide) agrees_tRogersG65
    have hH6 : Agrees 65 lH6 ((rogersH ℤ).expand 6 (by decide)) :=
      (show tExpand 65 6 tRogersH65 = lH6 by decide +kernel) ▸ agrees_expand (d := 6) (by decide) agrees_tRogersH65
    have hGG := agrees_mul_sparse_lit hG6 hG14 (L2 := l17_GG) (by decide +kernel)
    have hHH := agrees_mul_sparse_lit hH6 hH14 (L2 := l17_HH) (by decide +kernel)
    exact (show tAdd 65 l17_GG (tShift 65 4 l17_HH) = tFromSparse 65 sU17 by decide +kernel) ▸
      agrees_add hGG (agrees_shift (v := (6 + 14) / 5) hHH)
  have hP_ag : Agrees 65 l17_p10 P := by
    have h := agrees_tMulSparse_fold hf1_0
      [(sE2, eulerProdPow ℤ 2), (sE3, eulerProdPow ℤ 3), (sE4, eulerProdPow ℤ 4),
       (sE6, eulerProdPow ℤ 6), (sE7, eulerProdPow ℤ 7), (sE12, eulerProdPow ℤ 12),
       (sE14, eulerProdPow ℤ 14), (sE21, eulerProdPow ℤ 21), (sE28, eulerProdPow ℤ 28),
       (sE42, eulerProdPow ℤ 42)] (by rintro p hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (L' := l17_p10) (by decide +kernel)
    have h' := agrees_mul_eulerProdPow65_of_ge (d := 84) (by decide) h
    convert h' using 1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hP_def]; ring
  have hA_ag : Agrees 65 l17_A A := by
    have hUP := agrees_mul_sparse_lit hP_ag hU_ag (L2 := l17_UP) (by decide +kernel)
    rw [show A = PowerSeries.C (2 : ℤ) * ((X : ℤ⟦X⟧) ^ 1 * (P * formalU 6 14 (by decide) (by decide))) by
      simp only [A, map_ofNat, pow_one]; ring]
    exact (show tScale 65 2 (tShift 65 1 l17_UP) = l17_A by decide +kernel) ▸ agrees_scale (agrees_shift hUP)
  have hB_ag : Agrees 65 l17_B B := by
    have h := agrees_tMulSparse_fold hf2_0
      [(sE2, eulerProdPow ℤ 2), (sE2, eulerProdPow ℤ 2), (sE3, eulerProdPow ℤ 3),
       (sE3, eulerProdPow ℤ 3), (sE12, eulerProdPow ℤ 12), (sE14, eulerProdPow ℤ 14),
       (sE14, eulerProdPow ℤ 14), (sE14, eulerProdPow ℤ 14), (sE21, eulerProdPow ℤ 21),
       (sE21, eulerProdPow ℤ 21)] (by rintro p hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (L' := l17_B) (by decide +kernel)
    have h' := agrees_mul_eulerProdPow65_of_ge (d := 84) (by decide) h
    convert h' using 1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hB_def]; ring
  have hC_ag : Agrees 65 l17_C C := by
    have h := agrees_tMulSparse_fold hf1_0
      [(sE1, eulerProdPow ℤ 1), (sE4, eulerProdPow ℤ 4), (sE6, eulerProdPow ℤ 6),
       (sE6, eulerProdPow ℤ 6), (sE6, eulerProdPow ℤ 6), (sE7, eulerProdPow ℤ 7),
       (sE7, eulerProdPow ℤ 7), (sE28, eulerProdPow ℤ 28), (sE42, eulerProdPow ℤ 42),
       (sE42, eulerProdPow ℤ 42), (sE42, eulerProdPow ℤ 42)]
      (by rintro p hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (L' := l17_C) (by decide +kernel)
    convert h using 1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hC_def]; ring
  have hlin_zero : ∀ i < 65, (A - B + C).coeff i = 0 :=
    coeff_zero_of_agrees_zero (agrees_add (agrees_sub hA_ag hB_ag) hC_ag) (by decide +kernel)
  have hF_lt : ∀ i < 65, F.coeff i = 0 :=
    coeff_eq_zero_of_mul_eq_zero_lt (coeff_zero_prod_eulerProdPow e17)
      (by rw [show F * D = (A - B + C) * ((A + B - C) * (A - B - C) * (A + B + C)) by rw [hFD]; ring]
          exact coeff_mul_eq_zero_of_left_lt hlin_zero)
  have hF0 : F = 0 := powerSeries_sum_eq_zero_of_rr_sturm (N := 84) (k := 4) (m_ref := mRef17)
    (by rw [hdiv84]; decide) ts fun i hi ↦ hF_lt i (by rw [dedekindPsi_84] at hi; omega)
  have hquartic : (A - B + C) * (A + B - C) * (A - B - C) * (A + B + C) = 0 := by rw [← hFD, hF0, zero_mul]
  have hP0 : P.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expP17
  have hA0 : A.coeff 0 = 0 := by
    rw [show A = X * (2 * formalU 6 14 (by decide) (by decide) * P) by ring,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hA1 : A.coeff 1 = 2 := by
    rw [show A = X * (2 * formalU 6 14 (by decide) (by decide) * P) by ring, coeff_one_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_ofNat,
      constantCoeff_formalU 6 14 _ _ (by decide), ← PowerSeries.coeff_zero_eq_constantCoeff, hP0]; decide
  have hB0 : B.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expB17
  have hC0 : C.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expC17
  have hB1 : B.coeff 1 = 0 := by simpa [B, expB17] using coeff_one_prod_eulerProdPow (N := 84) expB17
  have hC1 : C.coeff 1 = -2 := by simpa [C, expC17] using coeff_one_prod_eulerProdPow (N := 84) expC17
  have hABC : A - B + C = 0 := eq_zero_of_four_factors_eq_zero hquartic
    (ne_zero_of_coeff_ne_zero (n := 1) (by simp only [map_sub, map_add, hA1, hB1, hC1]; decide))
    (ne_zero_of_coeff_ne_zero (n := 0) (by simp only [map_sub, hA0, hB0, hC0]; decide))
    (ne_zero_of_coeff_ne_zero (n := 0) (by simp only [map_add, hA0, hB0, hC0]; decide))
  have hchi1 : ramanujanChi ℤ * eulerProdPow ℤ 1 * eulerProdPow ℤ 4 = eulerProdPow ℤ 2 ^ 2 := by
    simpa [eulerProdPow_one] using ramanujanChi_mul_eulerProd_mul_eulerProdPow_four ℤ
  have hchi7 := ramanujanChi_expand_mul ℤ (d := 7) (by decide)
  have hchi3 := ramanujanChi_expand_mul ℤ (d := 3) (by decide)
  have hchi21 := ramanujanChi_expand_mul ℤ (d := 21) (by decide)
  have hnchi1 : negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2 = eulerProdPow ℤ 1 := by
    simpa [eulerProdPow_one] using negSubst_ramanujanChi_mul_eulerProdPow_two ℤ
  have hnchi3 := negSubst_ramanujanChi_expand_mul ℤ (d := 3) (by decide)
  have hnchi7 := negSubst_ramanujanChi_expand_mul ℤ (d := 7) (by decide)
  have hnchi21 := negSubst_ramanujanChi_expand_mul ℤ (d := 21) (by decide)
  have hBP : (ramanujanChi ℤ * (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
      (ramanujanChi ℤ).expand 7 (by decide) * (negSubst ℤ (ramanujanChi ℤ)).expand 21 (by decide)) * P = B := by
    rw [hP_def, hB_def]
    calc _ = (ramanujanChi ℤ * eulerProdPow ℤ 1 * eulerProdPow ℤ 4) *
          ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
          ((ramanujanChi ℤ).expand 7 (by decide) * eulerProdPow ℤ 7 * eulerProdPow ℤ 28) *
          ((negSubst ℤ (ramanujanChi ℤ)).expand 21 (by decide) * eulerProdPow ℤ 42) *
          (eulerProdPow ℤ 2 * eulerProdPow ℤ 3 * eulerProdPow ℤ 12 *
            eulerProdPow ℤ 14 * eulerProdPow ℤ 21 * eulerProdPow ℤ 84) := by ring
      _ = _ := by rw [hchi1, hnchi3, hchi7, hnchi21]; ring
  have hCP : (negSubst ℤ (ramanujanChi ℤ) * (ramanujanChi ℤ).expand 3 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) * (ramanujanChi ℤ).expand 21 (by decide)) * P = C := by
    rw [hP_def, hC_def]
    calc _ = (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) *
          ((ramanujanChi ℤ).expand 3 (by decide) * eulerProdPow ℤ 3 * eulerProdPow ℤ 12) *
          ((negSubst ℤ (ramanujanChi ℤ)).expand 7 (by decide) * eulerProdPow ℤ 14) *
          ((ramanujanChi ℤ).expand 21 (by decide) * eulerProdPow ℤ 21 * eulerProdPow ℤ 84) *
          (eulerProdPow ℤ 1 * eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
            eulerProdPow ℤ 7 * eulerProdPow ℤ 28 * eulerProdPow ℤ 42) := by ring
      _ = _ := by rw [hnchi1, hchi3, hnchi7, hchi21]; ring
  apply (isUnit_prod_eulerProdPow expP17).mul_right_cancel
  rw [sub_mul, hBP, hCP]; linear_combination hABC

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

private def m21_0 : ℕ → ℤ | 1 => 2 | 31 => 2 | _ => 0
private def m21_1 : ℕ → ℤ | 1 => 1 | 2 => 2 | 4 => -1 | 31 => 1 | 62 => 2 | 124 => -1 | _ => 0
private def m21_2 : ℕ → ℤ | 1 => 3 | 2 => -1 | 31 => 3 | 62 => -1 | _ => 0
private def m21_3 : ℕ → ℤ | 1 => 2 | 2 => -1 | 4 => 1 | 31 => 2 | 62 => -1 | 124 => 1 | _ => 0
private def m21_5 : ℕ → ℤ | 2 => 4 | 4 => -2 | 62 => 4 | 124 => -2 | _ => 0
private def m21_6 : ℕ → ℤ | 1 => 4 | 2 => -2 | 31 => 4 | 62 => -2 | _ => 0
private def m21_7 : ℕ → ℤ | 1 => 2 | 2 => -2 | 4 => 2 | 31 => 2 | 62 => -2 | 124 => 2 | _ => 0
private def m21_8 : ℕ → ℤ | 1 => 2 | 2 => 1 | 4 => -1 | 31 => 2 | 62 => 1 | 124 => -1 | _ => 0
private def m21_9 : ℕ → ℤ | 1 => 1 | 2 => 1 | 31 => 1 | 62 => 1 | _ => 0
private def m21_10 : ℕ → ℤ | 1 => 3 | 2 => -2 | 4 => 1 | 31 => 3 | 62 => -2 | 124 => 1 | _ => 0
private def mRef21 : ℕ → ℤ | 1 => -18 | 31 => -18 | _ => 0
private def e21 : ℕ → ℕ | 2 => 4 | 4 => 4 | 62 => 4 | 124 => 4 | _ => 0

private lemma hdiv124 : (124 : ℕ).divisors = {1, 2, 4, 31, 62, 124} := by decide +kernel

private def expQ21 : ℕ → ℕ | _ => 1
private def expB21 : ℕ → ℕ | 2 => 3 | 62 => 3 | _ => 0
private def expC21 : ℕ → ℕ | 1 => 2 | 4 => 1 | 31 => 2 | 124 => 1 | _ => 0
private def expE21 : ℕ → ℕ | 1 => 1 | 4 => 2 | 31 => 1 | 124 => 2 | _ => 0

private def mkTerm124 (coeff : ℤ) (p v : ℕ) (m : ℕ → ℤ)
    (hk : ∑ δ ∈ (124 : ℕ).divisors, m δ = (4 : ℤ) := by rw [hdiv124]; decide)
    (hv : 5 * (∑ δ ∈ (124 : ℕ).divisors, (δ : ℤ) * m δ) + (p : ℤ) * (11 * (1 : ℤ) - (31 : ℤ)) = 60 * (v : ℤ) := by rw [hdiv124]; decide)
    (hcusp : ∀ c ∈ (124 : ℕ).divisors,
      2 * (p : ℤ) * (((Nat.gcd 31 c) ^ 2 * (124 / 31) + (Nat.gcd 1 c) ^ 2 * (124 / 1) : ℕ) : ℤ) ≤
        5 * etaCuspVal24N 124 (fun δ ↦ 2 * m δ) c := by simp only [etaCuspVal24N, hdiv124]; decide)
    (hchar_even : (2 : ℤ) ∣ ∑ δ ∈ (124 : ℕ).divisors,
      (m δ - (if δ = 31 then 5 * (p : ℤ) else 0) - (if δ = 1 then 5 * (p : ℤ) else 0) - mRef21 δ) := by rw [hdiv124]; decide)
    (hchar_1 : (12 : ℤ) ∣ ∑ δ ∈ (124 : ℕ).divisors, (δ : ℤ) *
      (m δ - (if δ = 31 then 5 * (p : ℤ) else 0) - (if δ = 1 then 5 * (p : ℤ) else 0) - mRef21 δ) := by rw [hdiv124]; decide)
    (hchar_2 : (12 : ℤ) ∣ ∑ δ ∈ (124 : ℕ).divisors, ((124 / δ : ℕ) : ℤ) *
      (m δ - (if δ = 31 then 5 * (p : ℤ) else 0) - (if δ = 1 then 5 * (p : ℤ) else 0) - mRef21 δ) := by rw [hdiv124]; decide) :
    SturmTerm 124 4 mRef21 :=
  mkTermH 124 4 mRef21 .v coeff 31 1 p v m (hkind := ⟨by decide, Or.inr (by decide)⟩)
    (hk := hk) (hv := hv) (hcusp := hcusp)
    (hchar_even := hchar_even) (hchar_1 := hchar_1) (hchar_2 := hchar_2)

private def t21_0 := mkTerm124 16 4 4 m21_0
private def t21_1 := mkTerm124 (-8) 2 2 m21_1
private def t21_2 := mkTerm124 (-8) 2 2 m21_2
private def t21_3 := mkTerm124 (-32) 2 10 m21_3
private def t21_4 := mkTerm124 32 1 5 m21_0
private def t21_5 := mkTerm124 1 0 0 m21_5
private def t21_6 := mkTerm124 1 0 0 m21_6
private def t21_7 := mkTerm124 16 0 16 m21_7
private def t21_8 := mkTerm124 (-2) 0 0 m21_8
private def t21_9 := mkTerm124 (-8) 0 8 m21_9
private def t21_10 := mkTerm124 (-8) 0 8 m21_10

private def l21_vf : List ℤ :=
  [1, -1, 0, 0, -1, 0, -1, 1, 1, 1, 0, 0, 0, 1, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, -1, -1, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, -1, -1, 1, 0]
private def l21_VQ : List ℤ :=
  [1, -1, -1, 1, -3, 2, 1, 0, 4, 0, 2, -5, -2, -1, -1, -1, -3, 0, -2, 9, 3, 1, 2, 3, -2, -1, -1, -4, 5, -4, -1, -5, -5, 1, 0, -1, 5, 1, -4, -1, 2, 5, 5, 1, 1, 0, 2, 7, -4, 0, -5, 0, -3, -2, -1, -6, -4, 2, 1, 0, -3, -2, 9, 6, 4]
private def l21_A : List ℤ :=
  [0, 2, -2, -2, 2, -6, 4, 2, 0, 8, 0, 4, -10, -4, -2, -2, -2, -6, 0, -4, 18, 6, 2, 4, 6, -4, -2, -2, -8, 10, -8, -2, -10, -10, 2, 0, -2, 10, 2, -8, -2, 4, 10, 10, 2, 2, 0, 4, 14, -8, 0, -10, 0, -6, -4, -2, -12, -8, 4, 2, 0, -6, -4, 18, 12]
private def l21_B : List ℤ :=
  [1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0, 0, -3, 0, 9]
private def l21_C : List ℤ :=
  [1, -2, -1, 2, 0, 4, -1, -2, -4, -2, 4, -2, 1, 2, 4, -2, 4, 0, -4, 0, -3, -4, -4, 4, 0, 2, 0, 6, 0, -2, -1, 2, 8, 6, -8, -8, -4, -4, 4, 6, -4, -8, 11, -4, 0, -10, 8, -8, 0, 14, 4, 6, 4, 8, -8, 0, -3, 6, -16, -4, -4, 4, -13, -10, -7]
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
  have hB_def : B = eulerProdPow ℤ 2 ^ 3 * eulerProdPow ℤ 62 ^ 3 := by simp only [B, hdiv124]; simp [expB21]
  have hC_def : C = eulerProdPow ℤ 1 ^ 2 * eulerProdPow ℤ 4 * eulerProdPow ℤ 31 ^ 2 * eulerProdPow ℤ 124 := by
    simp only [C, hdiv124]; simp [expC21, mul_assoc]
  have hE0_def : E0 = eulerProdPow ℤ 1 * eulerProdPow ℤ 4 ^ 2 * eulerProdPow ℤ 31 * eulerProdPow ℤ 124 ^ 2 := by
    simp only [E0, hdiv124]; simp [expE21, mul_assoc]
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
    exact Finset.prod_congr rfl fun δ hδ ↦ by
      rw [← pow_add, ← pow_add, ← pow_mul']; congr 1
      exact (show ∀ d ∈ (124 : ℕ).divisors, expB21 d + expC21 d + expE21 d = 3 * expQ21 d by rw [hdiv124]; decide) δ hδ
  have hFD : F * D = (A - B + C - E) * (A + B - C - E) * (A - B - C + E) * (A + B + C + E) := by
    rw [quartic_four]
    simp only [F, ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      SturmTerm.formal, t21_0, t21_1, t21_2, t21_3, t21_4, t21_5, t21_6, t21_7, t21_8, t21_9, t21_10,
      mkTerm124, mkTermH, pow_zero, pow_one, mul_one, one_mul, map_one, map_neg, map_ofNat,
      add_mul, mul_assoc, neg_mul]
    rw [hc0, hc1, hc2, hc3, hc5, hc6, hc7, hc8, hc9, hc10]
    have hABCE : 8 * (A * (B * (C * E))) = 32 * (X : ℤ⟦X⟧) ^ 5 * formalV 31 1 (by decide) (by decide) * Q ^ 4 := by
      calc _ = 32 * (X : ℤ⟦X⟧) ^ 5 * formalV 31 1 (by decide) (by decide) * Q * (B * C * E0) := by simp only [A, E]; ring
        _ = _ := by rw [hBCE0]; ring
    rw [hABCE]; simp only [A, E]; ring
  have hf1_0 : Agrees 65 tEuler65 (eulerProdPow ℤ 1) := eulerProdPow_one ℤ ▸ agrees_tEuler65
  have hf2_0 : Agrees 65 lE2 (eulerProdPow ℤ 2) :=
    (show tExpand 65 2 tEuler65 = lE2 by decide +kernel) ▸ agrees_eulerProdPow65 2 (by decide)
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
    have hvf_raw :=
      (show tSub 65 (tMulSparse 65 tThetaB65 sTA31) (tShift 65 6 (tMulSparse 65 tThetaA65 sTB31)) =
          l21_vf by decide +kernel) ▸
        agrees_sub (agrees_tMulSparse agrees_tThetaB65 hTA31)
          (agrees_shift (agrees_tMulSparse agrees_tThetaA65 hTB31))
    have hvf : Agrees 65 l21_vf (formalV 31 1 (by decide) (by decide) * eulerProdPow ℤ 1 * eulerProdPow ℤ 31) := by
      convert hvf_raw using 1
      simp only [formalV, map_mul, PowerSeries.expand_one, AlgHom.id_apply, eulerProdPow_one,
        eulerProdPow_eq_expand ℤ (by decide : (31 : ℕ) ≠ 0)]; ring
    have hv3 := agrees_tMulSparse_fold hvf
      [(sE2, eulerProdPow ℤ 2), (sE4, eulerProdPow ℤ 4), (sE62, eulerProdPow ℤ 62)]
      (by rintro p hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl | rfl <;> assumption)
      (L' := l21_VQ) (by decide +kernel)
    have hv4 := agrees_mul_eulerProdPow65_of_ge (d := 124) (by decide) hv3
    have hVQ : Agrees 65 l21_VQ (formalV 31 1 (by decide) (by decide) * Q) := by
      convert hv4 using 1
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hQ_def]; ring
    rw [show A = PowerSeries.C (2 : ℤ) * ((X : ℤ⟦X⟧) ^ 1 * (formalV 31 1 (by decide) (by decide) * Q)) by
      simp only [A, map_ofNat, pow_one]; ring]
    exact (show tScale 65 2 (tShift 65 1 l21_VQ) = l21_A by decide +kernel) ▸ agrees_scale (agrees_shift hVQ)
  have hB_ag : Agrees 65 l21_B B := by
    have h := agrees_tMulSparse_fold hf2_0
      [(sE2, eulerProdPow ℤ 2), (sE2, eulerProdPow ℤ 2), (sE62, eulerProdPow ℤ 62),
       (sE62, eulerProdPow ℤ 62), (sE62, eulerProdPow ℤ 62)]
      (by rintro p hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (L' := l21_B) (by decide +kernel)
    convert h using 1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hB_def]; ring
  have hC_ag : Agrees 65 l21_C C := by
    have h := agrees_tMulSparse_fold hf1_0
      [(sE1, eulerProdPow ℤ 1), (sE4, eulerProdPow ℤ 4), (sE31, eulerProdPow ℤ 31), (sE31, eulerProdPow ℤ 31)]
      (by rintro p hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl | rfl | rfl <;> assumption)
      (L' := l21_C) (by decide +kernel)
    have h' := agrees_mul_eulerProdPow65_of_ge (d := 124) (by decide) h
    convert h' using 1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hC_def]; ring
  have hE_ag : Agrees 65 l21_E E := by
    have h := agrees_tMulSparse_fold hf1_0
      [(sE4, eulerProdPow ℤ 4), (sE4, eulerProdPow ℤ 4), (sE31, eulerProdPow ℤ 31)]
      (by rintro p hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl | rfl <;> assumption)
      (L' := l21_e3) (by decide +kernel)
    have h' := agrees_mul_eulerProdPow65_of_ge (d := 124) (by decide)
      (agrees_mul_eulerProdPow65_of_ge (d := 124) (by decide) h)
    have hE0 : Agrees 65 l21_e3 E0 := by
      convert h' using 1
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hE0_def]; ring
    rw [show E = PowerSeries.C (2 : ℤ) * ((X : ℤ⟦X⟧) ^ 4 * E0) by simp only [E, map_ofNat]; ring]
    exact (show tScale 65 2 (tShift 65 4 l21_e3) = l21_E by decide +kernel) ▸ agrees_scale (agrees_shift hE0)
  have hlin_zero : ∀ i < 65, (A - B + C - E).coeff i = 0 :=
    coeff_zero_of_agrees_zero (agrees_sub (agrees_add (agrees_sub hA_ag hB_ag) hC_ag) hE_ag) (by decide +kernel)
  have hF_lt : ∀ i < 65, F.coeff i = 0 :=
    coeff_eq_zero_of_mul_eq_zero_lt (coeff_zero_prod_eulerProdPow e21)
      (by rw [show F * D = (A - B + C - E) * ((A + B - C - E) * (A - B - C + E) * (A + B + C + E)) by rw [hFD]; ring]
          exact coeff_mul_eq_zero_of_left_lt hlin_zero)
  have hF0 : F = 0 := powerSeries_sum_eq_zero_of_rr_sturm (N := 124) (k := 4) (m_ref := mRef21)
    (by rw [hdiv124]; decide) ts fun i hi ↦ hF_lt i (by rw [dedekindPsi_124] at hi; omega)
  have hquartic : (A - B + C - E) * (A + B - C - E) * (A - B - C + E) * (A + B + C + E) = 0 := by
    rw [← hFD, hF0, zero_mul]
  have hQ0 : Q.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expQ21
  have hA0 : A.coeff 0 = 0 := by
    rw [show A = X * (2 * formalV 31 1 (by decide) (by decide) * Q) by ring,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hA1 : A.coeff 1 = 2 := by
    rw [show A = X * (2 * formalV 31 1 (by decide) (by decide) * Q) by ring, coeff_one_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_ofNat,
      constantCoeff_formalV 31 1 _ _ (by decide), ← PowerSeries.coeff_zero_eq_constantCoeff, hQ0]; decide
  have hB0 : B.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expB21
  have hC0 : C.coeff 0 = 1 := coeff_zero_prod_eulerProdPow expC21
  have hE0 : E.coeff 0 = 0 := by
    rw [show E = X ^ 4 * (2 * E0) by simp only [E]; ring,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by decide), zero_mul]
  have hE1 : E.coeff 1 = 0 := by
    rw [show E = X ^ 4 * (2 * E0) by simp only [E]; ring, PowerSeries.coeff_X_pow_mul']; simp
  have hB1 : B.coeff 1 = 0 := by simpa [B, expB21] using coeff_one_prod_eulerProdPow (N := 124) expB21
  have hC1 : C.coeff 1 = -2 := by simpa [C, expC21] using coeff_one_prod_eulerProdPow (N := 124) expC21
  have hABCE : A - B + C - E = 0 := eq_zero_of_four_factors_eq_zero hquartic
    (ne_zero_of_coeff_ne_zero (n := 1) (by simp only [map_sub, map_add, hA1, hB1, hC1, hE1]; decide))
    (ne_zero_of_coeff_ne_zero (n := 0) (by simp only [map_sub, map_add, hA0, hB0, hC0, hE0]; decide))
    (ne_zero_of_coeff_ne_zero (n := 0) (by simp only [map_add, hA0, hB0, hC0, hE0]; decide))
  have hchi1 : ramanujanChi ℤ * eulerProdPow ℤ 1 * eulerProdPow ℤ 4 = eulerProdPow ℤ 2 ^ 2 := by
    simpa [eulerProdPow_one] using ramanujanChi_mul_eulerProd_mul_eulerProdPow_four ℤ
  have hchi31 := ramanujanChi_expand_mul ℤ (d := 31) (by decide)
  have hnchi1 : negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2 = eulerProdPow ℤ 1 := by
    simpa [eulerProdPow_one] using negSubst_ramanujanChi_mul_eulerProdPow_two ℤ
  have hnchi31 := negSubst_ramanujanChi_expand_mul ℤ (d := 31) (by decide)
  have hnchi2 := negSubst_ramanujanChi_expand_mul ℤ (d := 2) (by decide)
  have hnchi62 := negSubst_ramanujanChi_expand_mul ℤ (d := 62) (by decide)
  have hBQ : (ramanujanChi ℤ * (ramanujanChi ℤ).expand 31 (by decide)) * Q = B := by
    rw [hQ_def, hB_def]
    calc _ = (ramanujanChi ℤ * eulerProdPow ℤ 1 * eulerProdPow ℤ 4) *
          ((ramanujanChi ℤ).expand 31 (by decide) * eulerProdPow ℤ 31 * eulerProdPow ℤ 124) *
          (eulerProdPow ℤ 2 * eulerProdPow ℤ 62) := by ring
      _ = _ := by rw [hchi1, hchi31]; ring
  have hCQ : (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 31 (by decide)) * Q = C := by
    rw [hQ_def, hC_def]
    calc _ = (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) *
          ((negSubst ℤ (ramanujanChi ℤ)).expand 31 (by decide) * eulerProdPow ℤ 62) *
          (eulerProdPow ℤ 1 * eulerProdPow ℤ 4 * eulerProdPow ℤ 31 * eulerProdPow ℤ 124) := by ring
      _ = _ := by rw [hnchi1, hnchi31]; ring
  have hEQ : E * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 62 (by decide)) = 2 * X ^ 4 * Q := by
    rw [hQ_def]
    calc _ = 2 * X ^ 4 * (eulerProdPow ℤ 1 *
          ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4) *
          eulerProdPow ℤ 4 * eulerProdPow ℤ 31 *
          ((negSubst ℤ (ramanujanChi ℤ)).expand 62 (by decide) * eulerProdPow ℤ 124) *
          eulerProdPow ℤ 124) := by simp only [E, hE0_def]; ring
      _ = _ := by rw [hnchi2, hnchi62]
  apply (isUnit_prod_eulerProdPow expQ21).mul_right_cancel
  set c262 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) *
    (negSubst ℤ (ramanujanChi ℤ)).expand 62 (by decide)
  calc _ = A * c262 := by ring
    _ = (B * c262 - C * c262) + E * c262 := by linear_combination c262 * hABCE
    _ = _ := by rw [← hBQ, ← hCQ, hEQ]; ring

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
