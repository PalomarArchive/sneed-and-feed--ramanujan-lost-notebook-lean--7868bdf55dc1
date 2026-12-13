/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG
public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra
public import LostNotebook.MockTheta.SixthOrder.AppellChangeZAx0
public import LostNotebook.MockTheta.SixthOrder.CubicDissection
public import LostNotebook.MockTheta.SixthOrder.Gamma6P017Eval

/-!
# Sixth-Order `γ₆` Identity (`LN_p017_mt6_01`)

Complete elementary proof of Ramanujan's Lost Notebook p. 17 identity over any commutative ring `R`:
$$2\,\gamma_6(q) = 3\,\varphi_6(q) - \frac{\varphi(-q)^2}{f(q, q^2)}.$$

Combines the 0th- and 1st-order `cH 1 1 3` evaluations at `z = q²` (`Gamma6P017Eval`) with:
1. Unified 2D bijection `(k, m) ↔ (U, V) = (k + m + 1, k - m)` (`U + V` odd), proving in one
   framework all three basis identities for `e₀ = j(-q⁵; q⁶)`, `e₁ = q² j(-q⁸; q⁶)`:
   - `e₀ * e₁ = ψ(q³) f(q, q²)`,
   - `W = e₀' e₁ - e₀ e₁' = (q; q)_∞ (q³; q³)³_∞`,
   - `3 S + 4 e₀ e₁ = ψ(q³) ∑_{U ∈ ℤ} (6U + 1) q^{U(3U+1)/2}`.
2. Elementary 2D mod-3 bijection `(m, n) ↔ (a, b)` on `m(m-1)/2 + n²` proving
   `∑_{U ∈ ℤ} (6U + 1) q^{U(3U+1)/2} = (q; q)_∞ φ(-q)²`.
3. Five-line `ring` elimination closing `LN_p017_mt6_01` over `ℤ`, transferred to arbitrary `R`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook.Core.HickersonG

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

/-! ### Shared Finite-Sum & Quadratic-Exponent Helpers -/

section Helpers

private lemma coeff_lsSum_zero_of_forall {f : ℤ → LSQ} (hf : IsSummableLS f) {e : ℤ}
    (h0 : ∀ n : ℤ, (f n).coeff e = 0) : (lsSum f hf).coeff e = 0 := by
  rw [coeff_lsSum_eq_Icc hf (M := 0) (fun n _ ↦ h0 n)]
  exact Finset.sum_eq_zero fun n _ ↦ h0 n

private lemma jExp_add_nonneg {Q a c : ℤ} (hQ : 1 ≤ Q) (ha0 : 0 ≤ a) (ha5 : 2 * a ≤ 5 * Q)
    (hc : 0 ≤ c) (h1 : 0 ≤ Q - a + c) (h2 : 0 ≤ 3 * Q - 2 * a + c) (x : ℤ) :
    0 ≤ jExp Q a x + c := by
  unfold jExp; have hx := two_mul_div_two_mul_pred x
  have hq : 2 * (Q * (x * (x - 1) / 2) + a * x + c) = Q * (x * (x - 1)) + 2 * a * x + 2 * c := by
    linear_combination Q * hx
  have htwo : 0 ≤ Q * (x * (x - 1)) + 2 * a * x + 2 * c := by
    rcases le_or_gt x (-2) with h | h
    · have hprod : 0 ≤ (x + 2) * (Q * (x - 3) + 2 * a) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)
      have hid : Q * (x * (x - 1)) + 2 * a * x + 2 * c =
          (x + 2) * (Q * (x - 3) + 2 * a) + 2 * (3 * Q - 2 * a + c) := by ring
      linarith
    · rcases le_or_gt 1 x with h' | h'
      · have hxx : 0 ≤ x * (x - 1) := by nlinarith
        have : 0 ≤ Q * (x * (x - 1)) := mul_nonneg (by omega) hxx
        have : 0 ≤ 2 * a * x := mul_nonneg (by omega) (by omega)
        linarith
      · have hcases : x = -1 ∨ x = 0 := by omega
        rcases hcases with rfl | rfl <;> linarith
  linarith

private lemma jExp_add_gt_of_natAbs {Q a c d : ℤ} {R : ℕ}
    (hQ : 1 ≤ Q) (ha0 : 0 ≤ a) (ha : a ≤ 2 * Q) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hR : 2 * d + 10 ≤ R) {x : ℤ} (hx : (R : ℤ) < x.natAbs) :
    d < jExp Q a x + c := by
  unfold jExp; have h2 := two_mul_div_two_mul_pred x
  have hq : 2 * (Q * (x * (x - 1) / 2) + a * x + c) = Q * (x * (x - 1)) + 2 * a * x + 2 * c := by
    linear_combination Q * h2
  have htwo : 2 * d < Q * (x * (x - 1)) + 2 * a * x + 2 * c := by
    rcases le_or_gt x 0 with h | h
    · have hx1 : x ≤ -(R : ℤ) - 1 := by omega
      have hax : 4 * Q * x ≤ 2 * a * x := by nlinarith
      have hQ1 : x * (x + 3) ≤ Q * (x * (x + 3)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ (by nlinarith : 0 ≤ x * (x + 3))
      have hid : Q * (x * (x - 1)) + 4 * Q * x = Q * (x * (x + 3)) := by ring
      nlinarith
    · have hx1 : (R : ℤ) + 1 ≤ x := by omega
      have hQ1 : x * (x - 1) ≤ Q * (x * (x - 1)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ (by nlinarith : 0 ≤ x * (x - 1))
      have hax : 0 ≤ 2 * a * x := mul_nonneg (by omega) (by omega)
      nlinarith
  linarith

private lemma coeff_jTheta_zero_of_lt {s a Q e : ℤ} (hQ : 0 < Q) (h : ∀ m : ℤ, e < jExp Q a m) :
    (jTheta s a Q hQ).coeff e = 0 :=
  coeff_lsSum_zero_of_forall (isSummableLS_jTheta s a hQ) fun m ↦
    coeff_zSignPow_qPow_zero' (-s) m _ e (by have := h m; omega)

private lemma coeff_jThetaDeriv_zero_of_lt {s a Q e : ℤ} (hQ : 0 < Q) (h : ∀ m : ℤ, e < jExp Q a m) :
    (jThetaDeriv s a Q hQ).coeff e = 0 :=
  coeff_lsSum_zero_of_forall (isSummableLS_jThetaDeriv s a hQ) fun m ↦ by
    rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_qPow_zero' (-s) m _ e (by have := h m; omega), mul_zero]

private lemma coeff_jTheta_one_eq_sum {a Q k : ℤ} {M : ℕ} (hQ : 0 < Q)
    (hbig : ∀ m : ℤ, (M : ℤ) < m.natAbs → k < jExp Q a m) :
    (jTheta 1 a Q hQ).coeff k =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), if jExp Q a m = k then (if m % 2 = 0 then (1 : ℚ) else -1) else 0 := by
  unfold jTheta
  rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 a hQ) (M := M) (fun m hm ↦
    coeff_zSignPow_qPow_zero' (-1) m _ k (by have := hbig m (by omega); omega))]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [coeff_zSignPow_mul, coeff_qPow]; by_cases h : jExp Q a m = k <;> simp [h]

private lemma coeff_jTheta_neg_one_eq_sum {a Q k : ℤ} {M : ℕ} (hQ : 0 < Q)
    (hbig : ∀ m : ℤ, (M : ℤ) < m.natAbs → k < jExp Q a m) :
    (jTheta (-1) a Q hQ).coeff k =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), if jExp Q a m = k then (1 : ℚ) else 0 := by
  unfold jTheta
  rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta (-1) a hQ) (M := M) (fun m hm ↦ by
    rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow, ite_eq_right (by have := hbig m (by omega); omega)])]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [neg_neg, zSignPow_one_base, one_mul, coeff_qPow]

private lemma coeff_jThetaDeriv_one_eq_sum {a Q k : ℤ} {M : ℕ} (hQ : 0 < Q)
    (hbig : ∀ m : ℤ, (M : ℤ) < m.natAbs → k < jExp Q a m) :
    (jThetaDeriv 1 a Q hQ).coeff k =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if jExp Q a m = k then (m : ℚ) * (if m % 2 = 0 then (1 : ℚ) else -1) else 0 := by
  unfold jThetaDeriv
  rw [coeff_lsSum_eq_Icc (isSummableLS_jThetaDeriv 1 a hQ) (M := M) (fun m hm ↦ by
    rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_qPow_zero' (-1) m _ k (by have := hbig m (by omega); omega), mul_zero])]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_mul, coeff_qPow]; by_cases h : jExp Q a m = k <;> simp [h]

private lemma coeff_jThetaDeriv_neg_one_eq_sum {a Q k : ℤ} {M : ℕ} (hQ : 0 < Q)
    (hbig : ∀ m : ℤ, (M : ℤ) < m.natAbs → k < jExp Q a m) :
    (jThetaDeriv (-1) a Q hQ).coeff k =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), if jExp Q a m = k then (m : ℚ) else 0 := by
  unfold jThetaDeriv
  rw [coeff_lsSum_eq_Icc (isSummableLS_jThetaDeriv (-1) a hQ) (M := M) (fun m hm ↦ by
    rw [neg_neg, zSignPow_one_base, mul_one, coeff_zC_mul, coeff_qPow,
      ite_eq_right (by have := hbig m (by omega); omega), mul_zero])]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [neg_neg, zSignPow_one_base, mul_one, coeff_zC_mul, coeff_qPow]; by_cases h : jExp Q a m = k <;> simp [h]

private lemma coeff_mul_eq_double_sum_cond {A B : LSQ} {d : ℤ} {s₁ s₂ : Finset ℤ}
    {e₁ e₂ : ℤ → ℤ} {P : ℤ → ℤ → Prop} [∀ x y, Decidable (P x y)]
    {w₁ : ℤ → ℚ} {w : ℤ → ℤ → ℚ}
    (hAl : ∀ e < 0, A.coeff e = 0) (hBl : ∀ e < 0, B.coeff e = 0)
    (he₁ : ∀ x, 0 ≤ e₁ x) (he₂ : ∀ y, 0 ≤ e₂ y)
    (hA : ∀ k ∈ Finset.Icc (0 : ℤ) d, A.coeff k = ∑ x ∈ s₁, if e₁ x = k then w₁ x else 0)
    (hB : ∀ x ∈ s₁, ∀ b ∈ Finset.Icc (0 : ℤ) d,
      w₁ x * B.coeff b = ∑ y ∈ s₂, if P x y ∧ e₂ y = b then w x y else 0) :
    (A * B).coeff d = ∑ x ∈ s₁, ∑ y ∈ s₂, if P x y ∧ e₁ x + e₂ y = d then w x y else 0 := by
  rw [coeff_mul_eq_sum_Icc A B hAl hBl, sub_zero]
  calc ∑ k ∈ Finset.Icc (0 : ℤ) d, A.coeff k * B.coeff (d - k)
      = ∑ k ∈ Finset.Icc (0 : ℤ) d, ∑ x ∈ s₁, ∑ y ∈ s₂,
          if e₁ x = k ∧ P x y ∧ e₂ y = d - k then w x y else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hdk : d - k ∈ Finset.Icc (0 : ℤ) d := by simp only [Finset.mem_Icc] at hk ⊢; omega
        rw [hA k hk, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        by_cases h1 : e₁ x = k
        · rw [ite_eq_left h1, hB x hx (d - k) hdk]
          exact Finset.sum_congr rfl fun y _ ↦ by by_cases h2 : P x y ∧ e₂ y = d - k <;> simp [h1, h2]
        · rw [ite_eq_right h1, zero_mul]
          exact (Finset.sum_eq_zero fun y _ ↦ by simp [h1]).symm
    _ = ∑ x ∈ s₁, ∑ y ∈ s₂, ∑ k ∈ Finset.Icc (0 : ℤ) d,
          if e₁ x = k ∧ P x y ∧ e₂ y = d - k then w x y else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hcond : P x y ∧ e₁ x + e₂ y = d
        · rw [ite_eq_left hcond, Finset.sum_eq_single (e₁ x)]
          · rw [ite_eq_left ⟨rfl, hcond.1, by omega⟩]
          · intro k _ hne; rw [ite_eq_right (fun h ↦ hne h.1.symm)]
          · intro hnm; exact (hnm (by simp only [Finset.mem_Icc]; have := he₁ x; have := he₂ y; omega)).elim
        · rw [ite_eq_right hcond]
          exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun ⟨h1, h2, h3⟩ ↦ hcond ⟨h2, by omega⟩

private lemma coeff_mul_eq_double_sum {A B : LSQ} {d : ℤ} {s₁ s₂ : Finset ℤ}
    {e₁ e₂ : ℤ → ℤ} {w₁ w₂ : ℤ → ℚ}
    (hAl : ∀ e < 0, A.coeff e = 0) (hBl : ∀ e < 0, B.coeff e = 0)
    (he₁ : ∀ x, 0 ≤ e₁ x) (he₂ : ∀ y, 0 ≤ e₂ y)
    (hA : ∀ k ∈ Finset.Icc (0 : ℤ) d, A.coeff k = ∑ x ∈ s₁, if e₁ x = k then w₁ x else 0)
    (hB : ∀ b ∈ Finset.Icc (0 : ℤ) d, B.coeff b = ∑ y ∈ s₂, if e₂ y = b then w₂ y else 0) :
    (A * B).coeff d = ∑ x ∈ s₁, ∑ y ∈ s₂, if e₁ x + e₂ y = d then w₁ x * w₂ y else 0 := by
  have h := coeff_mul_eq_double_sum_cond (P := fun _ _ ↦ True) (w := fun x y ↦ w₁ x * w₂ y)
    hAl hBl he₁ he₂ hA (fun x _ b hb ↦ by
      rw [hB b hb, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : e₂ y = b <;> simp [h])
  simpa only [true_and] using h

end Helpers

/-! ### Section 1: Elementary `(m, n) ↔ (a, b)` Proof of `∑ (6u + 1) q^{u(3u+1)/2} = (q; q)_∞ φ(-q)²` -/

section QuintupleDeriv

lemma isSummableLS_six_u_plus_one :
    IsSummableLS (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) := by
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear_jExp' (Q := 3) (by omega) 2
  refine ⟨⟨B, fun u d hd ↦ ?_⟩, fun d ↦ ⟨d.natAbs + C + 1, fun u hu ↦ ?_⟩⟩
  · rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := (hBC u).1; omega), mul_zero]
  · rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := (hBC u).2 d (by omega); omega), mul_zero]

/-- `∑_{u ∈ ℤ} (6u + 1) q^{u(3u+1)/2} = (q; q)_∞ φ(-q)²` in `LSQ`,
proved by the elementary mod-3 bijection `(m, n) = (b + 2a + r, b - a)` on `m(m-1)/2 + n²`. -/
theorem lsSum_six_u_plus_one_eq :
    lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one =
      toLSQ (eulerProd ℤ) * toLSQ (negSubst ℤ (ramanujanPhi ℤ)) ^ 2 := by
  have hprod : eulerProdPow ℤ 2 * (eulerProd ℤ * negSubst ℤ (ramanujanPhi ℤ) ^ 2) =
      eulerProd ℤ ^ 3 * negSubst ℤ (ramanujanPhi ℤ) := by
    have hphi := negSubst_ramanujanPhi_eq_prod ℤ
    have hspl : eulerProd ℤ = qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 2 :=
      eulerProd_split_even_odd ℤ
    calc eulerProdPow ℤ 2 * (eulerProd ℤ * negSubst ℤ (ramanujanPhi ℤ) ^ 2)
        = (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 2) *
            eulerProd ℤ ^ 2 * negSubst ℤ (ramanujanPhi ℤ) := by rw [hphi]; ring
      _ = eulerProd ℤ ^ 3 * negSubst ℤ (ramanujanPhi ℤ) := by rw [← hspl]; ring
  have hcube1 : jThetaDeriv 1 0 1 (by omega) = -(toLSQ (eulerProd ℤ)) ^ 3 := by
    have hc := eulerProdPow_cube_eq_jacobiCube (Q := 1) (by omega)
    simp only [show (1 : ℤ).toNat = 1 by decide, eulerProdPow_one] at hc
    rw [hc]
    have hsub : jThetaDeriv 1 0 1 (by omega) +
        lsSum (fun u : ℤ ↦ zSignPow (-1) u * zC (1 - u) * qPow (jExp 1 0 u))
          (isSummableLS_jacobiCube 1 (by omega)) = 0 := by
      rw [← jTheta_zero_one (by omega : (0 : ℤ) < 1)]; unfold jThetaDeriv jTheta; rw [← lsSum_add]
      exact lsSum_congr _ _ fun u ↦ by rw [sub_eq_add_neg, zC_add, zC_neg, zC_one]; ring
    linear_combination hsub
  have hphi_j : jTheta 1 1 2 (by omega) = toLSQ (negSubst ℤ (ramanujanPhi ℤ)) := by
    have h := jTheta_phi_neg (k := 1) (by decide)
    rw [show (negSubst ℤ (ramanujanPhi ℤ)).expand 1 (by omega) = negSubst ℤ (ramanujanPhi ℤ) by ext n; simp] at h
    simpa only [Nat.cast_one, mul_one] using h
  have heul2_j : jTheta 1 2 6 (by omega) = toLSQ (eulerProdPow ℤ 2) := by
    have h := jTheta_euler (k := 2) (by decide)
    simpa only [Nat.cast_ofNat, show (3 : ℤ) * 2 = 6 by norm_num] using h
  have hmain : -(toLSQ (eulerProdPow ℤ 2) *
      lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one) =
      jThetaDeriv 1 0 1 (by omega) * jTheta 1 1 2 (by omega) := by
    ext d
    have hj1_nn : ∀ m : ℤ, 0 ≤ jExp 1 0 m := fun m ↦ by
      simpa only [add_zero] using jExp_add_nonneg (Q := 1) (a := 0) (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) m
    have hj2_nn : ∀ n : ℤ, 0 ≤ jExp 2 1 n := fun n ↦ by
      simpa only [add_zero] using jExp_add_nonneg (Q := 2) (a := 1) (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) n
    have hj32_nn : ∀ u : ℤ, 0 ≤ jExp 3 2 u := fun u ↦ by
      simpa only [add_zero] using jExp_add_nonneg (Q := 3) (a := 2) (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) u
    have hj62_nn : ∀ a : ℤ, 0 ≤ jExp 6 2 a := fun a ↦ by
      simpa only [add_zero] using jExp_add_nonneg (Q := 6) (a := 2) (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a
    have hlow_j62 : ∀ e < 0, (jTheta 1 2 6 (by omega)).coeff e = 0 := fun e he ↦
      coeff_jTheta_zero_of_lt (by omega) fun a ↦ by have := hj62_nn a; omega
    have hlow_s6 : ∀ e < 0, (lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u))
        isSummableLS_six_u_plus_one).coeff e = 0 := fun e he ↦
      coeff_lsSum_zero_of_forall isSummableLS_six_u_plus_one fun u ↦ by
        rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := hj32_nn u; omega), mul_zero]
    have hlow_jd1 : ∀ e < 0, (jThetaDeriv 1 0 1 (by omega)).coeff e = 0 := fun e he ↦
      coeff_jThetaDeriv_zero_of_lt (by omega) fun m ↦ by have := hj1_nn m; omega
    have hlow_j21 : ∀ e < 0, (jTheta 1 1 2 (by omega)).coeff e = 0 := fun e he ↦
      coeff_jTheta_zero_of_lt (by omega) fun n ↦ by have := hj2_nn n; omega
    by_cases hd0 : d < 0
    · rw [HahnSeries.coeff_neg, ← heul2_j,
        coeff_mul_eq_sum_Icc (jTheta 1 2 6 (by omega)) _ hlow_j62 hlow_s6,
        coeff_mul_eq_sum_Icc (jThetaDeriv 1 0 1 (by omega)) (jTheta 1 1 2 (by omega)) hlow_jd1 hlow_j21]
      simp [Finset.Icc_eq_empty (by omega : ¬ (0 ≤ d))]
    · push Not at hd0
      set R : ℕ := 2 * d.natAbs + 10
      set M : ℕ := 4 * R + 10
      have hbig_m : ∀ m : ℤ, (R : ℤ) < m.natAbs → d < jExp 1 0 m := fun m hm ↦ by
        simpa only [add_zero] using jExp_add_gt_of_natAbs (Q := 1) (a := 0) (c := 0) (by omega) (by omega) (by omega) (by omega) hd0 (by omega) hm
      have hbig_n : ∀ n : ℤ, (R : ℤ) < n.natAbs → d < jExp 2 1 n := fun n hn ↦ by
        simpa only [add_zero] using jExp_add_gt_of_natAbs (Q := 2) (a := 1) (c := 0) (by omega) (by omega) (by omega) (by omega) hd0 (by omega) hn
      have hbig_u : ∀ u : ℤ, (R : ℤ) < u.natAbs → d < jExp 3 2 u := fun u hu ↦ by
        simpa only [add_zero] using jExp_add_gt_of_natAbs (Q := 3) (a := 2) (c := 0) (by omega) (by omega) (by omega) (by omega) hd0 (by omega) hu
      have hbig_a : ∀ a : ℤ, (R : ℤ) < a.natAbs → d < jExp 6 2 a := fun a ha ↦ by
        simpa only [add_zero] using jExp_add_gt_of_natAbs (Q := 6) (a := 2) (c := 0) (by omega) (by omega) (by omega) (by omega) hd0 (by omega) ha
      let fMN : ℤ × ℤ → ℚ := fun p ↦
        if jExp 1 0 p.1 + jExp 2 1 p.2 = d then
          ((p.1 + 2 * p.2 : ℤ) : ℚ) * (if (p.1 + p.2) % 2 = 0 then (1 : ℚ) else -1)
        else 0
      have hRHS_mn : (jThetaDeriv 1 0 1 (by omega) * jTheta 1 1 2 (by omega)).coeff d =
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fMN (m, n) := by
        have hsum_m := coeff_mul_eq_double_sum (d := d) hlow_jd1 hlow_j21 hj1_nn hj2_nn
          (fun k hk ↦ coeff_jThetaDeriv_one_eq_sum (M := M) (by omega) fun m hm ↦ by
            simp only [Finset.mem_Icc] at hk; have := hbig_m m (by omega); omega)
          (fun b hb ↦ coeff_jTheta_one_eq_sum (M := M) (by omega) fun n hn ↦ by
            simp only [Finset.mem_Icc] at hb; have := hbig_n n (by omega); omega)
        have hzero_n : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (if jExp 1 0 m + jExp 2 1 n = d then
              (2 * (n : ℚ)) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          have hneg : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              (if jExp 1 0 m + jExp 2 1 n = d then
                (2 * (n : ℚ)) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1) else 0) =
              -(∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                if jExp 1 0 m + jExp 2 1 n = d then
                  (2 * (n : ℚ)) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1) else 0) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_nbij (fun n ↦ -n)
              (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
              (fun _ _ _ _ h ↦ by dsimp at h; omega)
              (fun n hn ↦ ⟨-n, by simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢; omega, neg_neg n⟩)
              fun n _ ↦ ?_
            have he : jExp 2 1 (-n) = jExp 2 1 n := by
              unfold jExp; have := two_mul_div_two_mul_pred n; have := two_mul_div_two_mul_pred (-n); linarith
            have hp : (m + -n) % 2 = (m + n) % 2 := by
              rw [show m + n = (m + -n) + 2 * n by ring, Int.add_mul_emod_self_left]
            rw [he, hp]; push_cast; split_ifs <;> ring
          linarith
        rw [hsum_m]
        have hadd : (∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            if jExp 1 0 x + jExp 2 1 y = d then ((x : ℚ) * if x % 2 = 0 then (1 : ℚ) else -1) * (if y % 2 = 0 then (1 : ℚ) else -1) else 0) +
            (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              if jExp 1 0 m + jExp 2 1 n = d then (2 * (n : ℚ)) * (if (m + n) % 2 = 0 then (1 : ℚ) else -1) else 0) =
            ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fMN (m, n) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp only [fMN]
          by_cases hEq : jExp 1 0 m + jExp 2 1 n = d
          · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq]
            rcases Int.emod_two_eq_zero_or_one m with h1 | h1 <;>
              rcases Int.emod_two_eq_zero_or_one n with h2 | h2 <;>
              simp [h1, h2, Int.add_emod, add_comm]
          · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq, add_zero]
        rw [hzero_n, add_zero] at hadd; exact hadd
      have hLHS_au : (-(toLSQ (eulerProdPow ℤ 2) *
          lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one)).coeff d =
          ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if jExp 6 2 a + jExp 3 2 u = d then
              -((6 * (u : ℚ) + 1) * (if a % 2 = 0 then (1 : ℚ) else -1)) else 0 := by
        rw [HahnSeries.coeff_neg, ← heul2_j,
          coeff_mul_eq_double_sum (w₂ := fun u ↦ (6 * (u : ℚ) + 1)) hlow_j62 hlow_s6 hj62_nn hj32_nn
            (fun k hk ↦ coeff_jTheta_one_eq_sum (M := R) (by omega) fun a ha ↦ by
              simp only [Finset.mem_Icc] at hk; have := hbig_a a (by omega); omega)
            (fun b hb ↦ by
              simp only [Finset.mem_Icc] at hb
              rw [coeff_lsSum_eq_Icc isSummableLS_six_u_plus_one (M := R) (fun u hu ↦ by
                rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := hbig_u u (by omega); omega), mul_zero])]
              exact Finset.sum_congr rfl fun u _ ↦ by
                rw [coeff_zC_mul, coeff_qPow]; by_cases h : jExp 3 2 u = b <;> simp [h]),
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by
            by_cases hEq : jExp 6 2 a + jExp 3 2 u = d
            · rw [ite_eq_left hEq, ite_eq_left hEq]; ring
            · rw [ite_eq_right hEq, ite_eq_right hEq, neg_zero]
      rw [hLHS_au, hRHS_mn]
      have hexp0 : ∀ a u : ℤ, jExp 1 0 (-u + 2 * a) + jExp 2 1 (-u - a) = jExp 6 2 a + jExp 3 2 u := fun a u ↦ by
        unfold jExp; have := two_mul_div_two_mul_pred (-u + 2 * a); have := two_mul_div_two_mul_pred (-u - a)
        have := two_mul_div_two_mul_pred a; have := two_mul_div_two_mul_pred u; nlinarith
      have hexp1 : ∀ a u : ℤ, jExp 1 0 (u - 2 * a + 1) + jExp 2 1 (u + a) = jExp 6 2 a + jExp 3 2 u := fun a u ↦ by
        unfold jExp; have := two_mul_div_two_mul_pred (u - 2 * a + 1); have := two_mul_div_two_mul_pred (u + a)
        have := two_mul_div_two_mul_pred a; have := two_mul_div_two_mul_pred u; nlinarith
      set S := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
      have hsplit3 : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fMN (m, n) =
          (∑ p ∈ S.filter (fun p ↦ (p.1 - p.2) % 3 = 0), fMN p) +
          (∑ p ∈ S.filter (fun p ↦ (p.1 - p.2) % 3 = 1), fMN p) +
          (∑ p ∈ S.filter (fun p ↦ (p.1 - p.2) % 3 = 2), fMN p) := by
        rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not S (fun p ↦ (p.1 - p.2) % 3 = 2),
          ← Finset.sum_filter_add_sum_filter_not (S.filter (fun p ↦ ¬ (p.1 - p.2) % 3 = 2)) (fun p ↦ (p.1 - p.2) % 3 = 0),
          show (S.filter (fun p ↦ ¬ (p.1 - p.2) % 3 = 2)).filter (fun p ↦ (p.1 - p.2) % 3 = 0) =
              S.filter (fun p ↦ (p.1 - p.2) % 3 = 0) by
            ext p; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩,
          show (S.filter (fun p ↦ ¬ (p.1 - p.2) % 3 = 2)).filter (fun p ↦ ¬ (p.1 - p.2) % 3 = 0) =
              S.filter (fun p ↦ (p.1 - p.2) % 3 = 1) by
            ext p; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨h.1.1, by omega⟩, fun h ↦ ⟨⟨h.1, by omega⟩, by omega⟩⟩]
        ring
      have hC0 : ∑ p ∈ S.filter (fun p ↦ (p.1 - p.2) % 3 = 0), fMN p =
          ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if jExp 6 2 a + jExp 3 2 u = d then -(3 * (u : ℚ)) * (if a % 2 = 0 then (1 : ℚ) else -1) else 0 := by
        rw [← Finset.sum_product']; symm
        refine Finset.sum_bij_ne_zero (fun q _ _ ↦ (-q.2 + 2 * q.1, -q.2 - q.1))
          (fun q hq _ ↦ by simp only [S, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at hq ⊢; exact ⟨⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega))
          (fun p hp hne ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
            dsimp only [fMN] at hne
            by_cases hEq : jExp 1 0 p.1 + jExp 2 1 p.2 = d
            · set a : ℤ := (p.1 - p.2) / 3; set u : ℤ := -(p.1 + 2 * p.2) / 3
              have hp1 : p.1 = -u + 2 * a := by omega
              have hp2 : p.2 = -u - a := by omega
              have hEq' : jExp 6 2 a + jExp 3 2 u = d := by rw [← hexp0 a u, ← hp1, ← hp2]; exact hEq
              have ha_le : a.natAbs ≤ R := by by_contra hgt; have := hbig_a a (by omega); have := hj32_nn u; omega
              have hu_le : u.natAbs ≤ R := by by_contra hgt; have := hbig_u u (by omega); have := hj62_nn a; omega
              refine ⟨(a, u), by simp only [Finset.mem_product, Finset.mem_Icc]; omega, ?_, Prod.ext hp1.symm hp2.symm⟩
              rw [ite_eq_left hEq']; rw [ite_eq_left hEq] at hne
              rw [show (p.1 + 2 * p.2 : ℤ) = -3 * u by omega,
                show (p.1 + p.2) % 2 = a % 2 by rw [show p.1 + p.2 = a + 2 * (-u) by omega, Int.add_mul_emod_self_left]] at hne
              push_cast at hne ⊢; exact fun h0 ↦ hne (by linear_combination h0)
            · rw [ite_eq_right hEq] at hne; exact (hne rfl).elim)
          fun q _ _ ↦ by
            dsimp only [fMN]; rw [hexp0 q.1 q.2,
              show (-q.2 + 2 * q.1 + 2 * (-q.2 - q.1) : ℤ) = -3 * q.2 by ring,
              show (-q.2 + 2 * q.1 + (-q.2 - q.1)) % 2 = q.1 % 2 by
                rw [show -q.2 + 2 * q.1 + (-q.2 - q.1) = q.1 + 2 * (-q.2) by ring, Int.add_mul_emod_self_left]]
            by_cases hEq : jExp 6 2 q.1 + jExp 3 2 q.2 = d
            · rw [ite_eq_left hEq, ite_eq_left hEq]; push_cast; ring
            · rw [ite_eq_right hEq, ite_eq_right hEq]
      have hC1 : ∑ p ∈ S.filter (fun p ↦ (p.1 - p.2) % 3 = 1), fMN p =
          ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ u ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if jExp 6 2 a + jExp 3 2 u = d then -(3 * (u : ℚ) + 1) * (if a % 2 = 0 then (1 : ℚ) else -1) else 0 := by
        rw [← Finset.sum_product']; symm
        refine Finset.sum_bij_ne_zero (fun q _ _ ↦ (q.2 - 2 * q.1 + 1, q.2 + q.1))
          (fun q hq _ ↦ by simp only [S, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at hq ⊢; exact ⟨⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega))
          (fun p hp hne ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
            dsimp only [fMN] at hne
            by_cases hEq : jExp 1 0 p.1 + jExp 2 1 p.2 = d
            · set a : ℤ := (1 - (p.1 - p.2)) / 3; set u : ℤ := (p.1 + 2 * p.2 - 1) / 3
              have hp1 : p.1 = u - 2 * a + 1 := by omega
              have hp2 : p.2 = u + a := by omega
              have hEq' : jExp 6 2 a + jExp 3 2 u = d := by rw [← hexp1 a u, ← hp1, ← hp2]; exact hEq
              have ha_le : a.natAbs ≤ R := by by_contra hgt; have := hbig_a a (by omega); have := hj32_nn u; omega
              have hu_le : u.natAbs ≤ R := by by_contra hgt; have := hbig_u u (by omega); have := hj62_nn a; omega
              refine ⟨(a, u), by simp only [Finset.mem_product, Finset.mem_Icc]; omega, ?_, Prod.ext hp1.symm hp2.symm⟩
              rw [ite_eq_left hEq']; rw [ite_eq_left hEq] at hne
              have h2 : (if (p.1 + p.2) % 2 = 0 then (1 : ℚ) else -1) = -(if a % 2 = 0 then (1 : ℚ) else -1) := by
                rw [show p.1 + p.2 = -a + 1 + 2 * u by omega]
                rcases Int.emod_two_eq_zero_or_one a with ha | ha <;> simp [ha, Int.add_emod]
              rw [show (p.1 + 2 * p.2 : ℤ) = 3 * u + 1 by omega, h2] at hne
              push_cast at hne ⊢; exact fun h0 ↦ hne (by linear_combination h0)
            · rw [ite_eq_right hEq] at hne; exact (hne rfl).elim)
          fun q _ _ ↦ by
            dsimp only [fMN]; rw [hexp1 q.1 q.2, show (q.2 - 2 * q.1 + 1 + 2 * (q.2 + q.1) : ℤ) = 3 * q.2 + 1 by ring]
            have h2 : (if (q.2 - 2 * q.1 + 1 + (q.2 + q.1)) % 2 = 0 then (1 : ℚ) else -1) =
                -(if q.1 % 2 = 0 then (1 : ℚ) else -1) := by
              rw [show q.2 - 2 * q.1 + 1 + (q.2 + q.1) = -q.1 + 1 + 2 * q.2 by ring]
              rcases Int.emod_two_eq_zero_or_one q.1 with ha | ha <;> simp [ha, Int.add_emod]
            rw [h2]
            by_cases hEq : jExp 6 2 q.1 + jExp 3 2 q.2 = d
            · rw [ite_eq_left hEq, ite_eq_left hEq]; push_cast; ring
            · rw [ite_eq_right hEq, ite_eq_right hEq]
      have hC2 : ∑ p ∈ S.filter (fun p ↦ (p.1 - p.2) % 3 = 2), fMN p = 0 := by
        set S2 := S.filter (fun p ↦ (p.1 - p.2) % 3 = 2)
        let inv2 : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((-p.1 + 4 * p.2 + 2) / 3, (2 * p.1 + p.2 - 1) / 3)
        have hinv_prop : ∀ p : ℤ × ℤ, (p.1 - p.2) % 3 = 2 → fMN (inv2 p) = -fMN p ∧ inv2 (inv2 p) = p := fun p hp2 ↦ by
          set q := inv2 p
          have hq1 : 3 * q.1 = -p.1 + 4 * p.2 + 2 := by dsimp only [q, inv2]; omega
          have hq2 : 3 * q.2 = 2 * p.1 + p.2 - 1 := by dsimp only [q, inv2]; omega
          have hq_exp : jExp 1 0 q.1 + jExp 2 1 q.2 = jExp 1 0 p.1 + jExp 2 1 p.2 := by
            have h18 : 18 * (jExp 1 0 q.1 + jExp 2 1 q.2) = 18 * (jExp 1 0 p.1 + jExp 2 1 p.2) := by
              unfold jExp
              have e1 := two_mul_div_two_mul_pred q.1; have e2 := two_mul_div_two_mul_pred q.2
              have e3 := two_mul_div_two_mul_pred p.1; have e4 := two_mul_div_two_mul_pred p.2
              linear_combination 9 * e1 + 18 * e2 - 9 * e3 - 18 * e4 +
                (3 * q.1 - p.1 + 4 * p.2 - 1) * hq1 + 2 * (3 * q.2 + 2 * p.1 + p.2 - 1) * hq2
            linarith
          have hq_par : (if (q.1 + q.2) % 2 = 0 then (1 : ℚ) else -1) = -(if (p.1 + p.2) % 2 = 0 then (1 : ℚ) else -1) := by
            have h3 : 3 * (q.1 + q.2) = p.1 + 5 * p.2 + 1 := by omega
            rcases Int.emod_two_eq_zero_or_one (q.1 + q.2) with h1 | h1 <;>
              rcases Int.emod_two_eq_zero_or_one (p.1 + p.2) with h2 | h2 <;> (try omega) <;> simp [h1, h2]
          refine ⟨?_, Prod.ext (by dsimp only [inv2]; omega) (by dsimp only [inv2]; omega)⟩
          dsimp only [fMN]; rw [hq_exp, show q.1 + 2 * q.2 = p.1 + 2 * p.2 by omega, hq_par]
          by_cases hEq : jExp 1 0 p.1 + jExp 2 1 p.2 = d
          · rw [ite_eq_left hEq, ite_eq_left hEq]; ring
          · rw [ite_eq_right hEq, ite_eq_right hEq, neg_zero]
        have hinv_mem : ∀ p ∈ S2, fMN p ≠ 0 → inv2 p ∈ S2 := fun p hp hne ↦ by
          simp only [S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
          by_cases hEq : jExp 1 0 p.1 + jExp 2 1 p.2 = d
          · have hm_le : p.1.natAbs ≤ R := by by_contra hgt; have := hbig_m p.1 (by omega); have := hj2_nn p.2; omega
            have hn_le : p.2.natAbs ≤ R := by by_contra hgt; have := hbig_n p.2 (by omega); have := hj1_nn p.1; omega
            dsimp only [inv2]; exact ⟨⟨by omega, by omega⟩, by omega⟩
          · dsimp only [fMN] at hne; rw [ite_eq_right hEq] at hne; exact (hne rfl).elim
        have hinv_eq : ∑ p ∈ S2, fMN p = -(∑ p ∈ S2, fMN p) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij_ne_zero (fun p _ _ ↦ inv2 p)
            (fun p hp hne ↦ hinv_mem p hp hne)
            (fun p₁ hp₁ _ p₂ hp₂ _ h ↦ by
              simp only [S2, Finset.mem_filter] at hp₁ hp₂
              rw [← (hinv_prop p₁ hp₁.2).2, ← (hinv_prop p₂ hp₂.2).2, h])
            (fun p hp hne ↦ by
              have hq := hinv_mem p hp (by intro h0; exact hne (by rw [h0, neg_zero]))
              simp only [S2, Finset.mem_filter] at hp
              obtain ⟨hf, hi⟩ := hinv_prop p hp.2
              exact ⟨inv2 p, hq, fun h0 ↦ hne (by rw [hf] at h0; exact h0), hi⟩)
            fun p hp _ ↦ by
              simp only [S2, Finset.mem_filter] at hp
              exact ((hinv_prop p hp.2).1).symm ▸ (neg_neg (fMN p)).symm
        linarith
      symm
      rw [hsplit3, hC0, hC1, hC2, add_zero, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by
          by_cases hEq : jExp 6 2 a + jExp 3 2 u = d
          · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq]; ring
          · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq, add_zero]
  rw [hcube1, hphi_j] at hmain
  have hprod_lsq : toLSQ (eulerProdPow ℤ 2) *
      (toLSQ (eulerProd ℤ) * toLSQ (negSubst ℤ (ramanujanPhi ℤ)) ^ 2) =
      toLSQ (eulerProd ℤ) ^ 3 * toLSQ (negSubst ℤ (ramanujanPhi ℤ)) := by
    simpa only [map_mul, map_pow] using congrArg toLSQ hprod
  have hne : toLSQ (eulerProdPow ℤ 2) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : LSQ ↦ x.coeff 0) h0
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, coeff_toLSQ_ofNat, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_eulerProdPow ℤ (by decide : (2 : ℕ) ≠ 0), Int.cast_one, HahnSeries.coeff_zero] at hc
    norm_num at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hmain - hprod_lsq)).resolve_left hne)

end QuintupleDeriv

/-! ### Section 2: Unified `(k, m) ↔ (U, V)` Bijection for `e₀ e₁`, `W`, and `3 S + 4 e₀ e₁` -/

section BasisIdentities

/-- Unified bilinear identity for `e₀ = j(-q⁵; q⁶)` and `e₁ = q² j(-q⁸; q⁶)` via
`(U, V) = (k + m + 1, k - m)` (`U + V = 2k + 1` odd, `(3k² + 2k) + (3m² + 5m + 2) = jExp 3 2 U + jExp 3 0 V`):
- `e₀ * e₁ = ψ(q³) * f(q, q²)`,
- `W = e₀' e₁ - e₀ e₁' = (q; q)_∞ * (q³; q³)³_∞`,
- `3 S + 4 e₀ e₁ = ψ(q³) * ∑_{U ∈ ℤ} (6U + 1) q^{jExp 3 2 U}`. -/
lemma basis_bijection_triple :
    let e₀ := jTheta (-1) 5 6 (by omega)
    let e₁ := qPow 2 * jTheta (-1) 8 6 (by omega)
    let e₀' := 2 * jThetaDeriv (-1) 5 6 (by omega)
    let e₁' := qPow 2 * (jTheta (-1) 8 6 (by omega) + 2 * jThetaDeriv (-1) 8 6 (by omega))
    e₀ * e₁ = toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) * toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) ∧
    e₀' * e₁ - e₀ * e₁' = toLSQ (eulerProd ℤ) * (toLSQ (eulerProdPow ℤ 3)) ^ 3 ∧
    3 * (e₀' * e₁ + e₀ * e₁') + 4 * (e₀ * e₁) =
      toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)) *
        lsSum (fun u : ℤ ↦ zC (6 * u + 1) * qPow (jExp 3 2 u)) isSummableLS_six_u_plus_one := by
  have hexp_km : ∀ k m : ℤ, jExp 6 5 k + (jExp 6 8 m + 2) = jExp 3 2 (k + m + 1) + jExp 3 0 (k - m) := fun k m ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred k; have := two_mul_div_two_mul_pred m
    have := two_mul_div_two_mul_pred (k + m + 1); have := two_mul_div_two_mul_pred (k - m); nlinarith
  have hk_nn : ∀ k : ℤ, 0 ≤ jExp 6 5 k := fun k ↦ by
    simpa only [add_zero] using jExp_add_nonneg (Q := 6) (a := 5) (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) k
  have hm_nn : ∀ m : ℤ, 0 ≤ jExp 6 8 m + 2 :=
    jExp_add_nonneg (Q := 6) (a := 8) (c := 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hU_nn : ∀ U : ℤ, 0 ≤ jExp 3 2 U := fun U ↦ by
    simpa only [add_zero] using jExp_add_nonneg (Q := 3) (a := 2) (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) U
  have hV_nn : ∀ V : ℤ, 0 ≤ jExp 3 0 V := fun V ↦ by
    simpa only [add_zero] using jExp_add_nonneg (Q := 3) (a := 0) (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) V
  have hzC2 : (2 : LSQ) = zC 2 := by rw [show (2 : ℤ) = 1 + 1 by rfl, zC_add, zC_one]; ring
  have hzC3 : (3 : LSQ) = zC 3 := by rw [show (3 : ℤ) = 2 + 1 by rfl, zC_add, ← hzC2, zC_one]; ring
  have hzC4 : (4 : LSQ) = zC 4 := by rw [show (4 : ℤ) = 3 + 1 by rfl, zC_add, ← hzC3, zC_one]; ring
  have hbig_U_gen : ∀ (d : ℤ), 0 ≤ d → ∀ U : ℤ, ((2 * d.natAbs + 10 : ℕ) : ℤ) < U.natAbs → d < jExp 3 2 U :=
    fun d hd0 U hU ↦ by
      simpa only [add_zero] using jExp_add_gt_of_natAbs (Q := 3) (a := 2) (c := 0) (by omega) (by omega) (by omega) (by omega) hd0 (by omega) hU
  have hbig_V_gen : ∀ (d : ℤ), 0 ≤ d → ∀ V : ℤ, ((2 * d.natAbs + 10 : ℕ) : ℤ) < V.natAbs → d < jExp 3 0 V :=
    fun d hd0 V hV ↦ by
      simpa only [add_zero] using jExp_add_gt_of_natAbs (Q := 3) (a := 0) (c := 0) (by omega) (by omega) (by omega) (by omega) hd0 (by omega) hV
  have hmaster : ∀ (c₁ c₂ c₃ : ℤ) (d : ℤ),
      (zC c₁ * (jTheta (-1) 5 6 (by omega) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
       zC c₂ * ((2 * jThetaDeriv (-1) 5 6 (by omega)) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
       zC c₃ * (jTheta (-1) 5 6 (by omega) * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
         2 * jThetaDeriv (-1) 8 6 (by omega))))).coeff d =
      if d < 0 then 0 else
        let R : ℕ := 2 * d.natAbs + 10
        ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then
            ((c₁ + c₂ * (U + V - 1) + c₃ * (U - V) : ℤ) : ℚ) else 0 := by
    intro c₁ c₂ c₃ d
    set e₀ := jTheta (-1) 5 6 (by omega)
    set e₁ := qPow 2 * jTheta (-1) 8 6 (by omega)
    set e₀' := 2 * jThetaDeriv (-1) 5 6 (by omega)
    set e₁' := qPow 2 * (jTheta (-1) 8 6 (by omega) + 2 * jThetaDeriv (-1) 8 6 (by omega))
    have he₀_low : ∀ e < 0, e₀.coeff e = 0 := fun e he ↦ coeff_jTheta_zero_of_lt (by omega) fun k ↦ by have := hk_nn k; omega
    have he₀'_low : ∀ e < 0, e₀'.coeff e = 0 := fun e he ↦ by
      dsimp only [e₀']; rw [hzC2, coeff_zC_mul, coeff_jThetaDeriv_zero_of_lt (by omega) fun k ↦ by have := hk_nn k; omega, mul_zero]
    have he₁_low : ∀ e < 0, e₁.coeff e = 0 := fun e he ↦ by
      dsimp only [e₁]; rw [coeff_qPow_mul, coeff_jTheta_zero_of_lt (by omega) fun m ↦ by have := hm_nn m; omega]
    have he₁'_low : ∀ e < 0, e₁'.coeff e = 0 := fun e he ↦ by
      dsimp only [e₁']
      rw [coeff_qPow_mul, HahnSeries.coeff_add, hzC2, coeff_zC_mul,
        coeff_jTheta_zero_of_lt (by omega) (fun m ↦ by have := hm_nn m; omega),
        coeff_jThetaDeriv_zero_of_lt (by omega) (fun m ↦ by have := hm_nn m; omega), mul_zero, add_zero]
    by_cases hd0 : d < 0
    · rw [ite_eq_left hd0, HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_zC_mul, coeff_zC_mul, coeff_zC_mul,
        coeff_mul_eq_sum_Icc e₀ e₁ he₀_low he₁_low, coeff_mul_eq_sum_Icc e₀' e₁ he₀'_low he₁_low,
        coeff_mul_eq_sum_Icc e₀ e₁' he₀_low he₁'_low]
      simp [Finset.Icc_eq_empty (by omega : ¬ (0 ≤ d))]
    · rw [ite_eq_right hd0]; push Not at hd0
      set R : ℕ := 2 * d.natAbs + 10
      have hbig_k : ∀ k : ℤ, (R : ℤ) < k.natAbs → d < jExp 6 5 k := fun k hk ↦ by
        simpa only [add_zero] using jExp_add_gt_of_natAbs (Q := 6) (a := 5) (c := 0) (by omega) (by omega) (by omega) (by omega) hd0 (by omega) hk
      have hbig_m : ∀ m : ℤ, (R : ℤ) < m.natAbs → d < jExp 6 8 m + 2 := fun m hm ↦
        jExp_add_gt_of_natAbs (Q := 6) (a := 8) (c := 2) (by omega) (by omega) (by omega) (by omega) hd0 (by omega) hm
      have he₀_c : ∀ a ∈ Finset.Icc (0 : ℤ) d,
          e₀.coeff a = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 5 k = a then (1 : ℚ) else 0 := fun a ha ↦
        coeff_jTheta_neg_one_eq_sum (by omega) fun k hk ↦ by simp only [Finset.mem_Icc] at ha; have := hbig_k k hk; omega
      have he₀'_c : ∀ a ∈ Finset.Icc (0 : ℤ) d,
          e₀'.coeff a = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 5 k = a then ((2 * k : ℤ) : ℚ) else 0 := fun a ha ↦ by
        dsimp only [e₀']
        rw [hzC2, coeff_zC_mul, coeff_jThetaDeriv_neg_one_eq_sum (by omega) fun k hk ↦ by
          simp only [Finset.mem_Icc] at ha; have := hbig_k k hk; omega, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : jExp 6 5 k = a <;> simp [h]
      have he₁_c : ∀ b ∈ Finset.Icc (0 : ℤ) d,
          e₁.coeff b = ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 8 m + 2 = b then (1 : ℚ) else 0 := fun b hb ↦ by
        dsimp only [e₁]
        rw [coeff_qPow_mul, coeff_jTheta_neg_one_eq_sum (by omega) fun m hm ↦ by
          simp only [Finset.mem_Icc] at hb; have := hbig_m m hm; omega]
        exact Finset.sum_congr rfl fun m _ ↦ by
          have hiff : jExp 6 8 m = b - 2 ↔ jExp 6 8 m + 2 = b := by omega
          by_cases h : jExp 6 8 m + 2 = b <;> simp [hiff, h]
      have he₁'_c : ∀ b ∈ Finset.Icc (0 : ℤ) d,
          e₁'.coeff b = ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 8 m + 2 = b then ((2 * m + 1 : ℤ) : ℚ) else 0 := fun b hb ↦ by
        have h1 : (jTheta (-1) 8 6 (by omega)).coeff (b - 2) =
            ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 6 8 m + 2 = b then (1 : ℚ) else 0 := by
          simpa only [e₁, coeff_qPow_mul] using he₁_c b hb
        dsimp only [e₁']
        rw [coeff_qPow_mul, HahnSeries.coeff_add, hzC2, coeff_zC_mul, h1,
          coeff_jThetaDeriv_neg_one_eq_sum (by omega) fun m hm ↦ by
            simp only [Finset.mem_Icc] at hb; have := hbig_m m hm; omega,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by
          have hiff : jExp 6 8 m = b - 2 ↔ jExp 6 8 m + 2 = b := by omega
          by_cases h : jExp 6 8 m + 2 = b
          · simp only [hiff, h, ↓reduceIte]; push_cast; ring
          · simp [hiff, h]
      have hp1 := coeff_mul_eq_double_sum he₀_low he₁_low hk_nn hm_nn he₀_c he₁_c
      have hp2 := coeff_mul_eq_double_sum he₀'_low he₁_low hk_nn hm_nn he₀'_c he₁_c
      have hp3 := coeff_mul_eq_double_sum he₀_low he₁'_low hk_nn hm_nn he₀_c he₁'_c
      have hLHS_km : (zC c₁ * (e₀ * e₁) + zC c₂ * (e₀' * e₁) + zC c₃ * (e₀ * e₁')).coeff d =
          ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ m ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if jExp 6 5 k + (jExp 6 8 m + 2) = d then ((c₁ + c₂ * (2 * k) + c₃ * (2 * m + 1) : ℤ) : ℚ) else 0 := by
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_zC_mul, coeff_zC_mul, coeff_zC_mul, hp1, hp2, hp3,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by
            by_cases hEq : jExp 6 5 k + (jExp 6 8 m + 2) = d
            · simp only [hEq, ↓reduceIte]; push_cast; ring
            · simp [hEq]
      rw [hLHS_km, ← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.1 + p.2 + 1, p.1 - p.2))
        (fun p _ hne ↦ by
          by_cases hEq : jExp 6 5 p.1 + (jExp 6 8 p.2 + 2) = d
          · have hEq' : jExp 3 2 (p.1 + p.2 + 1) + jExp 3 0 (p.1 - p.2) = d := by rw [← hexp_km]; exact hEq
            have hU_le : (p.1 + p.2 + 1).natAbs ≤ R := by
              by_contra hgt; have := hbig_U_gen d hd0 (p.1 + p.2 + 1) (by omega); have := hV_nn (p.1 - p.2); omega
            have hV_le : (p.1 - p.2).natAbs ≤ R := by
              by_contra hgt; have := hbig_V_gen d hd0 (p.1 - p.2) (by omega); have := hU_nn (p.1 + p.2 + 1); omega
            simp only [Finset.mem_product, Finset.mem_Icc]; omega
          · rw [ite_eq_right hEq] at hne; exact (hne rfl).elim)
        (fun _ _ _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega))
        (fun q _ hne ↦ by
          by_cases hcond : (q.1 + q.2) % 2 ≠ 0 ∧ jExp 3 2 q.1 + jExp 3 0 q.2 = d
          · set k : ℤ := (q.1 + q.2 - 1) / 2; set m : ℤ := (q.1 - q.2 - 1) / 2
            have hq1 : k + m + 1 = q.1 := by omega
            have hq2 : k - m = q.2 := by omega
            have hEq : jExp 6 5 k + (jExp 6 8 m + 2) = d := by rw [hexp_km k m, hq1, hq2]; exact hcond.2
            have hk_le : k.natAbs ≤ R := by by_contra hgt; have := hbig_k k (by omega); have := hm_nn m; omega
            have hm_le : m.natAbs ≤ R := by by_contra hgt; have := hbig_m m (by omega); have := hk_nn k; omega
            refine ⟨(k, m), by simp only [Finset.mem_product, Finset.mem_Icc]; omega, ?_, Prod.ext hq1 hq2⟩
            rw [ite_eq_left hEq]; rw [ite_eq_left hcond] at hne
            rwa [show 2 * k = q.1 + q.2 - 1 by omega, show 2 * m + 1 = q.1 - q.2 by omega]
          · rw [ite_eq_right hcond] at hne; exact (hne rfl).elim)
        fun p _ _ ↦ by
          rw [hexp_km p.1 p.2, show (p.1 + p.2 + 1) + (p.1 - p.2) - 1 = 2 * p.1 by ring,
            show (p.1 + p.2 + 1) - (p.1 - p.2) = 2 * p.2 + 1 by ring]
          by_cases hEq : jExp 3 2 (p.1 + p.2 + 1) + jExp 3 0 (p.1 - p.2) = d
          · rw [ite_eq_left hEq, ite_eq_left ⟨by omega, hEq⟩]
          · rw [ite_eq_right hEq, ite_eq_right (fun h ↦ hEq h.2)]
  have hj30_symm : ∀ V : ℤ, jExp 3 0 (1 - V) = jExp 3 0 V := fun V ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred (1 - V); have := two_mul_div_two_mul_pred V
    have : (1 - V) * (1 - V - 1) = V * (V - 1) := by ring
    omega
  have hsum_one_sub : ∀ (R : ℕ) (b : ℤ) (hbig : ∀ V : ℤ, (R : ℤ) < V.natAbs → b < jExp 3 0 V)
      (f g : ℤ → ℚ) (hf : ∀ V, jExp 3 0 V ≠ b → f V = 0) (hg : ∀ V, jExp 3 0 V ≠ b → g V = 0)
      (hfg : ∀ V, f V = g (1 - V)),
      ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), f V = ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), g V := fun R b hbig f g hf hg hfg ↦
    Finset.sum_bij_ne_zero (fun V _ _ ↦ 1 - V)
      (fun V _ hne ↦ by
        have heq : jExp 3 0 V = b := by by_contra h; exact hne (hf V h)
        have hle : (1 - V).natAbs ≤ R := by by_contra hgt; have := hbig (1 - V) (by omega); rw [hj30_symm] at this; omega
        simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ _ _ h ↦ by omega)
      (fun V _ hne ↦ by
        have heq : jExp 3 0 V = b := by by_contra h; exact hne (hg V h)
        have hle : (1 - V).natAbs ≤ R := by by_contra hgt; have := hbig (1 - V) (by omega); rw [hj30_symm] at this; omega
        exact ⟨1 - V, by simp only [Finset.mem_Icc]; omega, by rw [hfg (1 - V), show 1 - (1 - V) = V by ring]; exact hne, by ring⟩)
      fun V _ _ ↦ hfg V
  have hpsi3_coeff : ∀ (d : ℤ), 0 ≤ d → ∀ (U b : ℤ), 0 ≤ b → b ≤ d →
      ∑ V ∈ Finset.Icc (-((2 * d.natAbs + 10 : ℕ) : ℤ)) ((2 * d.natAbs + 10 : ℕ) : ℤ),
        (if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then (1 : ℚ) else 0) =
      (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide))).coeff b := fun d hd0 U b hb0 hbd ↦ by
    set R : ℕ := 2 * d.natAbs + 10
    have hbig_V : ∀ V : ℤ, (R : ℤ) < V.natAbs → b < jExp 3 0 V := fun V hV ↦ lt_of_le_of_lt hbd (hbig_V_gen d hd0 V hV)
    have h2psi : 2 * (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide))).coeff b =
        ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if jExp 3 0 V = b then (1 : ℚ) else 0 := by
      have hc := congrArg (fun x : LSQ ↦ x.coeff b) (jTheta_psi (k := 3) (by decide)).symm
      rw [hzC2, coeff_zC_mul, show ((2 : ℤ) : ℚ) = (2 : ℚ) by norm_num] at hc
      simp only [Nat.cast_ofNat] at hc
      rw [hc, coeff_jTheta_neg_one_eq_sum (by omega) hbig_V]
    have hsplit_V : ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (if jExp 3 0 V = b then (1 : ℚ) else 0) =
        (∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then (1 : ℚ) else 0) +
        (∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if (U + V) % 2 = 0 ∧ jExp 3 0 V = b then (1 : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun V _ ↦ by by_cases hp : (U + V) % 2 = 0 <;> by_cases he : jExp 3 0 V = b <;> simp [hp, he]
    have hswap_V := hsum_one_sub R b hbig_V
      (fun V ↦ if (U + V) % 2 = 0 ∧ jExp 3 0 V = b then (1 : ℚ) else 0)
      (fun V ↦ if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then (1 : ℚ) else 0)
      (fun V h ↦ by simp [h]) (fun V h ↦ by simp [h]) fun V ↦ by
        rw [hj30_symm]; have : (U + (1 - V)) % 2 ≠ 0 ↔ (U + V) % 2 = 0 := by omega
        by_cases hp : (U + V) % 2 = 0 <;> by_cases he : jExp 3 0 V = b <;> simp [this, hp, he]
    linarith
  have hcube3_coeff : ∀ (d : ℤ), 0 ≤ d → ∀ (U b : ℤ), 0 ≤ b → b ≤ d →
      ∑ V ∈ Finset.Icc (-((2 * d.natAbs + 10 : ℕ) : ℤ)) ((2 * d.natAbs + 10 : ℕ) : ℤ),
        (if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then ((2 * V - 1 : ℤ) : ℚ) else 0) =
      (if U % 2 = 0 then (1 : ℚ) else -1) * ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff b := fun d hd0 U b hb0 hbd ↦ by
    set R : ℕ := 2 * d.natAbs + 10
    have hbig_V : ∀ V : ℤ, (R : ℤ) < V.natAbs → b < jExp 3 0 V := fun V hV ↦ lt_of_le_of_lt hbd (hbig_V_gen d hd0 V hV)
    have h1 : ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff b =
        ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if jExp 3 0 V = b then ((V - 1 : ℤ) : ℚ) * (if (V - 1) % 2 = 0 then (1 : ℚ) else -1) else 0 := by
      have hexp33 : ∀ k : ℤ, jExp 3 3 k = jExp 3 0 (k + 1) := fun k ↦ by
        unfold jExp; have := two_mul_div_two_mul_pred k; have := two_mul_div_two_mul_pred (k + 1)
        have : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by ring
        omega
      rw [← jThetaDeriv_one_three_three, coeff_jThetaDeriv_one_eq_sum (M := R + 1) (by omega) fun k hk ↦ by
        rw [hexp33]; exact hbig_V (k + 1) (by omega)]
      refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k + 1)
        (fun k _ hne ↦ by
          rw [hexp33] at hne
          by_cases hEq : jExp 3 0 (k + 1) = b
          · have hle : (k + 1).natAbs ≤ R := by by_contra hgt; have := hbig_V (k + 1) (by omega); omega
            simp only [Finset.mem_Icc]; omega
          · rw [ite_eq_right hEq] at hne; exact (hne rfl).elim)
        (fun _ _ _ _ _ _ h ↦ by omega)
        (fun V _ hne ↦ by
          by_cases hEq : jExp 3 0 V = b
          · have hVle : V.natAbs ≤ R := by by_contra hgt; have := hbig_V V (by omega); omega
            refine ⟨V - 1, by simp only [Finset.mem_Icc]; omega, ?_, by ring⟩
            rw [hexp33, show V - 1 + 1 = V by ring, ite_eq_left hEq]
            rw [ite_eq_left hEq] at hne; exact hne
          · rw [ite_eq_right hEq] at hne; exact (hne rfl).elim)
        fun k _ _ ↦ by rw [hexp33, show k + 1 - 1 = k by ring]
    have h2 : ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff b =
        ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if jExp 3 0 V = b then (V : ℚ) * (if (V - 1) % 2 = 0 then (1 : ℚ) else -1) else 0 :=
      h1.trans <| hsum_one_sub R b hbig_V _ _ (fun V h ↦ by simp [h]) (fun V h ↦ by simp [h]) fun V ↦ by
        rw [hj30_symm]
        have hpar : (if (1 - V - 1) % 2 = 0 then (1 : ℚ) else -1) = -(if (V - 1) % 2 = 0 then (1 : ℚ) else -1) := by
          rcases Int.emod_two_eq_zero_or_one V with hV | hV <;> simp [Int.sub_emod, hV]
        by_cases hEq : jExp 3 0 V = b
        · rw [ite_eq_left hEq, ite_eq_left hEq, hpar]; push_cast; ring
        · rw [ite_eq_right hEq, ite_eq_right hEq]
    have h2cube : 2 * ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff b =
        ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if jExp 3 0 V = b then ((2 * V - 1 : ℤ) : ℚ) * (if (V - 1) % 2 = 0 then (1 : ℚ) else -1) else 0 := by
      have hadd := congrArg₂ (· + ·) h1 h2
      rw [← two_mul, ← Finset.sum_add_distrib] at hadd; rw [hadd]
      exact Finset.sum_congr rfl fun V _ ↦ by
        by_cases hEq : jExp 3 0 V = b
        · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq]; push_cast; ring
        · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq, add_zero]
    have hsplit : (if U % 2 = 0 then (1 : ℚ) else -1) * (2 * ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff b) =
        (∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then ((2 * V - 1 : ℤ) : ℚ) else 0) +
        (∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if (U + V) % 2 = 0 ∧ jExp 3 0 V = b then -((2 * V - 1 : ℤ) : ℚ) else 0) := by
      rw [h2cube, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun V _ ↦ by
        by_cases hEq : jExp 3 0 V = b
        · rcases Int.emod_two_eq_zero_or_one U with hU | hU <;>
            rcases Int.emod_two_eq_zero_or_one V with hV | hV <;> simp [hEq, hU, hV, Int.add_emod, Int.sub_emod]
        · simp [hEq]
    have hswap := hsum_one_sub R b hbig_V
      (fun V ↦ if (U + V) % 2 = 0 ∧ jExp 3 0 V = b then -((2 * V - 1 : ℤ) : ℚ) else 0)
      (fun V ↦ if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then ((2 * V - 1 : ℤ) : ℚ) else 0)
      (fun V h ↦ by simp [h]) (fun V h ↦ by simp [h]) fun V ↦ by
        rw [hj30_symm]; have : (U + (1 - V)) % 2 ≠ 0 ↔ (U + V) % 2 = 0 := by omega
        by_cases hp : (U + V) % 2 = 0 <;> by_cases he : jExp 3 0 V = b
        · simp only [this, hp, he, and_self, ↓reduceIte]; push_cast; ring
        · simp [this, hp, he]
        · simp [this, hp, he]
        · simp [this, hp, he]
    linarith
  have hcollapse_UV : ∀ (A B : LSQ) (wU : ℤ → ℚ) (wUV : ℤ → ℤ → ℚ)
      (hAl : ∀ e < 0, A.coeff e = 0) (hBl : ∀ e < 0, B.coeff e = 0)
      (hAc : ∀ d : ℤ, 0 ≤ d → ∀ a ∈ Finset.Icc (0 : ℤ) d,
        A.coeff a = ∑ U ∈ Finset.Icc (-((2 * d.natAbs + 10 : ℕ) : ℤ)) ((2 * d.natAbs + 10 : ℕ) : ℤ),
          if jExp 3 2 U = a then wU U else 0)
      (hBc : ∀ d : ℤ, 0 ≤ d → ∀ U b : ℤ, 0 ≤ b → b ≤ d →
        ∑ V ∈ Finset.Icc (-((2 * d.natAbs + 10 : ℕ) : ℤ)) ((2 * d.natAbs + 10 : ℕ) : ℤ),
          (if (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b then wUV U V else 0) = wU U * B.coeff b),
      ∀ (d : ℤ),
        (if d < 0 then 0 else
          let R : ℕ := 2 * d.natAbs + 10
          ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then wUV U V else 0) = (A * B).coeff d := by
    intro A B wU wUV hAl hBl hAc hBc d
    by_cases hd0 : d < 0
    · rw [ite_eq_left hd0, coeff_mul_eq_sum_Icc A B hAl hBl]
      simp [Finset.Icc_eq_empty (by omega : ¬ (0 ≤ d))]
    · rw [ite_eq_right hd0]; push Not at hd0
      exact (coeff_mul_eq_double_sum_cond hAl hBl hU_nn hV_nn (hAc d hd0)
        fun U _ b hb ↦ (hBc d hd0 U b (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2).symm).symm
  have hpsi_low : ∀ e < 0, (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide))).coeff e = 0 := fun _ he ↦ coeff_toLSQ_neg _ he
  have hcube_low : ∀ e < 0, ((toLSQ (eulerProdPow ℤ 3)) ^ 3).coeff e = 0 := fun _ he ↦ by rw [← map_pow]; exact coeff_toLSQ_neg _ he
  have hexp31 : ∀ u : ℤ, jExp 3 1 (-u) = jExp 3 2 u := fun u ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred (-u); have := two_mul_div_two_mul_pred u; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_comm (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)))]; ext d
    have hm := hmaster 1 0 0 d
    simp only [zC_one, zC_zero, one_mul, zero_mul, add_zero, Int.cast_one] at hm; rw [hm]
    have hf12 : toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2)) = jTheta (-1) 2 3 (by omega) := by
      rw [toLSQ_fTheta12_eq_jTheta]; unfold jTheta; rw [← lsSum_neg_idx (isSummableLS_jTheta (-1) 1 (by omega))]
      exact lsSum_congr _ _ fun u ↦ by rw [hexp31 u, neg_neg, zSignPow_one_base, zSignPow_one_base]
    exact hcollapse_UV _ _ (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ he ↦ coeff_toLSQ_neg _ he) hpsi_low
      (fun d' hd' a ha ↦ by
        rw [hf12]; exact coeff_jTheta_neg_one_eq_sum (by omega) fun U hU ↦ by
          simp only [Finset.mem_Icc] at ha; have := hbig_U_gen d' hd' U hU; omega)
      (fun d' hd' U b hb0 hbd ↦ by rw [one_mul]; exact hpsi3_coeff d' hd' U b hb0 hbd) d
  · ext d
    have hm := hmaster 0 1 (-1) d
    rw [show zC 0 * (jTheta (-1) 5 6 (by omega) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
        zC 1 * ((2 * jThetaDeriv (-1) 5 6 (by omega)) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
        zC (-1) * (jTheta (-1) 5 6 (by omega) * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
          2 * jThetaDeriv (-1) 8 6 (by omega)))) =
        (2 * jThetaDeriv (-1) 5 6 (by omega)) * (qPow 2 * jTheta (-1) 8 6 (by omega)) -
        jTheta (-1) 5 6 (by omega) * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
          2 * jThetaDeriv (-1) 8 6 (by omega))) by rw [zC_zero, zC_one, zC_neg, zC_one]; ring] at hm
    rw [hm]
    have hrew : (if d < 0 then 0 else let R : ℕ := 2 * d.natAbs + 10
        ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then ((0 + 1 * (U + V - 1) + -1 * (U - V) : ℤ) : ℚ) else 0) =
        (if d < 0 then 0 else let R : ℕ := 2 * d.natAbs + 10
          ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then ((2 * V - 1 : ℤ) : ℚ) else 0) := by
      split_ifs; · rfl
      · exact Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ by
          rw [show (0 : ℤ) + 1 * (U + V - 1) + -1 * (U - V) = 2 * V - 1 by ring]
    rw [hrew]
    have heul : toLSQ (eulerProd ℤ) = jTheta 1 2 3 (by omega) := by
      have h := jTheta_euler (k := 1) (by decide)
      simp only [Nat.cast_one, mul_one, eulerProdPow_one] at h
      rw [← h]; unfold jTheta; rw [← lsSum_neg_idx (isSummableLS_jTheta 1 1 (by omega))]
      exact lsSum_congr _ _ fun u ↦ by rw [hexp31 u, zSignPow_neg]
    exact hcollapse_UV _ _ (fun U ↦ if U % 2 = 0 then (1 : ℚ) else -1) (fun _ V ↦ ((2 * V - 1 : ℤ) : ℚ))
      (fun _ he ↦ coeff_toLSQ_neg _ he) hcube_low
      (fun d' hd' a ha ↦ by
        rw [heul]; exact coeff_jTheta_one_eq_sum (by omega) fun U hU ↦ by
          simp only [Finset.mem_Icc] at ha; have := hbig_U_gen d' hd' U hU; omega)
      hcube3_coeff d
  · rw [mul_comm (toLSQ ((ramanujanPsi ℤ).expand 3 (by decide)))]; ext d
    have hm := hmaster 4 3 3 d
    rw [show zC 4 * (jTheta (-1) 5 6 (by omega) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
        zC 3 * ((2 * jThetaDeriv (-1) 5 6 (by omega)) * (qPow 2 * jTheta (-1) 8 6 (by omega))) +
        zC 3 * (jTheta (-1) 5 6 (by omega) * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
          2 * jThetaDeriv (-1) 8 6 (by omega)))) =
        3 * ((2 * jThetaDeriv (-1) 5 6 (by omega)) * (qPow 2 * jTheta (-1) 8 6 (by omega)) +
          jTheta (-1) 5 6 (by omega) * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
            2 * jThetaDeriv (-1) 8 6 (by omega)))) +
        4 * (jTheta (-1) 5 6 (by omega) * (qPow 2 * jTheta (-1) 8 6 (by omega))) by rw [← hzC4, ← hzC3]; ring] at hm
    rw [hm]
    have hrew : (if d < 0 then 0 else let R : ℕ := 2 * d.natAbs + 10
        ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then ((4 + 3 * (U + V - 1) + 3 * (U - V) : ℤ) : ℚ) else 0) =
        (if d < 0 then 0 else let R : ℕ := 2 * d.natAbs + 10
          ∑ U ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ∑ V ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
            if (U + V) % 2 ≠ 0 ∧ jExp 3 2 U + jExp 3 0 V = d then ((6 * U + 1 : ℤ) : ℚ) else 0) := by
      split_ifs; · rfl
      · exact Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ by
          rw [show (4 : ℤ) + 3 * (U + V - 1) + 3 * (U - V) = 6 * U + 1 by ring]
    rw [hrew]
    exact hcollapse_UV _ _ (fun U ↦ ((6 * U + 1 : ℤ) : ℚ)) (fun U _ ↦ ((6 * U + 1 : ℤ) : ℚ))
      (fun e he ↦ coeff_lsSum_zero_of_forall isSummableLS_six_u_plus_one fun U ↦ by
        rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := hU_nn U; omega), mul_zero])
      hpsi_low
      (fun d' hd' a ha ↦ by
        simp only [Finset.mem_Icc] at ha
        rw [coeff_lsSum_eq_Icc isSummableLS_six_u_plus_one (M := 2 * d'.natAbs + 10) (fun U hU ↦ by
          rw [coeff_zC_mul, coeff_qPow, ite_eq_right (by have := hbig_U_gen d' hd' U (by omega); omega), mul_zero])]
        exact Finset.sum_congr rfl fun U _ ↦ by
          rw [coeff_zC_mul, coeff_qPow]; by_cases hEq : jExp 3 2 U = a <;> simp [hEq])
      (fun d' hd' U b hb0 hbd ↦ by
        rw [← hpsi3_coeff d' hd' U b hb0 hbd, Finset.mul_sum]
        exact Finset.sum_congr rfl fun V _ ↦ by by_cases hc : (U + V) % 2 ≠ 0 ∧ jExp 3 0 V = b <;> simp [hc]) d

end BasisIdentities

/-! ### Section 3: Final Algebraic Elimination for `LN_p017_mt6_01` -/

section FinalGamma6

/-- Cleared-denominator `LN_p017_mt6_01` over `ℤ`:
`2 * f(q, q²) * γ₆(q) = 3 * f(q, q²) * φ₆(q) - φ(-q)²`. -/
theorem LN_p017_mt6_01_cleared_int :
    2 * fTheta (X : ℤ⟦X⟧) (X ^ 2) * gamma6 ℤ =
      3 * fTheta (X : ℤ⟦X⟧) (X ^ 2) * phi6 ℤ - negSubst ℤ (ramanujanPhi ℤ) ^ 2 := by
  set e₀ := jTheta (-1) 5 6 (by omega)
  set e₁ := qPow 2 * jTheta (-1) 8 6 (by omega)
  set e₀' := 2 * jThetaDeriv (-1) 5 6 (by omega)
  set e₁' := qPow 2 * (jTheta (-1) 8 6 (by omega) + 2 * jThetaDeriv (-1) 8 6 (by omega))
  set J₁ := toLSQ (eulerProd ℤ)
  set J₃ := toLSQ (eulerProdPow ℤ 3)
  set Ψ₃ := toLSQ ((ramanujanPsi ℤ).expand 3 (by decide))
  set F₁₂ := toLSQ (fTheta (X : ℤ⟦X⟧) (X ^ 2))
  set Φ := toLSQ (negSubst ℤ (ramanujanPhi ℤ))
  have heval0 : cH 1 1 3 (by omega) 0 * e₀ + cH 1 1 3 (by omega) 1 * e₁ = -(J₃ ^ 3) := cH_1_1_3_eval_q2_zero
  have heval1 : cH 1 1 3 (by omega) 0 * e₀' + cH 1 1 3 (by omega) 1 * e₁' = J₃ ^ 3 * (gamma6SNe0 + 1) := cH_1_1_3_eval_q2_one
  have hphi_eval : cH 1 1 3 (by omega) 0 * e₀ - cH 1 1 3 (by omega) 1 * e₁ = Ψ₃ * F₁₂ * toLSQ (phi6 ℤ) := by
    have hbas := jTheta_mul_appellM_eq_basis (sx := 1) (by norm_num) 1 (sz := -1) (by norm_num) 2 (Q := 3) (by omega) (by decide)
    have hpsi3 : jTheta ((1 : ℤ) * (-1)) (1 + 2) 3 (by omega) = 2 * Ψ₃ := by
      have hp := jTheta_psi (k := 3) (by decide); simp only [Nat.cast_ofNat] at hp
      rw [show (1 : ℤ) * (-1) = -1 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num, ← hp]; unfold jTheta
      rw [← lsSum_shift (isSummableLS_jTheta (-1) 0 (by omega)) 1]
      refine lsSum_congr _ _ fun u ↦ ?_
      have hexp : jExp 3 0 (u + 1) = jExp 3 3 u := by
        unfold jExp; have := two_mul_div_two_mul_pred (u + 1); have := two_mul_div_two_mul_pred u
        have : (u + 1) * (u + 1 - 1) = u * (u - 1) + 2 * u := by ring
        omega
      rw [hexp, neg_neg, zSignPow_one_base, zSignPow_one_base]
    simp only [show (1 : ℤ) + 2 * 2 = 5 by norm_num, show (3 : ℤ) + 1 + 2 * 2 = 8 by norm_num,
      show (2 : ℤ) * 3 = 6 by norm_num, zC_neg, zC_one, hpsi3] at hbas
    linear_combination -Ψ₃ * toLSQ_fTheta12_mul_phi6_eq_appellM - hbas
  obtain ⟨he01, hW, h3S⟩ := basis_bijection_triple
  have hS_full : 3 * (e₀' * e₁ + e₀ * e₁') + 4 * (e₀ * e₁) = Ψ₃ * (J₁ * Φ ^ 2) := by rw [h3S, lsSum_six_u_plus_one_eq]
  have hgam : J₁ * toLSQ (gamma6 ℤ) = 1 + 3 * gamma6SNe0 := by simpa only [map_mul] using toLSQ_eulerProd_mul_gamma6_eq
  have hprod_eq : (Ψ₃ * J₁ * J₃ ^ 3) * (2 * F₁₂ * toLSQ (gamma6 ℤ)) =
      (Ψ₃ * J₁ * J₃ ^ 3) * (3 * F₁₂ * toLSQ (phi6 ℤ) - Φ ^ 2) := by
    have helim : 2 * (e₀ * e₁) * J₃ ^ 3 * (1 + 3 * gamma6SNe0) =
        3 * (Ψ₃ * F₁₂ * toLSQ (phi6 ℤ)) * (e₀' * e₁ - e₀ * e₁') -
        J₃ ^ 3 * (3 * (e₀' * e₁ + e₀ * e₁') + 4 * (e₀ * e₁)) := by
      linear_combination -6 * e₀ * e₁ * heval1 + 3 * (e₀' * e₁) * (heval0 + hphi_eval) +
        3 * (e₀ * e₁') * (heval0 - hphi_eval)
    rw [hS_full, he01, hW, ← hgam] at helim; linear_combination helim
  have hunit_ne : Ψ₃ * J₁ * J₃ ^ 3 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : LSQ ↦ x.coeff 0) h0
    rw [show Ψ₃ * J₁ * J₃ ^ 3 = toLSQ ((ramanujanPsi ℤ).expand 3 (by decide) * eulerProd ℤ * (eulerProdPow ℤ 3) ^ 3) by
        simp only [Ψ₃, J₁, J₃, map_mul, map_pow],
      show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, coeff_toLSQ_ofNat, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_mul, map_pow, PowerSeries.constantCoeff_expand, constantCoeff_ramanujanPsi, constantCoeff_eulerProd,
      constantCoeff_eulerProdPow ℤ (by decide : (3 : ℕ) ≠ 0), one_pow, mul_one, mul_one, Int.cast_one, HahnSeries.coeff_zero] at hc
    norm_num at hc
  have hLSQ := mul_left_cancel₀ hunit_ne hprod_eq
  ext n; apply Int.cast_injective (α := ℚ)
  have hc := congrArg (fun x : LSQ ↦ x.coeff (n : ℤ)) hLSQ
  rw [show 2 * F₁₂ * toLSQ (gamma6 ℤ) = toLSQ (2 * fTheta (X : ℤ⟦X⟧) (X ^ 2) * gamma6 ℤ) by simp only [F₁₂, map_mul, map_ofNat],
    show 3 * F₁₂ * toLSQ (phi6 ℤ) - Φ ^ 2 = toLSQ (3 * fTheta (X : ℤ⟦X⟧) (X ^ 2) * phi6 ℤ - negSubst ℤ (ramanujanPhi ℤ) ^ 2) by
      simp only [F₁₂, Φ, map_sub, map_mul, map_pow, map_ofNat],
    coeff_toLSQ_ofNat, coeff_toLSQ_ofNat] at hc
  exact hc

/-- Catalog ID: LN_p017_mt6_01 -/
theorem LN_p017_mt6_01 (R : Type*) [CommRing R] : LN_p017_mt6_01_statement R := by
  unfold LN_p017_mt6_01_statement
  have hZ := congrArg (PowerSeries.map (Int.castRingHom R)) LN_p017_mt6_01_cleared_int
  have hmap_fTheta : PowerSeries.map (Int.castRingHom R) (fTheta (X : ℤ⟦X⟧) (X ^ 2)) = fTheta (X : R⟦X⟧) (X ^ 2) := by
    unfold fTheta; simp only [map_mul, map_qPochhammerInf, map_neg, map_pow, PowerSeries.map_X]
  have hmap_gamma6 : PowerSeries.map (Int.castRingHom R) (gamma6 ℤ) = gamma6 R := by
    unfold gamma6; ext d
    rw [PowerSeries.coeff_map, coeff_psSum, coeff_psSum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← PowerSeries.coeff_map]; congr 1
    have hcc : (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 3) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) n
    simp only [map_mul, map_pow, PowerSeries.map_X, map_qPochhammer,
      map_invOfUnit_of_eq_one (Int.castRingHom R) hcc]
  have hmap_phi6 : PowerSeries.map (Int.castRingHom R) (phi6 ℤ) = phi6 R := by
    unfold phi6; ext d
    rw [PowerSeries.coeff_map, coeff_psSum, coeff_psSum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← PowerSeries.coeff_map]; congr 1
    have hcc : (qPochhammer (-X : ℤ⟦X⟧) X (2 * n)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) (2 * n)
    simp only [map_mul, map_pow, map_neg, map_one, PowerSeries.map_X, map_qPochhammer,
      map_invOfUnit_of_eq_one (Int.castRingHom R) hcc]
  have hmap_negPhi : PowerSeries.map (Int.castRingHom R) (negSubst ℤ (ramanujanPhi ℤ)) = negSubst R (ramanujanPhi R) := by
    ext d; rw [PowerSeries.coeff_map, coeff_negSubst, coeff_negSubst, map_mul, map_pow, map_neg, map_one,
      ← PowerSeries.coeff_map, map_ramanujanPhi]
  simp only [map_sub, map_mul, map_pow, map_ofNat, hmap_fTheta, hmap_gamma6, hmap_phi6, hmap_negPhi] at hZ
  have hcc : (fTheta (X : R⟦X⟧) (X ^ 2)).constantCoeff = 1 := by unfold fTheta; simp
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  calc fTheta (X : R⟦X⟧) (X ^ 2) * (2 * gamma6 R)
      = 2 * fTheta (X : R⟦X⟧) (X ^ 2) * gamma6 R := by ring
    _ = 3 * fTheta (X : R⟦X⟧) (X ^ 2) * phi6 R - negSubst R (ramanujanPhi R) ^ 2 := hZ
    _ = 3 * fTheta (X : R⟦X⟧) (X ^ 2) * phi6 R -
        negSubst R (ramanujanPhi R) ^ 2 * (fTheta (X : R⟦X⟧) (X ^ 2) * PowerSeries.invOfUnit (fTheta (X : R⟦X⟧) (X ^ 2)) 1) := by
      rw [mul_invOfUnit_of_eq_one hcc, mul_one]
    _ = fTheta (X : R⟦X⟧) (X ^ 2) *
        (3 * phi6 R - negSubst R (ramanujanPhi R) ^ 2 * PowerSeries.invOfUnit (fTheta (X : R⟦X⟧) (X ^ 2)) 1) := by ring

end FinalGamma6

end LostNotebook.MockTheta.SixthOrder
