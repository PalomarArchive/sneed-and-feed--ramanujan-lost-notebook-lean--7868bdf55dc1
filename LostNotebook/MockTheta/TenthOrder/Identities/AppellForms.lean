/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.Master10
public import LostNotebook.MockTheta.TenthOrder.Dissections
public import LostNotebook.MockTheta.SixthOrder.CubicDissection

/-!
# Tenth-Order Appell–Lerch Representations (Zero-Theta Forms)

Specializes `master_H0_eq` (`Master10.lean`) to all four 10th-order mock theta functions
`φ₁₀`, `ψ₁₀`, `X₁₀`, `χ₁₀`, and proves their exact zero-theta Appell–Lerch representations over
`LSQ = HahnSeries ℤ ℚ`:

1. `phi10_eq_appellM_28`: `j(q²; q¹⁰) φ₁₀(q) = -q⁻¹ (M(q, 10, q²) + M(q, 10, q⁸))`
2. `psi10_eq_appellM_46`: `j(q⁴; q¹⁰) ψ₁₀(q) = -(M(q³, 10, q⁴) + M(q³, 10, q⁶))`
3. `X10_eq_appellM_14`:   `j(q; q⁵) X₁₀(q) = M(-q², 5, q) + M(-q², 5, q⁴)`
4. `chi10_eq_appellM_23`: `j(q²; q⁵) χ₁₀(q) = M(-q, 5, q²) + M(-q, 5, q³)`
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.Core.HickersonG
open LostNotebook.MockTheta.SixthOrder

namespace LostNotebook.MockTheta.TenthOrder

/-! ### Section 0: Small `LSQ` / `jTheta` Helper Lemmas -/

lemma lsExpand_injective (k : ℕ) (hk : 0 < k) : Function.Injective (lsExpand k hk) := by
  intro f g h
  ext d
  have hc := congrArg (fun x : LSQ ↦ x.coeff ((k : ℤ) * d)) h
  rw [coeff_lsExpand, coeff_lsExpand, ite_eq_left (dvd_mul_right (k : ℤ) d),
    ite_eq_left (dvd_mul_right (k : ℤ) d),
    Int.mul_ediv_cancel_left d (by omega : (k : ℤ) ≠ 0)] at hc
  exact hc

lemma toLSQ_eulerProdPow_ne_zero (k : ℕ) (hk : 0 < k) :
    toLSQ (eulerProdPow ℤ k) ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : LSQ ↦ f.coeff 0) h0
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, coeff_toLSQ_ofNat,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProdPow ℤ (by omega : k ≠ 0)] at hc
  norm_num at hc

lemma jTheta_neg_one_zero_mul_euler (k : ℕ) (hk : 0 < k) :
    jTheta (-1) 0 (k : ℤ) (by omega) * toLSQ (eulerProdPow ℤ k) =
      2 * (toLSQ (eulerProdPow ℤ (2 * k))) ^ 2 := by
  have hk0 : k ≠ 0 := by omega
  rw [jTheta_psi hk]
  have h1 := congrArg (fun f ↦ toLSQ (f.expand k hk0)) (ramanujanPsi_mul_eulerProd ℤ)
  simp only [map_mul, map_pow] at h1
  rw [← eulerProdPow_eq_expand ℤ hk0, eulerProdPow_eq_expand ℤ (by decide : 2 ≠ 0),
    expand_expand_eq, ← eulerProdPow_eq_expand ℤ (by omega : 2 * k ≠ 0)] at h1
  calc 2 * toLSQ ((ramanujanPsi ℤ).expand k hk0) * toLSQ (eulerProdPow ℤ k)
      = 2 * (toLSQ (eulerProdPow ℤ k) * toLSQ ((ramanujanPsi ℤ).expand k hk0)) := by ring
    _ = 2 * (toLSQ (eulerProdPow ℤ (2 * k))) ^ 2 := by rw [h1]

lemma jTheta_sub_eq {s : ℤ} (hs : s ^ 2 = 1) (a b Q : ℤ) (hQ : 0 < Q) (hab : a + b = Q) :
    jTheta s a Q hQ = jTheta s b Q hQ := by
  have h := jTheta_sub hs a hQ
  rw [show Q - a = b by omega] at h
  exact h.symm

lemma jTheta_split5 {s : ℤ} (hs : s ^ 2 = 1) (a Q : ℤ) (hQ : 0 < Q) :
    (toLSQ (eulerProdPow ℤ (5 * Q).toNat)) ^ 5 * jTheta s a Q hQ =
      toLSQ (eulerProdPow ℤ Q.toNat) *
        jTheta s a (5 * Q) (by omega) *
        jTheta s (a + Q) (5 * Q) (by omega) *
        jTheta s (a + 2 * Q) (5 * Q) (by omega) *
        jTheta s (a + 3 * Q) (5 * Q) (by omega) *
        jTheta s (a + 4 * Q) (5 * Q) (by omega) := by
  have h := jTheta_split_n (n := 5) (by decide) hs a hQ
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_mul, add_zero, one_mul] at h
  rw [h]; ring

lemma jTheta_neg_one_1_4_eq_psi :
    jTheta (-1) 1 4 (by omega) = toLSQ (ramanujanPsi ℤ) := by
  have h := jTheta_dissect2 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega : (0 : ℤ) < 1)
  simp only [zC_neg, zC_one, qPow_zero, mul_zero, add_zero, one_mul, neg_mul, sub_neg_eq_add] at h
  norm_num at h
  have hj3 : jTheta (-1) 3 4 (by omega) = jTheta (-1) 1 4 (by omega) :=
    jTheta_sub_eq (by norm_num) 3 1 4 (by omega) (by omega)
  have hj1 : jTheta (-1) 0 1 (by omega) = 2 * toLSQ (ramanujanPsi ℤ) := by
    have hp := jTheta_psi (k := 1) (by decide)
    simpa [PowerSeries.expand_one] using hp
  rw [hj3, hj1] at h
  have h2 : (2 : LSQ) * (jTheta (-1) 1 4 (by omega) - toLSQ (ramanujanPsi ℤ)) = 0 := by
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (zC_ne_zero (by decide : (2 : ℤ) ≠ 0)))

/-! ### Section 1: Pairing `H₀(x)` into Compact Hecke Double Sums -/

private lemma zSignPow_neg_sub_two {s : ℤ} (hs : s ^ 2 = 1) (n : ℤ) :
    zSignPow s (-n - 2) = zSignPow s n := by
  rw [show -n - 2 = -(n + 2 * 1) by ring, zSignPow_neg, zSignPow_add hs, zSignPow_two_mul, mul_one]

private lemma coeff_H0_paired {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) (hax1 : 0 ≤ ax) (hax2 : ax ≤ 7)
    (shift : ℤ) (d : ℤ) :
    (qPow shift * H0 sx ax).coeff d =
      ∑ r ∈ Finset.range (d.natAbs + shift.natAbs + 12),
        (zSignPow (-sx) (r : ℤ) * ∑ k ∈ Finset.range (r + 1),
          (qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + ax * (r : ℤ) + shift +
              2 * (k : ℤ) * ((r : ℤ) - (k : ℤ))) -
           qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + (14 - ax) * (r : ℤ) + (14 - 2 * ax) + shift +
              2 * (k : ℤ) * ((r : ℤ) - (k : ℤ))))).coeff d := by
  have hsum := isQuadSeries_h0Coeff.summable_evalX sx ax
  set f : ℤ → LSQ := fun n ↦ h0Coeff n * zSignPow sx n * qPow (ax * n)
  have hf_pair : ∀ r : ℕ,
      qPow shift * (f (r : ℤ) + f (-(r : ℤ) - 2)) =
      zSignPow (-sx) (r : ℤ) * ∑ k ∈ Finset.range (r + 1),
        (qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + ax * (r : ℤ) + shift +
            2 * (k : ℤ) * ((r : ℤ) - (k : ℤ))) -
         qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + (14 - ax) * (r : ℤ) + (14 - 2 * ax) + shift +
            2 * (k : ℤ) * ((r : ℤ) - (k : ℤ)))) := by
    intro r
    dsimp only [f]
    rw [h0Coeff_neg_sub_two (r : ℤ), zSignPow_neg_sub_two hsx (r : ℤ)]
    have hq2 : qPow (14 * ((r : ℤ) + 1)) * qPow (ax * (-(r : ℤ) - 2)) =
        qPow ((14 - ax) * (r : ℤ) + (14 - 2 * ax)) := by
      rw [qPow_mul_qPow]; congr 1; ring
    have h1 : qPow shift * (h0Coeff (r : ℤ) * zSignPow sx (r : ℤ) * qPow (ax * (r : ℤ)) +
          -qPow (14 * ((r : ℤ) + 1)) * h0Coeff (r : ℤ) * zSignPow sx (r : ℤ) *
            qPow (ax * (-(r : ℤ) - 2))) =
        h0Coeff (r : ℤ) * zSignPow sx (r : ℤ) *
          (qPow (ax * (r : ℤ) + shift) - qPow ((14 - ax) * (r : ℤ) + (14 - 2 * ax) + shift)) := by
      calc _ = h0Coeff (r : ℤ) * zSignPow sx (r : ℤ) *
              (qPow (ax * (r : ℤ)) * qPow shift -
               (qPow (14 * ((r : ℤ) + 1)) * qPow (ax * (-(r : ℤ) - 2))) * qPow shift) := by ring
        _ = _ := by rw [hq2, qPow_mul_qPow, qPow_mul_qPow]
    rw [h1]
    unfold h0Coeff
    rw [ite_eq_left (Int.natCast_nonneg r), Int.toNat_natCast]
    have hsign : zSignPow (-1 : ℤ) (r : ℤ) * zSignPow sx (r : ℤ) = zSignPow (-sx) (r : ℤ) := by
      rw [← zSignPow_mul_sign]; congr 1; ring
    calc zSignPow (-1) (r : ℤ) *
          (∑ k ∈ Finset.range (r + 1),
            qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + 2 * (k : ℤ) * ((r : ℤ) - (k : ℤ)))) *
          zSignPow sx (r : ℤ) *
          (qPow (ax * (r : ℤ) + shift) - qPow ((14 - ax) * (r : ℤ) + (14 - 2 * ax) + shift))
        = (zSignPow (-1) (r : ℤ) * zSignPow sx (r : ℤ)) *
          ((∑ k ∈ Finset.range (r + 1),
              qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + 2 * (k : ℤ) * ((r : ℤ) - (k : ℤ)))) *
            (qPow (ax * (r : ℤ) + shift) -
              qPow ((14 - ax) * (r : ℤ) + (14 - 2 * ax) + shift))) := by ring
      _ = zSignPow (-sx) (r : ℤ) * ∑ k ∈ Finset.range (r + 1),
            (qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + 2 * (k : ℤ) * ((r : ℤ) - (k : ℤ))) *
              (qPow (ax * (r : ℤ) + shift) -
                qPow ((14 - ax) * (r : ℤ) + (14 - 2 * ax) + shift))) := by
            rw [hsign, Finset.sum_mul]
      _ = _ := by
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_sub, qPow_mul_qPow, qPow_mul_qPow]
            congr 1 <;> congr 1 <;> ring
  set N : ℕ := d.natAbs + shift.natAbs + 12
  obtain ⟨L, hL⟩ := hsum.finCutoff (d - shift)
  set M : ℕ := max N L + 3
  have hfm1 : f (-1) = 0 := by simp [f, h0Coeff]
  have hLHS : (qPow shift * H0 sx ax).coeff d =
      ∑ r ∈ Finset.range (M + 1), (qPow shift * (f (r : ℤ) + f (-(r : ℤ) - 2))).coeff d := by
    rw [coeff_qPow_mul]
    unfold H0 evalX
    rw [coeff_lsSum_eq_Icc hsum (M := M + 2) (fun n hn ↦ hL n (by omega))]
    have hsplit : ∀ g : ℤ → ℚ, g (-1) = 0 →
        ∑ n ∈ Finset.Icc (-((M + 2 : ℕ) : ℤ)) (((M + 2 : ℕ) : ℤ)), g n =
          (∑ r ∈ Finset.range (M + 1), (g (r : ℤ) + g (-(r : ℤ) - 2))) +
            g ((M + 1 : ℕ) : ℤ) + g ((M + 2 : ℕ) : ℤ) := by
      intro g hg1
      have hpart : Finset.Icc (-((M + 2 : ℕ) : ℤ)) (((M + 2 : ℕ) : ℤ)) =
          insert ((M + 2 : ℕ) : ℤ) (insert ((M + 1 : ℕ) : ℤ) (insert (-1 : ℤ)
            ((Finset.range (M + 1)).image (fun r : ℕ ↦ (r : ℤ)) ∪
             (Finset.range (M + 1)).image (fun r : ℕ ↦ -(r : ℤ) - 2)))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_range]
        constructor
        · intro ⟨hx1, hx2⟩
          by_cases h1 : x = (M + 2 : ℕ)
          · exact Or.inl h1
          · by_cases h2 : x = (M + 1 : ℕ)
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : x = -1
              · exact Or.inr (Or.inr (Or.inl h3))
              · right; right; right
                by_cases h0 : 0 ≤ x
                · exact Or.inl ⟨x.toNat, by omega, by omega⟩
                · exact Or.inr ⟨(-x - 2).toNat, by omega, by omega⟩
        · rintro (rfl | rfl | rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega
      rw [hpart, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_union, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib, hg1]
      · ring
      · intro a _ b _ h; dsimp at h; omega
      · intro a _ b _ h; dsimp at h; omega
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx1 hx2
        obtain ⟨a, _, rfl⟩ := hx1
        obtain ⟨b, _, hb⟩ := hx2
        omega
      · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
        rintro (⟨r, _, hr⟩ | ⟨r, _, hr⟩) <;> omega
      · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        rintro (h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩) <;> omega
      · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        rintro (h | h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩) <;> omega
    rw [hsplit (fun n ↦ (f n).coeff (d - shift)) (by rw [hfm1]; simp)]
    have hM1 : (f ((M + 1 : ℕ) : ℤ)).coeff (d - shift) = 0 := hL _ (by omega)
    have hM2 : (f ((M + 2 : ℕ) : ℤ)).coeff (d - shift) = 0 := hL _ (by omega)
    rw [hM1, hM2, add_zero, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coeff_qPow_mul, HahnSeries.coeff_add]
  rw [hLHS]
  have hrew : ∑ r ∈ Finset.range (M + 1), (qPow shift * (f (r : ℤ) + f (-(r : ℤ) - 2))).coeff d =
      ∑ r ∈ Finset.range (M + 1),
        (zSignPow (-sx) (r : ℤ) * ∑ k ∈ Finset.range (r + 1),
          (qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + ax * (r : ℤ) + shift +
              2 * (k : ℤ) * ((r : ℤ) - (k : ℤ))) -
           qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + (14 - ax) * (r : ℤ) + (14 - 2 * ax) + shift +
              2 * (k : ℤ) * ((r : ℤ) - (k : ℤ))))).coeff d :=
    Finset.sum_congr rfl fun r _ ↦ by rw [hf_pair r]
  rw [hrew]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : N ≤ M + 1)) fun r _ hnot ↦ ?_
  have hrN : N ≤ r := by simp only [Finset.mem_range] at hnot; omega
  rw [coeff_zSignPow_mul, HahnSeries.coeff_sum]
  convert mul_zero _
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
  have hprod : 0 ≤ 2 * (k : ℤ) * ((r : ℤ) - (k : ℤ)) := by nlinarith
  have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
  have hsh_le : -(shift.natAbs : ℤ) ≤ shift := by
    have := neg_abs_le shift; rwa [Int.abs_eq_natAbs] at this
  have hr_ge : (d.natAbs : ℤ) + (shift.natAbs : ℤ) + 12 ≤ (r : ℤ) := by omega
  have hsq1 : d < 2 * (r : ℤ) * ((r : ℤ) - 1) + ax * (r : ℤ) + shift := by nlinarith
  have hsq2 : d < 2 * (r : ℤ) * ((r : ℤ) - 1) + (14 - ax) * (r : ℤ) + (14 - 2 * ax) + shift := by nlinarith
  rw [HahnSeries.coeff_sub, coeff_qPow, coeff_qPow, ite_eq_right (by omega), ite_eq_right (by omega),
    sub_self]

private lemma toLSQ_psSum_expand_coeff (k : ℕ) (hk : 0 < k) (g : ℕ → ℤ⟦X⟧)
    (hvan : ∀ r d, d < r → (g r).coeff d = 0) (N : ℕ) (d : ℤ) (hN : d.natAbs + 1 ≤ N) :
    (toLSQ ((psSum g).expand k (by omega))).coeff d =
      ∑ r ∈ Finset.range N, (toLSQ ((g r).expand k (by omega))).coeff d := by
  cases d with
  | negSucc m =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m)]
    symm
    exact Finset.sum_eq_zero fun r _ ↦ coeff_toLSQ_neg _ (Int.negSucc_lt_zero m)
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hN ⊢
    rw [coeff_toLSQ_ofNat]
    by_cases hdiv : k ∣ m
    · obtain ⟨q, rfl⟩ := hdiv
      rw [PowerSeries.coeff_expand_mul k (by omega) _ q, coeff_psSum, map_sum, Int.cast_sum]
      have hle : q ≤ k * q := Nat.le_mul_of_pos_left q hk
      have hrew : ∑ r ∈ Finset.range N, (toLSQ ((g r).expand k (by omega))).coeff ((k * q : ℕ) : ℤ) =
          ∑ r ∈ Finset.range N, (((g r).coeff q : ℤ) : ℚ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [coeff_toLSQ_ofNat, PowerSeries.coeff_expand_mul k (by omega)]
      rw [hrew]
      refine Finset.sum_subset (Finset.range_mono (by omega : q + 1 ≤ N)) fun r _ hnot ↦ ?_
      rw [hvan r q (by simp only [Finset.mem_range] at hnot; omega), Int.cast_zero]
    · rw [PowerSeries.coeff_expand_of_not_dvd k (by omega) _ hdiv, Int.cast_zero]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [coeff_toLSQ_ofNat, PowerSeries.coeff_expand_of_not_dvd k (by omega) _ hdiv, Int.cast_zero]

private lemma toLSQ_neg_one_pow (r : ℕ) :
    toLSQ ((-1 : ℤ⟦X⟧) ^ r) = zSignPow (-1 : ℤ) (r : ℤ) := by
  rw [map_pow, map_neg, map_one]
  induction r with
  | zero => simp [zSignPow_zero]
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ, zSignPow_add (by norm_num), zSignPow_one, zC_neg, zC_one]

private lemma H0_eq_toLSQ_compact {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) (hax1 : 0 ≤ ax) (hax2 : ax ≤ 7)
    (shift : ℤ) (m : ℕ) (hm : 0 < m) (g : ℕ → ℤ⟦X⟧)
    (hvan : ∀ r d, d < r → (g r).coeff d = 0)
    (hterm : ∀ r : ℕ,
      zSignPow (-sx) (r : ℤ) * ∑ k ∈ Finset.range (r + 1),
        (qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + ax * (r : ℤ) + shift +
            2 * (k : ℤ) * ((r : ℤ) - (k : ℤ))) -
         qPow (2 * (r : ℤ) * ((r : ℤ) - 1) + (14 - ax) * (r : ℤ) + (14 - 2 * ax) + shift +
            2 * (k : ℤ) * ((r : ℤ) - (k : ℤ)))) =
      toLSQ ((g r).expand m (by omega))) :
    qPow shift * H0 sx ax = toLSQ ((psSum g).expand m (by omega)) := by
  ext d
  rw [coeff_H0_paired hsx ax hax1 hax2 shift d,
    toLSQ_psSum_expand_coeff m hm g hvan (d.natAbs + shift.natAbs + 12) d (by omega)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hterm r]

lemma H0_one_four :
    H0 1 4 = toLSQ ((negSubst ℤ (ramanujanPhi ℤ) * phi10 ℤ).expand 2 (by decide)) := by
  rw [phiNeg_mul_phi10_eq_compact ℤ]
  have h := H0_eq_toLSQ_compact (by norm_num : (1 : ℤ) ^ 2 = 1) 4 (by omega) (by omega) 0 2 (by decide)
    (fun r ↦ (-1 : ℤ⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
      ((X : ℤ⟦X⟧) ^ (r * (r + 1) + k * (r - k)) - X ^ (r * (r + 1) + 3 * r + 3 + k * (r - k))))
    (fun r d hd ↦ by
      rw [neg_one_pow_mul_coeff, map_sum]
      convert mul_zero _
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
      have hr : d < r * (r + 1) := by nlinarith
      rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self])
    (fun r ↦ by
      rw [map_mul, map_pow, map_neg, map_one, map_sum, map_mul, toLSQ_neg_one_pow, map_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
      rw [map_sub, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul, map_sub,
        toLSQ_X_pow, toLSQ_X_pow]
      congr 1 <;> congr 1 <;> (zify [hkr]; ring))
  simpa [qPow_zero] using h

lemma H0_one_six :
    qPow 2 * H0 1 6 = toLSQ ((negSubst ℤ (ramanujanPhi ℤ) * psi10 ℤ).expand 2 (by decide)) := by
  rw [phiNeg_mul_psi10_eq_compact ℤ]
  exact H0_eq_toLSQ_compact (by norm_num : (1 : ℤ) ^ 2 = 1) 6 (by omega) (by omega) 2 2 (by decide)
    (fun r ↦ (-1 : ℤ⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
      ((X : ℤ⟦X⟧) ^ ((r + 1) * (r + 1) + k * (r - k)) - X ^ ((r + 1) * (r + 2) + k * (r - k))))
    (fun r d hd ↦ by
      rw [neg_one_pow_mul_coeff, map_sum]
      convert mul_zero _
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hr : d < (r + 1) * (r + 1) := by nlinarith
      have hr2 : (r + 1) * (r + 1) ≤ (r + 1) * (r + 2) := by nlinarith
      rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self])
    (fun r ↦ by
      rw [map_mul, map_pow, map_neg, map_one, map_sum, map_mul, toLSQ_neg_one_pow, map_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
      rw [map_sub, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul, map_sub,
        toLSQ_X_pow, toLSQ_X_pow]
      congr 1 <;> congr 1 <;> (zify [hkr]; ring))

lemma H0_neg_three :
    H0 (-1) 3 = toLSQ (ramanujanPsi ℤ * X10 ℤ) := by
  rw [psi_mul_X10_eq_compact ℤ]
  have h := H0_eq_toLSQ_compact (by norm_num : (-1 : ℤ) ^ 2 = 1) 3 (by omega) (by omega) 0 1 (by decide)
    (fun r ↦ ∑ k ∈ Finset.range (r + 1),
      ((X : ℤ⟦X⟧) ^ (2 * r * r + r + 2 * (k * (r - k))) -
       X ^ (2 * r * r + 9 * r + 8 + 2 * (k * (r - k)))))
    (fun r d hd ↦ by
      rw [map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hr : d < 2 * r * r + r := by nlinarith
      rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self])
    (fun r ↦ by
      rw [PowerSeries.expand_one, AlgHom.id_apply, neg_neg, zSignPow_one_base, one_mul, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
      rw [map_sub, toLSQ_X_pow, toLSQ_X_pow]
      congr 1 <;> congr 1 <;> (zify [hkr]; ring))
  simpa [qPow_zero, PowerSeries.expand_one] using h

lemma H0_neg_five :
    qPow 1 * H0 (-1) 5 = toLSQ (ramanujanPsi ℤ * chi10 ℤ) := by
  rw [psi_mul_chi10_eq_compact ℤ]
  have h := H0_eq_toLSQ_compact (by norm_num : (-1 : ℤ) ^ 2 = 1) 5 (by omega) (by omega) 1 1 (by decide)
    (fun r ↦ ∑ k ∈ Finset.range (r + 1),
      ((X : ℤ⟦X⟧) ^ (2 * r * r + 3 * r + 1 + 2 * (k * (r - k))) -
       X ^ (2 * r * r + 7 * r + 5 + 2 * (k * (r - k)))))
    (fun r d hd ↦ by
      rw [map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hr : d < 2 * r * r + 3 * r + 1 := by nlinarith
      rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self])
    (fun r ↦ by
      rw [PowerSeries.expand_one, AlgHom.id_apply, neg_neg, zSignPow_one_base, one_mul, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
      rw [map_sub, toLSQ_X_pow, toLSQ_X_pow]
      congr 1 <;> congr 1 <;> (zify [hkr]; ring))
  simpa [PowerSeries.expand_one] using h

/-! ### Section 2: Direct `z = -1` Appell–Lerch Specializations from `master_H0_eq` -/

theorem phi10_appellM_neg_one :
    jTheta (-1) 0 10 (by omega) * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) *
        toLSQ (phi10 ℤ) +
      2 * qPow (-1) * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) *
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 1 10 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) =
      qPow (-1) * jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) *
        jTheta 1 1 5 (by omega) * jTheta 1 3 10 (by omega) := by
  have hm := master_H0_eq (by norm_num : (1 : ℤ) ^ 2 = 1) 4 (by omega)
  have hj4 : jTheta 1 4 4 (by omega) = 0 := by
    have hs := jTheta_shift (by norm_num : (1 : ℤ) ^ 2 = 1) 0 (by omega : (0 : ℤ) < 4)
    rw [zero_add, jTheta_zero_one (by omega), mul_zero] at hs
    exact hs
  have hj6 : jTheta 1 6 4 (by omega) = -qPow (-2) * jTheta 1 2 4 (by omega) := by
    have hs := jTheta_shift (by norm_num : (1 : ℤ) ^ 2 = 1) 2 (by omega : (0 : ℤ) < 4)
    rw [show (2 : ℤ) + 4 = 6 by norm_num, zC_one, neg_mul, one_mul] at hs
    exact hs
  have hj14 : jTheta 1 14 20 (by omega) = jTheta 1 6 20 (by omega) :=
    jTheta_sub_eq (by norm_num) 14 6 20 (by omega) (by omega)
  have hMinv : appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-2) 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) =
      qPow 2 * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 2 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) := by
    have h := appellM_inv (by norm_num : (1 : ℤ) ^ 2 = 1) 2 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega : (0 : ℤ) < 20)
    simp only [mul_neg, mul_one, neg_zero, sub_zero, zC_neg, zC_one, neg_neg, one_mul] at h
    exact h
  have hphi2 : jTheta 1 2 4 (by omega) = toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide)) :=
    jTheta_phi_neg (k := 2) (by decide)
  rw [H0_one_four, map_mul, map_mul, ← hphi2] at hm
  norm_num at hm
  rw [hj4, hj6, hj14, hMinv] at hm
  apply lsExpand_injective 2 (by decide)
  simp only [map_add, map_mul, lsExpand_jTheta, lsExpand_appellM, lsExpand_qPow, lsExpand_toLSQ,
    map_ofNat]
  norm_num
  have hq : qPow (-2) * qPow (-2) * qPow 2 = qPow (-2) := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1
  linear_combination hm - 2 * jTheta (-1) 2 10 (by omega) * jTheta 1 2 4 (by omega) *
    appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 2 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) * hq

theorem psi10_appellM_neg_one :
    jTheta (-1) 0 10 (by omega) * jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) *
        toLSQ (psi10 ℤ) +
      2 * jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) *
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 3 10 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) =
      jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 (by omega) *
        jTheta 1 2 5 (by omega) * jTheta 1 1 10 (by omega) := by
  have hm := master_H0_eq (by norm_num : (1 : ℤ) ^ 2 = 1) 6 (by omega)
  have hj8 : jTheta 1 8 4 (by omega) = 0 := by
    have hs := jTheta_shift (by norm_num : (1 : ℤ) ^ 2 = 1) 4 (by omega : (0 : ℤ) < 4)
    have hs0 := jTheta_shift (by norm_num : (1 : ℤ) ^ 2 = 1) 0 (by omega : (0 : ℤ) < 4)
    rw [zero_add, jTheta_zero_one (by omega), mul_zero] at hs0
    rw [show (4 : ℤ) + 4 = 8 by norm_num, hs0, mul_zero] at hs
    exact hs
  have hj6 : jTheta 1 6 4 (by omega) = -qPow (-2) * jTheta 1 2 4 (by omega) := by
    have hs := jTheta_shift (by norm_num : (1 : ℤ) ^ 2 = 1) 2 (by omega : (0 : ℤ) < 4)
    rw [show (2 : ℤ) + 4 = 6 by norm_num, zC_one, neg_mul, one_mul] at hs
    exact hs
  have hj18 : jTheta 1 18 20 (by omega) = jTheta 1 2 20 (by omega) :=
    jTheta_sub_eq (by norm_num) 18 2 20 (by omega) (by omega)
  have hphi2 : jTheta 1 2 4 (by omega) = toLSQ ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide)) :=
    jTheta_phi_neg (k := 2) (by decide)
  have hH6 : qPow 2 * H0 1 6 = jTheta 1 2 4 (by omega) * toLSQ ((psi10 ℤ).expand 2 (by decide)) := by
    rw [H0_one_six, map_mul, map_mul, ← hphi2]
  norm_num at hm
  rw [hj8, hj6, hj18] at hm
  have hm2 := congrArg (fun x ↦ qPow 2 * x) hm
  have hq : qPow 2 * qPow (-2) = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
  apply lsExpand_injective 2 (by decide)
  simp only [map_add, map_mul, lsExpand_jTheta, lsExpand_appellM, lsExpand_toLSQ,
    map_ofNat]
  norm_num
  have hH6' : jTheta (-1) 0 20 (by omega) * jTheta (-1) 4 10 (by omega) * (qPow 2 * H0 1 6) =
      jTheta (-1) 0 20 (by omega) * jTheta (-1) 4 10 (by omega) * jTheta 1 2 4 (by omega) *
        toLSQ ((psi10 ℤ).expand 2 (by decide)) := by rw [hH6]; ring
  linear_combination hm2 - hH6' -
    2 * jTheta (-1) 4 10 (by omega) * jTheta 1 2 4 (by omega) *
      appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 6 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) * hq +
    jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 (by omega) * jTheta 1 4 10 (by omega) *
      jTheta 1 2 20 (by omega) * hq

theorem X10_appellM_neg_one_base20 :
    jTheta (-1) 0 20 (by omega) * jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) *
        toLSQ (X10 ℤ) -
      2 * jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) *
        appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 9 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) +
      2 * qPow (-2) * jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) *
        appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 1 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) =
      qPow (-2) * jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 (by omega) *
        jTheta (-1) 1 10 (by omega) * jTheta 1 12 20 (by omega) := by
  have hm := master_H0_eq (by norm_num : (-1 : ℤ) ^ 2 = 1) 3 (by omega)
  have hj3 : jTheta (-1) 3 4 (by omega) = jTheta (-1) 1 4 (by omega) :=
    jTheta_sub_eq (by norm_num) 3 1 4 (by omega) (by omega)
  have hj5 : jTheta (-1) 5 4 (by omega) = qPow (-1) * jTheta (-1) 1 4 (by omega) := by
    have hs := jTheta_shift (by norm_num : (-1 : ℤ) ^ 2 = 1) 1 (by omega : (0 : ℤ) < 4)
    rw [show (1 : ℤ) + 4 = 5 by norm_num, zC_neg, zC_one, neg_neg, one_mul] at hs
    exact hs
  have hMinv : appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) (-1) 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) =
      -qPow 1 * appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 1 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) := by
    have h := appellM_inv (by norm_num : (-1 : ℤ) ^ 2 = 1) 1 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega : (0 : ℤ) < 20)
    rw [show (-1 : ℤ) * (-1) = 1 by norm_num, neg_zero, sub_zero, zC_one, neg_mul, one_mul] at h
    exact h
  rw [H0_neg_three, map_mul, ← jTheta_neg_one_1_4_eq_psi] at hm
  norm_num at hm
  rw [hj3, hj5, hMinv] at hm
  have hq : qPow (-2) * qPow (-1) * qPow 1 = qPow (-2) := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1
  linear_combination hm - 2 * jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) *
    appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 1 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) * hq

theorem chi10_appellM_neg_one_base20 :
    jTheta (-1) 0 20 (by omega) * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
        toLSQ (chi10 ℤ) -
      2 * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
        appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 7 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) +
      2 * qPow (-1) * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
        appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 3 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) =
      qPow (-1) * jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 (by omega) *
        jTheta (-1) 3 10 (by omega) * jTheta 1 16 20 (by omega) := by
  have hm := master_H0_eq (by norm_num : (-1 : ℤ) ^ 2 = 1) 5 (by omega)
  have hj5 : jTheta (-1) 5 4 (by omega) = qPow (-1) * jTheta (-1) 1 4 (by omega) := by
    have hs := jTheta_shift (by norm_num : (-1 : ℤ) ^ 2 = 1) 1 (by omega : (0 : ℤ) < 4)
    rw [show (1 : ℤ) + 4 = 5 by norm_num, zC_neg, zC_one, neg_neg, one_mul] at hs
    exact hs
  have hj7 : jTheta (-1) 7 4 (by omega) = qPow (-3) * jTheta (-1) 1 4 (by omega) := by
    have hs := jTheta_shift (by norm_num : (-1 : ℤ) ^ 2 = 1) 3 (by omega : (0 : ℤ) < 4)
    have hj3 : jTheta (-1) 3 4 (by omega) = jTheta (-1) 1 4 (by omega) :=
      jTheta_sub_eq (by norm_num) 3 1 4 (by omega) (by omega)
    rw [show (3 : ℤ) + 4 = 7 by norm_num, zC_neg, zC_one, neg_neg, one_mul, hj3] at hs
    exact hs
  have hMinv : appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) (-3) 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) =
      -qPow 3 * appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 3 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) := by
    have h := appellM_inv (by norm_num : (-1 : ℤ) ^ 2 = 1) 3 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega : (0 : ℤ) < 20)
    rw [show (-1 : ℤ) * (-1) = 1 by norm_num, neg_zero, sub_zero, zC_one, neg_mul, one_mul] at h
    exact h
  have hH5 : qPow 1 * H0 (-1) 5 = jTheta (-1) 1 4 (by omega) * toLSQ (chi10 ℤ) := by
    rw [H0_neg_five, map_mul, ← jTheta_neg_one_1_4_eq_psi]
  norm_num at hm
  rw [hj5, hj7, hMinv] at hm
  have hm1 := congrArg (fun x ↦ qPow 1 * x) hm
  have hq1 : qPow 1 * qPow (-1) = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
  have hq2 : qPow 1 * qPow (-2) = qPow (-1) := by rw [qPow_mul_qPow]; congr 1
  have hq3 : qPow 1 * qPow (-2) * qPow (-3) * qPow 3 = qPow (-1) := by
    rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; congr 1
  have hH5' : jTheta (-1) 0 20 (by omega) * jTheta 1 3 10 (by omega) * (qPow 1 * H0 (-1) 5) =
      jTheta (-1) 0 20 (by omega) * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
        toLSQ (chi10 ℤ) := by rw [hH5]; ring
  linear_combination hm1 - hH5' +
    2 * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 7 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) * hq1 -
    2 * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 3 20 (by norm_num : (-1 : ℤ) ^ 2 = 1) 0 (by omega) * hq3 +
    jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 (by omega) * jTheta (-1) 3 10 (by omega) *
      jTheta 1 16 20 (by omega) * hq2

/-! ### Section 3: Zero-Theta Appell–Lerch Representations for `φ₁₀, ψ₁₀, X₁₀, χ₁₀` -/

private lemma jTheta_core_base10 :
    jTheta (-1) 0 10 (by omega) * jTheta (-1) 2 10 (by omega) * jTheta 1 2 10 (by omega) *
        jTheta (-1) 4 10 (by omega) * jTheta 1 4 10 (by omega) =
      (toLSQ (eulerProdPow ℤ 10)) ^ 3 *
        (jTheta 1 1 10 (by omega) * jTheta (-1) 3 10 (by omega) +
         jTheta 1 3 10 (by omega) * jTheta (-1) 1 10 (by omega)) := by
  set J10 := toLSQ (eulerProdPow ℤ 10)
  set J20 := toLSQ (eulerProdPow ℤ 20)
  have h1 := jTheta_neg_one_zero_mul_euler 10 (by decide)
  have h2 := jTheta_neg_mul (by norm_num : (1 : ℤ) ^ 2 = 1) 2 (by omega : (0 : ℤ) < 10)
  have h4 := jTheta_neg_mul (by norm_num : (1 : ℤ) ^ 2 = 1) 4 (by omega : (0 : ℤ) < 10)
  have hadd := jTheta_sign_add (by norm_num : (1 : ℤ) ^ 2 = 1) (by norm_num : (1 : ℤ) ^ 2 = 1)
    1 3 (by omega : (0 : ℤ) < 10)
  norm_num at h1 h2 h4 hadd
  have hj12 : jTheta 1 12 20 (by omega) = jTheta 1 8 20 (by omega) :=
    jTheta_sub_eq (by norm_num) 12 8 20 (by omega) (by omega)
  rw [hj12] at hadd
  have hne : J10 * J20 ^ 2 ≠ 0 :=
    mul_ne_zero (toLSQ_eulerProdPow_ne_zero 10 (by decide))
      (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 20 (by decide)))
  apply mul_left_cancel₀ hne
  calc J10 * J20 ^ 2 * (jTheta (-1) 0 10 (by omega) * jTheta (-1) 2 10 (by omega) *
          jTheta 1 2 10 (by omega) * jTheta (-1) 4 10 (by omega) * jTheta 1 4 10 (by omega))
      = (jTheta (-1) 0 10 (by omega) * J10) *
        (J20 * jTheta 1 2 10 (by omega) * jTheta (-1) 2 10 (by omega)) *
        (J20 * jTheta 1 4 10 (by omega) * jTheta (-1) 4 10 (by omega)) := by ring
    _ = (2 * J20 ^ 2) * (J10 ^ 2 * jTheta 1 4 20 (by omega)) *
        (J10 ^ 2 * jTheta 1 8 20 (by omega)) := by rw [h1, h2, h4]
    _ = J10 * J20 ^ 2 * (J10 ^ 3 * (2 * jTheta 1 4 20 (by omega) * jTheta 1 8 20 (by omega))) := by ring
    _ = _ := by rw [← hadd]; ring

private lemma jTheta_core_base20 :
    jTheta (-1) 0 20 (by omega) * jTheta (-1) 4 20 (by omega) * jTheta 1 4 20 (by omega) *
        jTheta (-1) 8 20 (by omega) * jTheta 1 8 20 (by omega) =
      2 * (toLSQ (eulerProdPow ℤ 20)) ^ 3 *
        jTheta 1 8 40 (by omega) * jTheta 1 16 40 (by omega) := by
  set J20 := toLSQ (eulerProdPow ℤ 20)
  set J40 := toLSQ (eulerProdPow ℤ 40)
  have h1 := jTheta_neg_one_zero_mul_euler 20 (by decide)
  have h4 := jTheta_neg_mul (by norm_num : (1 : ℤ) ^ 2 = 1) 4 (by omega : (0 : ℤ) < 20)
  have h8 := jTheta_neg_mul (by norm_num : (1 : ℤ) ^ 2 = 1) 8 (by omega : (0 : ℤ) < 20)
  norm_num at h1 h4 h8
  have hne : J20 * J40 ^ 2 ≠ 0 :=
    mul_ne_zero (toLSQ_eulerProdPow_ne_zero 20 (by decide))
      (pow_ne_zero 2 (toLSQ_eulerProdPow_ne_zero 40 (by decide)))
  apply mul_left_cancel₀ hne
  calc J20 * J40 ^ 2 * (jTheta (-1) 0 20 (by omega) * jTheta (-1) 4 20 (by omega) *
          jTheta 1 4 20 (by omega) * jTheta (-1) 8 20 (by omega) * jTheta 1 8 20 (by omega))
      = (jTheta (-1) 0 20 (by omega) * J20) *
        (J40 * jTheta 1 4 20 (by omega) * jTheta (-1) 4 20 (by omega)) *
        (J40 * jTheta 1 8 20 (by omega) * jTheta (-1) 8 20 (by omega)) := by ring
    _ = (2 * J40 ^ 2) * (J20 ^ 2 * jTheta 1 8 40 (by omega)) *
        (J20 ^ 2 * jTheta 1 16 40 (by omega)) := by rw [h1, h4, h8]
    _ = _ := by ring

/-- **Zero-theta Appell–Lerch form of `φ₁₀(q)`**:
`j(q²; q¹⁰) φ₁₀(q) = -q⁻¹ (M(q, 10, q²) + M(q, 10, q⁸))`. -/
theorem phi10_eq_appellM_28 :
    jTheta 1 2 10 (by omega) * toLSQ (phi10 ℤ) =
      -qPow (-1) *
        (appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 1 10 (by norm_num : (1 : ℤ) ^ 2 = 1) 2 (by omega) +
         appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 1 10 (by norm_num : (1 : ℤ) ^ 2 = 1) 8 (by omega)) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h10 : (0 : ℤ) < 10 := by omega
  have hc2 := appellM_change_z h1 1 h1 hm1 2 0 h10 (by omega) (by omega) (by omega)
  have hc8 := appellM_change_z h1 1 h1 hm1 8 0 h10 (by omega) (by omega) (by omega)
  norm_num at hc2 hc8
  have hj8 : jTheta 1 8 10 h10 = jTheta 1 2 10 h10 := jTheta_sub_eq h1 8 2 10 h10 (by omega)
  have hjm8 : jTheta (-1) 8 10 h10 = jTheta (-1) 2 10 h10 := jTheta_sub_eq hm1 8 2 10 h10 (by omega)
  have hj9 : jTheta 1 9 10 h10 = jTheta 1 1 10 h10 := jTheta_sub_eq h1 9 1 10 h10 (by omega)
  have hjm9 : jTheta (-1) 9 10 h10 = jTheta (-1) 1 10 h10 := jTheta_sub_eq hm1 9 1 10 h10 (by omega)
  rw [hj8, hjm8, hj9, hjm9] at hc8
  -- Split j(-1; 2), j(q; 2), j(q; 5), j(-q; 5) into base-10 factors
  have hsp_m1 := jTheta_split5 hm1 0 2 (by omega)
  have hsp_q1 := jTheta_split5 h1 1 2 (by omega)
  have hsp_5p := jTheta_split2 h1 1 (by omega : (0 : ℤ) < 5)
  have hsp_5m := jTheta_split2 hm1 1 (by omega : (0 : ℤ) < 5)
  norm_num at hsp_m1 hsp_q1 hsp_5p hsp_5m
  have hjm6 : jTheta (-1) 6 10 h10 = jTheta (-1) 4 10 h10 := jTheta_sub_eq hm1 6 4 10 h10 (by omega)
  have hj6 : jTheta 1 6 10 h10 = jTheta 1 4 10 h10 := jTheta_sub_eq h1 6 4 10 h10 (by omega)
  have hj7 : jTheta 1 7 10 h10 = jTheta 1 3 10 h10 := jTheta_sub_eq h1 7 3 10 h10 (by omega)
  rw [hjm6, hjm8] at hsp_m1
  rw [hj7, hj9] at hsp_q1
  rw [hj6] at hsp_5p
  rw [hjm6] at hsp_5m
  set J10 := toLSQ (eulerProdPow ℤ 10)
  have hth : jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 h10 * jTheta 1 1 5 (by omega) *
        jTheta 1 3 10 h10 * jTheta 1 2 10 h10 * jTheta 1 3 10 h10 * jTheta 1 1 10 h10 *
        jTheta (-1) 1 10 h10 =
      jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * J10 ^ 3 * jTheta (-1) 2 10 h10 *
        (jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10 + jTheta 1 3 10 h10 * jTheta (-1) 1 10 h10) := by
    apply mul_left_cancel₀ (pow_ne_zero 7 (toLSQ_eulerProdPow_ne_zero 10 (by decide)))
    calc J10 ^ 7 * (jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 h10 * jTheta 1 1 5 (by omega) *
            jTheta 1 3 10 h10 * jTheta 1 2 10 h10 * jTheta 1 3 10 h10 * jTheta 1 1 10 h10 *
            jTheta (-1) 1 10 h10)
        = (J10 ^ 5 * jTheta (-1) 0 2 (by omega)) * (J10 ^ 2 * jTheta 1 1 5 (by omega)) *
            jTheta 1 5 10 h10 * jTheta 1 3 10 h10 ^ 2 * jTheta 1 2 10 h10 *
            jTheta 1 1 10 h10 * jTheta (-1) 1 10 h10 := by ring
      _ = (toLSQ (eulerProdPow ℤ 2) * jTheta (-1) 0 10 h10 * jTheta (-1) 2 10 h10 *
            jTheta (-1) 4 10 h10 * jTheta (-1) 4 10 h10 * jTheta (-1) 2 10 h10) *
          (toLSQ (eulerProdPow ℤ 5) * jTheta 1 1 10 h10 * jTheta 1 4 10 h10) *
          jTheta 1 5 10 h10 * jTheta 1 3 10 h10 ^ 2 * jTheta 1 2 10 h10 *
          jTheta 1 1 10 h10 * jTheta (-1) 1 10 h10 := by rw [hsp_m1, hsp_5p]
      _ = toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) * jTheta 1 1 10 h10 ^ 2 *
          jTheta 1 3 10 h10 ^ 2 * jTheta 1 5 10 h10 * jTheta (-1) 1 10 h10 *
          jTheta (-1) 2 10 h10 * jTheta (-1) 4 10 h10 *
          (jTheta (-1) 0 10 h10 * jTheta (-1) 2 10 h10 * jTheta 1 2 10 h10 *
            jTheta (-1) 4 10 h10 * jTheta 1 4 10 h10) := by ring
      _ = toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) * jTheta 1 1 10 h10 ^ 2 *
          jTheta 1 3 10 h10 ^ 2 * jTheta 1 5 10 h10 * jTheta (-1) 1 10 h10 *
          jTheta (-1) 2 10 h10 * jTheta (-1) 4 10 h10 *
          (J10 ^ 3 * (jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10 +
            jTheta 1 3 10 h10 * jTheta (-1) 1 10 h10)) := by rw [jTheta_core_base10]
      _ = (toLSQ (eulerProdPow ℤ 5) * jTheta (-1) 1 10 h10 * jTheta (-1) 4 10 h10) *
          (toLSQ (eulerProdPow ℤ 2) * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
            jTheta 1 5 10 h10 * jTheta 1 3 10 h10 * jTheta 1 1 10 h10) *
          J10 ^ 3 * jTheta (-1) 2 10 h10 *
          (jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10 +
            jTheta 1 3 10 h10 * jTheta (-1) 1 10 h10) := by ring
      _ = (J10 ^ 2 * jTheta (-1) 1 5 (by omega)) * (J10 ^ 5 * jTheta 1 1 2 (by omega)) *
          J10 ^ 3 * jTheta (-1) 2 10 h10 *
          (jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10 +
            jTheta 1 3 10 h10 * jTheta (-1) 1 10 h10) := by rw [← hsp_5m, ← hsp_q1]
      _ = _ := by ring
  have hmain := phi10_appellM_neg_one
  have hne : jTheta (-1) 0 10 h10 * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) *
      jTheta 1 3 10 h10 * jTheta 1 1 10 h10 * jTheta (-1) 1 10 h10 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
    · exact jTheta_ne_zero hm1 0 h10 (by omega)
    · exact jTheta_ne_zero hm1 1 (by omega) (by omega)
    · exact jTheta_ne_zero h1 1 (by omega) (by omega)
    · exact jTheta_ne_zero h1 3 h10 (by omega)
    · exact jTheta_ne_zero h1 1 h10 (by omega)
    · exact jTheta_ne_zero hm1 1 h10 (by omega)
  apply mul_left_cancel₀ hne
  linear_combination
    jTheta 1 2 10 h10 * jTheta 1 3 10 h10 * jTheta 1 1 10 h10 * jTheta (-1) 1 10 h10 * hmain +
    qPow (-1) * hth +
    qPow (-1) * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 1 10 h10 * hc2 +
    qPow (-1) * jTheta (-1) 1 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 3 10 h10 * hc8

/-- **Zero-theta Appell–Lerch form of `ψ₁₀(q)`**:
`j(q⁴; q¹⁰) ψ₁₀(q) = -(M(q³, 10, q⁴) + M(q³, 10, q⁶))`. -/
theorem psi10_eq_appellM_46 :
    jTheta 1 4 10 (by omega) * toLSQ (psi10 ℤ) =
      -(appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 3 10 (by norm_num : (1 : ℤ) ^ 2 = 1) 4 (by omega) +
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 3 10 (by norm_num : (1 : ℤ) ^ 2 = 1) 6 (by omega)) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h10 : (0 : ℤ) < 10 := by omega
  have hc4 := appellM_change_z h1 3 h1 hm1 4 0 h10 (by omega) (by omega) (by omega)
  have hc6 := appellM_change_z h1 3 h1 hm1 6 0 h10 (by omega) (by omega) (by omega)
  norm_num at hc4 hc6
  have hj6 : jTheta 1 6 10 h10 = jTheta 1 4 10 h10 := jTheta_sub_eq h1 6 4 10 h10 (by omega)
  have hjm6 : jTheta (-1) 6 10 h10 = jTheta (-1) 4 10 h10 := jTheta_sub_eq hm1 6 4 10 h10 (by omega)
  have hj7 : jTheta 1 7 10 h10 = jTheta 1 3 10 h10 := jTheta_sub_eq h1 7 3 10 h10 (by omega)
  have hjm7 : jTheta (-1) 7 10 h10 = jTheta (-1) 3 10 h10 := jTheta_sub_eq hm1 7 3 10 h10 (by omega)
  have hj9 : jTheta 1 9 10 h10 = jTheta 1 1 10 h10 := jTheta_sub_eq h1 9 1 10 h10 (by omega)
  have hjm9 : jTheta (-1) 9 10 h10 = jTheta (-1) 1 10 h10 := jTheta_sub_eq hm1 9 1 10 h10 (by omega)
  have hjm8 : jTheta (-1) 8 10 h10 = jTheta (-1) 2 10 h10 := jTheta_sub_eq hm1 8 2 10 h10 (by omega)
  rw [hj7, hjm7] at hc4
  rw [hj6, hjm6, hj9, hjm9] at hc6
  have hsp_m1 := jTheta_split5 hm1 0 2 (by omega)
  have hsp_q1 := jTheta_split5 h1 1 2 (by omega)
  have hsp_5p := jTheta_split2 h1 2 (by omega : (0 : ℤ) < 5)
  have hsp_5m := jTheta_split2 hm1 2 (by omega : (0 : ℤ) < 5)
  norm_num at hsp_m1 hsp_q1 hsp_5p hsp_5m
  rw [hjm6, hjm8] at hsp_m1
  rw [hj7, hj9] at hsp_q1
  rw [hj7] at hsp_5p
  rw [hjm7] at hsp_5m
  set J10 := toLSQ (eulerProdPow ℤ 10)
  have hth : jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 h10 * jTheta 1 2 5 (by omega) *
        jTheta 1 1 10 h10 * jTheta 1 4 10 h10 * jTheta 1 3 10 h10 * jTheta 1 1 10 h10 *
        jTheta (-1) 3 10 h10 =
      jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * J10 ^ 3 * jTheta (-1) 4 10 h10 *
        (jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10 + jTheta 1 3 10 h10 * jTheta (-1) 1 10 h10) := by
    apply mul_left_cancel₀ (pow_ne_zero 7 (toLSQ_eulerProdPow_ne_zero 10 (by decide)))
    calc J10 ^ 7 * (jTheta (-1) 0 2 (by omega) * jTheta 1 5 10 h10 * jTheta 1 2 5 (by omega) *
            jTheta 1 1 10 h10 * jTheta 1 4 10 h10 * jTheta 1 3 10 h10 * jTheta 1 1 10 h10 *
            jTheta (-1) 3 10 h10)
        = (J10 ^ 5 * jTheta (-1) 0 2 (by omega)) * (J10 ^ 2 * jTheta 1 2 5 (by omega)) *
            jTheta 1 5 10 h10 * jTheta 1 1 10 h10 ^ 2 * jTheta 1 4 10 h10 *
            jTheta 1 3 10 h10 * jTheta (-1) 3 10 h10 := by ring
      _ = (toLSQ (eulerProdPow ℤ 2) * jTheta (-1) 0 10 h10 * jTheta (-1) 2 10 h10 *
            jTheta (-1) 4 10 h10 * jTheta (-1) 4 10 h10 * jTheta (-1) 2 10 h10) *
          (toLSQ (eulerProdPow ℤ 5) * jTheta 1 2 10 h10 * jTheta 1 3 10 h10) *
          jTheta 1 5 10 h10 * jTheta 1 1 10 h10 ^ 2 * jTheta 1 4 10 h10 *
          jTheta 1 3 10 h10 * jTheta (-1) 3 10 h10 := by rw [hsp_m1, hsp_5p]
      _ = toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) * jTheta 1 1 10 h10 ^ 2 *
          jTheta 1 3 10 h10 ^ 2 * jTheta 1 5 10 h10 * jTheta (-1) 3 10 h10 *
          jTheta (-1) 2 10 h10 * jTheta (-1) 4 10 h10 *
          (jTheta (-1) 0 10 h10 * jTheta (-1) 2 10 h10 * jTheta 1 2 10 h10 *
            jTheta (-1) 4 10 h10 * jTheta 1 4 10 h10) := by ring
      _ = toLSQ (eulerProdPow ℤ 2) * toLSQ (eulerProdPow ℤ 5) * jTheta 1 1 10 h10 ^ 2 *
          jTheta 1 3 10 h10 ^ 2 * jTheta 1 5 10 h10 * jTheta (-1) 3 10 h10 *
          jTheta (-1) 2 10 h10 * jTheta (-1) 4 10 h10 *
          (J10 ^ 3 * (jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10 +
            jTheta 1 3 10 h10 * jTheta (-1) 1 10 h10)) := by rw [jTheta_core_base10]
      _ = (toLSQ (eulerProdPow ℤ 5) * jTheta (-1) 2 10 h10 * jTheta (-1) 3 10 h10) *
          (toLSQ (eulerProdPow ℤ 2) * jTheta 1 1 10 h10 * jTheta 1 3 10 h10 *
            jTheta 1 5 10 h10 * jTheta 1 3 10 h10 * jTheta 1 1 10 h10) *
          J10 ^ 3 * jTheta (-1) 4 10 h10 *
          (jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10 +
            jTheta 1 3 10 h10 * jTheta (-1) 1 10 h10) := by ring
      _ = (J10 ^ 2 * jTheta (-1) 2 5 (by omega)) * (J10 ^ 5 * jTheta 1 1 2 (by omega)) *
          J10 ^ 3 * jTheta (-1) 4 10 h10 *
          (jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10 +
            jTheta 1 3 10 h10 * jTheta (-1) 1 10 h10) := by rw [← hsp_5m, ← hsp_q1]
      _ = _ := by ring
  have hmain := psi10_appellM_neg_one
  have hne : jTheta (-1) 0 10 h10 * jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) *
      jTheta 1 3 10 h10 * jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
    · exact jTheta_ne_zero hm1 0 h10 (by omega)
    · exact jTheta_ne_zero hm1 2 (by omega) (by omega)
    · exact jTheta_ne_zero h1 1 (by omega) (by omega)
    · exact jTheta_ne_zero h1 3 h10 (by omega)
    · exact jTheta_ne_zero h1 1 h10 (by omega)
    · exact jTheta_ne_zero hm1 3 h10 (by omega)
  apply mul_left_cancel₀ hne
  linear_combination
    jTheta 1 4 10 h10 * jTheta 1 3 10 h10 * jTheta 1 1 10 h10 * jTheta (-1) 3 10 h10 * hmain +
    hth +
    jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 1 10 h10 * hc4 +
    jTheta (-1) 2 5 (by omega) * jTheta 1 1 2 (by omega) * jTheta 1 3 10 h10 * hc6

private lemma appellM_neg_inv_20 (ax az : ℤ) :
    appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) (-ax) 20 (by norm_num : (1 : ℤ) ^ 2 = 1) az (by omega) =
      -qPow ax * appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) ax 20 (by norm_num : (1 : ℤ) ^ 2 = 1) (20 - az) (by omega) := by
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have h20 : (0 : ℤ) < 20 := by omega
  have hinv := appellM_inv hm1 ax h1 (-az) h20
  have hsh := appellM_shift_z hm1 ax h1 (-az) h20
  rw [neg_neg, show (-1 : ℤ) * 1 = -1 by norm_num, zC_neg, zC_one, neg_neg, one_mul,
    show ax - -az = ax + az by ring] at hinv
  rw [zC_one, neg_mul, one_mul, neg_neg, show -az + 20 = 20 - az by ring] at hsh
  have hq : qPow (ax + az) = qPow ax * qPow az := qPow_add ax az
  rw [hinv, hq]
  calc qPow ax * qPow az * appellM hm1 ax 20 h1 (-az) h20
      = -qPow ax * (-qPow az * appellM hm1 ax 20 h1 (-az) h20) := by ring
    _ = -qPow ax * appellM hm1 ax 20 h1 (20 - az) h20 := by rw [← hsh]

/-- **Zero-theta Appell–Lerch form of `X₁₀(q)`**:
`j(q; q⁵) X₁₀(q) = M(-q², 5, q) + M(-q², 5, q⁴)`. -/
theorem X10_eq_appellM_14 :
    jTheta 1 1 5 (by omega) * toLSQ (X10 ℤ) =
      appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 2 5 (by norm_num : (1 : ℤ) ^ 2 = 1) 1 (by omega) +
      appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 2 5 (by norm_num : (1 : ℤ) ^ 2 = 1) 4 (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h5 : (0 : ℤ) < 5 := by omega
  have h20 : (0 : ℤ) < 20 := by omega
  -- Step 1: 2-dissect M(-q², 5, q) and M(-q², 5, q⁴); BOTH D2 theta errors vanish (j(q⁵; 5) = j(q¹⁰; 5) = 0)!
  have hd1 := appellM_dissect2 hm1 2 h5 h1 1 (by omega) (by omega)
  have hd4 := appellM_dissect2 hm1 2 h5 h1 4 (by omega) (by omega)
  norm_num at hd1 hd4
  have hj5_5 : jTheta 1 5 5 h5 = 0 := by
    have h := jTheta_shift h1 0 h5; rw [zero_add, jTheta_zero_one h5, mul_zero] at h; exact h
  have hj5_10 : jTheta 1 10 5 h5 = 0 := by
    have h := jTheta_shift h1 5 h5; rw [show (5 : ℤ) + 5 = 10 by norm_num, hj5_5, mul_zero] at h; exact h
  simp only [hj5_5, mul_zero, zero_mul] at hd1
  simp only [hj5_10, mul_zero, zero_mul] at hd4
  have hfac1_ne : jTheta (-1) 3 5 h5 * jTheta (-1) 13 20 h20 * jTheta (-1) 3 20 h20 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (jTheta_ne_zero hm1 3 h5 (by omega))
      (jTheta_ne_zero hm1 13 h20 (by omega))) (jTheta_ne_zero hm1 3 h20 (by omega))
  have hfac4_ne : jTheta (-1) 6 5 h5 * jTheta (-1) 25 20 h20 * jTheta (-1) 15 20 h20 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (jTheta_ne_zero hm1 6 h5 (by omega))
      (jTheta_ne_zero hm1 25 h20 (by omega))) (jTheta_ne_zero hm1 15 h20 (by omega))
  have hm1_eq := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hfac1_ne)
  have hm4_eq := sub_eq_zero.mp ((mul_eq_zero.mp hd4).resolve_left hfac4_ne)
  have hj5_4 : jTheta 1 4 5 h5 = jTheta 1 1 5 h5 := jTheta_sub_eq h1 4 1 5 h5 (by omega)
  have hj20_16 : jTheta 1 16 20 h20 = jTheta 1 4 20 h20 := jTheta_sub_eq h1 16 4 20 h20 (by omega)
  rw [appellM_neg_inv_20 1 4] at hm1_eq
  rw [hj5_4, hj20_16, appellM_neg_inv_20 1 16] at hm4_eq
  norm_num at hm1_eq hm4_eq
  have hq31 : qPow (-3) * qPow 1 = qPow (-2) := by rw [qPow_mul_qPow]; congr 1
  -- Combine hm1_eq + hm4_eq:
  have hpair : jTheta 1 4 20 h20 * (appellM hm1 2 5 h1 1 h5 + appellM hm1 2 5 h1 4 h5) =
      jTheta 1 1 5 h5 * (appellM hm1 9 20 h1 4 h20 + appellM hm1 9 20 h1 16 h20 -
        qPow (-2) * (appellM hm1 1 20 h1 4 h20 + appellM hm1 1 20 h1 16 h20)) := by
    linear_combination hm1_eq + hm4_eq -
      jTheta 1 1 5 h5 * (appellM hm1 1 20 h1 16 h20 + appellM hm1 1 20 h1 4 h20) * hq31
  -- Step 2: Change z from (q^4, q^{16}) to -1 for ax = 9 and ax = 1 at base Q = 20
  have hc9_4 := appellM_change_z hm1 9 h1 hm1 4 0 h20 (by omega) (by omega) (by omega)
  have hc9_16 := appellM_change_z hm1 9 h1 hm1 16 0 h20 (by omega) (by omega) (by omega)
  have hc1_4 := appellM_change_z hm1 1 h1 hm1 4 0 h20 (by omega) (by omega) (by omega)
  have hc1_16 := appellM_change_z hm1 1 h1 hm1 16 0 h20 (by omega) (by omega) (by omega)
  norm_num at hc9_4 hc9_16 hc1_4 hc1_16
  have hj_m13 : jTheta (-1) 13 20 h20 = jTheta (-1) 7 20 h20 := jTheta_sub_eq hm1 13 7 20 h20 (by omega)
  have hj_13 : jTheta 1 13 20 h20 = jTheta 1 7 20 h20 := jTheta_sub_eq h1 13 7 20 h20 (by omega)
  have hj_m16 : jTheta (-1) 16 20 h20 = jTheta (-1) 4 20 h20 := jTheta_sub_eq hm1 16 4 20 h20 (by omega)
  have hj_m17 : jTheta (-1) 17 20 h20 = jTheta (-1) 3 20 h20 := jTheta_sub_eq hm1 17 3 20 h20 (by omega)
  have hj_17 : jTheta 1 17 20 h20 = jTheta 1 3 20 h20 := jTheta_sub_eq h1 17 3 20 h20 (by omega)
  have hj_m25 : jTheta (-1) 25 20 h20 = qPow (-5) * jTheta (-1) 5 20 h20 := by
    have h := jTheta_shift hm1 5 h20; rw [show (5 : ℤ) + 20 = 25 by norm_num, zC_neg, zC_one, neg_neg, one_mul] at h; exact h
  have hj_25 : jTheta 1 25 20 h20 = -qPow (-5) * jTheta 1 5 20 h20 := by
    have h := jTheta_shift h1 5 h20; rw [show (5 : ℤ) + 20 = 25 by norm_num, zC_one, neg_mul, one_mul] at h; exact h
  rw [hj_m13, hj_13] at hc9_4
  rw [hj20_16, hj_m16, hj_m25, hj_25] at hc9_16
  rw [hj20_16, hj_m16, hj_m17, hj_17] at hc1_16
  have hc9_16' : jTheta (-1) 5 20 h20 * jTheta 1 9 20 h20 *
      (jTheta (-1) 0 20 h20 * appellM hm1 9 20 h1 16 h20 -
       jTheta 1 4 20 h20 * appellM hm1 9 20 hm1 0 h20) =
      (toLSQ (eulerProdPow ℤ 20)) ^ 3 * jTheta (-1) 4 20 h20 * jTheta 1 5 20 h20 := by
    apply mul_left_cancel₀ (qPow_ne_zero (-5))
    linear_combination hc9_16
  -- Step 3: Pure base-20/40 Schröter theta collapse
  set J20 := toLSQ (eulerProdPow ℤ 20)
  have hbr1 : jTheta 1 7 20 h20 * jTheta (-1) 5 20 h20 - jTheta (-1) 7 20 h20 * jTheta 1 5 20 h20 =
      2 * qPow 5 * jTheta 1 2 40 (by omega) * jTheta 1 8 40 (by omega) := by
    have h := jTheta_sign_sub h1 h1 5 7 h20
    norm_num at h
    have hj32 : jTheta 1 32 40 (by omega) = jTheta 1 8 40 (by omega) :=
      jTheta_sub_eq h1 32 8 40 (by omega) (by omega)
    rw [hj32] at h; linear_combination h
  have hbr2 : jTheta 1 5 20 h20 * jTheta (-1) 3 20 h20 + jTheta (-1) 5 20 h20 * jTheta 1 3 20 h20 =
      2 * jTheta 1 8 40 (by omega) * jTheta 1 18 40 (by omega) := by
    have h := jTheta_sign_add h1 h1 3 5 h20
    norm_num at h
    have hj22 : jTheta 1 22 40 (by omega) = jTheta 1 18 40 (by omega) :=
      jTheta_sub_eq h1 22 18 40 (by omega) (by omega)
    rw [hj22] at h; linear_combination h
  have hsA : jTheta 1 9 20 h20 * jTheta (-1) 7 20 h20 =
      jTheta 1 16 40 (by omega) * jTheta 1 18 40 (by omega) +
      qPow 7 * jTheta 1 4 40 (by omega) * jTheta 1 2 40 (by omega) := by
    have h := schroeter_identity h1 hm1 9 7 h20
    norm_num at h
    have h22 : jTheta 1 22 40 (by omega) = jTheta 1 18 40 (by omega) :=
      jTheta_sub_eq h1 22 18 40 (by omega) (by omega)
    have h36 : jTheta 1 36 40 (by omega) = jTheta 1 4 40 (by omega) :=
      jTheta_sub_eq h1 36 4 40 (by omega) (by omega)
    rw [h22, h36] at h; exact h
  have hsB : jTheta 1 1 20 h20 * jTheta (-1) 3 20 h20 =
      jTheta 1 4 40 (by omega) * jTheta 1 18 40 (by omega) -
      qPow 1 * jTheta 1 16 40 (by omega) * jTheta 1 2 40 (by omega) := by
    have h := schroeter_identity h1 hm1 1 3 h20
    norm_num at h
    have h24 : jTheta 1 24 40 (by omega) = jTheta 1 16 40 (by omega) :=
      jTheta_sub_eq h1 24 16 40 (by omega) (by omega)
    have hm2 : jTheta 1 (-2) 40 (by omega) = -qPow (-2) * jTheta 1 2 40 (by omega) := by
      have hn := jTheta_neg h1 2 (by omega : (0 : ℤ) < 40)
      rw [zC_one, neg_mul, one_mul] at hn
      exact hn
    have hq3 : qPow 3 * qPow (-2) = qPow 1 := by rw [qPow_mul_qPow]; congr 1
    rw [h24, hm2] at h
    linear_combination h - jTheta 1 16 40 (by omega) * jTheta 1 2 40 (by omega) * hq3
  have hsC : jTheta 1 10 20 h20 * jTheta (-1) 8 20 h20 =
      jTheta 1 18 40 (by omega) ^ 2 + qPow 8 * jTheta 1 2 40 (by omega) ^ 2 := by
    have h := schroeter_identity h1 hm1 10 8 h20
    norm_num at h
    have h22 : jTheta 1 22 40 (by omega) = jTheta 1 18 40 (by omega) :=
      jTheta_sub_eq h1 22 18 40 (by omega) (by omega)
    have h38 : jTheta 1 38 40 (by omega) = jTheta 1 2 40 (by omega) :=
      jTheta_sub_eq h1 38 2 40 (by omega) (by omega)
    rw [h22, h38] at h
    linear_combination h
  -- Combine hsA, hsB, hsC, hbr1, hbr2 with jTheta_core_base20:
  have hcol : qPow (-2) * jTheta (-1) 0 20 h20 * jTheta 1 10 20 h20 * jTheta 1 4 20 h20 *
        jTheta (-1) 4 20 h20 * jTheta 1 8 20 h20 * jTheta (-1) 8 20 h20 ^ 2 =
      J20 ^ 3 * (qPow (-2) * jTheta 1 9 20 h20 * jTheta (-1) 7 20 h20 *
          (jTheta 1 5 20 h20 * jTheta (-1) 3 20 h20 + jTheta (-1) 5 20 h20 * jTheta 1 3 20 h20) -
        jTheta 1 1 20 h20 * jTheta (-1) 3 20 h20 *
          (jTheta 1 7 20 h20 * jTheta (-1) 5 20 h20 - jTheta (-1) 7 20 h20 * jTheta 1 5 20 h20)) := by
    have hq1 : qPow (-2) * qPow 7 = qPow 5 := by rw [qPow_mul_qPow]; congr 1
    have hq2 : qPow 1 * qPow 5 = qPow (-2) * qPow 8 := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1
    rw [hbr1, hbr2]
    conv_rhs => rw [mul_assoc (qPow (-2)), hsA, hsB]
    calc qPow (-2) * jTheta (-1) 0 20 h20 * jTheta 1 10 20 h20 * jTheta 1 4 20 h20 *
            jTheta (-1) 4 20 h20 * jTheta 1 8 20 h20 * jTheta (-1) 8 20 h20 ^ 2
        = qPow (-2) * (jTheta (-1) 0 20 h20 * jTheta (-1) 4 20 h20 * jTheta 1 4 20 h20 *
            jTheta (-1) 8 20 h20 * jTheta 1 8 20 h20) *
          (jTheta 1 10 20 h20 * jTheta (-1) 8 20 h20) := by ring
      _ = qPow (-2) * (2 * J20 ^ 3 * jTheta 1 8 40 (by omega) * jTheta 1 16 40 (by omega)) *
          (jTheta 1 18 40 (by omega) ^ 2 + qPow 8 * jTheta 1 2 40 (by omega) ^ 2) := by
          rw [jTheta_core_base20, hsC]
      _ = J20 ^ 3 * (2 * qPow (-2) * jTheta 1 8 40 (by omega) * jTheta 1 16 40 (by omega) *
            jTheta 1 18 40 (by omega) ^ 2 +
          2 * (qPow (-2) * qPow 8) * jTheta 1 8 40 (by omega) * jTheta 1 16 40 (by omega) *
            jTheta 1 2 40 (by omega) ^ 2) := by ring
      _ = _ := by
          rw [← hq2]
          linear_combination
            -2 * J20 ^ 3 * jTheta 1 8 40 (by omega) * jTheta 1 4 40 (by omega) *
              jTheta 1 2 40 (by omega) * jTheta 1 18 40 (by omega) * hq1
  -- Step 4: Split j(-1; 4), j(-q; 4), j(q; 10), j(-q; 10) into base-20 factors
  have hsp_m1 := jTheta_split5 hm1 0 4 (by omega)
  have hsp_m4 := jTheta_split5 hm1 1 4 (by omega)
  have hsp_10p := jTheta_split2 h1 1 (by omega : (0 : ℤ) < 10)
  have hsp_10m := jTheta_split2 hm1 1 (by omega : (0 : ℤ) < 10)
  norm_num at hsp_m1 hsp_m4 hsp_10p hsp_10m
  have hj_m12 : jTheta (-1) 12 20 h20 = jTheta (-1) 8 20 h20 := jTheta_sub_eq hm1 12 8 20 h20 (by omega)
  have hj_12 : jTheta 1 12 20 h20 = jTheta 1 8 20 h20 := jTheta_sub_eq h1 12 8 20 h20 (by omega)
  have hj_11 : jTheta 1 11 20 h20 = jTheta 1 9 20 h20 := jTheta_sub_eq h1 11 9 20 h20 (by omega)
  have hj_m11 : jTheta (-1) 11 20 h20 = jTheta (-1) 9 20 h20 := jTheta_sub_eq hm1 11 9 20 h20 (by omega)
  rw [hj_m12, hj_m16] at hsp_m1
  rw [hj_m13, hj_m17] at hsp_m4
  rw [hj_11] at hsp_10p
  rw [hj_m11] at hsp_10m
  have hth : qPow (-2) * jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 h20 *
        jTheta (-1) 1 10 (by omega) * jTheta 1 12 20 h20 * jTheta 1 4 20 h20 *
        jTheta (-1) 7 20 h20 * jTheta 1 9 20 h20 * jTheta (-1) 5 20 h20 *
        jTheta (-1) 3 20 h20 * jTheta 1 1 20 h20 =
      jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) * J20 ^ 3 * jTheta (-1) 4 20 h20 *
        (qPow (-2) * jTheta 1 9 20 h20 * jTheta (-1) 7 20 h20 *
          (jTheta 1 5 20 h20 * jTheta (-1) 3 20 h20 + jTheta (-1) 5 20 h20 * jTheta 1 3 20 h20) -
         jTheta 1 1 20 h20 * jTheta (-1) 3 20 h20 *
          (jTheta 1 7 20 h20 * jTheta (-1) 5 20 h20 - jTheta (-1) 7 20 h20 * jTheta 1 5 20 h20)) := by
    rw [hj_12]
    apply mul_left_cancel₀ (pow_ne_zero 7 (toLSQ_eulerProdPow_ne_zero 20 (by decide)))
    calc J20 ^ 7 * (qPow (-2) * jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 h20 *
            jTheta (-1) 1 10 (by omega) * jTheta 1 8 20 h20 * jTheta 1 4 20 h20 *
            jTheta (-1) 7 20 h20 * jTheta 1 9 20 h20 * jTheta (-1) 5 20 h20 *
            jTheta (-1) 3 20 h20 * jTheta 1 1 20 h20)
        = (J20 ^ 5 * jTheta (-1) 0 4 (by omega)) * (J20 ^ 2 * jTheta (-1) 1 10 (by omega)) *
            qPow (-2) * jTheta 1 10 20 h20 * jTheta 1 8 20 h20 * jTheta 1 4 20 h20 *
            jTheta (-1) 7 20 h20 * jTheta 1 9 20 h20 * jTheta (-1) 5 20 h20 *
            jTheta (-1) 3 20 h20 * jTheta 1 1 20 h20 := by ring
      _ = (toLSQ (eulerProdPow ℤ 4) * jTheta (-1) 0 20 h20 * jTheta (-1) 4 20 h20 *
            jTheta (-1) 8 20 h20 * jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20) *
          (toLSQ (eulerProdPow ℤ 10) * jTheta (-1) 1 20 h20 * jTheta (-1) 9 20 h20) *
          qPow (-2) * jTheta 1 10 20 h20 * jTheta 1 8 20 h20 * jTheta 1 4 20 h20 *
          jTheta (-1) 7 20 h20 * jTheta 1 9 20 h20 * jTheta (-1) 5 20 h20 *
          jTheta (-1) 3 20 h20 * jTheta 1 1 20 h20 := by rw [hsp_m1, hsp_10m]
      _ = (toLSQ (eulerProdPow ℤ 10) * jTheta 1 1 20 h20 * jTheta 1 9 20 h20) *
          (toLSQ (eulerProdPow ℤ 4) * jTheta (-1) 1 20 h20 * jTheta (-1) 5 20 h20 *
            jTheta (-1) 9 20 h20 * jTheta (-1) 7 20 h20 * jTheta (-1) 3 20 h20) *
          jTheta (-1) 4 20 h20 *
          (qPow (-2) * jTheta (-1) 0 20 h20 * jTheta 1 10 20 h20 * jTheta 1 4 20 h20 *
            jTheta (-1) 4 20 h20 * jTheta 1 8 20 h20 * jTheta (-1) 8 20 h20 ^ 2) := by ring
      _ = (J20 ^ 2 * jTheta 1 1 10 (by omega)) * (J20 ^ 5 * jTheta (-1) 1 4 (by omega)) *
          jTheta (-1) 4 20 h20 * _ := by rw [← hsp_10p, ← hsp_m4, hcol]
      _ = _ := by ring
  -- Step 5: Assemble and cancel nonzero theta factors!
  have hmain := X10_appellM_neg_one_base20
  have hne : jTheta (-1) 0 20 h20 * jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta 1 4 20 h20 * jTheta (-1) 7 20 h20 * jTheta 1 9 20 h20 * jTheta (-1) 5 20 h20 *
      jTheta (-1) 3 20 h20 * jTheta 1 1 20 h20 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact jTheta_ne_zero hm1 0 h20 (by omega)
    · exact jTheta_ne_zero h1 1 (by omega) (by omega)
    · exact jTheta_ne_zero hm1 1 (by omega) (by omega)
    · exact jTheta_ne_zero h1 4 h20 (by omega)
    · exact jTheta_ne_zero hm1 7 h20 (by omega)
    · exact jTheta_ne_zero h1 9 h20 (by omega)
    · exact jTheta_ne_zero hm1 5 h20 (by omega)
    · exact jTheta_ne_zero hm1 3 h20 (by omega)
    · exact jTheta_ne_zero h1 1 h20 (by omega)
  apply mul_left_cancel₀ hne
  linear_combination
    jTheta 1 1 5 h5 * jTheta 1 4 20 h20 * jTheta (-1) 7 20 h20 * jTheta 1 9 20 h20 *
      jTheta (-1) 5 20 h20 * jTheta (-1) 3 20 h20 * jTheta 1 1 20 h20 * hmain +
    jTheta 1 1 5 h5 * hth -
    jTheta (-1) 0 20 h20 * jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta (-1) 7 20 h20 * jTheta 1 9 20 h20 * jTheta (-1) 5 20 h20 *
      jTheta (-1) 3 20 h20 * jTheta 1 1 20 h20 * hpair -
    jTheta 1 1 5 h5 * jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta (-1) 5 20 h20 * jTheta (-1) 3 20 h20 * jTheta 1 1 20 h20 * hc9_4 -
    jTheta 1 1 5 h5 * jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta (-1) 7 20 h20 * jTheta (-1) 3 20 h20 * jTheta 1 1 20 h20 * hc9_16' +
    qPow (-2) * jTheta 1 1 5 h5 * jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta (-1) 7 20 h20 * jTheta 1 9 20 h20 * jTheta (-1) 3 20 h20 * hc1_4 +
    qPow (-2) * jTheta 1 1 5 h5 * jTheta 1 1 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta (-1) 7 20 h20 * jTheta 1 9 20 h20 * jTheta (-1) 5 20 h20 * hc1_16

/-- **Zero-theta Appell–Lerch form of `χ₁₀(q)`**:
`j(q²; q⁵) χ₁₀(q) = M(-q, 5, q²) + M(-q, 5, q³)`. -/
theorem chi10_eq_appellM_23 :
    jTheta 1 2 5 (by omega) * toLSQ (chi10 ℤ) =
      appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 1 5 (by norm_num : (1 : ℤ) ^ 2 = 1) 2 (by omega) +
      appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) 1 5 (by norm_num : (1 : ℤ) ^ 2 = 1) 3 (by omega) := by
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h5 : (0 : ℤ) < 5 := by omega
  have h20 : (0 : ℤ) < 20 := by omega
  -- Step 1: 2-dissect M(-q, 5, q²) and M(-q, 5, q³); BOTH D2 theta errors vanish (j(q⁵; 5) = j(q¹⁰; 5) = 0)!
  have hd2 := appellM_dissect2 hm1 1 h5 h1 2 (by omega) (by omega)
  have hd3 := appellM_dissect2 hm1 1 h5 h1 3 (by omega) (by omega)
  norm_num at hd2 hd3
  have hj5_5 : jTheta 1 5 5 h5 = 0 := by
    have h := jTheta_shift h1 0 h5; rw [zero_add, jTheta_zero_one h5, mul_zero] at h; exact h
  have hj5_10 : jTheta 1 10 5 h5 = 0 := by
    have h := jTheta_shift h1 5 h5; rw [show (5 : ℤ) + 5 = 10 by norm_num, hj5_5, mul_zero] at h; exact h
  simp only [hj5_5, mul_zero, zero_mul] at hd2
  simp only [hj5_10, mul_zero, zero_mul] at hd3
  have hfac2_ne : jTheta (-1) 3 5 h5 * jTheta (-1) 15 20 h20 * jTheta (-1) 5 20 h20 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (jTheta_ne_zero hm1 3 h5 (by omega))
      (jTheta_ne_zero hm1 15 h20 (by omega))) (jTheta_ne_zero hm1 5 h20 (by omega))
  have hfac3_ne : jTheta (-1) 4 5 h5 * jTheta (-1) 19 20 h20 * jTheta (-1) 9 20 h20 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (jTheta_ne_zero hm1 4 h5 (by omega))
      (jTheta_ne_zero hm1 19 h20 (by omega))) (jTheta_ne_zero hm1 9 h20 (by omega))
  have hm2_eq := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_left hfac2_ne)
  have hm3_eq := sub_eq_zero.mp ((mul_eq_zero.mp hd3).resolve_left hfac3_ne)
  have hj5_3 : jTheta 1 3 5 h5 = jTheta 1 2 5 h5 := jTheta_sub_eq h1 3 2 5 h5 (by omega)
  have hj20_12 : jTheta 1 12 20 h20 = jTheta 1 8 20 h20 := jTheta_sub_eq h1 12 8 20 h20 (by omega)
  rw [appellM_neg_inv_20 3 8] at hm2_eq
  rw [hj5_3, hj20_12, appellM_neg_inv_20 3 12] at hm3_eq
  norm_num at hm2_eq hm3_eq
  have hq43 : qPow (-4) * qPow 3 = qPow (-1) := by rw [qPow_mul_qPow]; congr 1
  have hpair : jTheta 1 8 20 h20 * (appellM hm1 1 5 h1 2 h5 + appellM hm1 1 5 h1 3 h5) =
      jTheta 1 2 5 h5 * (appellM hm1 7 20 h1 8 h20 + appellM hm1 7 20 h1 12 h20 -
        qPow (-1) * (appellM hm1 3 20 h1 8 h20 + appellM hm1 3 20 h1 12 h20)) := by
    linear_combination hm2_eq + hm3_eq -
      jTheta 1 2 5 h5 * (appellM hm1 3 20 h1 12 h20 + appellM hm1 3 20 h1 8 h20) * hq43
  -- Step 2: Change z from (q^8, q^{12}) to -1 for ax = 7 and ax = 3 at base Q = 20
  have hc7_8 := appellM_change_z hm1 7 h1 hm1 8 0 h20 (by omega) (by omega) (by omega)
  have hc7_12 := appellM_change_z hm1 7 h1 hm1 12 0 h20 (by omega) (by omega) (by omega)
  have hc3_8 := appellM_change_z hm1 3 h1 hm1 8 0 h20 (by omega) (by omega) (by omega)
  have hc3_12 := appellM_change_z hm1 3 h1 hm1 12 0 h20 (by omega) (by omega) (by omega)
  norm_num at hc7_8 hc7_12 hc3_8 hc3_12
  have hj_m15 : jTheta (-1) 15 20 h20 = jTheta (-1) 5 20 h20 := jTheta_sub_eq hm1 15 5 20 h20 (by omega)
  have hj_15 : jTheta 1 15 20 h20 = jTheta 1 5 20 h20 := jTheta_sub_eq h1 15 5 20 h20 (by omega)
  have hj_m12 : jTheta (-1) 12 20 h20 = jTheta (-1) 8 20 h20 := jTheta_sub_eq hm1 12 8 20 h20 (by omega)
  have hj_m19 : jTheta (-1) 19 20 h20 = jTheta (-1) 1 20 h20 := jTheta_sub_eq hm1 19 1 20 h20 (by omega)
  have hj_19 : jTheta 1 19 20 h20 = jTheta 1 1 20 h20 := jTheta_sub_eq h1 19 1 20 h20 (by omega)
  have hj_m11 : jTheta (-1) 11 20 h20 = jTheta (-1) 9 20 h20 := jTheta_sub_eq hm1 11 9 20 h20 (by omega)
  have hj_11 : jTheta 1 11 20 h20 = jTheta 1 9 20 h20 := jTheta_sub_eq h1 11 9 20 h20 (by omega)
  rw [hj_m15, hj_15] at hc7_8
  rw [hj20_12, hj_m12, hj_m19, hj_19] at hc7_12
  rw [hj_m11, hj_11] at hc3_8
  rw [hj20_12, hj_m12, hj_m15, hj_15] at hc3_12
  -- Step 3: Pure base-20/40 Schröter theta collapse
  set J20 := toLSQ (eulerProdPow ℤ 20)
  have hbr1 : jTheta 1 5 20 h20 * jTheta (-1) 1 20 h20 + jTheta (-1) 5 20 h20 * jTheta 1 1 20 h20 =
      2 * jTheta 1 6 40 (by omega) * jTheta 1 16 40 (by omega) := by
    have h := jTheta_sign_add h1 h1 1 5 h20
    norm_num at h
    have hj24 : jTheta 1 24 40 (by omega) = jTheta 1 16 40 (by omega) :=
      jTheta_sub_eq h1 24 16 40 (by omega) (by omega)
    rw [hj24] at h; linear_combination h
  have hbr2 : jTheta 1 9 20 h20 * jTheta (-1) 5 20 h20 + jTheta (-1) 9 20 h20 * jTheta 1 5 20 h20 =
      2 * jTheta 1 14 40 (by omega) * jTheta 1 16 40 (by omega) := by
    have h := jTheta_sign_add h1 h1 5 9 h20
    norm_num at h
    have hj24 : jTheta 1 24 40 (by omega) = jTheta 1 16 40 (by omega) :=
      jTheta_sub_eq h1 24 16 40 (by omega) (by omega)
    rw [hj24] at h; linear_combination h
  have hsA : jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 =
      jTheta 1 8 40 (by omega) * jTheta 1 14 40 (by omega) +
      qPow 1 * jTheta 1 12 40 (by omega) * jTheta 1 6 40 (by omega) := by
    have h := schroeter_identity h1 hm1 7 1 h20
    norm_num at h
    have h26 : jTheta 1 26 40 (by omega) = jTheta 1 14 40 (by omega) :=
      jTheta_sub_eq h1 26 14 40 (by omega) (by omega)
    have h28 : jTheta 1 28 40 (by omega) = jTheta 1 12 40 (by omega) :=
      jTheta_sub_eq h1 28 12 40 (by omega) (by omega)
    rw [h26, h28] at h; exact h
  have hsB : jTheta 1 3 20 h20 * jTheta (-1) 9 20 h20 =
      jTheta 1 12 40 (by omega) * jTheta 1 14 40 (by omega) -
      qPow 3 * jTheta 1 8 40 (by omega) * jTheta 1 6 40 (by omega) := by
    have h := schroeter_identity h1 hm1 3 9 h20
    norm_num at h
    have h32 : jTheta 1 32 40 (by omega) = jTheta 1 8 40 (by omega) :=
      jTheta_sub_eq h1 32 8 40 (by omega) (by omega)
    have hm6 : jTheta 1 (-6) 40 (by omega) = -qPow (-6) * jTheta 1 6 40 (by omega) := by
      have hn := jTheta_neg h1 6 (by omega : (0 : ℤ) < 40)
      rw [zC_one, neg_mul, one_mul] at hn
      exact hn
    have hq9 : qPow 9 * qPow (-6) = qPow 3 := by rw [qPow_mul_qPow]; congr 1
    rw [h32, hm6] at h
    linear_combination h - jTheta 1 8 40 (by omega) * jTheta 1 6 40 (by omega) * hq9
  have hsC : jTheta 1 10 20 h20 * jTheta (-1) 4 20 h20 =
      jTheta 1 14 40 (by omega) ^ 2 + qPow 4 * jTheta 1 6 40 (by omega) ^ 2 := by
    have h := schroeter_identity h1 hm1 10 4 h20
    norm_num at h
    have h26 : jTheta 1 26 40 (by omega) = jTheta 1 14 40 (by omega) :=
      jTheta_sub_eq h1 26 14 40 (by omega) (by omega)
    have h34 : jTheta 1 34 40 (by omega) = jTheta 1 6 40 (by omega) :=
      jTheta_sub_eq h1 34 6 40 (by omega) (by omega)
    rw [h26, h34] at h
    linear_combination h
  have hcol : qPow (-1) * jTheta (-1) 0 20 h20 * jTheta 1 10 20 h20 * jTheta 1 8 20 h20 *
        jTheta (-1) 8 20 h20 * jTheta 1 4 20 h20 * jTheta (-1) 4 20 h20 ^ 2 =
      J20 ^ 3 * (qPow (-1) * jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 *
          (jTheta 1 9 20 h20 * jTheta (-1) 5 20 h20 + jTheta (-1) 9 20 h20 * jTheta 1 5 20 h20) -
        jTheta 1 3 20 h20 * jTheta (-1) 9 20 h20 *
          (jTheta 1 5 20 h20 * jTheta (-1) 1 20 h20 + jTheta (-1) 5 20 h20 * jTheta 1 1 20 h20)) := by
    have hq1 : qPow (-1) * qPow 1 = 1 := by rw [qPow_mul_qPow]; simp [qPow_zero]
    have hq2 : qPow (-1) * qPow 4 = qPow 3 := by rw [qPow_mul_qPow]; congr 1
    rw [hbr1, hbr2]
    conv_rhs => rw [mul_assoc (qPow (-1)), hsA, hsB]
    calc qPow (-1) * jTheta (-1) 0 20 h20 * jTheta 1 10 20 h20 * jTheta 1 8 20 h20 *
            jTheta (-1) 8 20 h20 * jTheta 1 4 20 h20 * jTheta (-1) 4 20 h20 ^ 2
        = qPow (-1) * (jTheta (-1) 0 20 h20 * jTheta (-1) 4 20 h20 * jTheta 1 4 20 h20 *
            jTheta (-1) 8 20 h20 * jTheta 1 8 20 h20) *
          (jTheta 1 10 20 h20 * jTheta (-1) 4 20 h20) := by ring
      _ = qPow (-1) * (2 * J20 ^ 3 * jTheta 1 8 40 (by omega) * jTheta 1 16 40 (by omega)) *
          (jTheta 1 14 40 (by omega) ^ 2 + qPow 4 * jTheta 1 6 40 (by omega) ^ 2) := by
          rw [jTheta_core_base20, hsC]
      _ = J20 ^ 3 * (2 * qPow (-1) * jTheta 1 8 40 (by omega) * jTheta 1 16 40 (by omega) *
            jTheta 1 14 40 (by omega) ^ 2 +
          2 * (qPow (-1) * qPow 4) * jTheta 1 8 40 (by omega) * jTheta 1 16 40 (by omega) *
            jTheta 1 6 40 (by omega) ^ 2) := by ring
      _ = _ := by
          rw [hq2]
          linear_combination
            -2 * J20 ^ 3 * jTheta 1 12 40 (by omega) * jTheta 1 16 40 (by omega) *
              jTheta 1 6 40 (by omega) * jTheta 1 14 40 (by omega) * hq1
  -- Step 4: Split j(-1; 4), j(-q; 4), j(q^3; 10), j(-q^3; 10) into base-20 factors
  have hsp_m1 := jTheta_split5 hm1 0 4 (by omega)
  have hsp_m4 := jTheta_split5 hm1 1 4 (by omega)
  have hsp_10p := jTheta_split2 h1 3 (by omega : (0 : ℤ) < 10)
  have hsp_10m := jTheta_split2 hm1 3 (by omega : (0 : ℤ) < 10)
  norm_num at hsp_m1 hsp_m4 hsp_10p hsp_10m
  have hj_m16 : jTheta (-1) 16 20 h20 = jTheta (-1) 4 20 h20 := jTheta_sub_eq hm1 16 4 20 h20 (by omega)
  have hj_16 : jTheta 1 16 20 h20 = jTheta 1 4 20 h20 := jTheta_sub_eq h1 16 4 20 h20 (by omega)
  have hj_13 : jTheta 1 13 20 h20 = jTheta 1 7 20 h20 := jTheta_sub_eq h1 13 7 20 h20 (by omega)
  have hj_m13 : jTheta (-1) 13 20 h20 = jTheta (-1) 7 20 h20 := jTheta_sub_eq hm1 13 7 20 h20 (by omega)
  have hj_m17 : jTheta (-1) 17 20 h20 = jTheta (-1) 3 20 h20 := jTheta_sub_eq hm1 17 3 20 h20 (by omega)
  rw [hj_m12, hj_m16] at hsp_m1
  rw [hj_m13, hj_m17] at hsp_m4
  rw [hj_13] at hsp_10p
  rw [hj_m13] at hsp_10m
  have hth : qPow (-1) * jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 h20 *
        jTheta (-1) 3 10 (by omega) * jTheta 1 16 20 h20 * jTheta 1 8 20 h20 *
        jTheta (-1) 5 20 h20 * jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 *
        jTheta (-1) 9 20 h20 * jTheta 1 3 20 h20 =
      jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) * J20 ^ 3 * jTheta (-1) 8 20 h20 *
        (qPow (-1) * jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 *
          (jTheta 1 9 20 h20 * jTheta (-1) 5 20 h20 + jTheta (-1) 9 20 h20 * jTheta 1 5 20 h20) -
         jTheta 1 3 20 h20 * jTheta (-1) 9 20 h20 *
          (jTheta 1 5 20 h20 * jTheta (-1) 1 20 h20 + jTheta (-1) 5 20 h20 * jTheta 1 1 20 h20)) := by
    rw [hj_16]
    apply mul_left_cancel₀ (pow_ne_zero 7 (toLSQ_eulerProdPow_ne_zero 20 (by decide)))
    calc J20 ^ 7 * (qPow (-1) * jTheta (-1) 0 4 (by omega) * jTheta 1 10 20 h20 *
            jTheta (-1) 3 10 (by omega) * jTheta 1 4 20 h20 * jTheta 1 8 20 h20 *
            jTheta (-1) 5 20 h20 * jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 *
            jTheta (-1) 9 20 h20 * jTheta 1 3 20 h20)
        = (J20 ^ 5 * jTheta (-1) 0 4 (by omega)) * (J20 ^ 2 * jTheta (-1) 3 10 (by omega)) *
            qPow (-1) * jTheta 1 10 20 h20 * jTheta 1 4 20 h20 * jTheta 1 8 20 h20 *
            jTheta (-1) 5 20 h20 * jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 *
            jTheta (-1) 9 20 h20 * jTheta 1 3 20 h20 := by ring
      _ = (toLSQ (eulerProdPow ℤ 4) * jTheta (-1) 0 20 h20 * jTheta (-1) 4 20 h20 *
            jTheta (-1) 8 20 h20 * jTheta (-1) 8 20 h20 * jTheta (-1) 4 20 h20) *
          (toLSQ (eulerProdPow ℤ 10) * jTheta (-1) 3 20 h20 * jTheta (-1) 7 20 h20) *
          qPow (-1) * jTheta 1 10 20 h20 * jTheta 1 4 20 h20 * jTheta 1 8 20 h20 *
          jTheta (-1) 5 20 h20 * jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 *
          jTheta (-1) 9 20 h20 * jTheta 1 3 20 h20 := by rw [hsp_m1, hsp_10m]
      _ = (toLSQ (eulerProdPow ℤ 10) * jTheta 1 3 20 h20 * jTheta 1 7 20 h20) *
          (toLSQ (eulerProdPow ℤ 4) * jTheta (-1) 1 20 h20 * jTheta (-1) 5 20 h20 *
            jTheta (-1) 9 20 h20 * jTheta (-1) 7 20 h20 * jTheta (-1) 3 20 h20) *
          jTheta (-1) 8 20 h20 *
          (qPow (-1) * jTheta (-1) 0 20 h20 * jTheta 1 10 20 h20 * jTheta 1 8 20 h20 *
            jTheta (-1) 8 20 h20 * jTheta 1 4 20 h20 * jTheta (-1) 4 20 h20 ^ 2) := by ring
      _ = (J20 ^ 2 * jTheta 1 3 10 (by omega)) * (J20 ^ 5 * jTheta (-1) 1 4 (by omega)) *
          jTheta (-1) 8 20 h20 * _ := by rw [← hsp_10p, ← hsp_m4, hcol]
      _ = _ := by ring
  -- Step 5: Assemble and cancel nonzero theta factors!
  have hmain := chi10_appellM_neg_one_base20
  have hne : jTheta (-1) 0 20 h20 * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta 1 8 20 h20 * jTheta (-1) 5 20 h20 * jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 *
      jTheta (-1) 9 20 h20 * jTheta 1 3 20 h20 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact jTheta_ne_zero hm1 0 h20 (by omega)
    · exact jTheta_ne_zero h1 3 (by omega) (by omega)
    · exact jTheta_ne_zero hm1 1 (by omega) (by omega)
    · exact jTheta_ne_zero h1 8 h20 (by omega)
    · exact jTheta_ne_zero hm1 5 h20 (by omega)
    · exact jTheta_ne_zero h1 7 h20 (by omega)
    · exact jTheta_ne_zero hm1 1 h20 (by omega)
    · exact jTheta_ne_zero hm1 9 h20 (by omega)
    · exact jTheta_ne_zero h1 3 h20 (by omega)
  apply mul_left_cancel₀ hne
  linear_combination
    jTheta 1 2 5 h5 * jTheta 1 8 20 h20 * jTheta (-1) 5 20 h20 * jTheta 1 7 20 h20 *
      jTheta (-1) 1 20 h20 * jTheta (-1) 9 20 h20 * jTheta 1 3 20 h20 * hmain +
    jTheta 1 2 5 h5 * hth -
    jTheta (-1) 0 20 h20 * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta (-1) 5 20 h20 * jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 *
      jTheta (-1) 9 20 h20 * jTheta 1 3 20 h20 * hpair -
    jTheta 1 2 5 h5 * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta (-1) 1 20 h20 * jTheta (-1) 9 20 h20 * jTheta 1 3 20 h20 * hc7_8 -
    jTheta 1 2 5 h5 * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta (-1) 5 20 h20 * jTheta (-1) 9 20 h20 * jTheta 1 3 20 h20 * hc7_12 +
    qPow (-1) * jTheta 1 2 5 h5 * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta (-1) 5 20 h20 * jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 * hc3_8 +
    qPow (-1) * jTheta 1 2 5 h5 * jTheta 1 3 10 (by omega) * jTheta (-1) 1 4 (by omega) *
      jTheta 1 7 20 h20 * jTheta (-1) 1 20 h20 * jTheta (-1) 9 20 h20 * hc3_12

end LostNotebook.MockTheta.TenthOrder
