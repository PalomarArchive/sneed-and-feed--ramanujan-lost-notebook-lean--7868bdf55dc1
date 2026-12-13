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

/-!
# Sixth-Order `γ₆` Identity (`LN_p017_mt6_01`)

Complete elementary proof of Ramanujan's Lost Notebook p. 17 identity over any commutative ring `R`:
$$2\,\gamma_6(q) = 3\,\varphi_6(q) - \frac{\varphi(-q)^2}{f(q, q^2)}.$$

Proof architecture (pure `LSQ` algebra, zero limits, zero dual numbers, zero modular forms):
1. `jThetaDeriv s a Q := ∑_{k ∈ ℤ} k (-s)^k q^{jExp Q a k}` and degree-2 recurrence derivative
   `theta_deg2_deriv_evalZ_eq_basis`.
2. 0th- and 1st-order evaluation of `cH 1 1 3` at `z = q²` (unique singular row `r = -1` reduces
   to `tailJ 3`, which is even so `∑_w w · tailJ 3 w = 0`!):
   - `cH(0) e₀ + cH(1) e₁ = -J₃³`,
   - `cH(0) e₀' + cH(1) e₁' = J₃³ (S_ne0 + 1)`, where `1 + 3 S_ne0 = (q; q)_∞ γ₆(q)`
     (from `Infra.eulerProd_mul_gamma6`).
   Combined with `jTheta_mul_appellM_eq_basis` at `z = -q²` (`cH(0) e₀ - cH(1) e₁ = ψ(q³) f(q, q²) φ₆(q)`):
   `2 e₀ e₁ J₃³ (S_ne0 + 1) = ψ(q³) f(q, q²) φ₆(q) W - J₃³ S`.
3. Elementary 2D bijections for the theta basis `e₀ = j(-q⁵; q⁶)`, `e₁ = q² j(-q⁸; q⁶)`:
   - `e₀ * e₁ = ψ(q³) f(q, q²)`,
   - Wronskian `W = e₀' e₁ - e₀ e₁' = (q; q)_∞ J₃³`,
   - Sum `3 S + 4 e₀ e₁ = ψ(q³) (q; q)_∞ φ(-q)²` (via `(m, n) ↔ (a, b)` on `m(m-1)/2 + n²`!).
4. Five-line `ring` cancellation yields `LN_p017_mt6_01` over `ℤ`, transferred to arbitrary `R`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook.Core.HickersonG

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

/-! ### Section 1: Formal `z d/dz` Derivative of `jTheta` and Degree-2 Recurrences -/

section JThetaDeriv

private lemma isSummableLS_zC_mul {f : ℤ → LSQ} (hf : IsSummableLS f) :
    IsSummableLS (fun n : ℤ ↦ zC n * f n) := by
  refine ⟨?_, fun d ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hf.1; exact ⟨B, fun n d hd ↦ by rw [coeff_zC_mul, hB n d hd, mul_zero]⟩
  · obtain ⟨N, hN⟩ := hf.2 d; exact ⟨N, fun n hn ↦ by rw [coeff_zC_mul, hN n hn, mul_zero]⟩

private lemma coeff_lsSum_eq_zero_of_forall {f : ℤ → LSQ} (hf : IsSummableLS f) {d : ℤ}
    (h0 : ∀ n : ℤ, (f n).coeff d = 0) : (lsSum f hf).coeff d = 0 := by
  rw [coeff_lsSum_eq_Icc hf (M := 0) (fun n _ ↦ h0 n)]; exact Finset.sum_eq_zero fun n _ ↦ h0 n

lemma isSummableLS_jThetaDeriv (s a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    IsSummableLS (fun k : ℤ ↦ zC k * zSignPow (-s) k * qPow (jExp Q a k)) := by
  have h := isSummableLS_zC_mul (isSummableLS_jTheta s a hQ)
  convert h using 1; funext k; ring

/-- Formal logarithmic `z`-derivative `z d/dz j(s z q^a; q^Q) |_{z=1} = ∑_{k ∈ ℤ} k (-s)^k q^{jExp Q a k}`. -/
noncomputable def jThetaDeriv (s a Q : ℤ) (hQ : 0 < Q) : LSQ :=
  lsSum (fun k : ℤ ↦ zC k * zSignPow (-s) k * qPow (jExp Q a k)) (isSummableLS_jThetaDeriv s a hQ)

/-- `jThetaDeriv 1 3 3 = (q³; q³)³_∞` via `eulerProdPow_cube_eq_jacobiCube`. -/
lemma jThetaDeriv_one_three_three :
    jThetaDeriv 1 3 3 (by omega) = (toLSQ (eulerProdPow ℤ 3)) ^ 3 := by
  have hcube := eulerProdPow_cube_eq_jacobiCube (Q := 3) (by omega)
  simp only [show (3 : ℤ).toNat = 3 by decide] at hcube
  rw [hcube, ← lsSum_shift (isSummableLS_jacobiCube 3 (by omega)) 1]; unfold jThetaDeriv
  refine lsSum_congr _ _ fun u ↦ ?_
  have hexp : jExp 3 0 (u + 1) = jExp 3 3 u := by
    unfold jExp
    have h1 := two_mul_div_two_mul_pred (u + 1); have h2 := two_mul_div_two_mul_pred u
    have : (u + 1) * (u + 1 - 1) = u * (u - 1) + 2 * u := by ring
    omega
  rw [hexp, zSignPow_add hm1sq, zSignPow_one, zC_neg, zC_one, show (1 : ℤ) - (u + 1) = -u by ring, zC_neg]; ring

private lemma step1_rec_closed {s₀ : ℤ} (hs₀ : s₀ ^ 2 = 1) (b Q : ℤ) (g : ℤ → LSQ)
    (hrec : ∀ k : ℤ, g (k + 1) = zC s₀ * qPow (b + 2 * Q * k) * g k) (k : ℤ) :
    g k = g 0 * zSignPow s₀ k * qPow (Q * k * (k - 1) + b * k) := by
  have hs2 : zC s₀ * zC s₀ = 1 := by rw [← zC_mul, ← sq, hs₀, zC_one]
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [hrec, ih, zSignPow_add hs₀, zSignPow_one]
    have hq : qPow (b + 2 * Q * (m : ℤ)) * qPow (Q * (m : ℤ) * ((m : ℤ) - 1) + b * (m : ℤ)) =
        qPow (Q * ((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) + b * ((m : ℤ) + 1)) := by
      rw [qPow_mul_qPow]; congr 1; ring
    linear_combination (zC s₀ * g 0 * zSignPow s₀ (m : ℤ)) * hq
  | pred m ih =>
    have hback := hrec (-(m : ℤ) - 1)
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring, ih] at hback
    have hqm1 : zSignPow s₀ (-(m : ℤ) - 1) = zC s₀ * zSignPow s₀ (-(m : ℤ)) := by
      rw [show -(m : ℤ) - 1 = -(m : ℤ) + (-1) by ring, zSignPow_add hs₀,
        show zSignPow s₀ (-1) = zC s₀ by rw [zSignPow_neg, zSignPow_one]]; ring
    have hq1 : qPow (-(b + 2 * Q * (-(m : ℤ) - 1))) * qPow (b + 2 * Q * (-(m : ℤ) - 1)) = 1 := by
      rw [qPow_mul_qPow, neg_add_cancel, qPow_zero]
    have hq2 : qPow (-(b + 2 * Q * (-(m : ℤ) - 1))) * qPow (Q * (-(m : ℤ)) * (-(m : ℤ) - 1) + b * (-(m : ℤ))) =
        qPow (Q * (-(m : ℤ) - 1) * (-(m : ℤ) - 1 - 1) + b * (-(m : ℤ) - 1)) := by
      rw [qPow_mul_qPow]; congr 1; ring
    rw [hqm1]
    linear_combination -zC s₀ * qPow (-(b + 2 * Q * (-(m : ℤ) - 1))) * hback -
      g (-(m : ℤ) - 1) * (zC s₀ * zC s₀ * hq1 + hs2) + g 0 * zC s₀ * zSignPow s₀ (-(m : ℤ)) * hq2

/-- Degree-2 recurrence first-moment evaluation:
`∑_{n ∈ ℤ} n · c(n) · s^n q^{a n} = c(0) · 2 j'(-s₀, a₀ + 2a, 2Q) + c(1) · s q^a (j + 2 j')(-s₀, Q + a₀ + 2a, 2Q)`. -/
theorem theta_deg2_deriv_evalZ_eq_basis {s₀ : ℤ} (hs₀ : s₀ ^ 2 = 1) (a₀ : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (c : ℤ → LSQ) (hrec : ∀ n : ℤ, c (n + 2) = zC s₀ * qPow (a₀ + Q * n) * c n)
    (s a : ℤ) (hs : s ^ 2 = 1)
    (hsum : IsSummableLS (fun n ↦ zC n * c n * zSignPow s n * qPow (a * n))) :
    lsSum (fun n ↦ zC n * c n * zSignPow s n * qPow (a * n)) hsum =
      c 0 * (2 * jThetaDeriv (-s₀) (a₀ + 2 * a) (2 * Q) (by omega)) +
      c 1 * (zC s * qPow a * (jTheta (-s₀) (Q + a₀ + 2 * a) (2 * Q) (by omega) +
        2 * jThetaDeriv (-s₀) (Q + a₀ + 2 * a) (2 * Q) (by omega))) := by
  have h2Q : 0 < 2 * Q := by omega
  have heven := step1_rec_closed hs₀ a₀ Q (fun k ↦ c (2 * k)) fun k ↦ by
    simpa [show 2 * (k + 1) = 2 * k + 2 by ring, show Q * (2 * k) = 2 * Q * k by ring] using hrec (2 * k)
  have hodd := step1_rec_closed hs₀ (Q + a₀) Q (fun k ↦ c (2 * k + 1)) fun k ↦ by
    have h := hrec (2 * k + 1)
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, show Q + a₀ + 2 * Q * k = a₀ + Q * (2 * k + 1) by ring]; exact h
  simp only [mul_zero, zero_add] at heven hodd
  rw [lsSum_even_add_odd hsum]
  have hzC2 : zC 2 = (2 : LSQ) := by rw [show (2 : ℤ) = 1 + 1 by rfl, zC_add, zC_one]; ring
  have hjExp2Q : ∀ (b k : ℤ), jExp (2 * Q) b k = Q * k * (k - 1) + b * k := fun b k ↦ by
    unfold jExp; linear_combination Q * two_mul_div_two_mul_pred k
  have hL1 : lsSum (fun k ↦ zC (2 * k) * c (2 * k) * zSignPow s (2 * k) * qPow (a * (2 * k)))
      (isSummableLS_even hsum) = c 0 * (2 * jThetaDeriv (-s₀) (a₀ + 2 * a) (2 * Q) h2Q) := by
    unfold jThetaDeriv; rw [← mul_assoc, ← lsSum_mul_left]
    refine lsSum_congr _ _ fun k ↦ ?_
    rw [heven k, zSignPow_two_mul, mul_one, neg_neg, zC_mul, hzC2]
    have hq : qPow (Q * k * (k - 1) + a₀ * k) * qPow (a * (2 * k)) = qPow (jExp (2 * Q) (a₀ + 2 * a) k) := by
      rw [qPow_mul_qPow, hjExp2Q]; congr 1; ring
    linear_combination (2 * zC k * c 0 * zSignPow s₀ k) * hq
  have hL2 : lsSum (fun k ↦ zC (2 * k + 1) * c (2 * k + 1) * zSignPow s (2 * k + 1) * qPow (a * (2 * k + 1)))
      (isSummableLS_odd hsum) =
      c 1 * (zC s * qPow a * (jTheta (-s₀) (Q + a₀ + 2 * a) (2 * Q) h2Q +
        2 * jThetaDeriv (-s₀) (Q + a₀ + 2 * a) (2 * Q) h2Q)) := by
    unfold jTheta jThetaDeriv
    rw [show c 1 * (zC s * qPow a * (lsSum _ (isSummableLS_jTheta (-s₀) (Q + a₀ + 2 * a) h2Q) +
          2 * lsSum _ (isSummableLS_jThetaDeriv (-s₀) (Q + a₀ + 2 * a) h2Q))) =
        (c 1 * zC s * qPow a) * lsSum _ (isSummableLS_jTheta (-s₀) (Q + a₀ + 2 * a) h2Q) +
        (c 1 * zC s * qPow a * 2) * lsSum _ (isSummableLS_jThetaDeriv (-s₀) (Q + a₀ + 2 * a) h2Q) by ring,
      ← lsSum_mul_left, ← lsSum_mul_left, ← lsSum_add]
    refine lsSum_congr _ _ fun k ↦ ?_
    rw [hodd k, zSignPow_add hs, zSignPow_two_mul, zSignPow_one, one_mul, neg_neg, zC_add, zC_mul, zC_one, hzC2]
    have hq : qPow (Q * k * (k - 1) + (Q + a₀) * k) * qPow (a * (2 * k + 1)) =
        qPow a * qPow (jExp (2 * Q) (Q + a₀ + 2 * a) k) := by
      rw [qPow_mul_qPow, ← qPow_add, hjExp2Q]; congr 1; ring
    linear_combination ((2 * zC k + 1) * c 1 * zC s * zSignPow s₀ k) * hq
  rw [hL1, hL2]

end JThetaDeriv

/-! ### Section 2: 0th- and 1st-Order Evaluation of `cH 1 1 3` at `z = q²` and `γ₆` Bridge -/

section CH113Eval

lemma isSummableLS_S_ne0 :
    IsSummableLS (fun r : ℤ ↦ if r = 0 then (0 : LSQ)
      else zSignPow (-1) r * qPow (jExp 3 2 r) * invOneSub 1 (3 * r)) := by
  have h := isSummableLS_appellM h1sq 1 h1sq 2 (Q := 3) (by omega)
  refine ⟨?_, fun d ↦ ?_⟩
  · obtain ⟨B, hB⟩ := h.1
    exact ⟨B, fun r d hd ↦ by
      split_ifs with hr; · simp
      · simpa only [one_mul, show (1 : ℤ) + 2 + 3 * (r - 1) = 3 * r by ring] using hB r d hd⟩
  · obtain ⟨N, hN⟩ := h.2 d
    exact ⟨N, fun r hr ↦ by
      split_ifs with hr0; · simp
      · simpa only [one_mul, show (1 : ℤ) + 2 + 3 * (r - 1) = 3 * r by ring] using hN r hr⟩

/-- Punctured Appell–Lerch sum `S_ne0 = ∑_{r ≠ 0} (-1)^r q^{jExp 3 2 r} / (1 - q^{3r})`. -/
noncomputable def gamma6SNe0 : LSQ :=
  lsSum (fun r : ℤ ↦ if r = 0 then (0 : LSQ)
    else zSignPow (-1) r * qPow (jExp 3 2 r) * invOneSub 1 (3 * r)) isSummableLS_S_ne0

private lemma jExp_3_2_nonneg (r : ℤ) : 0 ≤ jExp 3 2 r := by
  unfold jExp; have := two_mul_div_two_mul_pred r
  have : 0 ≤ 3 * r * (r - 1) + 4 * r := by
    rcases lt_trichotomy r 0 with h | rfl | h
    · have : r ≤ -1 := by omega
      nlinarith
    · norm_num
    · nlinarith
  linarith

/-- Bridge from `Infra.eulerProd_mul_gamma6` to `gamma6SNe0`:
`toLSQ (eulerProd ℤ * gamma6 ℤ) = 1 + 3 * gamma6SNe0`. -/
theorem toLSQ_eulerProd_mul_gamma6_eq :
    toLSQ (eulerProd ℤ * gamma6 ℤ) = 1 + 3 * gamma6SNe0 := by
  rw [eulerProd_mul_gamma6 ℤ]
  set f : ℤ → LSQ := fun r ↦ if r = 0 then 0 else zSignPow (-1) r * qPow (jExp 3 2 r) * invOneSub 1 (3 * r)
  have hto_inv : ∀ k : ℕ, 0 < k → toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ k) 1) = invOneSub 1 (k : ℤ) := by
    intro k hk
    have hmul := invOneSub_mul h1sq (k : ℤ) (by omega)
    have hcc : (1 - (X : ℤ⟦X⟧) ^ k).constantCoeff = 1 := by simp [show k ≠ 0 by omega]
    have h1 : toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ k) 1) * (1 - zC 1 * qPow (k : ℤ)) = 1 := by
      rw [show (1 : LSQ) - zC 1 * qPow (k : ℤ) = toLSQ (1 - (X : ℤ⟦X⟧) ^ k) by
        rw [map_sub, map_one, toLSQ_X_pow, zC_one, one_mul], ← map_mul, invOfUnit_mul_of_eq_one hcc, map_one]
    have hne : (1 : LSQ) - zC 1 * qPow (k : ℤ) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun x : LSQ ↦ x.coeff 0) h0
      simp only [HahnSeries.coeff_sub, HahnSeries.coeff_one, ↓reduceIte, zC_one, one_mul,
        coeff_qPow, ite_eq_right (by omega : (k : ℤ) ≠ 0), sub_zero, HahnSeries.coeff_zero] at hc
      norm_num at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [sub_mul, h1, hmul, sub_self])).resolve_right hne)
  have hpair : ∀ m : ℕ, f ((m + 1 : ℕ) : ℤ) + f (-((m + 1 : ℕ) : ℤ)) =
      toLSQ ((-1 : ℤ⟦X⟧) ^ (m + 1) * (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) *
        (1 + X ^ (m + 1)) * PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1) := fun m ↦ by
    dsimp only [f]
    rw [ite_eq_right (by omega : ((m + 1 : ℕ) : ℤ) ≠ 0), ite_eq_right (by omega : -((m + 1 : ℕ) : ℤ) ≠ 0)]
    have h2d : 2 ∣ (m + 1) * (3 * (m + 1) + 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * (3 * k + 2), by ring⟩
      · exact ⟨(k + 1) * (6 * k + 7), by ring⟩
    have he2 : 2 * (((m + 1) * (3 * (m + 1) + 1) / 2 : ℕ) : ℤ) =
        ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) + 1) := by exact_mod_cast Nat.mul_div_cancel' h2d
    have he_pos : jExp 3 2 ((m + 1 : ℕ) : ℤ) = (((m + 1) * (3 * (m + 1) + 1) / 2 : ℕ) : ℤ) := by
      unfold jExp; have := two_mul_div_two_mul_pred ((m + 1 : ℕ) : ℤ); push_cast at this he2 ⊢; nlinarith
    have he_neg : jExp 3 2 (-((m + 1 : ℕ) : ℤ)) + 3 * ((m + 1 : ℕ) : ℤ) =
        (((m + 1) * (3 * (m + 1) + 1) / 2 : ℕ) : ℤ) + 2 * ((m + 1 : ℕ) : ℤ) := by
      unfold jExp; have := two_mul_div_two_mul_pred (-((m + 1 : ℕ) : ℤ)); push_cast at this he2 ⊢; nlinarith
    have hinv_neg : invOneSub 1 (3 * -((m + 1 : ℕ) : ℤ)) =
        -qPow (3 * ((m + 1 : ℕ) : ℤ)) * invOneSub 1 (3 * ((m + 1 : ℕ) : ℤ)) := by
      have h := invOneSub_neg_arg h1sq (a := 3 * ((m + 1 : ℕ) : ℤ))
      rw [show -(3 * ((m + 1 : ℕ) : ℤ)) = 3 * -((m + 1 : ℕ) : ℤ) by ring, zC_one] at h
      simpa only [neg_mul, one_mul] using h
    have hsgn_pow : zSignPow (-1) ((m + 1 : ℕ) : ℤ) = toLSQ ((-1 : ℤ⟦X⟧) ^ (m + 1)) := by
      rw [map_pow, map_neg, map_one]; induction (m + 1) with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, zSignPow_add hm1sq, zSignPow_one, zC_neg, zC_one, ih, pow_succ]
    have hinv3 : invOneSub 1 (3 * ((m + 1 : ℕ) : ℤ)) =
        toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (3 * (m + 1))) 1) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hto_inv (3 * (m + 1)) (by omega)).symm
    have hrat : (1 - (X : ℤ⟦X⟧) ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (3 * (m + 1))) 1 =
        (1 + (X : ℤ⟦X⟧) ^ (m + 1)) * PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1 := by
      have hcc1 : (1 - (X : ℤ⟦X⟧) ^ (3 * (m + 1))).constantCoeff = 1 := by simp
      have hcc2 : (1 + (X : ℤ⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))).constantCoeff = 1 := by simp
      apply ((isUnit_of_constantCoeff_eq_one hcc1).mul (isUnit_of_constantCoeff_eq_one hcc2)).mul_left_cancel
      have h1 := mul_invOfUnit_of_eq_one hcc1; have h2 := mul_invOfUnit_of_eq_one hcc2
      have hfac : (1 - (X : ℤ⟦X⟧) ^ (2 * (m + 1))) * (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) =
          (1 - X ^ (3 * (m + 1))) * (1 + X ^ (m + 1)) := by
        rw [show (X : ℤ⟦X⟧) ^ (2 * (m + 1)) = (X ^ (m + 1)) ^ 2 by rw [← pow_mul, mul_comm],
          show (X : ℤ⟦X⟧) ^ (3 * (m + 1)) = (X ^ (m + 1)) ^ 3 by rw [← pow_mul, mul_comm]]; ring
      linear_combination (1 - (X : ℤ⟦X⟧) ^ (2 * (m + 1))) * (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) * h1 +
        hfac - (1 - (X : ℤ⟦X⟧) ^ (3 * (m + 1))) * (1 + X ^ (m + 1)) * h2
    have hq_neg : qPow (jExp 3 2 (-((m + 1 : ℕ) : ℤ))) * (-qPow (3 * ((m + 1 : ℕ) : ℤ)) *
        invOneSub 1 (3 * ((m + 1 : ℕ) : ℤ))) =
        -(qPow (((m + 1) * (3 * (m + 1) + 1) / 2 : ℕ) : ℤ) * qPow (2 * ((m + 1 : ℕ) : ℤ))) *
        invOneSub 1 (3 * ((m + 1 : ℕ) : ℤ)) := by
      rw [neg_mul, mul_neg, ← mul_assoc, qPow_mul_qPow, he_neg, qPow_add, neg_mul]
    rw [zSignPow_neg, hinv_neg, he_pos, mul_assoc (zSignPow (-1) _), mul_assoc (zSignPow (-1) _), hq_neg,
      hsgn_pow, hinv3, show (2 * ((m + 1 : ℕ) : ℤ)) = ((2 * (m + 1) : ℕ) : ℤ) by push_cast; rfl,
      ← toLSQ_X_pow, ← toLSQ_X_pow]
    rw [show toLSQ ((-1 : ℤ⟦X⟧) ^ (m + 1)) * (toLSQ ((X : ℤ⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2)) *
            toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (3 * (m + 1))) 1)) +
          toLSQ ((-1 : ℤ⟦X⟧) ^ (m + 1)) * (-(toLSQ ((X : ℤ⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2)) *
            toLSQ ((X : ℤ⟦X⟧) ^ (2 * (m + 1)))) *
            toLSQ (PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (3 * (m + 1))) 1)) =
        toLSQ ((-1 : ℤ⟦X⟧) ^ (m + 1) * (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) *
          ((1 - (X : ℤ⟦X⟧) ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (3 * (m + 1))) 1)) by
        simp only [map_mul, map_sub, map_one]; ring,
      hrat]; simp only [mul_assoc]
  rw [map_add, map_one, map_mul, map_ofNat]; congr 2; ext d
  cases d with
  | negSucc m =>
    rw [coeff_toLSQ_neg _ (Int.negSucc_lt_zero m)]; unfold gamma6SNe0
    exact (coeff_lsSum_eq_zero_of_forall isSummableLS_S_ne0 fun r ↦ by
      split_ifs with hr; · simp
      · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
          coeff_invOneSub_eq_zero_of_lt_zero h1sq (3 * r) (Int.negSucc m - jExp 3 2 r)
            (by have := jExp_3_2_nonneg r; have := Int.negSucc_lt_zero m; omega), mul_zero]).symm
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]; rw [coeff_toLSQ_ofNat]
    have hord : ∀ m s, s < m → ((-1 : ℤ⟦X⟧) ^ (m + 1) * (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) *
        (1 + X ^ (m + 1)) * PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1).coeff s = 0 := fun m s hs ↦ by
      rw [show (-1 : ℤ⟦X⟧) ^ (m + 1) * (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) *
          (1 + X ^ (m + 1)) * PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1 =
        ((-1 : ℤ⟦X⟧) ^ (m + 1) * (1 + X ^ (m + 1)) * PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1) *
          X ^ ((m + 1) * (3 * (m + 1) + 1) / 2) by ring]
      have h2 : m + 1 ≤ (m + 1) * (3 * (m + 1) + 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
      exact coeff_mul_pow_eq_zero_of_lt (z := (X : ℤ⟦X⟧)) PowerSeries.constantCoeff_X (by omega)
    rw [coeff_psSum_eq_sum hord (Nat.lt_succ_self k), map_sum, Int.cast_sum]; unfold gamma6SNe0
    rw [coeff_lsSum_eq_Icc isSummableLS_S_ne0 (M := k + 1) (fun r hr ↦ by
      split_ifs with hr0; · simp
      · have hj : (k : ℤ) < jExp 3 2 r := by
          unfold jExp; have := two_mul_div_two_mul_pred r
          rcases le_or_gt r 0 with h | h
          · have : r ≤ -(k : ℤ) - 2 := by omega
            nlinarith
          · have : (k : ℤ) + 2 ≤ r := by omega
            nlinarith
        rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
          coeff_invOneSub_eq_zero_of_lt_zero h1sq (3 * r) ((k : ℤ) - jExp 3 2 r) (by omega), mul_zero])]
    have hpair_sum : ∀ N : ℕ, ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f r).coeff (k : ℤ) =
        (f 0).coeff (k : ℤ) + ∑ m ∈ Finset.range N,
          ((f ((m + 1 : ℕ) : ℤ)).coeff (k : ℤ) + (f (-((m + 1 : ℕ) : ℤ))).coeff (k : ℤ)) := fun N ↦ by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih,
          show Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
            insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    rw [hpair_sum (k + 1), show (f 0).coeff (k : ℤ) = 0 by simp [f], zero_add]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← HahnSeries.coeff_add, hpair m, coeff_toLSQ_ofNat]

/-- Reflection symmetry of `tailJ`: `tailJ Q hQ (2 - w) = tailJ Q hQ w`. -/
lemma tailJ_two_sub {Q : ℤ} (hQ : 0 < Q) (w : ℤ) :
    tailJ Q hQ (2 - w) = tailJ Q hQ w := by
  rw [tailJ_eq_neg_upper Q hQ (2 - w)]; unfold tailJ
  rw [← lsSum_neg (isSummableLS_upperJ Q hQ (2 - w)),
    ← lsSum_shift (isSummableLS_neg (isSummableLS_upperJ Q hQ (2 - w))) 1,
    ← lsSum_neg_idx (isSummableLS_shift (isSummableLS_neg (isSummableLS_upperJ Q hQ (2 - w))) 1)]
  refine lsSum_congr _ _ fun m ↦ ?_
  by_cases hm : m ≤ w - 1
  · rw [ite_eq_left hm, ite_eq_left (by omega : 2 - w ≤ -m + 1)]
    have hexp : jExp Q 0 (-m + 1) = jExp Q 0 m := by
      unfold jExp
      have h1 := two_mul_div_two_mul_pred (-m + 1); have h2 := two_mul_div_two_mul_pred m
      have : (-m + 1) * (-m + 1 - 1) = m * (m - 1) := by ring
      rw [show (-m + 1) * (-m + 1 - 1) / 2 = m * (m - 1) / 2 by omega]; ring
    rw [hexp, ← neg_mul, show -(zSignPow (-1) (-m + 1)) = zSignPow (-1) m by
      rw [zSignPow_add hm1sq, zSignPow_neg, zSignPow_one, zC_neg, zC_one]; ring]
  · rw [ite_eq_right hm, ite_eq_right (by omega : ¬ (2 - w ≤ -m + 1)), neg_zero]

/-- Singular row `r = -1` of `cH 1 1 3` weighted by `q^{2n}` equals `-tailJ 3 (n + 2)`. -/
lemma cHRow_1_1_3_neg_one_mul_qPow (n : ℤ) :
    cHRow 1 1 3 (by omega) n (-1) * qPow (2 * n) = -tailJ 3 (by omega) (n + 2) := by
  rw [tailJ_eq_neg_upper 3 (by omega) (n + 2), neg_neg]; unfold cHRow
  rw [← lsSum_mul_right (isSummableLS_cHRow (by omega) 1 1 n (-1)),
    ← lsSum_neg_idx (isSummableLS_mul_right (isSummableLS_cHRow (by omega) 1 1 n (-1)) _),
    ← lsSum_shift (isSummableLS_neg_idx (isSummableLS_mul_right
      (isSummableLS_cHRow (by omega) 1 1 n (-1)) _)) (-(n + 1))]
  refine lsSum_congr _ _ fun u ↦ ?_
  simp only [show ¬ ((0 : ℤ) ≤ -1) by omega, ↓reduceIte]
  by_cases hu : n + 2 ≤ u
  · rw [ite_eq_left hu, ite_eq_left (by omega : -(u + -(n + 1)) < 0), zSignPow_one_base, mul_one, mul_assoc, qPow_mul_qPow]
    have hexp : cHExp 3 1 n (-1) (-(u + -(n + 1))) + 2 * n = jExp 3 0 u := by
      unfold cHExp jExp
      rw [show n - 1 - (-1) - (-(u + -(n + 1))) = u - 1 by ring, show (-1 : ℤ) * (-1 + 1) / 2 = 0 by norm_num]
      have h1 := two_mul_div_two_mul_pred (u - 1); have h2 := two_mul_div_two_mul_pred u
      have : 2 * (3 * ((u - 1) * (u - 1 - 1) / 2 + 0 + -1 * -(u + -(n + 1))) + 1 * (n - 1 - -1) + 2 * n) =
          2 * (3 * (u * (u - 1) / 2) + 0 * u) := by linear_combination 3 * h1 - 3 * h2
      linarith
    rw [hexp, show zSignPow (-1) (n - 1 - -(u + -(n + 1))) = zSignPow (-1) u by
      rw [show n - 1 - -(u + -(n + 1)) = u + 2 * (-1) by ring, zSignPow_add hm1sq, zSignPow_two_mul, mul_one]]
  · rw [ite_eq_right hu, ite_eq_right (by omega : ¬ (-(u + -(n + 1)) < 0)), zero_mul]

/-- Summability of `n * cH 1 1 3 n * q^{2n}`. -/
lemma isSummableLS_n_mul_cH_1_1_3_evalZ :
    IsSummableLS (fun n : ℤ ↦ zC n * cH 1 1 3 (by omega) n * qPow (2 * n)) := by
  have h := isSummableLS_zC_mul (isSummableLS_cH_evalZ h1sq 1 (Q := 3) (by omega) h1sq 2)
  convert h using 1; funext n; rw [zSignPow_one_base, mul_one, mul_assoc]

/-- Summability of `n * (-tailJ 3 (n + 2))`. -/
lemma isSummableLS_n_mul_neg_tailJ3 :
    IsSummableLS (fun n : ℤ ↦ zC n * (-tailJ 3 (by omega) (n + 2))) :=
  isSummableLS_zC_mul (isSummableLS_shift (isSummableLS_neg_tailJ 3 (by omega)) 2)

/-- `∑_{n ∈ ℤ} n * (-tailJ 3 (n + 2)) = (q³; q³)³_∞`. -/
lemma lsSum_n_mul_neg_tailJ3 :
    lsSum (fun n : ℤ ↦ zC n * (-tailJ 3 (by omega) (n + 2))) isSummableLS_n_mul_neg_tailJ3 =
      (toLSQ (eulerProdPow ℤ 3)) ^ 3 := by
  rw [← lsSum_shift isSummableLS_n_mul_neg_tailJ3 (-1)]
  have hsum_t : IsSummableLS (fun t : ℤ ↦ zC t * (-tailJ 3 (by omega) (t + 1))) :=
    isSummableLS_zC_mul (isSummableLS_shift (isSummableLS_neg_tailJ 3 (by omega)) 1)
  have hsum_c : IsSummableLS (fun t : ℤ ↦ tailJ 3 (by omega) (t + 1)) := by
    convert isSummableLS_neg (isSummableLS_shift (isSummableLS_neg_tailJ 3 (by omega)) 1) using 1; funext t; simp
  have hsplit : lsSum (fun t : ℤ ↦ zC (t + -1) * (-tailJ 3 (by omega) (t + -1 + 2)))
      (isSummableLS_shift isSummableLS_n_mul_neg_tailJ3 (-1)) =
      lsSum (fun t : ℤ ↦ zC t * (-tailJ 3 (by omega) (t + 1))) hsum_t +
      lsSum (fun t : ℤ ↦ tailJ 3 (by omega) (t + 1)) hsum_c := by
    rw [← lsSum_add hsum_t hsum_c]
    exact lsSum_congr _ _ fun t ↦ by rw [show t + -1 + 2 = t + 1 by ring, zC_add, zC_neg, zC_one]; ring
  have hodd : lsSum (fun t : ℤ ↦ zC t * (-tailJ 3 (by omega) (t + 1))) hsum_t = 0 := by
    have hneg : lsSum (fun t : ℤ ↦ zC t * (-tailJ 3 (by omega) (t + 1))) hsum_t =
        -lsSum (fun t : ℤ ↦ zC t * (-tailJ 3 (by omega) (t + 1))) hsum_t := by
      rw [← lsSum_neg hsum_t, ← lsSum_neg_idx (isSummableLS_neg hsum_t)]
      refine lsSum_congr _ _ fun t ↦ ?_
      rw [show tailJ 3 (by omega) (-t + 1) = tailJ 3 (by omega) (t + 1) by
        simpa only [show (2 : ℤ) - (t + 1) = -t + 1 by ring] using tailJ_two_sub (Q := 3) (by omega) (t + 1), zC_neg]; ring
    have h2ne : (2 : LSQ) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun x : LSQ ↦ x.coeff 0) h
      rw [show (2 : LSQ) = 1 + 1 by ring, HahnSeries.coeff_add, HahnSeries.coeff_one,
        ite_eq_left rfl, HahnSeries.coeff_zero] at hc; norm_num at hc
    exact (mul_eq_zero.mp (show (2 : LSQ) * _ = 0 by linear_combination hneg)).resolve_left h2ne
  have hconst : lsSum (fun t : ℤ ↦ tailJ 3 (by omega) (t + 1)) hsum_c = (toLSQ (eulerProdPow ℤ 3)) ^ 3 := by
    have h0 := lsSum_neg_tailJ_eq_neg_eulerProd_cube 3 (by omega)
    simp only [show (3 : ℤ).toNat = 3 by decide] at h0
    have h1 := lsSum_shift (isSummableLS_neg_tailJ 3 (by omega)) 1
    rw [h0] at h1; exact neg_inj.mp (by rw [← h1, ← lsSum_neg hsum_c])
  rw [hsplit, hodd, hconst, zero_add]

private lemma coeff_cHRow_summand_zero (n r k e : ℤ)
    (h : ((0 ≤ r ∧ 0 ≤ k) ∨ (r < 0 ∧ k < 0)) → cHExp 3 1 n r k ≠ e) :
    (if 0 ≤ r then
      if 0 ≤ k then -(zSignPow (-1) (n - 1 - k) * zSignPow 1 (n - 1 - r) * qPow (cHExp 3 1 n r k))
      else 0
    else
      if k < 0 then zSignPow (-1) (n - 1 - k) * zSignPow 1 (n - 1 - r) * qPow (cHExp 3 1 n r k)
      else 0).coeff e = 0 := by
  split_ifs with hr0 hkp hkn
  · rw [HahnSeries.coeff_neg, mul_assoc, coeff_zSignPow_mul,
      coeff_zSignPow_qPow_zero' 1 _ _ _ (h (Or.inl ⟨hr0, hkp⟩)), mul_zero, neg_zero]
  · simp
  · rw [mul_assoc, coeff_zSignPow_mul,
      coeff_zSignPow_qPow_zero' 1 _ _ _ (h (Or.inr ⟨by omega, hkn⟩)), mul_zero]
  · simp

/-- Core Fubini swap for `cH 1 1 3` at `z = q²` (both 0th and 1st order simultaneously!):
for `p ∈ {0, 1}`:
- `p = 0`: `∑_n (cH 1 1 3 n - cHRow 1 1 3 n (-1)) * q^{2n} = 0`,
- `p = 1`: `∑_n n * (cH 1 1 3 n - cHRow 1 1 3 n (-1)) * q^{2n} = J₃³ * gamma6SNe0`. -/
lemma lsSum_cH_1_1_3_sub_neg_one (p : ℕ) (_hp : p ≤ 1)
    (hsum : IsSummableLS (fun n : ℤ ↦
      (if p = 0 then (1 : LSQ) else zC n) *
      (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)) * qPow (2 * n))) :
    lsSum (fun n : ℤ ↦
      (if p = 0 then (1 : LSQ) else zC n) *
      (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)) * qPow (2 * n)) hsum =
    if p = 0 then 0 else (toLSQ (eulerProdPow ℤ 3)) ^ 3 * gamma6SNe0 := by
  have hj0 : jTheta 1 3 3 (by omega) = 0 := by
    have h := jTheta_shift h1sq 0 (Q := 3) (by omega); rw [zero_add, jTheta_zero_one, mul_zero] at h; exact h
  rw [show (if p = 0 then (0 : LSQ) else (toLSQ (eulerProdPow ℤ 3)) ^ 3 * gamma6SNe0) =
      (if p = 0 then jTheta 1 3 3 (by omega) else jThetaDeriv 1 3 3 (by omega)) * gamma6SNe0 by
    split_ifs <;> simp [hj0, jThetaDeriv_one_three_three]]
  ext d
  have hexp_id : ∀ n r' k : ℤ, cHExp 3 1 n (r' - 1) k + 2 * n =
      jExp 3 3 (n - r' - k) + jExp 3 2 r' + 3 * r' * k := fun n r' k ↦ by
    unfold cHExp jExp
    have h2 : 2 * ((r' - 1) * (r' - 1 + 1) / 2) = (r' - 1) * (r' - 1 + 1) := by
      simpa only [show r' - 1 + 1 = r' by ring, mul_comm (r' - 1) r'] using two_mul_div_two_mul_pred r'
    have h4 := two_mul_div_two_mul_pred r'
    rw [show n - 1 - (r' - 1) - k = n - r' - k by ring]
    have : 2 * (3 * ((n - r' - k) * (n - r' - k - 1) / 2 + (r' - 1) * (r' - 1 + 1) / 2 + (r' - 1) * k) +
          1 * (n - 1 - (r' - 1)) + 2 * n) =
        2 * (3 * ((n - r' - k) * (n - r' - k - 1) / 2) + 3 * (n - r' - k) +
          (3 * (r' * (r' - 1) / 2) + 2 * r') + 3 * r' * k) := by linear_combination 3 * h2 - 3 * h4
    omega
  have hm_nn : ∀ m : ℤ, 0 ≤ jExp 3 3 m := fun m ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred m
    have : 0 ≤ 3 * m * (m - 1) + 6 * m := by
      rcases le_or_gt m (-1) with h1 | h1
      · nlinarith
      · have : 0 ≤ m := by omega
        nlinarith
    linarith
  have hr_nn := jExp_3_2_nonneg
  have hdomain_nn : ∀ r' k : ℤ, ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) → 0 ≤ 3 * r' * k := fun r' k h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have hd_le : d ≤ (d.natAbs : ℤ) := le_trans (le_abs_self d) (by rw [Int.abs_eq_natAbs])
  have hbig_m : ∀ m : ℤ, (d.natAbs : ℤ) + 3 < m.natAbs → d < jExp 3 3 m := fun m hm ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred m
    rcases le_or_gt m 0 with h1 | h1
    · have : m ≤ -(d.natAbs : ℤ) - 4 := by omega
      nlinarith
    · have : (d.natAbs : ℤ) + 4 ≤ m := by omega
      nlinarith
  have hbig_r : ∀ r' : ℤ, (d.natAbs : ℤ) + 3 < r'.natAbs → d < jExp 3 2 r' := fun r' hr ↦ by
    unfold jExp; have := two_mul_div_two_mul_pred r'
    rcases le_or_gt r' 0 with h1 | h1
    · have : r' ≤ -(d.natAbs : ℤ) - 4 := by omega
      nlinarith
    · have : (d.natAbs : ℤ) + 4 ≤ r' := by omega
      nlinarith
  have hbig_k : ∀ r' k : ℤ, ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) →
      (d.natAbs : ℤ) + 3 < k.natAbs → d < 3 * r' * k := fun r' k hd hk ↦ by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (d.natAbs : ℤ) + 4 ≤ k := by omega
      nlinarith
    · have : k ≤ -(d.natAbs : ℤ) - 4 := by omega
      nlinarith
  set R0 : ℕ := d.natAbs + 5
  set M : ℕ := 3 * R0 + 5
  have hbox : ∀ n r' k : ℤ, ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) →
      cHExp 3 1 n (r' - 1) k + 2 * n = d →
      (n - r' - k).natAbs ≤ R0 ∧ r'.natAbs ≤ R0 ∧ k.natAbs ≤ R0 ∧ n.natAbs ≤ M := fun n r' k hdom heq ↦ by
    rw [hexp_id] at heq
    have := hm_nn (n - r' - k); have := hr_nn r'; have := hdomain_nn r' k hdom
    have h1 : (n - r' - k).natAbs ≤ R0 := by by_contra h; have := hbig_m (n - r' - k) (by omega); omega
    have h2 : r'.natAbs ≤ R0 := by by_contra h; have := hbig_r r' (by omega); omega
    have h3 : k.natAbs ≤ R0 := by by_contra h; have := hbig_k r' k hdom (by omega); omega
    exact ⟨h1, h2, h3, by omega⟩
  have hsub_trunc : ∀ (n : ℤ) (C : ℕ),
      (∀ r k : ℤ, ((0 ≤ r ∧ 0 ≤ k) ∨ (r < 0 ∧ k < 0)) →
        d - 2 * n < (r.natAbs : ℤ) + (k.natAbs : ℤ) - C → d - 2 * n < cHExp 3 1 n r k) →
      ∀ (M1 : ℕ), (d - 2 * n).natAbs + C + 2 ≤ M1 →
      (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)).coeff (d - 2 * n) =
        ∑ r ∈ Finset.Icc (-(M1 : ℤ)) (M1 : ℤ),
          if r = -1 then 0 else (cHRow 1 1 3 (by omega) n r).coeff (d - 2 * n) := fun n C hC M1 hM1 ↦ by
    rw [HahnSeries.coeff_sub]; unfold cH
    rw [coeff_lsSum_eq_Icc (isSummableLS_cH 1 1 3 (by omega) n) (M := M1) (fun r hr ↦ by
      unfold cHRow
      exact coeff_lsSum_eq_zero_of_forall _ fun k ↦ coeff_cHRow_summand_zero n r k (d - 2 * n)
        fun hdom ↦ ne_of_gt (hC r k hdom (by omega)))]
    have hmem : (-1 : ℤ) ∈ Finset.Icc (-(M1 : ℤ)) (M1 : ℤ) := by simp only [Finset.mem_Icc]; omega
    rw [← Finset.sum_erase_add _ _ hmem, add_sub_cancel_right, ← Finset.sum_erase_add _ _ hmem, ite_eq_left rfl, add_zero]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hr)]
  have hLHS_n : (lsSum (fun n : ℤ ↦
      (if p = 0 then (1 : LSQ) else zC n) *
      (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)) * qPow (2 * n)) hsum).coeff d =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((if p = 0 then (1 : LSQ) else zC n) *
         (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)) * qPow (2 * n)).coeff d := by
    refine coeff_lsSum_eq_Icc hsum (M := M) fun n hn ↦ ?_
    have hsub_zero : ((cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)) * qPow (2 * n)).coeff d = 0 := by
      rw [mul_comm, coeff_qPow_mul]
      obtain ⟨_, C, hBC⟩ := cHExp_bounds (Q := 3) (by omega) 1 n
      set M1 : ℕ := (d - 2 * n).natAbs + C + 2
      rw [hsub_trunc n C (fun r k hdom hlt ↦ (hBC r k hdom).2 (d - 2 * n) hlt) M1 le_rfl]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr1; · rfl
      · unfold cHRow
        exact coeff_lsSum_eq_zero_of_forall _ fun k ↦ coeff_cHRow_summand_zero n r k (d - 2 * n) fun hdom hEq ↦ by
          have ⟨_, _, _, hnle⟩ := hbox n (r + 1) k
            (hdom.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by omega, h2⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, by omega⟩))
            (by rw [show r + 1 - 1 = r by ring]; omega)
          omega
    rw [mul_assoc]; split_ifs
    · rw [one_mul, hsub_zero]
    · rw [coeff_zC_mul, hsub_zero, mul_zero]
  let term : ℤ → ℤ → ℤ → ℚ := fun m r' k ↦
    if ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 3 m + jExp 3 2 r' + 3 * r' * k = d then
      (if p = 0 then (1 : ℚ) else ((m + r' + k : ℤ) : ℚ)) * (if 1 ≤ r' then (1 : ℚ) else -1) *
      (if m % 2 = 0 then (1 : ℚ) else -1) * (if r' % 2 = 0 then (1 : ℚ) else -1)
    else 0
  have hLHS_triple : (lsSum (fun n : ℤ ↦
      (if p = 0 then (1 : LSQ) else zC n) *
      (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)) * qPow (2 * n)) hsum).coeff d =
      ∑ r' ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), ∑ k ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        ∑ m ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), term m r' k := by
    rw [hLHS_n]
    have hinner : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((if p = 0 then (1 : LSQ) else zC n) *
          (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)) * qPow (2 * n)).coeff d =
        ∑ r' ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          ∑ k ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), term (n - r' - k) r' k := fun n hn ↦ by
      obtain ⟨_, C, hBC⟩ := cHExp_bounds (Q := 3) (by omega) 1 n
      set M1 : ℕ := (d - 2 * n).natAbs + C + R0 + 3
      rw [mul_assoc, mul_comm (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)) (qPow (2 * n)),
        show ((if p = 0 then (1 : LSQ) else zC n) *
            (qPow (2 * n) * (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)))).coeff d =
          (if p = 0 then (1 : ℚ) else (n : ℚ)) *
            (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)).coeff (d - 2 * n) by
          split_ifs
          · rw [one_mul, coeff_qPow_mul, one_mul]
          · rw [coeff_zC_mul, coeff_qPow_mul],
        hsub_trunc n C (fun r k hdom hlt ↦ (hBC r k hdom).2 (d - 2 * n) hlt) M1 (by omega), Finset.mul_sum]
      have hsub_r : ∑ r ∈ Finset.Icc (-(M1 : ℤ)) (M1 : ℤ),
          (if p = 0 then (1 : ℚ) else (n : ℚ)) *
            (if r = -1 then 0 else (cHRow 1 1 3 (by omega) n r).coeff (d - 2 * n)) =
          ∑ r' ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
            (if p = 0 then (1 : ℚ) else (n : ℚ)) *
              (if r' = 0 then 0 else (cHRow 1 1 3 (by omega) n (r' - 1)).coeff (d - 2 * n)) := by
        symm
        refine Finset.sum_bij_ne_zero (fun r' _ _ ↦ r' - 1)
          (fun r' hr' _ ↦ by simp only [Finset.mem_Icc] at hr' ⊢; omega)
          (fun _ _ _ _ _ _ h ↦ by omega) ?_
          (fun r' _ _ ↦ by by_cases hr'0 : r' = 0
                           · rw [ite_eq_left hr'0, ite_eq_left (by omega : r' - 1 = -1)]
                           · rw [ite_eq_right hr'0, ite_eq_right (by omega : r' - 1 ≠ -1)])
        intro r hr hne; simp only [Finset.mem_Icc] at hr
        by_cases hr1 : r = -1
        · rw [ite_eq_left hr1, mul_zero] at hne; exact (hne rfl).elim
        · rw [ite_eq_right hr1] at hne
          have hr_le : (r + 1).natAbs ≤ R0 := by
            by_contra hgt; apply hne
            have hrow0 : (cHRow 1 1 3 (by omega) n r).coeff (d - 2 * n) = 0 := by
              unfold cHRow
              exact coeff_lsSum_eq_zero_of_forall _ fun k ↦ coeff_cHRow_summand_zero n r k (d - 2 * n) fun hdom hEq ↦ by
                have ⟨_, h2, _, _⟩ := hbox n (r + 1) k
                  (hdom.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by omega, h2⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, by omega⟩))
                  (by rw [show r + 1 - 1 = r by ring]; omega)
                omega
            rw [hrow0, mul_zero]
          exact ⟨r + 1, by simp only [Finset.mem_Icc]; omega,
            by rw [ite_eq_right (by omega : r + 1 ≠ 0), show r + 1 - 1 = r by ring]; exact hne, by ring⟩
      rw [hsub_r]
      refine Finset.sum_congr rfl fun r' hr' ↦ ?_
      by_cases hr'0 : r' = 0
      · subst hr'0; rw [ite_eq_left rfl, mul_zero]
        exact (Finset.sum_eq_zero fun k _ ↦ by dsimp only [term]; rw [ite_eq_right (by omega)]).symm
      · rw [ite_eq_right hr'0]; unfold cHRow
        rw [coeff_lsSum_eq_Icc (isSummableLS_cHRow (by omega) 1 1 n (r' - 1)) (M := R0) (fun k hk ↦
          coeff_cHRow_summand_zero n (r' - 1) k (d - 2 * n) fun hdom hEq ↦ by
            have ⟨_, _, h3, _⟩ := hbox n r' k
              (hdom.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by omega, h2⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, by omega⟩))
              (by omega)
            omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [term]
        have heq_iff : cHExp 3 1 n (r' - 1) k = d - 2 * n ↔ jExp 3 3 (n - r' - k) + jExp 3 2 r' + 3 * r' * k = d := by
          have := hexp_id n r' k; omega
        rw [show (n - r' - k) + r' + k = n by ring]
        have hsgn_split : (if (n - 1 - k) % 2 = 0 then (1 : ℚ) else -1) =
            -((if (n - r' - k) % 2 = 0 then (1 : ℚ) else -1) * (if r' % 2 = 0 then (1 : ℚ) else -1)) := by
          rw [show (n - 1 - k) % 2 = ((n - r' - k) + r' - 1) % 2 by congr 1; ring]
          rcases Int.emod_two_eq_zero_or_one (n - r' - k) with h1 | h1 <;>
            rcases Int.emod_two_eq_zero_or_one r' with h2 | h2 <;>
            simp [h1, h2, Int.add_emod, Int.sub_emod]
        by_cases hdom : (1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)
        · by_cases hEq : jExp 3 3 (n - r' - k) + jExp 3 2 r' + 3 * r' * k = d
          · rcases hdom with ⟨hr1, hk0⟩ | ⟨hrn, hkn⟩
            · rw [ite_eq_left (by omega : 0 ≤ r' - 1), ite_eq_left hk0, zSignPow_one_base, mul_one,
                HahnSeries.coeff_neg, coeff_zSignPow_mul, coeff_qPow, ite_eq_left (heq_iff.mpr hEq), mul_one,
                Int.cast_neg, Int.cast_one, hsgn_split]
              simp only [hEq, hr1, hk0, and_self, true_or, ↓reduceIte]; ring
            · rw [ite_eq_right (by omega : ¬ (0 ≤ r' - 1)), ite_eq_left (by omega : k < 0), zSignPow_one_base, mul_one,
                coeff_zSignPow_mul, coeff_qPow, ite_eq_left (heq_iff.mpr hEq), mul_one,
                Int.cast_neg, Int.cast_one, hsgn_split]
              simp only [hEq, hrn, hkn, and_self, or_true, show ¬ (1 ≤ r') by omega, ↓reduceIte]; ring
          · rw [coeff_cHRow_summand_zero n (r' - 1) k (d - 2 * n) (fun _ h ↦ hEq (heq_iff.mp h)), mul_zero]
            simp only [hEq, and_false, ↓reduceIte]
        · simp only [hdom, false_and, ↓reduceIte]
          rcases le_or_gt 1 r' with hr1 | hrn
          · rw [ite_eq_left (by omega : 0 ≤ r' - 1), ite_eq_right (by omega : ¬ (0 ≤ k)), HahnSeries.coeff_zero, mul_zero]
          · rw [ite_eq_right (by omega : ¬ (0 ≤ r' - 1)), ite_eq_right (by omega : ¬ (k < 0)), HahnSeries.coeff_zero, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; simp only [Finset.mem_Icc] at hr' hk
    refine Finset.sum_bij_ne_zero (fun n _ _ ↦ n - r' - k)
      (fun n _ hne ↦ by
        simp only [Finset.mem_Icc]; dsimp only [term] at hne
        by_cases hcond : ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 3 (n - r' - k) + jExp 3 2 r' + 3 * r' * k = d
        · have := (hbox n r' k hcond.1 (by rw [hexp_id]; exact hcond.2)).1; omega
        · rw [ite_eq_right hcond] at hne; exact (hne rfl).elim)
      (fun _ _ _ _ _ _ h ↦ by omega)
      (fun m hm hne ↦ ⟨m + r' + k, by simp only [Finset.mem_Icc] at hm ⊢; omega,
        by simpa only [show m + r' + k - r' - k = m by ring] using hne, by ring⟩)
      (fun _ _ _ ↦ rfl)
  rw [hLHS_triple]
  have hRHS_triple : ((if p = 0 then jTheta 1 3 3 (by omega) else jThetaDeriv 1 3 3 (by omega)) * gamma6SNe0).coeff d =
      ∑ r' ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), ∑ k ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        ∑ m ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          if ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 3 m + jExp 3 2 r' + 3 * r' * k = d then
            (if p = 0 then (1 : ℚ) else (m : ℚ)) * (if 1 ≤ r' then (1 : ℚ) else -1) *
            (if m % 2 = 0 then (1 : ℚ) else -1) * (if r' % 2 = 0 then (1 : ℚ) else -1)
          else 0 := by
    set A : LSQ := if p = 0 then jTheta 1 3 3 (by omega) else jThetaDeriv 1 3 3 (by omega)
    have hA_low : ∀ e < 0, A.coeff e = 0 := fun e he ↦ by
      dsimp only [A]; split_ifs
      · exact coeff_lsSum_eq_zero_of_forall _ fun m ↦ coeff_zSignPow_qPow_zero' (-1) m _ e (by have := hm_nn m; omega)
      · exact coeff_lsSum_eq_zero_of_forall _ fun m ↦ by
          rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_qPow_zero' (-1) m _ e (by have := hm_nn m; omega), mul_zero]
    have hB_low : ∀ e < 0, gamma6SNe0.coeff e = 0 := fun e he ↦
      coeff_lsSum_eq_zero_of_forall _ fun r ↦ by
        split_ifs; · simp
        · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
            coeff_invOneSub_eq_zero_of_lt_zero h1sq (3 * r) (e - jExp 3 2 r) (by have := hr_nn r; omega), mul_zero]
    rw [coeff_mul_eq_sum_Icc A gamma6SNe0 hA_low hB_low, sub_zero]
    have hA_coeff : ∀ a ∈ Finset.Icc (0 : ℤ) d, A.coeff a =
        ∑ m ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          if jExp 3 3 m = a then (if p = 0 then (1 : ℚ) else (m : ℚ)) * (if m % 2 = 0 then (1 : ℚ) else -1)
          else 0 := fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha; dsimp only [A]; split_ifs with hp0
      · unfold jTheta
        rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 3 (by omega)) (M := R0) (fun m hm ↦
          coeff_zSignPow_qPow_zero' (-1) m _ a (by have := hbig_m m (by omega); omega))]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [coeff_zSignPow_mul, coeff_qPow]; split_ifs <;> ring
      · unfold jThetaDeriv
        rw [coeff_lsSum_eq_Icc (isSummableLS_jThetaDeriv 1 3 (by omega)) (M := R0) (fun m hm ↦ by
          rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_qPow_zero' (-1) m _ a (by have := hbig_m m (by omega); omega), mul_zero])]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_assoc, coeff_zC_mul, coeff_zSignPow_mul, coeff_qPow]; split_ifs <;> ring
    have hB_coeff : ∀ b : ℤ, 0 ≤ b → b ≤ d → gamma6SNe0.coeff b =
        ∑ r' ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), ∑ k ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          if ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 2 r' + 3 * r' * k = b then
            (if 1 ≤ r' then (1 : ℚ) else -1) * (if r' % 2 = 0 then (1 : ℚ) else -1)
          else 0 := fun b hb0 hbd ↦ by
      unfold gamma6SNe0
      rw [coeff_lsSum_eq_Icc isSummableLS_S_ne0 (M := R0) (fun r' hr' ↦ by
        split_ifs; · simp
        · rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul,
            coeff_invOneSub_eq_zero_of_lt_zero h1sq (3 * r') (b - jExp 3 2 r') (by have := hbig_r r' (by omega); omega), mul_zero])]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      by_cases hr'0 : r' = 0
      · subst hr'0; rw [ite_eq_left rfl, HahnSeries.coeff_zero]
        exact (Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (by omega)]).symm
      · rw [ite_eq_right hr'0, mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul]
        have hinv_sum : (invOneSub 1 (3 * r')).coeff (b - jExp 3 2 r') =
            ∑ k ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
              if ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 2 r' + 3 * r' * k = b then
                if 1 ≤ r' then (1 : ℚ) else -1
              else 0 := by
          set e : ℤ := b - jExp 3 2 r'
          by_cases hr1 : 1 ≤ r'
          · rw [coeff_invOneSub_pos h1sq (by omega : 0 < 3 * r') e]
            by_cases he : 0 ≤ e ∧ (3 * r') ∣ e
            · obtain ⟨he0, k0, hk0⟩ := he
              have hk0_nn : 0 ≤ k0 := by nlinarith
              have hk0_le : k0.natAbs ≤ R0 := by
                by_contra hgt; have := hbig_k r' k0 (Or.inl ⟨hr1, hk0_nn⟩) (by omega); have := hr_nn r'; omega
              rw [ite_eq_left ⟨he0, ⟨k0, hk0⟩⟩]; simp only [Int.cast_one, ite_self]
              rw [Finset.sum_eq_single k0]
              · rw [ite_eq_left ⟨Or.inl ⟨hr1, hk0_nn⟩, by omega⟩, ite_eq_left hr1]
              · intro k _ hne; rw [ite_eq_right]; rintro ⟨_, hEq⟩; exact hne (by nlinarith)
              · intro hnm; exact (hnm (by simp only [Finset.mem_Icc]; omega)).elim
            · rw [ite_eq_right he]
              exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun ⟨hdom, hEq⟩ ↦
                hdom.elim (fun ⟨_, hk0⟩ ↦ he ⟨by nlinarith, ⟨k, by omega⟩⟩) (fun ⟨h1, _⟩ ↦ by omega)).symm
          · have hrn : r' ≤ -1 := by omega
            have hneg_arg : invOneSub 1 (3 * r') = -qPow (-(3 * r')) * invOneSub 1 (-(3 * r')) := by
              have h := invOneSub_neg_arg h1sq (-(3 * r'))
              rw [neg_neg, zC_one] at h; simpa only [neg_mul, one_mul] using h
            rw [hneg_arg, neg_mul, HahnSeries.coeff_neg, coeff_qPow_mul, coeff_invOneSub_pos h1sq (by omega : 0 < -(3 * r'))]
            by_cases he : 0 ≤ e - -(3 * r') ∧ (-(3 * r')) ∣ (e - -(3 * r'))
            · obtain ⟨he0, m0, hm0⟩ := he
              set k0 : ℤ := -(m0 + 1)
              have hk0_neg : k0 ≤ -1 := by dsimp only [k0]; nlinarith
              have hk0_eq : 3 * r' * k0 = e := by dsimp only [k0]; nlinarith
              have hk0_le : k0.natAbs ≤ R0 := by
                by_contra hgt; have := hbig_k r' k0 (Or.inr ⟨hrn, hk0_neg⟩) (by omega); have := hr_nn r'; omega
              rw [ite_eq_left ⟨he0, ⟨m0, hm0⟩⟩]; simp only [Int.cast_one, ite_self]
              rw [Finset.sum_eq_single k0]
              · rw [ite_eq_left ⟨Or.inr ⟨hrn, hk0_neg⟩, by omega⟩, ite_eq_right hr1]
              · intro k _ hne; rw [ite_eq_right]; rintro ⟨_, hEq⟩; exact hne (by nlinarith)
              · intro hnm; exact (hnm (by simp only [Finset.mem_Icc]; omega)).elim
            · rw [ite_eq_right he, neg_zero]
              exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun ⟨hdom, hEq⟩ ↦
                hdom.elim (fun ⟨h1, _⟩ ↦ by omega) (fun ⟨_, hk0⟩ ↦ he ⟨by nlinarith, ⟨-k - 1, by nlinarith⟩⟩)).symm
        rw [hinv_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    have hstep1 : ∑ a ∈ Finset.Icc (0 : ℤ) d, A.coeff a * gamma6SNe0.coeff (d - a) =
        ∑ a ∈ Finset.Icc (0 : ℤ) d, ∑ r' ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          ∑ k ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), ∑ m ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
            if jExp 3 3 m = a ∧ ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 2 r' + 3 * r' * k = d - a then
              (if p = 0 then (1 : ℚ) else (m : ℚ)) * (if 1 ≤ r' then (1 : ℚ) else -1) *
              (if m % 2 = 0 then (1 : ℚ) else -1) * (if r' % 2 = 0 then (1 : ℚ) else -1)
            else 0 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hA_coeff a ha, hB_coeff (d - a) (by simp only [Finset.mem_Icc] at ha; omega) (by simp only [Finset.mem_Icc] at ha; omega),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases h1 : jExp 3 3 m = a
      · by_cases h2 : ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 2 r' + 3 * r' * k = d - a
        · simp only [h1, h2, and_self, ↓reduceIte]; ring
        · simp [h1, h2]
      · simp [h1]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hcond : ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 3 m + jExp 3 2 r' + 3 * r' * k = d
    · rw [ite_eq_left hcond, Finset.sum_eq_single (jExp 3 3 m)]
      · rw [ite_eq_left ⟨rfl, hcond.1, by omega⟩]
      · intro a _ hne; rw [ite_eq_right (fun h ↦ hne h.1.symm)]
      · intro hnm; exact (hnm (by simp only [Finset.mem_Icc]; have := hm_nn m; have := hr_nn r'; have := hdomain_nn r' k hcond.1; omega)).elim
    · rw [ite_eq_right hcond]
      exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun ⟨h1, h2, h3⟩ ↦ hcond ⟨h2, by omega⟩
  rw [hRHS_triple]
  refine Finset.sum_congr rfl fun r' hr' ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  by_cases hdom : (1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)
  · by_cases hp0 : p = 0
    · exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [term]; simp only [hp0, ↓reduceIte]
    · set d' : ℤ := d - jExp 3 2 r' - 3 * r' * k
      have h1 : (jTheta 1 3 3 (by omega)).coeff d' = 0 := by rw [hj0, HahnSeries.coeff_zero]
      have hj0_d' : ∑ m ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          (if jExp 3 3 m = d' then (if m % 2 = 0 then (1 : ℚ) else -1) else 0) = 0 := by
        unfold jTheta at h1
        rw [coeff_lsSum_eq_Icc (isSummableLS_jTheta 1 3 (by omega)) (M := R0) (fun m hm ↦
          coeff_zSignPow_qPow_zero' (-1) m _ d' (by
            have := hr_nn r'; have := hdomain_nn r' k hdom; have := hbig_m m (by omega); omega))] at h1
        refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans h1
        rw [coeff_zSignPow_mul, coeff_qPow, Int.cast_neg, Int.cast_one]; split_ifs <;> ring
      have hdiff_eq : ∑ m ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), term m r' k -
          ∑ m ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
            (if ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 3 m + jExp 3 2 r' + 3 * r' * k = d then
              (if p = 0 then (1 : ℚ) else (m : ℚ)) * (if 1 ≤ r' then (1 : ℚ) else -1) *
              (if m % 2 = 0 then (1 : ℚ) else -1) * (if r' % 2 = 0 then (1 : ℚ) else -1)
            else 0) =
          (((r' + k : ℤ) : ℚ) * (if 1 ≤ r' then (1 : ℚ) else -1) * (if r' % 2 = 0 then (1 : ℚ) else -1)) *
          ∑ m ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
            (if jExp 3 3 m = d' then (if m % 2 = 0 then (1 : ℚ) else -1) else 0) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [term]; simp only [hp0, ↓reduceIte]
        by_cases hEq : jExp 3 3 m = d'
        · have hboth : ((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 3 m + jExp 3 2 r' + 3 * r' * k = d := ⟨hdom, by omega⟩
          rw [ite_eq_left hboth, ite_eq_left hboth, ite_eq_left hEq]; push_cast; ring
        · have hnboth : ¬ (((1 ≤ r' ∧ 0 ≤ k) ∨ (r' ≤ -1 ∧ k ≤ -1)) ∧ jExp 3 3 m + jExp 3 2 r' + 3 * r' * k = d) :=
            fun h ↦ hEq (by omega)
          rw [ite_eq_right hnboth, ite_eq_right hnboth, ite_eq_right hEq]; ring
      rw [hj0_d', mul_zero] at hdiff_eq; exact sub_eq_zero.mp hdiff_eq
  · exact Finset.sum_congr rfl fun m _ ↦ by
      dsimp only [term]; rw [ite_eq_right (fun h ↦ hdom h.1), ite_eq_right (fun h ↦ hdom h.1)]

/-- **0th-order evaluation of `cH 1 1 3` at `z = q²`**:
`cH 1 1 3 0 * j(-q⁵; q⁶) + cH 1 1 3 1 * (q² j(-q⁸; q⁶)) = -(q³; q³)³_∞`. -/
theorem cH_1_1_3_eval_q2_zero :
    cH 1 1 3 (by omega) 0 * jTheta (-1) 5 6 (by omega) +
      cH 1 1 3 (by omega) 1 * (qPow 2 * jTheta (-1) 8 6 (by omega)) =
    -((toLSQ (eulerProdPow ℤ 3)) ^ 3) := by
  have heval := theta_deg2_evalZ_eq_basis h1sq 1 (Q := 3) (by omega) (cH 1 1 3 (by omega))
    (fun n ↦ cH_rec h1sq 1 (by omega) n) 1 2 h1sq (isSummableLS_cH_evalZ h1sq 1 (by omega) h1sq 2)
  simp only [zSignPow_one_base, mul_one, zC_one, one_mul,
    show (1 : ℤ) + 2 * 2 = 5 by norm_num, show (3 : ℤ) + 1 + 2 * 2 = 8 by norm_num,
    show (2 : ℤ) * 3 = 6 by norm_num] at heval
  rw [← heval]
  have hsum_all' : IsSummableLS (fun n : ℤ ↦ cH 1 1 3 (by omega) n * qPow (2 * n)) := by
    convert isSummableLS_cH_evalZ h1sq 1 (Q := 3) (by omega) h1sq 2 using 1; funext n; rw [zSignPow_one_base, mul_one]
  have hsum_row : IsSummableLS (fun n : ℤ ↦ cHRow 1 1 3 (by omega) n (-1) * qPow (2 * n)) := by
    convert isSummableLS_shift (isSummableLS_neg_tailJ 3 (by omega)) 2 using 1; funext n; exact cHRow_1_1_3_neg_one_mul_qPow n
  have hsum_diff : IsSummableLS (fun n : ℤ ↦
      (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)) * qPow (2 * n)) := by
    convert isSummableLS_sub hsum_all' hsum_row using 1; funext n; ring
  have hdiff := lsSum_cH_1_1_3_sub_neg_one 0 (by decide) (by convert hsum_diff using 1; funext n; simp)
  simp only [↓reduceIte, one_mul] at hdiff
  have hrow_val : lsSum (fun n : ℤ ↦ cHRow 1 1 3 (by omega) n (-1) * qPow (2 * n)) hsum_row =
      -((toLSQ (eulerProdPow ℤ 3)) ^ 3) := by
    have h0 := lsSum_neg_tailJ_eq_neg_eulerProd_cube 3 (by omega)
    simp only [show (3 : ℤ).toNat = 3 by decide] at h0
    rw [← h0, ← lsSum_shift (isSummableLS_neg_tailJ 3 (by omega)) 2]
    exact lsSum_congr _ _ fun n ↦ cHRow_1_1_3_neg_one_mul_qPow n
  refine (lsSum_congr _ (isSummableLS_add hsum_diff hsum_row) fun n ↦ by ring).trans ?_
  rw [lsSum_add hsum_diff hsum_row, hrow_val, show lsSum _ hsum_diff = 0 from hdiff, zero_add]

/-- **1st-order evaluation of `cH 1 1 3` at `z = q²`**:
`cH 1 1 3 0 * (2 j'(-q⁵; q⁶)) + cH 1 1 3 1 * (q² (j(-q⁸; q⁶) + 2 j'(-q⁸; q⁶)))
  = (q³; q³)³_∞ * (gamma6SNe0 + 1)`. -/
theorem cH_1_1_3_eval_q2_one :
    cH 1 1 3 (by omega) 0 * (2 * jThetaDeriv (-1) 5 6 (by omega)) +
      cH 1 1 3 (by omega) 1 * (qPow 2 * (jTheta (-1) 8 6 (by omega) +
        2 * jThetaDeriv (-1) 8 6 (by omega))) =
    (toLSQ (eulerProdPow ℤ 3)) ^ 3 * (gamma6SNe0 + 1) := by
  have heval := theta_deg2_deriv_evalZ_eq_basis h1sq 1 (Q := 3) (by omega) (cH 1 1 3 (by omega))
    (fun n ↦ cH_rec h1sq 1 (by omega) n) 1 2 h1sq (by
      convert isSummableLS_n_mul_cH_1_1_3_evalZ using 1; funext n; rw [zSignPow_one_base, mul_one])
  simp only [zSignPow_one_base, mul_one, zC_one, one_mul,
    show (1 : ℤ) + 2 * 2 = 5 by norm_num, show (3 : ℤ) + 1 + 2 * 2 = 8 by norm_num,
    show (2 : ℤ) * 3 = 6 by norm_num] at heval
  rw [← heval]
  have hsum_row : IsSummableLS (fun n : ℤ ↦ zC n * cHRow 1 1 3 (by omega) n (-1) * qPow (2 * n)) := by
    convert isSummableLS_n_mul_neg_tailJ3 using 1; funext n; rw [mul_assoc, cHRow_1_1_3_neg_one_mul_qPow n]
  have hsum_diff : IsSummableLS (fun n : ℤ ↦
      zC n * (cH 1 1 3 (by omega) n - cHRow 1 1 3 (by omega) n (-1)) * qPow (2 * n)) := by
    convert isSummableLS_sub isSummableLS_n_mul_cH_1_1_3_evalZ hsum_row using 1; funext n; ring
  have hdiff := lsSum_cH_1_1_3_sub_neg_one 1 (by decide) (by convert hsum_diff using 1; funext n; simp)
  simp only [one_ne_zero, ↓reduceIte] at hdiff
  have hrow_val : lsSum (fun n : ℤ ↦ zC n * cHRow 1 1 3 (by omega) n (-1) * qPow (2 * n)) hsum_row =
      (toLSQ (eulerProdPow ℤ 3)) ^ 3 := by
    rw [← lsSum_n_mul_neg_tailJ3]
    exact lsSum_congr _ _ fun n ↦ by rw [mul_assoc, cHRow_1_1_3_neg_one_mul_qPow n]
  refine (lsSum_congr _ (isSummableLS_add hsum_diff hsum_row) fun n ↦ by ring).trans ?_
  rw [lsSum_add hsum_diff hsum_row, hrow_val, show lsSum _ hsum_diff = (toLSQ (eulerProdPow ℤ 3)) ^ 3 * gamma6SNe0 from hdiff]; ring

end CH113Eval

end LostNotebook.MockTheta.SixthOrder
