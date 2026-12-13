/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG.ThetaIdentities
public import LostNotebook.Core.HickersonG.AppellChangeZ

/-!
# Hickerson–Mortenson (2014) Functional Equations and Dissections of `appellM`

Proves the algebraic functional equations and root-of-unity-free dissections of the
cleared-denominator Appell–Lerch sum `appellM` over `LSQ = HahnSeries ℤ ℚ`:

1. **`x`-shift functional equations** (HM Prop. 2.1 / (2.2b)):
   * `appellM_shift_x`: `M(q^Q x, Q, z) = j(z; q^Q) - x · M(x, Q, z)`.
   * `appellM_shift_x_neg`: `M(q^{-Q} x, Q, z) = x^{-1} q^Q (j(z; q^Q) - M(x, Q, z))`.
2. **Root-of-unity-free general `n`-dissection of `appellM`**:
   * `invOneSub_dissect_n`: `(1 - s q^a)^{-1} = ∑_{j=0}^{n-1} s^j q^{a j} (1 - s^n q^{n a})^{-1}`.
   * `appellM_raw_dissect`: expresses `M(x, Q, z)` as an `n × n` sum of base-`n² Q` Appell sums
     for every `n > 0` with no complex roots of unity.
3. **Hickerson–Mortenson Theorem 2.5 / Corollary 2.7 (`n = 2` dissection)**:
   * `appellM_dissect2`: cleared-denominator 2-dissection of `M(x, Q, z)` into two base-`4Q`
     Appell sums at `z' = z⁴` plus a single theta product, proved via a 3-step Schröter collapse.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.Core.HickersonG

/-! ### Section 1: `x`-Shift Functional Equations for `appellM` -/

/-- **`x`-shift functional equation for `appellM`** (HM Prop. 2.1 / (2.2b)):
$$M(q^Q x, Q, z) = j(z; q^Q) - x \cdot M(x, Q, z)$$
whenever `¬ (sx * sz = 1 ∧ Q ∣ (ax + az))`. -/
theorem appellM_shift_x {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd : ¬ (sx * sz = 1 ∧ Q ∣ (ax + az))) :
    appellM hsx (ax + Q) Q hsz az hQ =
      jTheta sz az Q hQ - zC sx * qPow ax * appellM hsx ax Q hsz az hQ := by
  have hsxz : (sx * sz) ^ 2 = 1 := by
    calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
      _ = 1 := by rw [hsx, hsz, mul_one]
  have hnsz : (-sz) ^ 2 = 1 := by
    calc (-sz) ^ 2 = sz ^ 2 := by ring
      _ = 1 := hsz
  have hterm_eq : ∀ r : ℤ,
      zSignPow (-sz) r * qPow (jExp Q az r) * invOneSub (sx * sz) (ax + Q + az + Q * (r - 1)) =
      zSignPow (-sz) r * qPow (jExp Q az r) -
        zC sx * qPow ax *
          (zSignPow (-sz) (r + 1) * qPow (jExp Q az (r + 1)) *
            invOneSub (sx * sz) (ax + az + Q * ((r + 1) - 1))) := by
    intro r
    have harg : ax + Q + az + Q * (r - 1) = ax + az + Q * r := by ring
    have harg' : ax + az + Q * ((r + 1) - 1) = ax + az + Q * r := by ring
    rw [harg, harg']
    have hne : ¬ (sx * sz = 1 ∧ ax + az + Q * r = 0) := by
      intro ⟨hs, he⟩
      exact hnd ⟨hs, ⟨-r, by linarith⟩⟩
    have hinv : invOneSub (sx * sz) (ax + az + Q * r) =
        1 + zC (sx * sz) * qPow (ax + az + Q * r) * invOneSub (sx * sz) (ax + az + Q * r) := by
      have hm := mul_invOneSub hsxz (ax + az + Q * r) hne
      linear_combination hm
    have hexp : jExp Q az r + (ax + az + Q * r) = ax + jExp Q az (r + 1) := by
      unfold jExp
      have h1 := two_mul_div_two_mul_pred r
      have h2 := two_mul_div_two_mul_pred (r + 1)
      have hmul : 2 * (Q * (r * (r - 1) / 2) + az * r + (ax + az + Q * r)) =
          2 * (ax + (Q * ((r + 1) * ((r + 1) - 1) / 2) + az * (r + 1))) := by
        linear_combination Q * h1 - Q * h2
      omega
    have hsign : zSignPow (-sz) (r + 1) = -zC sz * zSignPow (-sz) r := by
      rw [zSignPow_add hnsz, zSignPow_one, zC_neg]; ring
    have hq : qPow (jExp Q az r) * qPow (ax + az + Q * r) = qPow ax * qPow (jExp Q az (r + 1)) := by
      rw [qPow_mul_qPow, hexp, ← qPow_mul_qPow]
    rw [hsign]
    calc zSignPow (-sz) r * qPow (jExp Q az r) * invOneSub (sx * sz) (ax + az + Q * r)
        = zSignPow (-sz) r * qPow (jExp Q az r) *
            (1 + zC (sx * sz) * qPow (ax + az + Q * r) * invOneSub (sx * sz) (ax + az + Q * r)) := by
            conv_lhs => rw [hinv]
      _ = zSignPow (-sz) r * qPow (jExp Q az r) +
          zC sx * zC sz * zSignPow (-sz) r * (qPow (jExp Q az r) * qPow (ax + az + Q * r)) *
            invOneSub (sx * sz) (ax + az + Q * r) := by rw [zC_mul]; ring
      _ = zSignPow (-sz) r * qPow (jExp Q az r) +
          zC sx * zC sz * zSignPow (-sz) r * (qPow ax * qPow (jExp Q az (r + 1))) *
            invOneSub (sx * sz) (ax + az + Q * r) := by rw [hq]
      _ = _ := by ring
  unfold appellM jTheta
  have h1 := isSummableLS_appellM hsx (ax + Q) hsz az hQ
  have h2 := isSummableLS_jTheta sz az hQ
  have h3 := isSummableLS_mul_left (zC sx * qPow ax)
    (isSummableLS_shift (isSummableLS_appellM hsx ax hsz az hQ) 1)
  rw [← lsSum_shift (isSummableLS_appellM hsx ax hsz az hQ) 1, ← lsSum_mul_left, ← lsSum_sub h2 h3]
  exact lsSum_congr h1 (isSummableLS_sub h2 h3) hterm_eq

/-- Backward `x`-shift for `appellM`:
`M(q^{-Q} x, Q, z) = x^{-1} q^Q (j(z; q^Q) - M(x, Q, z))`. -/
lemma appellM_shift_x_neg {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ) {Q : ℤ} (hQ : 0 < Q)
    (hnd : ¬ (sx * sz = 1 ∧ Q ∣ (ax + az))) :
    appellM hsx (ax - Q) Q hsz az hQ =
      zC sx * qPow (Q - ax) * (jTheta sz az Q hQ - appellM hsx ax Q hsz az hQ) := by
  have hnd' : ¬ (sx * sz = 1 ∧ Q ∣ ((ax - Q) + az)) := by
    intro ⟨hs, k, hk⟩
    exact hnd ⟨hs, k + 1, by linarith⟩
  have h := appellM_shift_x hsx (ax - Q) hsz az hQ hnd'
  rw [show (ax - Q) + Q = ax by ring] at h
  have hsx2 : zC sx * zC sx = 1 := by rw [← zC_mul, ← sq, hsx, zC_one]
  have hq : qPow (Q - ax) * qPow (ax - Q) = 1 := by
    rw [qPow_mul_qPow, show Q - ax + (ax - Q) = 0 by ring, qPow_zero]
  calc appellM hsx (ax - Q) Q hsz az hQ
      = (zC sx * zC sx) * (qPow (Q - ax) * qPow (ax - Q)) * appellM hsx (ax - Q) Q hsz az hQ := by
          rw [hsx2, hq]; ring
    _ = zC sx * qPow (Q - ax) * (zC sx * qPow (ax - Q) * appellM hsx (ax - Q) Q hsz az hQ) := by ring
    _ = zC sx * qPow (Q - ax) * (jTheta sz az Q hQ - appellM hsx ax Q hsz az hQ) := by
          congr 1; linear_combination h

/-! ### Section 2: Root-of-Unity-Free General `n`-Dissection of `appellM` -/

private lemma qPow_pow_nat (a : ℤ) (k : ℕ) : (qPow a) ^ k = qPow (a * (k : ℤ)) := by
  induction k with
  | zero => simp [qPow_zero]
  | succ m ih =>
    rw [pow_succ, ih, qPow_mul_qPow, Nat.cast_succ]
    congr 1; ring

/-- Exact finite geometric multisection of `invOneSub`:
for `n > 0`, `s² = 1`, `a : ℤ`, excluding the single even-`n` pole `(Even n ∧ s = -1 ∧ a = 0)`:
$$(1 - s q^a)^{-1} = \sum_{j=0}^{n-1} s^j q^{a j} \cdot (1 - s^n q^{n a})^{-1}.$$ -/
lemma invOneSub_dissect_n {n : ℕ} (hn : 0 < n) {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ)
    (hnd : Even n → ¬ (s = -1 ∧ a = 0)) :
    invOneSub s a =
      ∑ j ∈ Finset.range n, zSignPow s (j : ℤ) * qPow (a * (j : ℤ)) * invOneSub (s ^ n) ((n : ℤ) * a) := by
  have hsn : (s ^ n) ^ 2 = 1 := by
    calc (s ^ n) ^ 2 = (s ^ 2) ^ n := by ring
      _ = 1 := by rw [hs, one_pow]
  have hpow : ∀ k : ℕ, zSignPow s (k : ℤ) = (zC s) ^ k := fun k ↦ by
    induction k with
    | zero => simp [zSignPow_zero]
    | succ m ih =>
      rw [Nat.cast_succ, zSignPow_add hs, ih, zSignPow_one, pow_succ]
  have hgeom : (1 - zC s * qPow a) * ∑ j ∈ Finset.range n, zSignPow s (j : ℤ) * qPow (a * (j : ℤ)) =
      1 - zC (s ^ n) * qPow ((n : ℤ) * a) := by
    have hrew : ∑ j ∈ Finset.range n, zSignPow s (j : ℤ) * qPow (a * (j : ℤ)) =
        ∑ j ∈ Finset.range n, (zC s * qPow a) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpow j, mul_pow, qPow_pow_nat]
    rw [hrew]
    have htel := geom_sum_mul_neg (zC s * qPow a) n
    have hzc_pow : ∀ k : ℕ, zSignPow s (k : ℤ) = zC (s ^ k) := fun k ↦ by
      induction k with
      | zero => simp [zSignPow_zero, zC_one]
      | succ m ih => rw [Nat.cast_succ, zSignPow_add hs, ih, zSignPow_one, pow_succ, zC_mul]
    have hpow_n : (zC s * qPow a) ^ n = zC (s ^ n) * qPow ((n : ℤ) * a) := by
      rw [mul_pow, qPow_pow_nat, mul_comm a (n : ℤ), ← hpow n, hzc_pow n]
    rw [mul_comm, htel, hpow_n]
  by_cases hpole : s = 1 ∧ a = 0
  · obtain ⟨rfl, rfl⟩ := hpole
    simp only [one_pow, mul_zero, invOneSub_one_zero, mul_zero, Finset.sum_const_zero]
  · have hpole_n : ¬ (s ^ n = 1 ∧ (n : ℤ) * a = 0) := by
      intro ⟨hsn1, hna0⟩
      have ha0 : a = 0 := by
        rcases mul_eq_zero.mp hna0 with h | h
        · omega
        · exact h
      have hscases : s = 1 ∨ s = -1 := by
        have : (s - 1) * (s + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      rcases hscases with rfl | rfl
      · exact hpole ⟨rfl, ha0⟩
      · rcases Nat.even_or_odd n with hev | ⟨t, rfl⟩
        · exact hnd hev ⟨rfl, ha0⟩
        · have hodd : ((-1 : ℤ) ^ (2 * t + 1)) = -1 := by rw [pow_succ, pow_mul]; norm_num
          rw [hodd] at hsn1; omega
    have h1 : (1 - zC s * qPow a) * invOneSub s a = 1 := mul_invOneSub hs a hpole
    have h2 : (1 - zC s * qPow a) *
        (∑ j ∈ Finset.range n, zSignPow s (j : ℤ) * qPow (a * (j : ℤ)) * invOneSub (s ^ n) ((n : ℤ) * a)) = 1 := by
      rw [← Finset.sum_mul, ← mul_assoc, hgeom, mul_invOneSub hsn ((n : ℤ) * a) hpole_n]
    exact mul_left_cancel₀ (oneSub_ne_zero hs a hpole) (h1.trans h2.symm)

private lemma zSignPow_pow_eq {s : ℤ} (hs : s ^ 2 = 1) (n : ℕ) (k : ℤ) :
    zSignPow (s ^ n) k = zSignPow s ((n : ℤ) * k) := by
  have hpow : ∀ m : ℕ, s ^ m = if (m : ℤ) % 2 = 0 then 1 else s := by
    intro m
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [ite_eq_left (by omega), show t + t = 2 * t by ring, pow_mul, hs, one_pow]
    · rw [ite_eq_right (by omega), pow_succ, pow_mul, hs, one_pow, one_mul]
  rw [hpow n]
  unfold zSignPow
  by_cases hn2 : (n : ℤ) % 2 = 0
  · rw [ite_eq_left hn2]
    have hnk : ((n : ℤ) * k) % 2 = 0 := by
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (n : ℤ) = 2 * t := Int.dvd_of_emod_eq_zero hn2
      rw [ht, show 2 * t * k = 2 * (t * k) by ring]; omega
    rw [ite_eq_left hnk]
    split_ifs <;> simp
  · rw [ite_eq_right hn2]
    have hn1 : (n : ℤ) % 2 = 1 := by omega
    have hiff : ((n : ℤ) * k) % 2 = 0 ↔ k % 2 = 0 := by
      constructor <;> intro h
      · by_contra hk
        have hk1 : k % 2 = 1 := by omega
        have : ((n : ℤ) * k) % 2 = 1 := by rw [Int.mul_emod, hn1, hk1]; decide
        omega
      · rw [Int.mul_emod, hn1, h]; decide
    by_cases hk : k % 2 = 0
    · rw [ite_eq_left hk, ite_eq_left (hiff.mpr hk)]
    · rw [ite_eq_right hk, ite_eq_right (fun hc ↦ hk (hiff.mp hc))]

/-- **Root-of-Unity-Free General `n`-Dissection of `appellM`**:
for every `n > 0`, `sx² = sz² = 1`, `Q > 0`, excluding only the even-`n` pole
`(Even n → ¬ (sx * sz = -1 ∧ Q ∣ (ax + az)))`:
$$M(s_x q^{a_x}, Q, s_z q^{a_z})
  = \sum_{t=0}^{n-1} \sum_{j=0}^{n-1} (-s_z)^t (s_x s_z)^j
    q^{Q \binom{t}{2} + a_z t + (a_x + a_z + Q(t - 1)) j}
    M\bigl(-(-s_x)^n q^{Q \binom{n}{2} + n a_x - n Q j},\; n^2 Q,\;
      -(-s_z)^n q^{Q \binom{n}{2} + n a_z + n Q (t + j)}\bigr).$$
Notice that the new `x`-parameter is completely independent of `t`. -/
theorem appellM_raw_dissect {n : ℕ} (hn : 0 < n)
    {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) {Q : ℤ} (hQ : 0 < Q)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ)
    (hnd : Even n → ¬ (sx * sz = -1 ∧ Q ∣ (ax + az))) :
    appellM hsx ax Q hsz az hQ =
      ∑ t ∈ Finset.range n, ∑ j ∈ Finset.range n,
        zSignPow (-sz) (t : ℤ) * zSignPow (sx * sz) (j : ℤ) *
        qPow (Q * ((t : ℤ) * ((t : ℤ) - 1) / 2) + az * (t : ℤ) + (ax + az + Q * ((t : ℤ) - 1)) * (j : ℤ)) *
        appellM (by
          rw [neg_sq, ← pow_mul, mul_comm n 2, pow_mul, neg_sq, hsx, one_pow] : (-((-sx) ^ n)) ^ 2 = 1)
          (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * ax - (n : ℤ) * Q * (j : ℤ))
          ((n : ℤ) * (n : ℤ) * Q)
          (by
            rw [neg_sq, ← pow_mul, mul_comm n 2, pow_mul, neg_sq, hsz, one_pow] : (-((-sz) ^ n)) ^ 2 = 1)
          (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * az + (n : ℤ) * Q * ((t : ℤ) + (j : ℤ)))
          (by positivity) := by
  have hn2Q : 0 < (n : ℤ) * (n : ℤ) * Q := by positivity
  have hsxz : (sx * sz) ^ 2 = 1 := by
    calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
      _ = 1 := by rw [hsx, hsz, mul_one]
  have hnsx : (-sx) ^ 2 = 1 := by ring_nf; exact hsx
  have hnsz : (-sz) ^ 2 = 1 := by ring_nf; exact hsz
  have hsx' : (-((-sx) ^ n)) ^ 2 = 1 := by
    rw [neg_sq, ← pow_mul, mul_comm n 2, pow_mul, neg_sq, hsx, one_pow]
  have hsz' : (-((-sz) ^ n)) ^ 2 = 1 := by
    rw [neg_sq, ← pow_mul, mul_comm n 2, pow_mul, neg_sq, hsz, one_pow]
  have hs_prod : (-((-sx) ^ n)) * (-((-sz) ^ n)) = (sx * sz) ^ n := by
    rw [neg_mul_neg, ← mul_pow, neg_mul_neg]
  have hexp_split : ∀ (t j : ℕ) (k : ℤ),
      Q * ((t : ℤ) * ((t : ℤ) - 1) / 2) + az * (t : ℤ) + (ax + az + Q * ((t : ℤ) - 1)) * (j : ℤ) +
        jExp ((n : ℤ) * (n : ℤ) * Q)
          (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * az + (n : ℤ) * Q * ((t : ℤ) + (j : ℤ))) k =
      jExp Q az ((n : ℤ) * k + (t : ℤ)) + (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) * (j : ℤ) := by
    intro t j k
    unfold jExp
    have h1 := two_mul_div_two_mul_pred (t : ℤ)
    have h2 := two_mul_div_two_mul_pred k
    have h3 := two_mul_div_two_mul_pred (n : ℤ)
    have h4 := two_mul_div_two_mul_pred ((n : ℤ) * k + (t : ℤ))
    have hmul : 2 * (Q * ((t : ℤ) * ((t : ℤ) - 1) / 2) + az * (t : ℤ) + (ax + az + Q * ((t : ℤ) - 1)) * (j : ℤ) +
        ((n : ℤ) * (n : ℤ) * Q * (k * (k - 1) / 2) +
          (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * az + (n : ℤ) * Q * ((t : ℤ) + (j : ℤ))) * k)) =
        2 * (Q * (((n : ℤ) * k + (t : ℤ)) * ((n : ℤ) * k + (t : ℤ) - 1) / 2) +
          az * ((n : ℤ) * k + (t : ℤ)) + (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) * (j : ℤ)) := by
      linear_combination Q * h1 + (n : ℤ) * (n : ℤ) * Q * h2 + Q * k * h3 - Q * h4
    omega
  have harg_split : ∀ (t j : ℕ) (k : ℤ),
      (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * ax - (n : ℤ) * Q * (j : ℤ)) +
        (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * az + (n : ℤ) * Q * ((t : ℤ) + (j : ℤ))) +
        ((n : ℤ) * (n : ℤ) * Q) * (k - 1) =
      (n : ℤ) * (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) := by
    intro t j k
    have h3 := two_mul_div_two_mul_pred (n : ℤ)
    linear_combination Q * h3
  have hsign_split : ∀ (t : ℕ) (k : ℤ),
      zSignPow (-sz) (t : ℤ) * zSignPow (-(-((-sz) ^ n))) k =
        zSignPow (-sz) ((n : ℤ) * k + (t : ℤ)) := fun t k ↦ by
    rw [neg_neg, zSignPow_pow_eq hnsz n k, add_comm, zSignPow_add hnsz]
  have hterm_eq : ∀ (t j : ℕ) (k : ℤ),
      zSignPow (-sz) (t : ℤ) * zSignPow (sx * sz) (j : ℤ) *
        qPow (Q * ((t : ℤ) * ((t : ℤ) - 1) / 2) + az * (t : ℤ) + (ax + az + Q * ((t : ℤ) - 1)) * (j : ℤ)) *
        (zSignPow (-(-((-sz) ^ n))) k *
          qPow (jExp ((n : ℤ) * (n : ℤ) * Q)
            (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * az + (n : ℤ) * Q * ((t : ℤ) + (j : ℤ))) k) *
          invOneSub ((-((-sx) ^ n)) * (-((-sz) ^ n)))
            ((Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * ax - (n : ℤ) * Q * (j : ℤ)) +
              (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * az + (n : ℤ) * Q * ((t : ℤ) + (j : ℤ))) +
              ((n : ℤ) * (n : ℤ) * Q) * (k - 1))) =
      zSignPow (-sz) ((n : ℤ) * k + (t : ℤ)) * qPow (jExp Q az ((n : ℤ) * k + (t : ℤ))) *
        (zSignPow (sx * sz) (j : ℤ) * qPow ((ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) * (j : ℤ)) *
          invOneSub ((sx * sz) ^ n) ((n : ℤ) * (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)))) := by
    intro t j k
    rw [hs_prod, harg_split t j k]
    have hq : qPow (Q * ((t : ℤ) * ((t : ℤ) - 1) / 2) + az * (t : ℤ) + (ax + az + Q * ((t : ℤ) - 1)) * (j : ℤ)) *
        qPow (jExp ((n : ℤ) * (n : ℤ) * Q)
          (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * az + (n : ℤ) * Q * ((t : ℤ) + (j : ℤ))) k) =
        qPow (jExp Q az ((n : ℤ) * k + (t : ℤ))) *
          qPow ((ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) * (j : ℤ)) := by
      rw [qPow_mul_qPow, qPow_mul_qPow, hexp_split t j k]
    calc _ = (zSignPow (-sz) (t : ℤ) * zSignPow (-(-((-sz) ^ n))) k) * zSignPow (sx * sz) (j : ℤ) *
          (qPow (Q * ((t : ℤ) * ((t : ℤ) - 1) / 2) + az * (t : ℤ) + (ax + az + Q * ((t : ℤ) - 1)) * (j : ℤ)) *
            qPow (jExp ((n : ℤ) * (n : ℤ) * Q)
              (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * az + (n : ℤ) * Q * ((t : ℤ) + (j : ℤ))) k)) *
          invOneSub ((sx * sz) ^ n) ((n : ℤ) * (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1))) := by ring
      _ = _ := by rw [hsign_split t k, hq]; ring
  ext d
  obtain ⟨B, C, hBC⟩ := quad_exp_ge_linear_jExp' hQ az
  have hlow_inv : ∀ (s a' e : ℤ), s ^ 2 = 1 → e < 0 → (invOneSub s a').coeff e = 0 :=
    fun s a' e hs' he ↦ coeff_invOneSub_eq_zero_of_lt_zero hs' a' e he
  have hsn : ((sx * sz) ^ n) ^ 2 = 1 := by
    calc ((sx * sz) ^ n) ^ 2 = ((sx * sz) ^ 2) ^ n := by ring
      _ = 1 := by rw [hsxz, one_pow]
  have hvan_L : ∀ r : ℤ, d < jExp Q az r →
      (zSignPow (-sz) r * qPow (jExp Q az r) * invOneSub (sx * sz) (ax + az + Q * (r - 1))).coeff d = 0 := by
    intro r hr
    rw [mul_assoc, coeff_zSignPow_mul, coeff_qPow_mul, hlow_inv _ _ _ hsxz (by omega), mul_zero]
  have hvan_R : ∀ (t j : ℕ) (k : ℤ),
      d < jExp Q az ((n : ℤ) * k + (t : ℤ)) + (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) * (j : ℤ) →
      (zSignPow (-sz) ((n : ℤ) * k + (t : ℤ)) * qPow (jExp Q az ((n : ℤ) * k + (t : ℤ))) *
        (zSignPow (sx * sz) (j : ℤ) * qPow ((ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) * (j : ℤ)) *
          invOneSub ((sx * sz) ^ n) ((n : ℤ) * (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1))))).coeff d = 0 := by
    intro t j k hr
    have hrew : zSignPow (-sz) ((n : ℤ) * k + (t : ℤ)) * qPow (jExp Q az ((n : ℤ) * k + (t : ℤ))) *
        (zSignPow (sx * sz) (j : ℤ) * qPow ((ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) * (j : ℤ)) *
          invOneSub ((sx * sz) ^ n) ((n : ℤ) * (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)))) =
        zSignPow (-sz) ((n : ℤ) * k + (t : ℤ)) * (zSignPow (sx * sz) (j : ℤ) *
          (qPow (jExp Q az ((n : ℤ) * k + (t : ℤ)) + (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) * (j : ℤ)) *
            invOneSub ((sx * sz) ^ n) ((n : ℤ) * (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1))))) := by
      rw [← qPow_mul_qPow]; ring
    rw [hrew, coeff_zSignPow_mul, coeff_zSignPow_mul, coeff_qPow_mul, hlow_inv _ _ _ hsn (by omega),
      mul_zero, mul_zero]
  have hexp_R_ge : ∃ M : ℕ, ∀ (t j : ℕ), t < n → j < n → ∀ k : ℤ, M < k.natAbs →
      d < jExp Q az ((n : ℤ) * k + (t : ℤ)) + (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) * (j : ℤ) := by
    have hquad_j : ∀ j : ℕ, ∃ Cj : ℕ, ∀ r : ℤ,
        (Cj : ℤ) < (r.natAbs : ℤ) → d < jExp Q az r + (ax + az + Q * (r - 1)) * (j : ℤ) := by
      intro j
      obtain ⟨Bj, Cj, hBj⟩ := quad_exp_ge_linear_jExp' hQ (az + Q * (j : ℤ))
      refine ⟨(d - (ax + az - Q) * (j : ℤ)).natAbs + Cj + 2, fun r hr ↦ ?_⟩
      have hrewrite : jExp Q az r + (ax + az + Q * (r - 1)) * (j : ℤ) =
          jExp Q (az + Q * (j : ℤ)) r + (ax + az - Q) * (j : ℤ) := by unfold jExp; ring
      rw [hrewrite]
      have := (hBj r).2 (d - (ax + az - Q) * (j : ℤ)) (by omega)
      omega
    choose Cfun hCfun using hquad_j
    let M0 := (Finset.range n).sup Cfun + n + d.natAbs + C + 4
    refine ⟨M0, fun t j ht hj k hk ↦ ?_⟩
    have hCj_le : Cfun j ≤ (Finset.range n).sup Cfun := Finset.le_sup (f := Cfun) (Finset.mem_range.mpr hj)
    apply hCfun j ((n : ℤ) * k + (t : ℤ))
    have h1 : (M0 : ℤ) + 1 ≤ (k.natAbs : ℤ) := by omega
    have h2 : (M0 : ℤ) + 1 ≤ (n : ℤ) * (k.natAbs : ℤ) := by nlinarith
    have h3 : (n : ℤ) * (k.natAbs : ℤ) = (((n : ℤ) * k).natAbs : ℤ) := by rw [Int.natAbs_mul]; simp
    omega
  obtain ⟨M1, hM1⟩ := hexp_R_ge
  set L : ℕ := M1 + d.natAbs + C + n + 4
  have hLHS : (appellM hsx ax Q hsz az hQ).coeff d =
      ∑ r ∈ Finset.Icc (-((n * L : ℕ) : ℤ)) (((n * L + n - 1 : ℕ) : ℤ)),
        (zSignPow (-sz) r * qPow (jExp Q az r) * invOneSub (sx * sz) (ax + az + Q * (r - 1))).coeff d := by
    unfold appellM
    have hbig := coeff_lsSum_eq_Icc (isSummableLS_appellM hsx ax hsz az hQ) (d := d) (M := n * L + n)
      fun r hr ↦ hvan_L r (by
        have : L ≤ n * L := Nat.le_mul_of_pos_left L hn
        exact (hBC r).2 d (by omega))
    rw [hbig]
    symm
    refine Finset.sum_subset (fun r hr ↦ by simp only [Finset.mem_Icc] at hr ⊢; omega)
      (fun r hr hnot ↦ hvan_L r (by
        simp only [Finset.mem_Icc] at hr hnot
        have : L ≤ n * L := Nat.le_mul_of_pos_left L hn
        exact (hBC r).2 d (by omega)))
  have hcoeff_sum : ∀ (S : Finset ℕ) (f : ℕ → LSQ), (∑ i ∈ S, f i).coeff d = ∑ i ∈ S, (f i).coeff d := by
    intro S f
    induction S using Finset.cons_induction with
    | empty => simp
    | cons x S hx ih => rw [Finset.sum_cons, Finset.sum_cons, HahnSeries.coeff_add, ih]
  rw [hLHS, hcoeff_sum]
  have hRHS_each : ∀ t ∈ Finset.range n,
      (∑ j ∈ Finset.range n,
        zSignPow (-sz) (t : ℤ) * zSignPow (sx * sz) (j : ℤ) *
        qPow (Q * ((t : ℤ) * ((t : ℤ) - 1) / 2) + az * (t : ℤ) + (ax + az + Q * ((t : ℤ) - 1)) * (j : ℤ)) *
        appellM hsx' (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * ax - (n : ℤ) * Q * (j : ℤ))
          ((n : ℤ) * (n : ℤ) * Q) hsz'
          (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * az + (n : ℤ) * Q * ((t : ℤ) + (j : ℤ)))
          hn2Q).coeff d =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (zSignPow (-sz) ((n : ℤ) * k + (t : ℤ)) * qPow (jExp Q az ((n : ℤ) * k + (t : ℤ))) *
          invOneSub (sx * sz) (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1))).coeff d := by
    intro t ht
    have ht_lt : t < n := Finset.mem_range.mp ht
    rw [hcoeff_sum]
    have hinner : ∀ j ∈ Finset.range n,
        (zSignPow (-sz) (t : ℤ) * zSignPow (sx * sz) (j : ℤ) *
          qPow (Q * ((t : ℤ) * ((t : ℤ) - 1) / 2) + az * (t : ℤ) + (ax + az + Q * ((t : ℤ) - 1)) * (j : ℤ)) *
          appellM hsx' (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * ax - (n : ℤ) * Q * (j : ℤ))
            ((n : ℤ) * (n : ℤ) * Q) hsz'
            (Q * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) * az + (n : ℤ) * Q * ((t : ℤ) + (j : ℤ)))
            hn2Q).coeff d =
        ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (zSignPow (-sz) ((n : ℤ) * k + (t : ℤ)) * qPow (jExp Q az ((n : ℤ) * k + (t : ℤ))) *
            (zSignPow (sx * sz) (j : ℤ) * qPow ((ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) * (j : ℤ)) *
              invOneSub ((sx * sz) ^ n) ((n : ℤ) * (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1))))).coeff d := by
      intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      unfold appellM
      rw [← lsSum_mul_left]
      rw [coeff_lsSum_eq_Icc (isSummableLS_mul_left _ (isSummableLS_appellM hsx' _ hsz' _ hn2Q)) (M := L) fun k hk ↦ by
        rw [hterm_eq t j k]
        exact hvan_R t j k (hM1 t j ht_lt hj_lt k (by omega))]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hterm_eq t j k]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hcoeff_sum, ← Finset.mul_sum]
    congr 2
    symm
    refine invOneSub_dissect_n hn hsxz (ax + az + Q * ((n : ℤ) * k + (t : ℤ) - 1)) ?_
    intro hev ⟨hs, ha0⟩
    exact hnd hev ⟨hs, ⟨-(((n : ℤ) * k + (t : ℤ) - 1)), by linarith⟩⟩
  rw [Finset.sum_congr rfl hRHS_each, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p : ℕ × ℤ ↦ (n : ℤ) * p.2 + (p.1 : ℤ))
    (fun r : ℤ ↦ ((r % (n : ℤ)).toNat, r / (n : ℤ))) ?_ ?_ ?_ ?_ ?_
  · intro ⟨t, k⟩ htk
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at htk ⊢
    have h1 : -((n : ℤ) * (L : ℤ)) ≤ (n : ℤ) * k := by nlinarith
    have h2 : (n : ℤ) * k ≤ (n : ℤ) * (L : ℤ) := by nlinarith
    push_cast; omega
  · intro r hr
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hr ⊢
    have hmod_nn : 0 ≤ r % (n : ℤ) := Int.emod_nonneg r (by omega)
    have hmod_lt : r % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos r (by omega)
    have hdiv := Int.mul_ediv_add_emod r (n : ℤ)
    refine ⟨by omega, ?_, ?_⟩
    · by_contra hlt
      have h1 : r / (n : ℤ) ≤ -(L : ℤ) - 1 := by omega
      have h2 : (n : ℤ) * (r / (n : ℤ)) ≤ (n : ℤ) * (-(L : ℤ) - 1) := by nlinarith
      push_cast at hr; nlinarith
    · by_contra hgt
      have h1 : (L : ℤ) + 1 ≤ r / (n : ℤ) := by omega
      have h2 : (n : ℤ) * ((L : ℤ) + 1) ≤ (n : ℤ) * (r / (n : ℤ)) := by nlinarith
      have hhi : ((n * L + n - 1 : ℕ) : ℤ) = (n : ℤ) * (L : ℤ) + (n : ℤ) - 1 := by omega
      rw [hhi] at hr; nlinarith
  · intro ⟨t, k⟩ htk
    simp only [Finset.mem_product, Finset.mem_range] at htk
    ext <;> dsimp only
    · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; simp
    · rw [Int.mul_add_ediv_left k (t : ℤ) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
        add_zero]
  · intro r _
    have hmod_nn : 0 ≤ r % (n : ℤ) := Int.emod_nonneg r (by omega)
    rw [Int.toNat_of_nonneg hmod_nn, Int.mul_ediv_add_emod]
  · intro _ _; rfl

/-! ### Section 3: Hickerson–Mortenson Theorem 2.5 / Corollary 2.7 (`n = 2` Dissection) -/

/-- Helper: `jTheta s a Q` shifted backwards by one period `Q`:
`j(s q^a; q^Q) = -s q^a j(s q^{a + Q}; q^Q)`. -/
private lemma jTheta_eq_shift_back {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s a Q hQ = -zC s * qPow a * jTheta s (a + Q) Q hQ := by
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  have hq : qPow a * qPow (-a) = 1 := by rw [qPow_mul_qPow, add_neg_cancel, qPow_zero]
  rw [jTheta_shift hs a hQ]
  calc jTheta s a Q hQ = (zC s * zC s) * (qPow a * qPow (-a)) * jTheta s a Q hQ := by rw [hs2, hq]; ring
    _ = _ := by ring

private lemma jTheta_base_congr {s a Q₁ Q₂ : ℤ} (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (h : Q₁ = Q₂) :
    jTheta s a Q₁ hQ₁ = jTheta s a Q₂ hQ₂ := by subst h; rfl

private lemma toLSQ_eulerProdPow_toNat_ne_zero {Q : ℤ} (hQ : 0 < Q) :
    toLSQ (eulerProdPow ℤ Q.toNat) ≠ 0 := by
  obtain ⟨QN, hQN0, hQN⟩ : ∃ QN : ℕ, 0 < QN ∧ Q = (QN : ℤ) :=
    ⟨Q.toNat, by omega, (Int.toNat_of_nonneg (by omega)).symm⟩
  subst hQN
  rw [Int.toNat_natCast, ← jTheta_euler hQN0]
  exact jTheta_ne_zero (by norm_num : (1 : ℤ) ^ 2 = 1) (QN : ℤ) (by omega) (fun ⟨_, k, hk⟩ ↦ by
    have : 3 * k = 1 := by nlinarith
    omega)

/-- **Hickerson–Mortenson Theorem 2.5 / Corollary 2.7 (`n = 2` Dissection of `appellM`)**:
For `sx² = sz² = 1`, `Q > 0`, `¬ (Q ∣ (ax + az))`, `¬ (2 * Q ∣ (Q + 2 * ax))`:
$$j(x z; q^Q) j(-q^Q x^2 z^4; q^{4Q}) j(-q^{-Q} x^2 z^4; q^{4Q})
  \Bigl(j(z^4; q^{4Q}) M(x, Q, z) - j(z; q^Q)\bigl(M(-q^Q x^2, 4Q, z^4) - q^{-Q} x M(-q^{-Q} x^2, 4Q, z^4)\bigr)\Bigr)$$
$$= -x z^4 q^{-Q} J_{4Q}^3 \cdot j(-x z^3; q^Q) j(-x z^2; q^Q) j(z; q^Q).$$
Proved purely algebraically via `appellM_raw_dissect` (`n = 2`), four calls to `appellM_change_z`,
and three applications of `schroeter_identity` (no roots of unity). -/
theorem appellM_dissect2 {sx : ℤ} (hsx : sx ^ 2 = 1) (ax : ℤ) {Q : ℤ} (hQ : 0 < Q)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ)
    (hnd_xz : ¬ (Q ∣ (ax + az)))
    (hnd_x : ¬ (2 * Q ∣ (Q + 2 * ax))) :
    jTheta (sx * sz) (ax + az) Q hQ *
      jTheta (-1) (Q + 2 * ax + 4 * az) (4 * Q) (by omega) *
      jTheta (-1) (-Q + 2 * ax + 4 * az) (4 * Q) (by omega) *
      (jTheta 1 (4 * az) (4 * Q) (by omega) * appellM hsx ax Q hsz az hQ -
        jTheta sz az Q hQ *
          (appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) (Q + 2 * ax) (4 * Q)
              (by norm_num : (1 : ℤ) ^ 2 = 1) (4 * az) (by omega) -
           zC sx * qPow (ax - Q) *
             appellM (by norm_num : (-1 : ℤ) ^ 2 = 1) (-Q + 2 * ax) (4 * Q)
               (by norm_num : (1 : ℤ) ^ 2 = 1) (4 * az) (by omega))) =
    zC (-sx) * qPow (ax + 4 * az - Q) * (toLSQ (eulerProdPow ℤ (4 * Q).toNat)) ^ 3 *
      jTheta (-sx * sz) (ax + 3 * az) Q hQ *
      jTheta (-sx) (ax + 2 * az) Q hQ *
      jTheta sz az Q hQ := by
  have h2Q : 0 < 2 * Q := by omega
  have h4Q : 0 < 4 * Q := by omega
  have hm1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  have hsxz : (sx * sz) ^ 2 = 1 := by
    calc (sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
      _ = 1 := by rw [hsx, hsz, mul_one]
  have hnsx : (-sx) ^ 2 = 1 := by ring_nf; exact hsx
  have hnsxz : (-sx * sz) ^ 2 = 1 := by
    calc (-sx * sz) ^ 2 = sx ^ 2 * sz ^ 2 := by ring
      _ = 1 := by rw [hsx, hsz, mul_one]
  have hsz2 : zC sz * zC sz = 1 := by rw [← zC_mul, ← sq, hsz, zC_one]
  have hraw : appellM hsx ax Q hsz az hQ =
      appellM hm1 (Q + 2 * ax) (4 * Q) hm1 (Q + 2 * az) h4Q +
      zC (sx * sz) * qPow (ax + az - Q) *
        appellM hm1 (-Q + 2 * ax) (4 * Q) hm1 (3 * Q + 2 * az) h4Q -
      zC sz * qPow az *
        appellM hm1 (Q + 2 * ax) (4 * Q) hm1 (3 * Q + 2 * az) h4Q -
      zC sx * qPow (ax + 2 * az) *
        appellM hm1 (-Q + 2 * ax) (4 * Q) hm1 (5 * Q + 2 * az) h4Q := by
    have hr := appellM_raw_dissect (n := 2) (by decide) hsx ax hQ hsz az (fun _ ⟨_, hd⟩ ↦ hnd_xz hd)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hr
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hr
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hr
    have hsx2' : -((-sx) ^ 2) = -1 := by calc -((-sx) ^ 2) = -(sx ^ 2) := by ring
      _ = -1 := by rw [hsx]
    have hsz2' : -((-sz) ^ 2) = -1 := by calc -((-sz) ^ 2) = -(sz ^ 2) := by ring
      _ = -1 := by rw [hsz]
    rw [hr]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero, add_zero, zero_add,
      mul_one, sub_zero, sub_self, Int.zero_ediv, zSignPow_zero, zSignPow_one, qPow_zero, one_mul,
      zC_neg, zC_mul,
      show (2 : ℤ) * (2 - 1) / 2 = 1 by decide,
      show (2 : ℤ) * 2 * Q = 4 * Q by ring,
      show Q + 2 * ax - 2 * Q = -Q + 2 * ax by ring,
      show Q + 2 * az + 2 * Q = 3 * Q + 2 * az by ring,
      show Q + 2 * az + 2 * Q * (1 + 1) = 5 * Q + 2 * az by ring,
      show ax + az + Q * (0 - 1) = ax + az - Q by ring,
      show az + (ax + az) = ax + 2 * az by ring,
      hsx2', hsz2']
    calc _ = appellM hm1 (Q + 2 * ax) (4 * Q) hm1 (Q + 2 * az) h4Q +
          zC sx * zC sz * qPow (ax + az - Q) *
            appellM hm1 (-Q + 2 * ax) (4 * Q) hm1 (3 * Q + 2 * az) h4Q -
          zC sz * qPow az *
            appellM hm1 (Q + 2 * ax) (4 * Q) hm1 (3 * Q + 2 * az) h4Q -
          zC sx * (zC sz * zC sz) * qPow (ax + 2 * az) *
            appellM hm1 (-Q + 2 * ax) (4 * Q) hm1 (5 * Q + 2 * az) h4Q := by ring
      _ = _ := by rw [hsz2]; ring
  have hnd_x0 : ¬ (4 * Q ∣ (Q + 2 * ax)) := fun ⟨k, hk⟩ ↦ hnd_x ⟨2 * k, by linarith⟩
  have hnd_x1 : ¬ (4 * Q ∣ (-Q + 2 * ax)) := fun ⟨k, hk⟩ ↦ hnd_x ⟨2 * k + 1, by linarith⟩
  have hnd_A : ¬ ((-1 : ℤ) * (-1) = 1 ∧ 4 * Q ∣ (2 * Q + 2 * ax + 2 * az)) := fun ⟨_, k, hk⟩ ↦
    hnd_xz ⟨2 * k - 1, by linarith⟩
  have hnd_B : ¬ ((-1 : ℤ) * (-1) = 1 ∧ 4 * Q ∣ (4 * Q + 2 * ax + 2 * az)) := fun ⟨_, k, hk⟩ ↦
    hnd_xz ⟨2 * k - 2, by linarith⟩
  have hnd_Z' : ∀ a' : ℤ, ¬ ((-1 : ℤ) * 1 = 1 ∧ 4 * Q ∣ a') := fun _ ⟨h, _⟩ ↦ by norm_num at h
  set jX0Z := jTheta (-1) (Q + 2 * ax + 4 * az) (4 * Q) h4Q
  set jX1Z := jTheta (-1) (-Q + 2 * ax + 4 * az) (4 * Q) h4Q
  set jA := jTheta 1 (2 * Q + 2 * ax + 2 * az) (4 * Q) h4Q
  set jB := jTheta 1 (4 * Q + 2 * ax + 2 * az) (4 * Q) h4Q
  set jz := jTheta sz az Q hQ
  set jz4 := jTheta 1 (4 * az) (4 * Q) h4Q
  set J4 := toLSQ (eulerProdPow ℤ (4 * Q).toNat)
  set M0 := appellM hm1 (Q + 2 * ax) (4 * Q) h1 (4 * az) h4Q
  set M1 := appellM hm1 (-Q + 2 * ax) (4 * Q) h1 (4 * az) h4Q
  have hc00 := appellM_change_z hm1 (Q + 2 * ax) hm1 h1 (Q + 2 * az) (4 * az) h4Q
    hnd_x0 (by simpa [show Q + 2 * ax + (Q + 2 * az) = 2 * Q + 2 * ax + 2 * az by ring] using hnd_A)
    (hnd_Z' _)
  have hc01 := appellM_change_z hm1 (-Q + 2 * ax) hm1 h1 (3 * Q + 2 * az) (4 * az) h4Q
    hnd_x1 (by simpa [show -Q + 2 * ax + (3 * Q + 2 * az) = 2 * Q + 2 * ax + 2 * az by ring] using hnd_A)
    (hnd_Z' _)
  have hc10 := appellM_change_z hm1 (Q + 2 * ax) hm1 h1 (3 * Q + 2 * az) (4 * az) h4Q
    hnd_x0 (by simpa [show Q + 2 * ax + (3 * Q + 2 * az) = 4 * Q + 2 * ax + 2 * az by ring] using hnd_B)
    (hnd_Z' _)
  have hc11 := appellM_change_z hm1 (-Q + 2 * ax) hm1 h1 (5 * Q + 2 * az) (4 * az) h4Q
    hnd_x1 (by simpa [show -Q + 2 * ax + (5 * Q + 2 * az) = 4 * Q + 2 * ax + 2 * az by ring] using hnd_B)
    (hnd_Z' _)
  simp only [show (-1 : ℤ) * (-1) = 1 by norm_num, show (-1 : ℤ) * 1 = -1 by norm_num,
    zC_one, one_mul,
    show Q + 2 * ax + (Q + 2 * az) = 2 * Q + 2 * ax + 2 * az by ring,
    show -Q + 2 * ax + (3 * Q + 2 * az) = 2 * Q + 2 * ax + 2 * az by ring,
    show Q + 2 * ax + (3 * Q + 2 * az) = 4 * Q + 2 * ax + 2 * az by ring,
    show -Q + 2 * ax + (5 * Q + 2 * az) = 4 * Q + 2 * ax + 2 * az by ring,
    show Q + 2 * az - 4 * az = Q - 2 * az by ring,
    show 3 * Q + 2 * az - 4 * az = 3 * Q - 2 * az by ring,
    show 5 * Q + 2 * az - 4 * az = 5 * Q - 2 * az by ring,
    show 2 * Q + 2 * ax + 2 * az + 4 * az = 2 * Q + 2 * ax + 6 * az by ring,
    show 4 * Q + 2 * ax + 2 * az + 4 * az = 4 * Q + 2 * ax + 6 * az by ring] at hc00 hc01 hc10 hc11
  have hjz_eq : jTheta (-1) (Q + 2 * az) (4 * Q) h4Q - zC sz * qPow az * jTheta (-1) (3 * Q + 2 * az) (4 * Q) h4Q = jz :=
    (jTheta_dissect2 hsz az hQ).symm
  have hj5z : jTheta (-1) (5 * Q + 2 * az) (4 * Q) h4Q =
      qPow (-(Q + 2 * az)) * jTheta (-1) (Q + 2 * az) (4 * Q) h4Q := by
    have h := jTheta_shift hm1 (Q + 2 * az) h4Q
    rw [show Q + 2 * az + 4 * Q = 5 * Q + 2 * az by ring, zC_neg, zC_one, neg_neg, one_mul] at h
    exact h
  have hcoef_M1 : zC (sx * sz) * qPow (ax + az - Q) * jTheta (-1) (3 * Q + 2 * az) (4 * Q) h4Q -
      zC sx * qPow (ax + 2 * az) * jTheta (-1) (5 * Q + 2 * az) (4 * Q) h4Q =
      -(zC sx * qPow (ax - Q) * jz) := by
    rw [hj5z, ← hjz_eq, zC_mul]
    have hq1 : qPow (ax + 2 * az) * qPow (-(Q + 2 * az)) = qPow (ax - Q) := by
      rw [qPow_mul_qPow]; congr 1; ring
    have hq2 : qPow (ax - Q) * qPow az = qPow (ax + az - Q) := by
      rw [qPow_mul_qPow]; congr 1; ring
    calc zC sx * zC sz * qPow (ax + az - Q) * jTheta (-1) (3 * Q + 2 * az) (4 * Q) h4Q -
          zC sx * qPow (ax + 2 * az) * (qPow (-(Q + 2 * az)) * jTheta (-1) (Q + 2 * az) (4 * Q) h4Q)
        = zC sx * zC sz * (qPow (ax - Q) * qPow az) * jTheta (-1) (3 * Q + 2 * az) (4 * Q) h4Q -
          zC sx * (qPow (ax + 2 * az) * qPow (-(Q + 2 * az))) * jTheta (-1) (Q + 2 * az) (4 * Q) h4Q := by
            rw [hq2]; ring
      _ = _ := by rw [hq1]; ring
  have hmid : jX0Z * jX1Z * jA * jB *
      (jz4 * appellM hsx ax Q hsz az hQ - jz * (M0 - zC sx * qPow (ax - Q) * M1)) =
      qPow (4 * az) * J4 ^ 3 *
        (jB * jTheta 1 (2 * Q + 2 * ax + 6 * az) (4 * Q) h4Q *
          (jX1Z * jTheta (-1) (Q - 2 * az) (4 * Q) h4Q +
           zC (sx * sz) * qPow (ax + az - Q) * jX0Z * jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q) +
         jA * jTheta 1 (4 * Q + 2 * ax + 6 * az) (4 * Q) h4Q *
          (-zC sz * qPow az * jX1Z * jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q -
           zC sx * qPow (ax + 2 * az) * jX0Z * jTheta (-1) (5 * Q - 2 * az) (4 * Q) h4Q)) := by
    rw [hraw]
    have hcomb : jX0Z * jX1Z * jA * jB *
        (jz4 * (appellM hm1 (Q + 2 * ax) (4 * Q) hm1 (Q + 2 * az) h4Q +
          zC (sx * sz) * qPow (ax + az - Q) * appellM hm1 (-Q + 2 * ax) (4 * Q) hm1 (3 * Q + 2 * az) h4Q -
          zC sz * qPow az * appellM hm1 (Q + 2 * ax) (4 * Q) hm1 (3 * Q + 2 * az) h4Q -
          zC sx * qPow (ax + 2 * az) * appellM hm1 (-Q + 2 * ax) (4 * Q) hm1 (5 * Q + 2 * az) h4Q) -
         (jTheta (-1) (Q + 2 * az) (4 * Q) h4Q - zC sz * qPow az * jTheta (-1) (3 * Q + 2 * az) (4 * Q) h4Q) * M0 -
         (zC (sx * sz) * qPow (ax + az - Q) * jTheta (-1) (3 * Q + 2 * az) (4 * Q) h4Q -
          zC sx * qPow (ax + 2 * az) * jTheta (-1) (5 * Q + 2 * az) (4 * Q) h4Q) * M1) =
        jX1Z * jB * (qPow (4 * az) * J4 ^ 3 * jTheta (-1) (Q - 2 * az) (4 * Q) h4Q *
          jTheta 1 (2 * Q + 2 * ax + 6 * az) (4 * Q) h4Q) +
        zC (sx * sz) * qPow (ax + az - Q) * jX0Z * jB * (qPow (4 * az) * J4 ^ 3 *
          jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q * jTheta 1 (2 * Q + 2 * ax + 6 * az) (4 * Q) h4Q) -
        zC sz * qPow az * jX1Z * jA * (qPow (4 * az) * J4 ^ 3 * jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q *
          jTheta 1 (4 * Q + 2 * ax + 6 * az) (4 * Q) h4Q) -
        zC sx * qPow (ax + 2 * az) * jX0Z * jA * (qPow (4 * az) * J4 ^ 3 *
          jTheta (-1) (5 * Q - 2 * az) (4 * Q) h4Q * jTheta 1 (4 * Q + 2 * ax + 6 * az) (4 * Q) h4Q) := by
      linear_combination jX1Z * jB * hc00 + zC (sx * sz) * qPow (ax + az - Q) * jX0Z * jB * hc01 -
        zC sz * qPow az * jX1Z * jA * hc10 - zC sx * qPow (ax + 2 * az) * jX0Z * jA * hc11
    rw [hjz_eq, hcoef_M1] at hcomb
    linear_combination hcomb
  have hPA : jX1Z * jTheta (-1) (Q - 2 * az) (4 * Q) h4Q +
      zC (sx * sz) * qPow (ax + az - Q) * jX0Z * jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q =
      jTheta (-sx * sz) (-Q + ax + az) (2 * Q) h2Q * jTheta (-sx * sz) (ax + 3 * az) (2 * Q) h2Q := by
    have hs := schroeter_identity hnsxz hnsxz (-Q + ax + az) (ax + 3 * az) h2Q
    have hsign1 : -((-sx * sz) * (-sx * sz)) = -1 := by
      calc -((-sx * sz) * (-sx * sz)) = -(sx ^ 2 * sz ^ 2) := by ring
        _ = -1 := by rw [hsx, hsz, mul_one]
    have hsh : jTheta (-1) (-Q - 2 * az) (4 * Q) h4Q =
        qPow (-Q - 2 * az) * jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q := by
      have h := jTheta_eq_shift_back hm1 (-Q - 2 * az) h4Q
      rw [zC_neg, zC_one, neg_neg, one_mul, show -Q - 2 * az + 4 * Q = 3 * Q - 2 * az by ring] at h
      exact h
    rw [hsign1,
      show (-Q + ax + az) + (ax + 3 * az) = -Q + 2 * ax + 4 * az by ring,
      show 2 * Q + (-Q + ax + az) - (ax + 3 * az) = Q - 2 * az by ring,
      show 2 * Q + (-Q + ax + az) + (ax + 3 * az) = Q + 2 * ax + 4 * az by ring,
      show (-Q + ax + az) - (ax + 3 * az) = -Q - 2 * az by ring,
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q),
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q),
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q),
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q),
      hsh, show zC (-sx * sz) = -zC (sx * sz) by rw [show -sx * sz = -(sx * sz) by ring, zC_neg]] at hs
    rw [hs]
    have hq : qPow (ax + 3 * az) * qPow (-Q - 2 * az) = qPow (ax + az - Q) := by
      rw [qPow_mul_qPow]; congr 1; ring
    calc jX1Z * jTheta (-1) (Q - 2 * az) (4 * Q) h4Q +
          zC (sx * sz) * qPow (ax + az - Q) * jX0Z * jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q
        = jX1Z * jTheta (-1) (Q - 2 * az) (4 * Q) h4Q +
          zC (sx * sz) * (qPow (ax + 3 * az) * qPow (-Q - 2 * az)) * jX0Z *
            jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q := by rw [hq]
      _ = _ := by ring
  have hPB : -zC sz * qPow az * jX1Z * jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q -
      zC sx * qPow (ax + 2 * az) * jX0Z * jTheta (-1) (5 * Q - 2 * az) (4 * Q) h4Q =
      -zC sz * qPow az *
        (jTheta (-sx * sz) (ax + az) (2 * Q) h2Q * jTheta (-sx * sz) (-Q + ax + 3 * az) (2 * Q) h2Q) := by
    have hs := schroeter_identity hnsxz hnsxz (ax + az) (-Q + ax + 3 * az) h2Q
    have hsign1 : -((-sx * sz) * (-sx * sz)) = -1 := by
      calc -((-sx * sz) * (-sx * sz)) = -(sx ^ 2 * sz ^ 2) := by ring
        _ = -1 := by rw [hsx, hsz, mul_one]
    have hsh : jTheta (-1) (5 * Q - 2 * az) (4 * Q) h4Q =
        qPow (-(Q - 2 * az)) * jTheta (-1) (Q - 2 * az) (4 * Q) h4Q := by
      have h := jTheta_shift hm1 (Q - 2 * az) h4Q
      rw [show Q - 2 * az + 4 * Q = 5 * Q - 2 * az by ring, zC_neg, zC_one, neg_neg, one_mul] at h
      exact h
    rw [hsign1,
      show (ax + az) + (-Q + ax + 3 * az) = -Q + 2 * ax + 4 * az by ring,
      show 2 * Q + (ax + az) - (-Q + ax + 3 * az) = 3 * Q - 2 * az by ring,
      show 2 * Q + (ax + az) + (-Q + ax + 3 * az) = Q + 2 * ax + 4 * az by ring,
      show (ax + az) - (-Q + ax + 3 * az) = Q - 2 * az by ring,
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q),
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q),
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q),
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q),
      show zC (-sx * sz) = -zC (sx * sz) by rw [show -sx * sz = -(sx * sz) by ring, zC_neg]] at hs
    rw [hs, hsh, zC_mul]
    have hq1 : qPow (ax + 2 * az) * qPow (-(Q - 2 * az)) = qPow az * qPow (-Q + ax + 3 * az) := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    calc -zC sz * qPow az * jX1Z * jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q -
          zC sx * qPow (ax + 2 * az) * jX0Z * (qPow (-(Q - 2 * az)) * jTheta (-1) (Q - 2 * az) (4 * Q) h4Q)
        = -zC sz * qPow az * jX1Z * jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q -
          zC sx * (zC sz * zC sz) * (qPow (ax + 2 * az) * qPow (-(Q - 2 * az))) *
            jX0Z * jTheta (-1) (Q - 2 * az) (4 * Q) h4Q := by rw [hsz2]; ring
      _ = -zC sz * qPow az * jX1Z * jTheta (-1) (3 * Q - 2 * az) (4 * Q) h4Q -
          zC sx * (zC sz * zC sz) * (qPow az * qPow (-Q + ax + 3 * az)) *
            jX0Z * jTheta (-1) (Q - 2 * az) (4 * Q) h4Q := by rw [hq1]
      _ = _ := by ring
  set J1 := toLSQ (eulerProdPow ℤ Q.toNat)
  set J2 := toLSQ (eulerProdPow ℤ (2 * Q).toNat)
  have hJ2_ne : J2 ≠ 0 := toLSQ_eulerProdPow_toNat_ne_zero h2Q
  have hJ4_ne : J4 ≠ 0 := toLSQ_eulerProdPow_toNat_ne_zero h4Q
  have h22Q : (2 * (2 * Q)).toNat = (4 * Q).toNat := by congr 1; ring
  have hjB_shift : jB = -qPow (-(2 * ax + 2 * az)) * jTheta 1 (2 * ax + 2 * az) (4 * Q) h4Q := by
    have h := jTheta_shift h1 (2 * ax + 2 * az) h4Q
    rw [show 2 * ax + 2 * az + 4 * Q = 4 * Q + 2 * ax + 2 * az by ring, zC_one] at h
    simpa [jB] using h
  have hneg_s : -(sx * sz) = -sx * sz := by ring
  have hjAB : J1 ^ 2 * (jA * jB) =
      -qPow (-(2 * ax + 2 * az)) * J4 ^ 2 *
        jTheta (sx * sz) (ax + az) Q hQ * jTheta (-sx * sz) (ax + az) Q hQ := by
    have hsp := jTheta_split2 h1 (2 * ax + 2 * az) h2Q
    rw [h22Q, show 2 * ax + 2 * az + 2 * Q = 2 * Q + 2 * ax + 2 * az by ring,
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q),
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q)] at hsp
    have hnm := jTheta_neg_mul hsxz (ax + az) hQ
    rw [show 2 * (ax + az) = 2 * ax + 2 * az by ring, hneg_s] at hnm
    have hmul : J2 * (J1 ^ 2 * (jA * jB)) =
        J2 * (-qPow (-(2 * ax + 2 * az)) * J4 ^ 2 *
          jTheta (sx * sz) (ax + az) Q hQ * jTheta (-sx * sz) (ax + az) Q hQ) := by
      rw [hjB_shift]
      calc J2 * (J1 ^ 2 * (jA * (-qPow (-(2 * ax + 2 * az)) * jTheta 1 (2 * ax + 2 * az) (4 * Q) h4Q)))
          = -qPow (-(2 * ax + 2 * az)) * J1 ^ 2 *
              (J2 * jTheta 1 (2 * ax + 2 * az) (4 * Q) h4Q * jA) := by ring
        _ = -qPow (-(2 * ax + 2 * az)) * J1 ^ 2 * (J4 ^ 2 * jTheta 1 (2 * ax + 2 * az) (2 * Q) h2Q) := by
              rw [← hsp]
        _ = -qPow (-(2 * ax + 2 * az)) * J4 ^ 2 * (J1 ^ 2 * jTheta 1 (2 * ax + 2 * az) (2 * Q) h2Q) := by ring
        _ = -qPow (-(2 * ax + 2 * az)) * J4 ^ 2 *
              (J2 * jTheta (sx * sz) (ax + az) Q hQ * jTheta (-sx * sz) (ax + az) Q hQ) := by rw [← hnm]
        _ = _ := by ring
    exact mul_left_cancel₀ hJ2_ne hmul
  have hnmB : J2 ^ 2 * jB = -qPow (-(2 * ax + 2 * az)) * J4 *
      jTheta (sx * sz) (ax + az) (2 * Q) h2Q * jTheta (-sx * sz) (ax + az) (2 * Q) h2Q := by
    have h := jTheta_neg_mul hsxz (ax + az) h2Q
    rw [h22Q, show 2 * (ax + az) = 2 * ax + 2 * az by ring, hneg_s,
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q)] at h
    rw [hjB_shift]; linear_combination -qPow (-(2 * ax + 2 * az)) * h.symm
  have hnmA : J2 ^ 2 * jA = J4 *
      jTheta (sx * sz) (Q + ax + az) (2 * Q) h2Q * jTheta (-sx * sz) (Q + ax + az) (2 * Q) h2Q := by
    have h := jTheta_neg_mul hsxz (Q + ax + az) h2Q
    rw [h22Q, show 2 * (Q + ax + az) = 2 * Q + 2 * ax + 2 * az by ring, hneg_s,
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q)] at h
    exact h.symm
  have hnmC1 : J2 ^ 2 * jTheta 1 (2 * Q + 2 * ax + 6 * az) (4 * Q) h4Q = J4 *
      jTheta (sx * sz) (Q + ax + 3 * az) (2 * Q) h2Q * jTheta (-sx * sz) (Q + ax + 3 * az) (2 * Q) h2Q := by
    have h := jTheta_neg_mul hsxz (Q + ax + 3 * az) h2Q
    rw [h22Q, show 2 * (Q + ax + 3 * az) = 2 * Q + 2 * ax + 6 * az by ring, hneg_s,
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q)] at h
    exact h.symm
  have hnmC2 : J2 ^ 2 * jTheta 1 (4 * Q + 2 * ax + 6 * az) (4 * Q) h4Q =
      -qPow (-(2 * ax + 6 * az)) * J4 *
        jTheta (sx * sz) (ax + 3 * az) (2 * Q) h2Q * jTheta (-sx * sz) (ax + 3 * az) (2 * Q) h2Q := by
    have hsh := jTheta_shift h1 (2 * ax + 6 * az) h4Q
    rw [show 2 * ax + 6 * az + 4 * Q = 4 * Q + 2 * ax + 6 * az by ring, zC_one] at hsh
    have h := jTheta_neg_mul hsxz (ax + 3 * az) h2Q
    rw [h22Q, show 2 * (ax + 3 * az) = 2 * ax + 6 * az by ring, hneg_s,
      jTheta_base_congr _ h4Q (by ring : 2 * (2 * Q) = 4 * Q)] at h
    rw [hsh]; linear_combination -qPow (-(2 * ax + 6 * az)) * h.symm
  have hzc_neg_sxz : -zC (-sx * sz) = zC (sx * sz) := by
    rw [show -sx * sz = -(sx * sz) by ring, zC_neg, neg_neg]
  have hsh_m1 : jTheta (-sx * sz) (-Q + ax + az) (2 * Q) h2Q =
      zC (sx * sz) * qPow (-Q + ax + az) * jTheta (-sx * sz) (Q + ax + az) (2 * Q) h2Q := by
    have h := jTheta_eq_shift_back hnsxz (-Q + ax + az) h2Q
    rw [show -Q + ax + az + 2 * Q = Q + ax + az by ring, hzc_neg_sxz] at h
    exact h
  have hsh_m2 : jTheta (-sx * sz) (-Q + ax + 3 * az) (2 * Q) h2Q =
      zC (sx * sz) * qPow (-Q + ax + 3 * az) * jTheta (-sx * sz) (Q + ax + 3 * az) (2 * Q) h2Q := by
    have h := jTheta_eq_shift_back hnsxz (-Q + ax + 3 * az) h2Q
    rw [show -Q + ax + 3 * az + 2 * Q = Q + ax + 3 * az by ring, hzc_neg_sxz] at h
    exact h
  have hsp_m1 : J1 * (jTheta (-sx * sz) (ax + az) (2 * Q) h2Q * jTheta (-sx * sz) (Q + ax + az) (2 * Q) h2Q) =
      J2 ^ 2 * jTheta (-sx * sz) (ax + az) Q hQ := by
    have h := jTheta_split2 hnsxz (ax + az) hQ
    rw [show ax + az + Q = Q + ax + az by ring] at h
    linear_combination -h
  have hsp_m2 : J1 * (jTheta (-sx * sz) (ax + 3 * az) (2 * Q) h2Q * jTheta (-sx * sz) (Q + ax + 3 * az) (2 * Q) h2Q) =
      J2 ^ 2 * jTheta (-sx * sz) (ax + 3 * az) Q hQ := by
    have h := jTheta_split2 hnsxz (ax + 3 * az) hQ
    rw [show ax + 3 * az + Q = Q + ax + 3 * az by ring] at h
    linear_combination -h
  have hSch3 : jTheta (sx * sz) (ax + az) (2 * Q) h2Q * jTheta (sx * sz) (Q + ax + 3 * az) (2 * Q) h2Q -
      zC sz * qPow (-az) * jTheta (sx * sz) (Q + ax + az) (2 * Q) h2Q * jTheta (sx * sz) (ax + 3 * az) (2 * Q) h2Q =
      -zC sz * qPow (-az) * jTheta (-sx) (ax + 2 * az) Q hQ * jTheta sz az Q hQ := by
    have hs := schroeter_identity hnsx hsz (ax + 2 * az) (-az) hQ
    rw [show -(-sx * sz) = sx * sz by ring,
      show ax + 2 * az + -az = ax + az by ring,
      show Q + (ax + 2 * az) - -az = Q + ax + 3 * az by ring,
      show Q + (ax + 2 * az) + -az = Q + ax + az by ring,
      show ax + 2 * az - -az = ax + 3 * az by ring,
      jTheta_neg hsz az hQ] at hs
    linear_combination -hs
  have hfull : (J2 ^ 4 * J4 ^ 2 * (-qPow (-(2 * ax + 2 * az))) * jTheta (-sx * sz) (ax + az) Q hQ) *
      (jTheta (sx * sz) (ax + az) Q hQ * jX0Z * jX1Z *
        (jz4 * appellM hsx ax Q hsz az hQ - jz * (M0 - zC sx * qPow (ax - Q) * M1))) =
      (J2 ^ 4 * J4 ^ 2 * (-qPow (-(2 * ax + 2 * az))) * jTheta (-sx * sz) (ax + az) Q hQ) *
      (zC (-sx) * qPow (ax + 4 * az - Q) * J4 ^ 3 *
        jTheta (-sx * sz) (ax + 3 * az) Q hQ * jTheta (-sx) (ax + 2 * az) Q hQ * jz) := by
    set inner := jz4 * appellM hsx ax Q hsz az hQ - jz * (M0 - zC sx * qPow (ax - Q) * M1)
    have hL : J1 ^ 2 * J2 ^ 4 * (jX0Z * jX1Z * jA * jB * inner) =
        (J2 ^ 4 * J4 ^ 2 * (-qPow (-(2 * ax + 2 * az))) * jTheta (-sx * sz) (ax + az) Q hQ) *
        (jTheta (sx * sz) (ax + az) Q hQ * jX0Z * jX1Z * inner) := by
      calc J1 ^ 2 * J2 ^ 4 * (jX0Z * jX1Z * jA * jB * inner)
          = J2 ^ 4 * (J1 ^ 2 * (jA * jB)) * (jX0Z * jX1Z * inner) := by ring
        _ = J2 ^ 4 * (-qPow (-(2 * ax + 2 * az)) * J4 ^ 2 *
              jTheta (sx * sz) (ax + az) Q hQ * jTheta (-sx * sz) (ax + az) Q hQ) *
              (jX0Z * jX1Z * inner) := by rw [hjAB]
        _ = _ := by ring
    rw [← hL, hmid, hPA, hPB]
    set m1a := jTheta (-sx * sz) (ax + az) (2 * Q) h2Q
    set m1b := jTheta (-sx * sz) (Q + ax + az) (2 * Q) h2Q
    set m2a := jTheta (-sx * sz) (ax + 3 * az) (2 * Q) h2Q
    set m2b := jTheta (-sx * sz) (Q + ax + 3 * az) (2 * Q) h2Q
    set p1a := jTheta (sx * sz) (ax + az) (2 * Q) h2Q
    set p1b := jTheta (sx * sz) (Q + ax + az) (2 * Q) h2Q
    set p2a := jTheta (sx * sz) (ax + 3 * az) (2 * Q) h2Q
    set p2b := jTheta (sx * sz) (Q + ax + 3 * az) (2 * Q) h2Q
    set bigSum := jB * jTheta 1 (2 * Q + 2 * ax + 6 * az) (4 * Q) h4Q *
        (jTheta (-sx * sz) (-Q + ax + az) (2 * Q) h2Q * m2a) +
      jA * jTheta 1 (4 * Q + 2 * ax + 6 * az) (4 * Q) h4Q *
        (-zC sz * qPow az * (m1a * jTheta (-sx * sz) (-Q + ax + 3 * az) (2 * Q) h2Q))
    have hq_t1 : qPow (-(2 * ax + 2 * az)) * qPow (-Q + ax + az) = qPow (-Q - ax - az) := by
      rw [qPow_mul_qPow]; congr 1; ring
    have hq_t2 : qPow az * qPow (-(2 * ax + 6 * az)) * qPow (-Q + ax + 3 * az) =
        qPow (-Q - ax - az) * qPow (-az) := by
      rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    have hR1 : J2 ^ 4 * bigSum =
        -zC (sx * sz) * qPow (-Q - ax - az) * J4 ^ 2 * (m1a * m1b) * (m2a * m2b) *
          (p1a * p2b - zC sz * qPow (-az) * p1b * p2a) := by
      dsimp only [bigSum]
      rw [hsh_m1, hsh_m2]
      calc J2 ^ 4 *
            (jB * jTheta 1 (2 * Q + 2 * ax + 6 * az) (4 * Q) h4Q * (zC (sx * sz) * qPow (-Q + ax + az) * m1b * m2a) +
             jA * jTheta 1 (4 * Q + 2 * ax + 6 * az) (4 * Q) h4Q *
              (-zC sz * qPow az * (m1a * (zC (sx * sz) * qPow (-Q + ax + 3 * az) * m2b))))
          = (J2 ^ 2 * jB) * (J2 ^ 2 * jTheta 1 (2 * Q + 2 * ax + 6 * az) (4 * Q) h4Q) *
              (zC (sx * sz) * qPow (-Q + ax + az) * m1b * m2a) +
            (J2 ^ 2 * jA) * (J2 ^ 2 * jTheta 1 (4 * Q + 2 * ax + 6 * az) (4 * Q) h4Q) *
              (-zC sz * qPow az * (m1a * (zC (sx * sz) * qPow (-Q + ax + 3 * az) * m2b))) := by ring
        _ = (-qPow (-(2 * ax + 2 * az)) * J4 * p1a * m1a) * (J4 * p2b * m2b) *
              (zC (sx * sz) * qPow (-Q + ax + az) * m1b * m2a) +
            (J4 * p1b * m1b) * (-qPow (-(2 * ax + 6 * az)) * J4 * p2a * m2a) *
              (-zC sz * qPow az * (m1a * (zC (sx * sz) * qPow (-Q + ax + 3 * az) * m2b))) := by
              rw [hnmB, hnmC1, hnmA, hnmC2]
        _ = -zC (sx * sz) * (qPow (-(2 * ax + 2 * az)) * qPow (-Q + ax + az)) * J4 ^ 2 *
              (m1a * m1b) * (m2a * m2b) * (p1a * p2b) +
            zC (sx * sz) * zC sz * (qPow az * qPow (-(2 * ax + 6 * az)) * qPow (-Q + ax + 3 * az)) *
              J4 ^ 2 * (m1a * m1b) * (m2a * m2b) * (p1b * p2a) := by ring
        _ = _ := by rw [hq_t1, hq_t2]; ring
    have hq_fin : qPow (4 * az) * qPow (-Q - ax - az) * qPow (-az) =
        qPow (-(2 * ax + 2 * az)) * qPow (ax + 4 * az - Q) := by
      rw [qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    calc J1 ^ 2 * J2 ^ 4 * (qPow (4 * az) * J4 ^ 3 * bigSum)
        = qPow (4 * az) * J4 ^ 3 * J1 ^ 2 * (J2 ^ 4 * bigSum) := by ring
      _ = qPow (4 * az) * J4 ^ 3 * J1 ^ 2 *
            (-zC (sx * sz) * qPow (-Q - ax - az) * J4 ^ 2 * (m1a * m1b) * (m2a * m2b) *
              (p1a * p2b - zC sz * qPow (-az) * p1b * p2a)) := by rw [hR1]
      _ = -zC (sx * sz) * (qPow (4 * az) * qPow (-Q - ax - az)) * J4 ^ 5 *
            (J1 * (m1a * m1b)) * (J1 * (m2a * m2b)) *
            (p1a * p2b - zC sz * qPow (-az) * p1b * p2a) := by ring
      _ = -zC (sx * sz) * (qPow (4 * az) * qPow (-Q - ax - az)) * J4 ^ 5 *
            (J2 ^ 2 * jTheta (-sx * sz) (ax + az) Q hQ) *
            (J2 ^ 2 * jTheta (-sx * sz) (ax + 3 * az) Q hQ) *
            (-zC sz * qPow (-az) * jTheta (-sx) (ax + 2 * az) Q hQ * jz) := by
            rw [hsp_m1, hsp_m2, hSch3]
      _ = zC sx * (zC sz * zC sz) * (qPow (4 * az) * qPow (-Q - ax - az) * qPow (-az)) *
            J2 ^ 4 * J4 ^ 5 * jTheta (-sx * sz) (ax + az) Q hQ *
            jTheta (-sx * sz) (ax + 3 * az) Q hQ * jTheta (-sx) (ax + 2 * az) Q hQ * jz := by
            rw [zC_mul]; ring
      _ = _ := by rw [hsz2, hq_fin, zC_neg]; ring
  have hcancel_ne : J2 ^ 4 * J4 ^ 2 * (-qPow (-(2 * ax + 2 * az))) *
      jTheta (-sx * sz) (ax + az) Q hQ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hJ2_ne) (pow_ne_zero 2 hJ4_ne))
      (neg_ne_zero.mpr (qPow_ne_zero _))) ?_
    exact jTheta_ne_zero hnsxz (ax + az) hQ (fun ⟨_, hd⟩ ↦ hnd_xz hd)
  exact mul_left_cancel₀ hcancel_ne hfull

end LostNotebook.Core.HickersonG
