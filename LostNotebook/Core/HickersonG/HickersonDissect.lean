/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HickersonG.AppellDissect
public import LostNotebook.Core.HickersonG.UniversalG

/-!
# Hickerson (1988) Theorem 2.2 Dissections of `universalG` and Fifth-Order `Φ₅`/`Ψ₅`

Re-exports `AppellDissect` (`appellM_shift_x`, `appellM_raw_dissect`, `appellM_dissect2`)
and proves Hickerson (1988) Theorem 2.2 / Hickerson–Mortenson (2014) Proposition 3.2
expressing `universalG(a, Q)` as a sum of two level-`3Q` Appell–Lerch sums:

* `toLSQ_universalG_eq_appellM_2a`: zero-theta-term specialization at `z = q^{2a}`:
  $$j(q^{2a}; q^{3Q}) \cdot \mathrm{universalG}(a, Q)
    = -M(q^{2Q - 3a}, q^{3Q}, q^{2a}) - q^{-a} M(q^{Q - 3a}, q^{3Q}, q^{2a}).$$
* `toLSQ_universalG_eq_appellM`: general-`z` cleared-denominator form for arbitrary `z = s_z q^{a_z}`:
  $$j(q^a; q^Q) \cdot j(z q^{2Q - 3a}; q^{3Q}) \cdot j(z q^{Q - 3a}; q^{3Q}) \cdot
    \Bigl(j(z; q^{3Q}) \cdot \mathrm{universalG}(a, Q) + M(q^{2Q - 3a}, q^{3Q}, z)
      + q^{-a} M(q^{Q - 3a}, q^{3Q}, z)\Bigr)$$
  $$= q^a \cdot (q^Q; q^Q)_\infty \cdot (q^{3Q}; q^{3Q})_\infty^3 \cdot j(z q^{-2a}; q^Q).$$
* Ready-to-use specializations for fifth-order Mock Theta Conjectures `MTC05`/`MTC06`:
  `toLSQ_Phi5_eq_appellM_2a`, `toLSQ_Psi5_eq_appellM_2a`,
  `toLSQ_Phi5_eq_appellM`, `toLSQ_Psi5_eq_appellM`,
  `toLSQ_Phi5_expand2_eq_appellM`, `toLSQ_Psi5_expand2_eq_appellM`.
-/

@[expose] public section

open Finset Function PowerSeries LostNotebook LostNotebook.MockTheta.FifthOrderConjectures

namespace LostNotebook.Core.HickersonG

/-! ### Section 1: Hickerson (1988) Theorem 2.2 / HM Prop. 3.2 for `universalG` -/

private lemma jTheta_sub_period {s : ℤ} (hs : s ^ 2 = 1) (a : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    jTheta s (Q - a) Q hQ = jTheta s a Q hQ := by
  have h1 := jTheta_shift hs (-a) hQ
  rw [show -a + Q = Q - a by ring, jTheta_neg hs a hQ] at h1
  have hs2 : zC s * zC s = 1 := by rw [← zC_mul, ← sq, hs, zC_one]
  have hq : qPow a * qPow (-a) = 1 := by rw [qPow_mul_qPow, add_neg_cancel, qPow_zero]
  rw [h1, neg_neg]
  linear_combination (jTheta s a Q hQ) * hs2 + (zC s ^ 2 * jTheta s a Q hQ) * hq

private lemma not_dvd_of_bounds {Q x : ℤ} (hlo : -Q < x) (hhi : x < Q) (hne : x ≠ 0) : ¬ (Q ∣ x) :=
  fun ⟨k, hk⟩ ↦ by rcases lt_trichotomy k 0 with h | rfl | h
                   · nlinarith
                   · simp at hk; exact hne hk
                   · nlinarith

private lemma toLSQ_eulerProdPow_ne_zero {k : ℕ} (hk : 0 < k) : toLSQ (eulerProdPow ℤ k) ≠ 0 := by
  rw [← jTheta_euler hk]
  exact jTheta_ne_zero (by norm_num : (1 : ℤ) ^ 2 = 1) (k : ℤ) (by omega)
    (fun ⟨_, hd⟩ ↦ not_dvd_of_bounds (by omega) (by omega) (by omega) hd)

/-- **Hickerson (1988), Theorem 2.2 / HM Proposition 3.2 at `z = q^{2a}` (Zero Theta Term)**:
For `0 < a < Q` with `3 a ≠ Q` and `3 a ≠ 2 Q`:
$$j(q^{2a}; q^{3Q}) \cdot \mathrm{universalG}(a, Q)
  = -M(q^{2Q - 3a}, q^{3Q}, q^{2a}) - q^{-a} M(q^{Q - 3a}, q^{3Q}, q^{2a}).$$ -/
theorem toLSQ_universalG_eq_appellM_2a {a Q : ℕ} (ha0 : 0 < a) (haQ : a < Q)
    (h3a1 : 3 * a ≠ Q) (h3a2 : 3 * a ≠ 2 * Q) :
    jTheta 1 (2 * (a : ℤ)) (3 * (Q : ℤ)) (by omega) * toLSQ (universalG ℤ a Q) =
      -appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (2 * (Q : ℤ) - 3 * (a : ℤ)) (3 * (Q : ℤ))
        (by norm_num : (1 : ℤ) ^ 2 = 1) (2 * (a : ℤ)) (by omega) -
      qPow (-(a : ℤ)) *
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) ((Q : ℤ) - 3 * (a : ℤ)) (3 * (Q : ℤ))
          (by norm_num : (1 : ℤ) ^ 2 = 1) (2 * (a : ℤ)) (by omega) := by
  have hQ0 : 0 < Q := lt_trans ha0 haQ
  have h3Q : (0 : ℤ) < 3 * (Q : ℤ) := by omega
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  set az : ℤ := (a : ℤ)
  set Qz : ℤ := (Q : ℤ)
  set JQ := toLSQ (eulerProdPow ℤ Q)
  set J3Q := toLSQ (eulerProdPow ℤ (3 * Q))
  have hJQ_eq : JQ = jTheta 1 Qz (3 * Qz) h3Q := (jTheta_euler hQ0).symm
  have hJ2Q_eq : jTheta 1 (2 * Qz) (3 * Qz) h3Q = JQ := by
    rw [hJQ_eq, show 2 * Qz = 3 * Qz - Qz by ring]
    exact jTheta_sub_period h1 Qz h3Q
  have h3Q_toNat : (3 * Qz).toNat = 3 * Q := by
    rw [show 3 * Qz = ((3 * Q : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hdis := toLSQ_eulerProdPow_mul_universalG_dissect3 ha0 haQ
  rw [map_mul] at hdis
  have hM1_rew : -qPow (2 * az - Qz) * appellM h1 (3 * az - Qz) (3 * Qz) h1 Qz h3Q =
      -qPow (-az) * appellM h1 (Qz - 3 * az) (3 * Qz) h1 (2 * Qz) h3Q := by
    have hinv := appellM_inv h1 (3 * az - Qz) h1 Qz h3Q
    have hsh := appellM_shift_z h1 (Qz - 3 * az) h1 (-Qz) h3Q
    simp only [show -(3 * az - Qz) = Qz - 3 * az by ring, mul_one, zC_one,
      show 3 * az - Qz - Qz = 3 * az - 2 * Qz by ring] at hinv
    simp only [show -Qz + 3 * Qz = 2 * Qz by ring, zC_one, neg_neg] at hsh
    rw [hsh, hinv]
    have hq : qPow (-az) * qPow Qz * qPow (3 * az - 2 * Qz) = qPow (2 * az - Qz) := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    linear_combination appellM h1 (3 * az - Qz) (3 * Qz) h1 Qz h3Q * hq
  have hM2_rew : -qPow (3 * az - 2 * Qz) * appellM h1 (3 * az - 2 * Qz) (3 * Qz) h1 (2 * Qz) h3Q =
      -appellM h1 (2 * Qz - 3 * az) (3 * Qz) h1 Qz h3Q := by
    have hinv := appellM_inv h1 (3 * az - 2 * Qz) h1 (2 * Qz) h3Q
    have hsh := appellM_shift_z h1 (2 * Qz - 3 * az) h1 (-2 * Qz) h3Q
    simp only [show -(3 * az - 2 * Qz) = 2 * Qz - 3 * az by ring, show -(2 * Qz) = -2 * Qz by ring,
      mul_one, zC_one, show 3 * az - 2 * Qz - 2 * Qz = 3 * az - 4 * Qz by ring] at hinv
    simp only [show -2 * Qz + 3 * Qz = Qz by ring, zC_one, show -(-2 * Qz) = 2 * Qz by ring] at hsh
    rw [hsh, hinv]
    have hq : qPow (2 * Qz) * qPow (3 * az - 4 * Qz) = qPow (3 * az - 2 * Qz) := by
      rw [qPow_mul_qPow]; congr 1; ring
    linear_combination appellM h1 (3 * az - 2 * Qz) (3 * Qz) h1 (2 * Qz) h3Q * hq
  have hstep1 : JQ * toLSQ (universalG ℤ a Q) =
      qPow az * kroneckerSum h1 (3 * az) (3 * Qz) h3Q -
      appellM h1 (2 * Qz - 3 * az) (3 * Qz) h1 Qz h3Q -
      qPow (-az) * appellM h1 (Qz - 3 * az) (3 * Qz) h1 (2 * Qz) h3Q := by
    linear_combination hdis + hM1_rew + hM2_rew
  have hnd_3a : ¬ (3 * Qz ∣ 3 * az) := not_dvd_of_bounds (by omega) (by omega) (by omega)
  have hnd_2Q3a : ¬ (3 * Qz ∣ (2 * Qz - 3 * az)) := not_dvd_of_bounds (by omega) (by omega) (by omega)
  have hnd_Q3a : ¬ (3 * Qz ∣ (Qz - 3 * az)) := not_dvd_of_bounds (by omega) (by omega) (by omega)
  have hnd_3Q3a : ¬ (3 * Qz ∣ (3 * Qz - 3 * az)) := fun ⟨k, hk⟩ ↦ hnd_3a ⟨1 - k, by linarith⟩
  have hnd_2Qa : ¬ (3 * Qz ∣ (2 * Qz - az)) := not_dvd_of_bounds (by omega) (by omega) (by omega)
  have hnd_Qa : ¬ (3 * Qz ∣ (Qz - az)) := not_dvd_of_bounds (by omega) (by omega) (by omega)
  have hK := kronecker_appell h1 h3Q hnd_3a
  rw [h3Q_toNat] at hK
  have hc1 := appellM_change_z h1 (2 * Qz - 3 * az) h1 h1 Qz (2 * az) h3Q hnd_2Q3a
    (fun ⟨_, hd⟩ ↦ hnd_3Q3a (by simpa [show 2 * Qz - 3 * az + Qz = 3 * Qz - 3 * az by ring] using hd))
    (fun ⟨_, hd⟩ ↦ hnd_2Qa (by simpa [show 2 * Qz - 3 * az + 2 * az = 2 * Qz - az by ring] using hd))
  have hc2 := appellM_change_z h1 (Qz - 3 * az) h1 h1 (2 * Qz) (2 * az) h3Q hnd_Q3a
    (fun ⟨_, hd⟩ ↦ hnd_3Q3a (by simpa [show Qz - 3 * az + 2 * Qz = 3 * Qz - 3 * az by ring] using hd))
    (fun ⟨_, hd⟩ ↦ hnd_Qa (by simpa [show Qz - 3 * az + 2 * az = Qz - az by ring] using hd))
  simp only [mul_one, zC_one, one_mul, h3Q_toNat,
    show 2 * Qz - 3 * az + Qz = 3 * Qz - 3 * az by ring,
    show 2 * Qz - 3 * az + 2 * az = 2 * Qz - az by ring,
    show Qz - 3 * az + 2 * Qz = 3 * Qz - 3 * az by ring,
    show Qz - 3 * az + 2 * az = Qz - az by ring,
    show 3 * Qz - 3 * az + 2 * az = 3 * Qz - az by ring,
    jTheta_sub_period h1 (3 * az) h3Q, jTheta_sub_period h1 az h3Q, ← hJQ_eq, hJ2Q_eq] at hc1 hc2
  set t2a := jTheta 1 (2 * az) (3 * Qz) h3Q
  set t3a := jTheta 1 (3 * az) (3 * Qz) h3Q
  set t2Qa := jTheta 1 (2 * Qz - az) (3 * Qz) h3Q
  set tQa := jTheta 1 (Qz - az) (3 * Qz) h3Q
  set ta := jTheta 1 az (3 * Qz) h3Q
  set tQ2a := jTheta 1 (Qz - 2 * az) (3 * Qz) h3Q
  set t2Q2a := jTheta 1 (2 * Qz - 2 * az) (3 * Qz) h3Q
  have hW : qPow az * t2a * t2Qa * tQa - qPow (2 * az) * tQ2a * ta * tQa -
      qPow az * t2Q2a * ta * t2Qa = 0 := by
    have hw := weierstrass_three_term h1 h1 h1 h1 (-2 * az) (Qz - 2 * az) (Qz - az) Qz h3Q
    simp only [mul_one, zC_one, one_mul,
      show -2 * az - (Qz - 2 * az) = -Qz by ring,
      show Qz - (Qz - az) = az by ring,
      show Qz - az + Qz - -2 * az = 3 * Qz - (Qz - az) by ring,
      show -2 * az - (Qz - az) = -(Qz + az) by ring,
      show Qz - (Qz - 2 * az) = 2 * az by ring,
      show Qz - 2 * az + Qz - -2 * az = 2 * Qz by ring,
      show -2 * az - Qz = -(Qz + 2 * az) by ring,
      show Qz - az - (Qz - 2 * az) = az by ring,
      show Qz - 2 * az + (Qz - az) - -2 * az = 2 * Qz - az by ring] at hw
    rw [jTheta_neg h1 Qz h3Q, jTheta_sub_period h1 (Qz - az) h3Q,
      jTheta_neg h1 (Qz + az) h3Q,
      show Qz + az = 3 * Qz - (2 * Qz - az) by ring, jTheta_sub_period h1 (2 * Qz - az) h3Q,
      hJ2Q_eq, ← hJQ_eq, jTheta_neg h1 (Qz + 2 * az) h3Q,
      show Qz + 2 * az = 3 * Qz - (2 * Qz - 2 * az) by ring,
      jTheta_sub_period h1 (2 * Qz - 2 * az) h3Q, zC_one] at hw
    have hq1 : qPow (Qz + 2 * az) * qPow (-Qz) = qPow (2 * az) := by rw [qPow_mul_qPow]; congr 1; ring
    have hq2 : qPow (Qz + 2 * az) * qPow (-(3 * Qz - (2 * Qz - az))) = qPow az := by rw [qPow_mul_qPow]; congr 1; ring
    have hq3 : qPow (Qz + 2 * az) * (qPow az * qPow (-(3 * Qz - (2 * Qz - 2 * az)))) = qPow az := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    have hw' : JQ * (qPow az * t2a * t2Qa * tQa - qPow (2 * az) * tQ2a * ta * tQa -
        qPow az * t2Q2a * ta * t2Qa) = 0 := by
      linear_combination qPow (Qz + 2 * az) * hw + (JQ * tQ2a * ta * tQa) * hq1 -
        (JQ * t2a * t2Qa * tQa) * hq2 + (JQ * t2Q2a * ta * t2Qa) * hq3
    exact (mul_eq_zero.mp hw').resolve_left (toLSQ_eulerProdPow_ne_zero hQ0)
  have hq_a : qPow (-az) * qPow (2 * az) = qPow az := by rw [qPow_mul_qPow]; congr 1; ring
  have hzero : (JQ * t3a * t2Qa * tQa) *
      (t2a * toLSQ (universalG ℤ a Q) -
        (-appellM h1 (2 * Qz - 3 * az) (3 * Qz) h1 (2 * az) h3Q -
         qPow (-az) * appellM h1 (Qz - 3 * az) (3 * Qz) h1 (2 * az) h3Q)) = 0 := by
    linear_combination t3a * t2Qa * tQa * t2a * hstep1 + qPow az * t2a * t2Qa * tQa * hK -
      tQa * hc1 - qPow (-az) * t2Qa * hc2 + J3Q ^ 3 * hW -
      (J3Q ^ 3 * t2Q2a * ta * t2Qa) * hq_a
  have hfac_ne : JQ * t3a * t2Qa * tQa ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (toLSQ_eulerProdPow_ne_zero hQ0)
      (jTheta_ne_zero h1 (3 * az) h3Q (fun ⟨_, hd⟩ ↦ hnd_3a hd)))
      (jTheta_ne_zero h1 (2 * Qz - az) h3Q (fun ⟨_, hd⟩ ↦ hnd_2Qa hd)))
      (jTheta_ne_zero h1 (Qz - az) h3Q (fun ⟨_, hd⟩ ↦ hnd_Qa hd))
  linear_combination (mul_eq_zero.mp hzero).resolve_left hfac_ne

/-- **Hickerson (1988), Theorem 2.2 (General-`z` Cleared-Denominator Form)**:
For `0 < a < Q` with `3 a ≠ Q`, `3 a ≠ 2 Q`, and any `z = s_z q^{a_z}` (`sz² = 1`)
not hitting the two Appell poles (`¬ (sz = 1 ∧ 3Q ∣ (2Q - 3a + az))`, `¬ (sz = 1 ∧ 3Q ∣ (Q - 3a + az))`):
$$j(q^a; q^Q) \cdot j(z q^{2Q - 3a}; q^{3Q}) \cdot j(z q^{Q - 3a}; q^{3Q}) \cdot
  \Bigl(j(z; q^{3Q}) \cdot \mathrm{universalG}(a, Q) + M(q^{2Q - 3a}, q^{3Q}, z)
    + q^{-a} M(q^{Q - 3a}, q^{3Q}, z)\Bigr)$$
$$= q^a \cdot (q^Q; q^Q)_\infty \cdot (q^{3Q}; q^{3Q})_\infty^3 \cdot j(z q^{-2a}; q^Q).$$ -/
theorem toLSQ_universalG_eq_appellM {a Q : ℕ} (ha0 : 0 < a) (haQ : a < Q)
    (h3a1 : 3 * a ≠ Q) (h3a2 : 3 * a ≠ 2 * Q)
    {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ)
    (hnd1 : ¬ (sz = 1 ∧ 3 * (Q : ℤ) ∣ (2 * (Q : ℤ) - 3 * (a : ℤ) + az)))
    (hnd2 : ¬ (sz = 1 ∧ 3 * (Q : ℤ) ∣ ((Q : ℤ) - 3 * (a : ℤ) + az))) :
    jTheta 1 (a : ℤ) (Q : ℤ) (by omega) *
      jTheta sz (2 * (Q : ℤ) - 3 * (a : ℤ) + az) (3 * (Q : ℤ)) (by omega) *
      jTheta sz ((Q : ℤ) - 3 * (a : ℤ) + az) (3 * (Q : ℤ)) (by omega) *
      (jTheta sz az (3 * (Q : ℤ)) (by omega) * toLSQ (universalG ℤ a Q) +
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (2 * (Q : ℤ) - 3 * (a : ℤ)) (3 * (Q : ℤ))
          hsz az (by omega) +
        qPow (-(a : ℤ)) *
          appellM (by norm_num : (1 : ℤ) ^ 2 = 1) ((Q : ℤ) - 3 * (a : ℤ)) (3 * (Q : ℤ))
            hsz az (by omega)) =
    qPow (a : ℤ) * toLSQ (eulerProdPow ℤ Q) * (toLSQ (eulerProdPow ℤ (3 * Q))) ^ 3 *
      jTheta sz (az - 2 * (a : ℤ)) (Q : ℤ) (by omega) := by
  have hQ0 : 0 < Q := lt_trans ha0 haQ
  have hQz : (0 : ℤ) < (Q : ℤ) := by omega
  have h3Q : (0 : ℤ) < 3 * (Q : ℤ) := by omega
  have h1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  set aa : ℤ := (a : ℤ)
  set Qz : ℤ := (Q : ℤ)
  set JQ := toLSQ (eulerProdPow ℤ Q)
  set J3Q := toLSQ (eulerProdPow ℤ (3 * Q))
  have hQ_toNat : Qz.toNat = Q := Int.toNat_natCast Q
  have h3Q_toNat : (3 * Qz).toNat = 3 * Q := by
    rw [show 3 * Qz = ((3 * Q : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hJQ_eq : JQ = jTheta 1 Qz (3 * Qz) h3Q := (jTheta_euler hQ0).symm
  have hbase := toLSQ_universalG_eq_appellM_2a ha0 haQ h3a1 h3a2
  have hnd_2Q3a : ¬ (3 * Qz ∣ (2 * Qz - 3 * aa)) := not_dvd_of_bounds (by omega) (by omega) (by omega)
  have hnd_Q3a : ¬ (3 * Qz ∣ (Qz - 3 * aa)) := not_dvd_of_bounds (by omega) (by omega) (by omega)
  have hnd_2Qa : ¬ (3 * Qz ∣ (2 * Qz - aa)) := not_dvd_of_bounds (by omega) (by omega) (by omega)
  have hnd_Qa : ¬ (3 * Qz ∣ (Qz - aa)) := not_dvd_of_bounds (by omega) (by omega) (by omega)
  have hnd_2a : ¬ (3 * Qz ∣ (2 * aa)) := not_dvd_of_bounds (by omega) (by omega) (by omega)
  have hc1 := appellM_change_z h1 (2 * Qz - 3 * aa) h1 hsz (2 * aa) az h3Q hnd_2Q3a
    (fun ⟨_, hd⟩ ↦ hnd_2Qa (by simpa [show 2 * Qz - 3 * aa + 2 * aa = 2 * Qz - aa by ring] using hd))
    (by simpa [one_mul] using hnd1)
  have hc2 := appellM_change_z h1 (Qz - 3 * aa) h1 hsz (2 * aa) az h3Q hnd_Q3a
    (fun ⟨_, hd⟩ ↦ hnd_Qa (by simpa [show Qz - 3 * aa + 2 * aa = Qz - aa by ring] using hd))
    (by simpa [one_mul] using hnd2)
  simp only [one_mul, h3Q_toNat,
    show 2 * Qz - 3 * aa + 2 * aa = 2 * Qz - aa by ring,
    show Qz - 3 * aa + 2 * aa = Qz - aa by ring] at hc1 hc2
  set ta := jTheta 1 aa (3 * Qz) h3Q
  set t2a := jTheta 1 (2 * aa) (3 * Qz) h3Q
  set tQa := jTheta 1 (Qz - aa) (3 * Qz) h3Q
  set t2Qa := jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q
  set sQ3a := jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q
  set s2Q3a := jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q
  set sQa := jTheta sz (Qz - aa + az) (3 * Qz) h3Q
  set s2Qa := jTheta sz (2 * Qz - aa + az) (3 * Qz) h3Q
  set sQ2a := jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q
  set s2Q2a := jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q
  set s2az := jTheta sz (2 * aa - az) (3 * Qz) h3Q
  have hW : ta * tQa * sQ3a * s2Qa + qPow (-aa) * ta * t2Qa * s2Q3a * sQa -
      qPow (-aa) * JQ * t2a * sQ2a * s2Q2a = 0 := by
    have hw := weierstrass_three_term h1 hsz hsz hsz (3 * Qz - 4 * aa + 2 * az)
      (Qz - 3 * aa + az) (2 * Qz - 3 * aa + az) (Qz - 2 * aa + az) h3Q
    have hsz_sq : sz * sz = 1 := by rw [← sq]; exact hsz
    simp only [one_mul, hsz_sq, zC_one,
      show 3 * Qz - 4 * aa + 2 * az - (Qz - 3 * aa + az) = 2 * Qz - aa + az by ring,
      show Qz - 2 * aa + az - (2 * Qz - 3 * aa + az) = -(Qz - aa) by ring,
      show 2 * Qz - 3 * aa + az + (Qz - 2 * aa + az) - (3 * Qz - 4 * aa + 2 * az) = -aa by ring,
      show 3 * Qz - 4 * aa + 2 * az - (2 * Qz - 3 * aa + az) = Qz - aa + az by ring,
      show Qz - 2 * aa + az - (Qz - 3 * aa + az) = aa by ring,
      show Qz - 3 * aa + az + (Qz - 2 * aa + az) - (3 * Qz - 4 * aa + 2 * az) = -(Qz + aa) by ring,
      show 3 * Qz - 4 * aa + 2 * az - (Qz - 2 * aa + az) = 2 * Qz - 2 * aa + az by ring,
      show 2 * Qz - 3 * aa + az - (Qz - 3 * aa + az) = Qz by ring,
      show Qz - 3 * aa + az + (2 * Qz - 3 * aa + az) - (3 * Qz - 4 * aa + 2 * az) = -(2 * aa) by ring] at hw
    rw [jTheta_neg h1 (Qz - aa) h3Q, jTheta_neg h1 aa h3Q, jTheta_neg h1 (Qz + aa) h3Q,
      jTheta_neg h1 (2 * aa) h3Q, zC_one,
      show Qz + aa = 3 * Qz - (2 * Qz - aa) by ring, jTheta_sub_period h1 (2 * Qz - aa) h3Q,
      ← hJQ_eq] at hw
    have hq1 : qPow Qz * (qPow (-(Qz - aa)) * qPow (-aa)) = 1 := by
      rw [qPow_mul_qPow, qPow_mul_qPow, show Qz + (-(Qz - aa) + -aa) = 0 by ring, qPow_zero]
    have hq2 : qPow Qz * qPow (-(3 * Qz - (2 * Qz - aa))) = qPow (-aa) := by rw [qPow_mul_qPow]; congr 1; ring
    have hq3 : qPow Qz * (qPow (-(Qz - aa)) * qPow (-(2 * aa))) = qPow (-aa) := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    linear_combination qPow Qz * hw - (ta * tQa * sQ3a * s2Qa) * hq1 -
      (ta * t2Qa * s2Q3a * sQa) * hq2 + (JQ * t2a * sQ2a * s2Q2a) * hq3
  have hsp_a : J3Q ^ 3 * jTheta 1 aa Qz hQz = JQ * ta * t2Qa * tQa := by
    have h := jTheta_split3 h1 aa hQz
    simp only [hQ_toNat, h3Q_toNat] at h
    rw [show aa + Qz = 3 * Qz - (2 * Qz - aa) by ring, jTheta_sub_period h1 (2 * Qz - aa) h3Q,
      show aa + 2 * Qz = 3 * Qz - (Qz - aa) by ring, jTheta_sub_period h1 (Qz - aa) h3Q] at h
    exact h
  have hsp_z : J3Q ^ 3 * jTheta sz (az - 2 * aa) Qz hQz =
      JQ * (-zC sz * qPow (az - 2 * aa)) * s2az * sQ2a * s2Q2a := by
    have h := jTheta_split3 hsz (az - 2 * aa) hQz
    simp only [hQ_toNat, h3Q_toNat, show az - 2 * aa + Qz = Qz - 2 * aa + az by ring,
      show az - 2 * aa + 2 * Qz = 2 * Qz - 2 * aa + az by ring] at h
    have hneg := jTheta_neg hsz (2 * aa - az) h3Q
    rw [show -(2 * aa - az) = az - 2 * aa by ring] at hneg
    rw [hneg] at h; linear_combination h
  have hq_z : qPow aa * qPow (az - 2 * aa) = qPow az * qPow (-aa) := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
  set inner := jTheta sz az (3 * Qz) h3Q * toLSQ (universalG ℤ a Q) +
    appellM h1 (2 * Qz - 3 * aa) (3 * Qz) hsz az h3Q +
    qPow (-aa) * appellM h1 (Qz - 3 * aa) (3 * Qz) hsz az h3Q
  have hstepB : t2Qa * tQa * s2Q3a * sQ3a * (t2a * inner) =
      -(zC sz * qPow az * J3Q ^ 3 * s2az) *
        (tQa * sQ3a * s2Qa + qPow (-aa) * t2Qa * s2Q3a * sQa) := by
    linear_combination t2Qa * tQa * s2Q3a * sQ3a * jTheta sz az (3 * Qz) h3Q * hbase -
      tQa * sQ3a * hc1 - qPow (-aa) * t2Qa * s2Q3a * hc2
  have hfinal : (J3Q ^ 3 * t2a * t2Qa * tQa) *
      (jTheta 1 aa Qz hQz * s2Q3a * sQ3a * inner -
       qPow aa * JQ * J3Q ^ 3 * jTheta sz (az - 2 * aa) Qz hQz) = 0 := by
    have h1' : (J3Q ^ 3 * t2a * t2Qa * tQa) * (jTheta 1 aa Qz hQz * s2Q3a * sQ3a * inner) =
        -(JQ * t2Qa * tQa * zC sz * qPow az * J3Q ^ 3 * s2az) *
          (ta * tQa * sQ3a * s2Qa + qPow (-aa) * ta * t2Qa * s2Q3a * sQa) := by
      calc (J3Q ^ 3 * t2a * t2Qa * tQa) * (jTheta 1 aa Qz hQz * s2Q3a * sQ3a * inner)
          = (J3Q ^ 3 * jTheta 1 aa Qz hQz) * (t2Qa * tQa * s2Q3a * sQ3a * (t2a * inner)) := by ring
        _ = (JQ * ta * t2Qa * tQa) * (-(zC sz * qPow az * J3Q ^ 3 * s2az) *
              (tQa * sQ3a * s2Qa + qPow (-aa) * t2Qa * s2Q3a * sQa)) := by rw [hsp_a, hstepB]
        _ = _ := by ring
    linear_combination h1' - (qPow aa * JQ * J3Q ^ 3 * t2a * t2Qa * tQa) * hsp_z +
      (JQ ^ 2 * t2a * t2Qa * tQa * zC sz * J3Q ^ 3 * s2az * sQ2a * s2Q2a) * hq_z -
      (JQ * t2Qa * tQa * zC sz * qPow az * J3Q ^ 3 * s2az) * hW
  have hfac_ne : J3Q ^ 3 * t2a * t2Qa * tQa ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (toLSQ_eulerProdPow_ne_zero (by omega)))
      (jTheta_ne_zero h1 (2 * aa) h3Q (fun ⟨_, hd⟩ ↦ hnd_2a hd)))
      (jTheta_ne_zero h1 (2 * Qz - aa) h3Q (fun ⟨_, hd⟩ ↦ hnd_2Qa hd)))
      (jTheta_ne_zero h1 (Qz - aa) h3Q (fun ⟨_, hd⟩ ↦ hnd_Qa hd))
  linear_combination (mul_eq_zero.mp hfinal).resolve_left hfac_ne

/-! ### Section 2: Fifth-Order `Φ₅` / `Ψ₅` Specializations (Ready for `MTC05` / `MTC06`) -/

/-- `Φ₅(q)` Appell–Lerch representation at `z = q²` (zero theta term). -/
theorem toLSQ_Phi5_eq_appellM_2a :
    jTheta 1 2 15 (by omega) * toLSQ (Phi5 ℤ) =
      -appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 7 15 (by norm_num : (1 : ℤ) ^ 2 = 1) 2 (by omega) -
      qPow (-1) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 2 15 (by norm_num : (1 : ℤ) ^ 2 = 1) 2 (by omega) := by
  rw [Phi5_eq_universalG]
  simpa using toLSQ_universalG_eq_appellM_2a (a := 1) (Q := 5) (by decide) (by decide) (by decide) (by decide)

/-- `Ψ₅(q)` Appell–Lerch representation at `z = q⁴` (zero theta term). -/
theorem toLSQ_Psi5_eq_appellM_2a :
    jTheta 1 4 15 (by omega) * toLSQ (Psi5 ℤ) =
      -appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 4 15 (by norm_num : (1 : ℤ) ^ 2 = 1) 4 (by omega) -
      qPow (-2) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-1) 15 (by norm_num : (1 : ℤ) ^ 2 = 1) 4 (by omega) := by
  rw [Psi5_eq_universalG]
  simpa using toLSQ_universalG_eq_appellM_2a (a := 2) (Q := 5) (by decide) (by decide) (by decide) (by decide)

/-- `Φ₅(q)` general-`z` Appell–Lerch representation (Hickerson 1988, Theorem 2.2 at `a = 1, Q = 5`). -/
theorem toLSQ_Phi5_eq_appellM {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ)
    (hnd1 : ¬ (sz = 1 ∧ (15 : ℤ) ∣ (7 + az)))
    (hnd2 : ¬ (sz = 1 ∧ (15 : ℤ) ∣ (2 + az))) :
    jTheta 1 1 5 (by omega) *
      jTheta sz (7 + az) 15 (by omega) *
      jTheta sz (2 + az) 15 (by omega) *
      (jTheta sz az 15 (by omega) * toLSQ (Phi5 ℤ) +
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 7 15 hsz az (by omega) +
        qPow (-1) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 2 15 hsz az (by omega)) =
    qPow 1 * toLSQ (eulerProdPow ℤ 5) * (toLSQ (eulerProdPow ℤ 15)) ^ 3 *
      jTheta sz (az - 2) 5 (by omega) := by
  rw [Phi5_eq_universalG]
  simpa using toLSQ_universalG_eq_appellM (a := 1) (Q := 5) (by decide) (by decide)
    (by decide) (by decide) hsz az (by simpa using hnd1) (by simpa using hnd2)

/-- `Ψ₅(q)` general-`z` Appell–Lerch representation (Hickerson 1988, Theorem 2.2 at `a = 2, Q = 5`). -/
theorem toLSQ_Psi5_eq_appellM {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ)
    (hnd1 : ¬ (sz = 1 ∧ (15 : ℤ) ∣ (4 + az)))
    (hnd2 : ¬ (sz = 1 ∧ (15 : ℤ) ∣ (-1 + az))) :
    jTheta 1 2 5 (by omega) *
      jTheta sz (4 + az) 15 (by omega) *
      jTheta sz (-1 + az) 15 (by omega) *
      (jTheta sz az 15 (by omega) * toLSQ (Psi5 ℤ) +
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 4 15 hsz az (by omega) +
        qPow (-2) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-1) 15 hsz az (by omega)) =
    qPow 2 * toLSQ (eulerProdPow ℤ 5) * (toLSQ (eulerProdPow ℤ 15)) ^ 3 *
      jTheta sz (az - 4) 5 (by omega) := by
  rw [Psi5_eq_universalG]
  simpa using toLSQ_universalG_eq_appellM (a := 2) (Q := 5) (by decide) (by decide)
    (by decide) (by decide) hsz az (by simpa using hnd1) (by simpa using hnd2)

/-- `Φ₅(q²)` general-`z` Appell–Lerch representation (level 30, ready for `MTC05`). -/
theorem toLSQ_Phi5_expand2_eq_appellM {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ)
    (hnd1 : ¬ (sz = 1 ∧ (30 : ℤ) ∣ (14 + az)))
    (hnd2 : ¬ (sz = 1 ∧ (30 : ℤ) ∣ (4 + az))) :
    jTheta 1 2 10 (by omega) *
      jTheta sz (14 + az) 30 (by omega) *
      jTheta sz (4 + az) 30 (by omega) *
      (jTheta sz az 30 (by omega) * toLSQ ((Phi5 ℤ).expand 2 (by decide)) +
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 14 30 hsz az (by omega) +
        qPow (-2) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 4 30 hsz az (by omega)) =
    qPow 2 * toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 30)) ^ 3 *
      jTheta sz (az - 4) 10 (by omega) := by
  rw [Phi5_eq_universalG, expand_universalG ℤ (by decide) (by decide) (by decide)]
  simpa using toLSQ_universalG_eq_appellM (a := 2) (Q := 10) (by decide) (by decide)
    (by decide) (by decide) hsz az (by simpa using hnd1) (by simpa using hnd2)

/-- `Ψ₅(q²)` general-`z` Appell–Lerch representation (level 30, ready for `MTC06`). -/
theorem toLSQ_Psi5_expand2_eq_appellM {sz : ℤ} (hsz : sz ^ 2 = 1) (az : ℤ)
    (hnd1 : ¬ (sz = 1 ∧ (30 : ℤ) ∣ (8 + az)))
    (hnd2 : ¬ (sz = 1 ∧ (30 : ℤ) ∣ (-2 + az))) :
    jTheta 1 4 10 (by omega) *
      jTheta sz (8 + az) 30 (by omega) *
      jTheta sz (-2 + az) 30 (by omega) *
      (jTheta sz az 30 (by omega) * toLSQ ((Psi5 ℤ).expand 2 (by decide)) +
        appellM (by norm_num : (1 : ℤ) ^ 2 = 1) 8 30 hsz az (by omega) +
        qPow (-4) * appellM (by norm_num : (1 : ℤ) ^ 2 = 1) (-2) 30 hsz az (by omega)) =
    qPow 4 * toLSQ (eulerProdPow ℤ 10) * (toLSQ (eulerProdPow ℤ 30)) ^ 3 *
      jTheta sz (az - 8) 10 (by omega) := by
  rw [Psi5_eq_universalG, expand_universalG ℤ (by decide) (by decide) (by decide)]
  simpa using toLSQ_universalG_eq_appellM (a := 4) (Q := 10) (by decide) (by decide)
    (by decide) (by decide) hsz az (by simpa using hnd1) (by simpa using hnd2)

end LostNotebook.Core.HickersonG
