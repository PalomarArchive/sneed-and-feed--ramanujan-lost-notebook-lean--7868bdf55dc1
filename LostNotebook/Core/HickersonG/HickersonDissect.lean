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
  calc -zC s * qPow a * (-zC s * qPow (-a) * jTheta s a Q hQ)
      = (zC s * zC s) * (qPow a * qPow (-a)) * jTheta s a Q hQ := by ring
    _ = jTheta s a Q hQ := by rw [hs2, hq]; ring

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
    rw [show -(3 * az - Qz) = Qz - 3 * az by ring, show (1 : ℤ) * 1 = 1 by norm_num, zC_one,
      show 3 * az - Qz - Qz = 3 * az - 2 * Qz by ring] at hinv
    rw [show -Qz + 3 * Qz = 2 * Qz by ring, zC_one, neg_neg] at hsh
    rw [hsh, hinv]
    have hq : qPow (-az) * qPow Qz * qPow (3 * az - 2 * Qz) = qPow (2 * az - Qz) := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    calc -qPow (2 * az - Qz) * appellM h1 (3 * az - Qz) (3 * Qz) h1 Qz h3Q
        = -(qPow (-az) * qPow Qz * qPow (3 * az - 2 * Qz)) *
            appellM h1 (3 * az - Qz) (3 * Qz) h1 Qz h3Q := by rw [hq]
      _ = _ := by ring
  have hM2_rew : -qPow (3 * az - 2 * Qz) * appellM h1 (3 * az - 2 * Qz) (3 * Qz) h1 (2 * Qz) h3Q =
      -appellM h1 (2 * Qz - 3 * az) (3 * Qz) h1 Qz h3Q := by
    have hinv := appellM_inv h1 (3 * az - 2 * Qz) h1 (2 * Qz) h3Q
    have hsh := appellM_shift_z h1 (2 * Qz - 3 * az) h1 (-2 * Qz) h3Q
    rw [show -(3 * az - 2 * Qz) = 2 * Qz - 3 * az by ring, show -(2 * Qz) = -2 * Qz by ring,
      show (1 : ℤ) * 1 = 1 by norm_num, zC_one,
      show 3 * az - 2 * Qz - 2 * Qz = 3 * az - 4 * Qz by ring] at hinv
    rw [show -2 * Qz + 3 * Qz = Qz by ring, zC_one, show -(-2 * Qz) = 2 * Qz by ring] at hsh
    rw [hsh, hinv]
    have hq : qPow (2 * Qz) * qPow (3 * az - 4 * Qz) = qPow (3 * az - 2 * Qz) := by
      rw [qPow_mul_qPow]; congr 1; ring
    calc -qPow (3 * az - 2 * Qz) * appellM h1 (3 * az - 2 * Qz) (3 * Qz) h1 (2 * Qz) h3Q
        = -(qPow (2 * Qz) * qPow (3 * az - 4 * Qz)) *
            appellM h1 (3 * az - 2 * Qz) (3 * Qz) h1 (2 * Qz) h3Q := by rw [hq]
      _ = _ := by ring
  have hstep1 : JQ * toLSQ (universalG ℤ a Q) =
      qPow az * kroneckerSum h1 (3 * az) (3 * Qz) h3Q -
      appellM h1 (2 * Qz - 3 * az) (3 * Qz) h1 Qz h3Q -
      qPow (-az) * appellM h1 (Qz - 3 * az) (3 * Qz) h1 (2 * Qz) h3Q := by
    calc JQ * toLSQ (universalG ℤ a Q)
        = qPow az * kroneckerSum h1 (3 * az) (3 * Qz) h3Q +
          (-qPow (2 * az - Qz) * appellM h1 (3 * az - Qz) (3 * Qz) h1 Qz h3Q) +
          (-qPow (3 * az - 2 * Qz) * appellM h1 (3 * az - 2 * Qz) (3 * Qz) h1 (2 * Qz) h3Q) := by
            linear_combination hdis
      _ = qPow az * kroneckerSum h1 (3 * az) (3 * Qz) h3Q +
          (-qPow (-az) * appellM h1 (Qz - 3 * az) (3 * Qz) h1 (2 * Qz) h3Q) +
          (-appellM h1 (2 * Qz - 3 * az) (3 * Qz) h1 Qz h3Q) := by rw [hM1_rew, hM2_rew]
      _ = _ := by ring
  have hnd_3a : ¬ (3 * Qz ∣ 3 * az) := fun ⟨k, hk⟩ ↦ by
    have : Qz * k = az := by linarith
    rcases le_or_gt k 0 with h | h <;> nlinarith
  have hnd_2Q3a : ¬ (3 * Qz ∣ (2 * Qz - 3 * az)) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 0 with h | h
    · rcases eq_or_lt_of_le h with rfl | hlt
      · omega
      · nlinarith
    · nlinarith
  have hnd_Q3a : ¬ (3 * Qz ∣ (Qz - 3 * az)) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 0 with h | h
    · rcases eq_or_lt_of_le h with rfl | hlt
      · omega
      · nlinarith
    · nlinarith
  have hnd_3Q3a : ¬ (3 * Qz ∣ (3 * Qz - 3 * az)) := fun ⟨k, hk⟩ ↦
    hnd_3a ⟨1 - k, by linarith⟩
  have hnd_2Qa : ¬ (3 * Qz ∣ (2 * Qz - az)) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 0 with h | h <;> nlinarith
  have hnd_Qa : ¬ (3 * Qz ∣ (Qz - az)) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 0 with h | h <;> nlinarith
  have hK := kronecker_appell h1 h3Q hnd_3a
  rw [h3Q_toNat] at hK
  have hc1 := appellM_change_z h1 (2 * Qz - 3 * az) h1 h1 Qz (2 * az) h3Q
    hnd_2Q3a
    (fun ⟨_, hd⟩ ↦ hnd_3Q3a (by simpa [show 2 * Qz - 3 * az + Qz = 3 * Qz - 3 * az by ring] using hd))
    (fun ⟨_, hd⟩ ↦ hnd_2Qa (by simpa [show 2 * Qz - 3 * az + 2 * az = 2 * Qz - az by ring] using hd))
  have hc2 := appellM_change_z h1 (Qz - 3 * az) h1 h1 (2 * Qz) (2 * az) h3Q
    hnd_Q3a
    (fun ⟨_, hd⟩ ↦ hnd_3Q3a (by simpa [show Qz - 3 * az + 2 * Qz = 3 * Qz - 3 * az by ring] using hd))
    (fun ⟨_, hd⟩ ↦ hnd_Qa (by simpa [show Qz - 3 * az + 2 * az = Qz - az by ring] using hd))
  have hj3Q3a : jTheta 1 (3 * Qz - 3 * az) (3 * Qz) h3Q = jTheta 1 (3 * az) (3 * Qz) h3Q :=
    jTheta_sub_period h1 (3 * az) h3Q
  have hj3Qa : jTheta 1 (3 * Qz - az) (3 * Qz) h3Q = jTheta 1 az (3 * Qz) h3Q :=
    jTheta_sub_period h1 az h3Q
  simp only [mul_one, zC_one, one_mul, h3Q_toNat,
    show 2 * Qz - 3 * az + Qz = 3 * Qz - 3 * az by ring,
    show 2 * Qz - 3 * az + 2 * az = 2 * Qz - az by ring,
    show Qz - 3 * az + 2 * Qz = 3 * Qz - 3 * az by ring,
    show Qz - 3 * az + 2 * az = Qz - az by ring,
    show 3 * Qz - 3 * az + 2 * az = 3 * Qz - az by ring,
    hj3Q3a, hj3Qa, ← hJQ_eq, hJ2Q_eq] at hc1 hc2
  have hW : qPow az * jTheta 1 (2 * az) (3 * Qz) h3Q *
        jTheta 1 (2 * Qz - az) (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
      qPow (2 * az) * jTheta 1 (Qz - 2 * az) (3 * Qz) h3Q *
        jTheta 1 az (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
      qPow az * jTheta 1 (2 * Qz - 2 * az) (3 * Qz) h3Q *
        jTheta 1 az (3 * Qz) h3Q * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q = 0 := by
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
      hJ2Q_eq, ← hJQ_eq,
      jTheta_neg h1 (Qz + 2 * az) h3Q,
      show Qz + 2 * az = 3 * Qz - (2 * Qz - 2 * az) by ring,
      jTheta_sub_period h1 (2 * Qz - 2 * az) h3Q, zC_one] at hw
    have hq1 : qPow (Qz + 2 * az) * qPow (-Qz) = qPow (2 * az) := by
      rw [qPow_mul_qPow]; congr 1; ring
    have hq2 : qPow (Qz + 2 * az) * qPow (-(3 * Qz - (2 * Qz - az))) = qPow az := by
      rw [qPow_mul_qPow]; congr 1; ring
    have hq3 : qPow (Qz + 2 * az) * (qPow az * qPow (-(3 * Qz - (2 * Qz - 2 * az)))) = qPow az := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    have hw' : JQ * (qPow az * jTheta 1 (2 * az) (3 * Qz) h3Q *
          jTheta 1 (2 * Qz - az) (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
        qPow (2 * az) * jTheta 1 (Qz - 2 * az) (3 * Qz) h3Q *
          jTheta 1 az (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
        qPow az * jTheta 1 (2 * Qz - 2 * az) (3 * Qz) h3Q *
          jTheta 1 az (3 * Qz) h3Q * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q) = 0 := by
      have hmul0 : qPow (Qz + 2 * az) * (
            jTheta 1 (Qz - 2 * az) (3 * Qz) h3Q * (-1 * qPow (-Qz) * JQ) *
              jTheta 1 az (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
            jTheta 1 (Qz - az) (3 * Qz) h3Q *
              (-1 * qPow (-(3 * Qz - (2 * Qz - az))) * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q) *
              jTheta 1 (2 * az) (3 * Qz) h3Q * JQ +
            qPow az * JQ *
              (-1 * qPow (-(3 * Qz - (2 * Qz - 2 * az))) * jTheta 1 (2 * Qz - 2 * az) (3 * Qz) h3Q) *
              jTheta 1 az (3 * Qz) h3Q * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q) = 0 := by
        rw [hw, mul_zero]
      have hre : qPow (Qz + 2 * az) * (
            jTheta 1 (Qz - 2 * az) (3 * Qz) h3Q * (-1 * qPow (-Qz) * JQ) *
              jTheta 1 az (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
            jTheta 1 (Qz - az) (3 * Qz) h3Q *
              (-1 * qPow (-(3 * Qz - (2 * Qz - az))) * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q) *
              jTheta 1 (2 * az) (3 * Qz) h3Q * JQ +
            qPow az * JQ *
              (-1 * qPow (-(3 * Qz - (2 * Qz - 2 * az))) * jTheta 1 (2 * Qz - 2 * az) (3 * Qz) h3Q) *
              jTheta 1 az (3 * Qz) h3Q * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q) =
          JQ * (qPow az * jTheta 1 (2 * az) (3 * Qz) h3Q *
              jTheta 1 (2 * Qz - az) (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
            qPow (2 * az) * jTheta 1 (Qz - 2 * az) (3 * Qz) h3Q *
              jTheta 1 az (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
            qPow az * jTheta 1 (2 * Qz - 2 * az) (3 * Qz) h3Q *
              jTheta 1 az (3 * Qz) h3Q * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q) := by
        calc _ = (qPow (Qz + 2 * az) * qPow (-(3 * Qz - (2 * Qz - az)))) *
                JQ * jTheta 1 (2 * az) (3 * Qz) h3Q *
                jTheta 1 (2 * Qz - az) (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
              (qPow (Qz + 2 * az) * qPow (-Qz)) *
                JQ * jTheta 1 (Qz - 2 * az) (3 * Qz) h3Q *
                jTheta 1 az (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
              (qPow (Qz + 2 * az) * (qPow az * qPow (-(3 * Qz - (2 * Qz - 2 * az))))) *
                JQ * jTheta 1 (2 * Qz - 2 * az) (3 * Qz) h3Q *
                jTheta 1 az (3 * Qz) h3Q * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q := by ring
          _ = _ := by rw [hq1, hq2, hq3]; ring
      rw [← hre]; exact hmul0
    have hJQ_ne : JQ ≠ 0 := by
      rw [hJQ_eq]; exact jTheta_ne_zero h1 Qz h3Q (fun ⟨_, k, hk⟩ ↦ by
        have : 3 * k = 1 := by nlinarith
        omega)
    exact (mul_eq_zero.mp hw').resolve_left hJQ_ne
  have hq_a : qPow (-az) * qPow (2 * az) = qPow az := by
    rw [qPow_mul_qPow]; congr 1; ring
  have hzero : (JQ * jTheta 1 (3 * az) (3 * Qz) h3Q *
      jTheta 1 (2 * Qz - az) (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q) *
      (jTheta 1 (2 * az) (3 * Qz) h3Q * toLSQ (universalG ℤ a Q) -
        (-appellM h1 (2 * Qz - 3 * az) (3 * Qz) h1 (2 * az) h3Q -
         qPow (-az) * appellM h1 (Qz - 3 * az) (3 * Qz) h1 (2 * az) h3Q)) = 0 := by
    have h1' : jTheta 1 (3 * az) (3 * Qz) h3Q * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q *
        jTheta 1 (Qz - az) (3 * Qz) h3Q *
        (jTheta 1 (2 * az) (3 * Qz) h3Q * (JQ * toLSQ (universalG ℤ a Q)) +
         JQ * appellM h1 (2 * Qz - 3 * az) (3 * Qz) h1 (2 * az) h3Q +
         qPow (-az) * JQ * appellM h1 (Qz - 3 * az) (3 * Qz) h1 (2 * az) h3Q) =
        J3Q ^ 3 * (qPow az * jTheta 1 (2 * az) (3 * Qz) h3Q *
            jTheta 1 (2 * Qz - az) (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
          qPow (2 * az) * jTheta 1 (Qz - 2 * az) (3 * Qz) h3Q *
            jTheta 1 az (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q -
          (qPow (-az) * qPow (2 * az)) * jTheta 1 (2 * Qz - 2 * az) (3 * Qz) h3Q *
            jTheta 1 az (3 * Qz) h3Q * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q) := by
      linear_combination
        jTheta 1 (3 * az) (3 * Qz) h3Q * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q *
          jTheta 1 (Qz - az) (3 * Qz) h3Q * jTheta 1 (2 * az) (3 * Qz) h3Q * hstep1 +
        qPow az * jTheta 1 (2 * az) (3 * Qz) h3Q * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q *
          jTheta 1 (Qz - az) (3 * Qz) h3Q * hK -
        jTheta 1 (Qz - az) (3 * Qz) h3Q * hc1 -
        qPow (-az) * jTheta 1 (2 * Qz - az) (3 * Qz) h3Q * hc2
    rw [hq_a, hW, mul_zero] at h1'
    linear_combination h1'
  have hfac_ne : JQ * jTheta 1 (3 * az) (3 * Qz) h3Q *
      jTheta 1 (2 * Qz - az) (3 * Qz) h3Q * jTheta 1 (Qz - az) (3 * Qz) h3Q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · rw [hJQ_eq]; exact jTheta_ne_zero h1 Qz h3Q (fun ⟨_, k, hk⟩ ↦ by
        have : 3 * k = 1 := by nlinarith
        omega)
    · exact jTheta_ne_zero h1 (3 * az) h3Q (fun ⟨_, hd⟩ ↦ hnd_3a hd)
    · exact jTheta_ne_zero h1 (2 * Qz - az) h3Q (fun ⟨_, hd⟩ ↦ hnd_2Qa hd)
    · exact jTheta_ne_zero h1 (Qz - az) h3Q (fun ⟨_, hd⟩ ↦ hnd_Qa hd)
  have hdiff := (mul_eq_zero.mp hzero).resolve_left hfac_ne
  linear_combination hdiff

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
  have hnd_2Q3a : ¬ (3 * Qz ∣ (2 * Qz - 3 * aa)) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 0 with h | h
    · rcases eq_or_lt_of_le h with rfl | hlt
      · omega
      · nlinarith
    · nlinarith
  have hnd_Q3a : ¬ (3 * Qz ∣ (Qz - 3 * aa)) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 0 with h | h
    · rcases eq_or_lt_of_le h with rfl | hlt
      · omega
      · nlinarith
    · nlinarith
  have hnd_2Qa : ¬ (3 * Qz ∣ (2 * Qz - aa)) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 0 with h | h <;> nlinarith
  have hnd_Qa : ¬ (3 * Qz ∣ (Qz - aa)) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 0 with h | h <;> nlinarith
  have hnd_2a : ¬ (3 * Qz ∣ (2 * aa)) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 0 with h | h <;> nlinarith
  have hc1 := appellM_change_z h1 (2 * Qz - 3 * aa) h1 hsz (2 * aa) az h3Q
    hnd_2Q3a
    (fun ⟨_, hd⟩ ↦ hnd_2Qa (by simpa [show 2 * Qz - 3 * aa + 2 * aa = 2 * Qz - aa by ring] using hd))
    (by simpa [one_mul] using hnd1)
  have hc2 := appellM_change_z h1 (Qz - 3 * aa) h1 hsz (2 * aa) az h3Q
    hnd_Q3a
    (fun ⟨_, hd⟩ ↦ hnd_Qa (by simpa [show Qz - 3 * aa + 2 * aa = Qz - aa by ring] using hd))
    (by simpa [one_mul] using hnd2)
  simp only [one_mul, h3Q_toNat,
    show 2 * Qz - 3 * aa + 2 * aa = 2 * Qz - aa by ring,
    show Qz - 3 * aa + 2 * aa = Qz - aa by ring] at hc1 hc2
  have hW : jTheta 1 aa (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
        jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (2 * Qz - aa + az) (3 * Qz) h3Q +
      qPow (-aa) * jTheta 1 aa (3 * Qz) h3Q * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q *
        jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (Qz - aa + az) (3 * Qz) h3Q -
      qPow (-aa) * JQ * jTheta 1 (2 * aa) (3 * Qz) h3Q *
        jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q * jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q = 0 := by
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
    have hq2 : qPow Qz * qPow (-(3 * Qz - (2 * Qz - aa))) = qPow (-aa) := by
      rw [qPow_mul_qPow]; congr 1; ring
    have hq3 : qPow Qz * (qPow (-(Qz - aa)) * qPow (-(2 * aa))) = qPow (-aa) := by
      rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
    have hmul0 : qPow Qz * (
          jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (2 * Qz - aa + az) (3 * Qz) h3Q *
            (-1 * qPow (-(Qz - aa)) * jTheta 1 (Qz - aa) (3 * Qz) h3Q) *
            (-1 * qPow (-aa) * jTheta 1 aa (3 * Qz) h3Q) -
          jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (Qz - aa + az) (3 * Qz) h3Q *
            jTheta 1 aa (3 * Qz) h3Q *
            (-1 * qPow (-(3 * Qz - (2 * Qz - aa))) * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q) +
          qPow (-(Qz - aa)) * jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q *
            jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q * JQ *
            (-1 * qPow (-(2 * aa)) * jTheta 1 (2 * aa) (3 * Qz) h3Q)) = 0 := by
      rw [hw, mul_zero]
    have hre : qPow Qz * (
          jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (2 * Qz - aa + az) (3 * Qz) h3Q *
            (-1 * qPow (-(Qz - aa)) * jTheta 1 (Qz - aa) (3 * Qz) h3Q) *
            (-1 * qPow (-aa) * jTheta 1 aa (3 * Qz) h3Q) -
          jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (Qz - aa + az) (3 * Qz) h3Q *
            jTheta 1 aa (3 * Qz) h3Q *
            (-1 * qPow (-(3 * Qz - (2 * Qz - aa))) * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q) +
          qPow (-(Qz - aa)) * jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q *
            jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q * JQ *
            (-1 * qPow (-(2 * aa)) * jTheta 1 (2 * aa) (3 * Qz) h3Q)) =
        jTheta 1 aa (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
          jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (2 * Qz - aa + az) (3 * Qz) h3Q +
        qPow (-aa) * jTheta 1 aa (3 * Qz) h3Q * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q *
          jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (Qz - aa + az) (3 * Qz) h3Q -
        qPow (-aa) * JQ * jTheta 1 (2 * aa) (3 * Qz) h3Q *
          jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q * jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q := by
      calc _ = (qPow Qz * (qPow (-(Qz - aa)) * qPow (-aa))) *
              jTheta 1 aa (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
              jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (2 * Qz - aa + az) (3 * Qz) h3Q +
            (qPow Qz * qPow (-(3 * Qz - (2 * Qz - aa)))) *
              jTheta 1 aa (3 * Qz) h3Q * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q *
              jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (Qz - aa + az) (3 * Qz) h3Q -
            (qPow Qz * (qPow (-(Qz - aa)) * qPow (-(2 * aa)))) *
              JQ * jTheta 1 (2 * aa) (3 * Qz) h3Q *
              jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q * jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q := by ring
        _ = _ := by rw [hq1, hq2, hq3]; ring
    rw [← hre]; exact hmul0
  have hsp_a : J3Q ^ 3 * jTheta 1 aa Qz hQz =
      JQ * jTheta 1 aa (3 * Qz) h3Q * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q *
        jTheta 1 (Qz - aa) (3 * Qz) h3Q := by
    have h := jTheta_split3 h1 aa hQz
    simp only [hQ_toNat, h3Q_toNat] at h
    rw [show aa + Qz = 3 * Qz - (2 * Qz - aa) by ring, jTheta_sub_period h1 (2 * Qz - aa) h3Q,
      show aa + 2 * Qz = 3 * Qz - (Qz - aa) by ring, jTheta_sub_period h1 (Qz - aa) h3Q] at h
    exact h
  have hsp_z : J3Q ^ 3 * jTheta sz (az - 2 * aa) Qz hQz =
      JQ * (-zC sz * qPow (az - 2 * aa)) *
        jTheta sz (2 * aa - az) (3 * Qz) h3Q *
        jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q *
        jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q := by
    have h := jTheta_split3 hsz (az - 2 * aa) hQz
    simp only [hQ_toNat, h3Q_toNat,
      show az - 2 * aa + Qz = Qz - 2 * aa + az by ring,
      show az - 2 * aa + 2 * Qz = 2 * Qz - 2 * aa + az by ring] at h
    have hneg : jTheta sz (az - 2 * aa) (3 * Qz) h3Q =
        -zC sz * qPow (az - 2 * aa) * jTheta sz (2 * aa - az) (3 * Qz) h3Q := by
      have hn := jTheta_neg hsz (2 * aa - az) h3Q
      rw [show -(2 * aa - az) = az - 2 * aa by ring] at hn
      exact hn
    rw [hneg] at h
    calc J3Q ^ 3 * jTheta sz (az - 2 * aa) Qz hQz
        = JQ * (-zC sz * qPow (az - 2 * aa) * jTheta sz (2 * aa - az) (3 * Qz) h3Q) *
            jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q *
            jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q := h
      _ = _ := by ring
  have hq_z : qPow aa * qPow (az - 2 * aa) = qPow az * qPow (-aa) := by
    rw [qPow_mul_qPow, qPow_mul_qPow]; congr 1; ring
  have hstepB : jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
      jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q *
      jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q *
      (jTheta 1 (2 * aa) (3 * Qz) h3Q *
        (jTheta sz az (3 * Qz) h3Q * toLSQ (universalG ℤ a Q) +
          appellM h1 (2 * Qz - 3 * aa) (3 * Qz) hsz az h3Q +
          qPow (-aa) * appellM h1 (Qz - 3 * aa) (3 * Qz) hsz az h3Q)) =
      -(zC sz * qPow az * J3Q ^ 3 * jTheta sz (2 * aa - az) (3 * Qz) h3Q) *
        (jTheta 1 (Qz - aa) (3 * Qz) h3Q * jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q *
          jTheta sz (2 * Qz - aa + az) (3 * Qz) h3Q +
         qPow (-aa) * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q *
          jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q *
          jTheta sz (Qz - aa + az) (3 * Qz) h3Q) := by
    linear_combination
      jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
        jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q *
        jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz az (3 * Qz) h3Q * hbase -
      jTheta 1 (Qz - aa) (3 * Qz) h3Q * jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q * hc1 -
      qPow (-aa) * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q *
        jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q * hc2
  have hfinal : (J3Q ^ 3 * jTheta 1 (2 * aa) (3 * Qz) h3Q *
      jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q) *
      (jTheta 1 aa Qz hQz * jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q *
        jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q *
        (jTheta sz az (3 * Qz) h3Q * toLSQ (universalG ℤ a Q) +
          appellM h1 (2 * Qz - 3 * aa) (3 * Qz) hsz az h3Q +
          qPow (-aa) * appellM h1 (Qz - 3 * aa) (3 * Qz) hsz az h3Q) -
       qPow aa * JQ * J3Q ^ 3 * jTheta sz (az - 2 * aa) Qz hQz) = 0 := by
    set inner := jTheta sz az (3 * Qz) h3Q * toLSQ (universalG ℤ a Q) +
      appellM h1 (2 * Qz - 3 * aa) (3 * Qz) hsz az h3Q +
      qPow (-aa) * appellM h1 (Qz - 3 * aa) (3 * Qz) hsz az h3Q
    have hL1 : (J3Q ^ 3 * jTheta 1 (2 * aa) (3 * Qz) h3Q *
        jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q) *
        (jTheta 1 aa Qz hQz * jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q *
          jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q * inner) =
        -(JQ * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
          zC sz * qPow az * J3Q ^ 3 * jTheta sz (2 * aa - az) (3 * Qz) h3Q) *
          (jTheta 1 aa (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
            jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (2 * Qz - aa + az) (3 * Qz) h3Q +
           qPow (-aa) * jTheta 1 aa (3 * Qz) h3Q * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q *
            jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q * jTheta sz (Qz - aa + az) (3 * Qz) h3Q) := by
      calc (J3Q ^ 3 * jTheta 1 (2 * aa) (3 * Qz) h3Q *
            jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q) *
            (jTheta 1 aa Qz hQz * jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q *
              jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q * inner)
          = (J3Q ^ 3 * jTheta 1 aa Qz hQz) *
              (jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
                jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q *
                jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q *
                (jTheta 1 (2 * aa) (3 * Qz) h3Q * inner)) := by ring
        _ = (JQ * jTheta 1 aa (3 * Qz) h3Q * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q *
              jTheta 1 (Qz - aa) (3 * Qz) h3Q) *
            (-(zC sz * qPow az * J3Q ^ 3 * jTheta sz (2 * aa - az) (3 * Qz) h3Q) *
              (jTheta 1 (Qz - aa) (3 * Qz) h3Q * jTheta sz (Qz - 3 * aa + az) (3 * Qz) h3Q *
                jTheta sz (2 * Qz - aa + az) (3 * Qz) h3Q +
               qPow (-aa) * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q *
                jTheta sz (2 * Qz - 3 * aa + az) (3 * Qz) h3Q *
                jTheta sz (Qz - aa + az) (3 * Qz) h3Q)) := by rw [hsp_a, hstepB]
        _ = _ := by ring
    have hL2 : (J3Q ^ 3 * jTheta 1 (2 * aa) (3 * Qz) h3Q *
        jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q) *
        (qPow aa * JQ * J3Q ^ 3 * jTheta sz (az - 2 * aa) Qz hQz) =
        -(JQ * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
          zC sz * qPow az * J3Q ^ 3 * jTheta sz (2 * aa - az) (3 * Qz) h3Q) *
          (qPow (-aa) * JQ * jTheta 1 (2 * aa) (3 * Qz) h3Q *
            jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q * jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q) := by
      calc _ = qPow aa * JQ * J3Q ^ 3 * jTheta 1 (2 * aa) (3 * Qz) h3Q *
              jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
              (J3Q ^ 3 * jTheta sz (az - 2 * aa) Qz hQz) := by ring
        _ = qPow aa * JQ * J3Q ^ 3 * jTheta 1 (2 * aa) (3 * Qz) h3Q *
              jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
              (JQ * (-zC sz * qPow (az - 2 * aa)) * jTheta sz (2 * aa - az) (3 * Qz) h3Q *
                jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q *
                jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q) := by rw [hsp_z]
        _ = -(JQ * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
              zC sz * (qPow aa * qPow (az - 2 * aa)) * J3Q ^ 3 *
              jTheta sz (2 * aa - az) (3 * Qz) h3Q *
              JQ * jTheta 1 (2 * aa) (3 * Qz) h3Q *
              jTheta sz (Qz - 2 * aa + az) (3 * Qz) h3Q *
              jTheta sz (2 * Qz - 2 * aa + az) (3 * Qz) h3Q) := by ring
        _ = _ := by rw [hq_z]; ring
    linear_combination hL1 - hL2 -
      (JQ * jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q *
        zC sz * qPow az * J3Q ^ 3 * jTheta sz (2 * aa - az) (3 * Qz) h3Q) * hW
  have hJ3Q_ne : J3Q ≠ 0 := by
    have : J3Q = jTheta 1 (3 * Qz) (3 * (3 * Qz)) (by omega) := by
      simpa only [J3Q, Nat.cast_mul, Nat.cast_ofNat] using (jTheta_euler (k := 3 * Q) (by omega)).symm
    rw [this]; exact jTheta_ne_zero h1 (3 * Qz) (by omega) (fun ⟨_, k, hk⟩ ↦ by
      have : 3 * k = 1 := by nlinarith
      omega)
  have hfac_ne : J3Q ^ 3 * jTheta 1 (2 * aa) (3 * Qz) h3Q *
      jTheta 1 (2 * Qz - aa) (3 * Qz) h3Q * jTheta 1 (Qz - aa) (3 * Qz) h3Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hJ3Q_ne)
      (jTheta_ne_zero h1 (2 * aa) h3Q (fun ⟨_, hd⟩ ↦ hnd_2a hd)))
      (jTheta_ne_zero h1 (2 * Qz - aa) h3Q (fun ⟨_, hd⟩ ↦ hnd_2Qa hd)))
      (jTheta_ne_zero h1 (Qz - aa) h3Q (fun ⟨_, hd⟩ ↦ hnd_Qa hd))
  have hdiff := (mul_eq_zero.mp hfinal).resolve_left hfac_ne
  linear_combination hdiff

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
