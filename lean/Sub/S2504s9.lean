import Mathlib
import Audit.A2504
import Audit.A2504s9

set_option autoImplicit false

namespace Sub.S2504s9

theorem solution : Audit.A2504.claim_9 ↔ Audit.A2504s9.claim_1 := by
  haveI : Fact (1 < 4) := ⟨by decide⟩
  have hright : ¬ Audit.A2504s9.claim_1 := by
    intro h
    have h1 := (h 3 1 (by decide) (by decide) (by norm_num) (by norm_num)).1
    have hp : ∃ p : Polynomial (ZMod 4), Audit.A2504s9.CongR 3 0 (p * (1 + 2 * 1)) ∧ Audit.A2504s9.CongR 1 0 0 := by
      refine ⟨0, ?_, ?_⟩
      · unfold Audit.A2504s9.CongR
        simp only [zero_mul, sub_zero]
        exact dvd_zero _
      · unfold Audit.A2504s9.CongR
        simp only [sub_zero]
        exact dvd_zero _
    have h2 := h1 1 1 (Polynomial.X ^ 3 - 1) 0 0 (dvd_refl _) (one_dvd _) Polynomial.natDegree_one Polynomial.natDegree_one (mul_one _) 0 0 hp
    obtain ⟨a, b, ha, hb, hcong, _⟩ := h2
    have ha2 : a.natDegree = 2 := ha
    unfold Audit.A2504s9.CongR at hcong
    have hsum : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 4)) ∣ a * (1 + 2 * 1) + Audit.A2504s9.liftF2 b * (2 * (Polynomial.X ^ 3 - 1) * 1) := by
      rw [zero_sub] at hcong
      exact dvd_neg.mp hcong
    have hterm : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 4)) ∣ Audit.A2504s9.liftF2 b * (2 * (Polynomial.X ^ 3 - 1) * 1) :=
      ⟨Audit.A2504s9.liftF2 b * 2, by ring⟩
    have hdvd : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 4)) ∣ (3 : Polynomial (ZMod 4)) * a := by
      have hsub := dvd_sub hsum hterm
      have heq : a * (1 + 2 * 1) + Audit.A2504s9.liftF2 b * (2 * (Polynomial.X ^ 3 - 1) * 1) - Audit.A2504s9.liftF2 b * (2 * (Polynomial.X ^ 3 - 1) * 1) = (3 : Polynomial (ZMod 4)) * a := by ring
      rwa [heq] at hsub
    obtain ⟨q, hq⟩ := hdvd
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0] at ha2
      simp at ha2
    have h3eq : (3 : Polynomial (ZMod 4)) = Polynomial.C 3 := rfl
    have hcalc : Polynomial.C (3 : ZMod 4) * ((3 : Polynomial (ZMod 4)) * a) = a := by
      rw [h3eq, ← mul_assoc, ← map_mul, show (3 : ZMod 4) * 3 = 1 by decide, map_one, one_mul]
    have h3a_ne : (3 : Polynomial (ZMod 4)) * a ≠ 0 := by
      intro h0
      apply ha_ne
      rw [h0, mul_zero] at hcalc
      exact hcalc.symm
    have hq_ne : q ≠ 0 := by
      intro h0
      apply h3a_ne
      rw [hq, h0, mul_zero]
    have hmon : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 4)).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hDdeg : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 4)).natDegree = 3 := by
      apply Polynomial.natDegree_eq_of_degree_eq_some
      rw [show ((Polynomial.X : Polynomial (ZMod 4)) ^ 3 - 1) = Polynomial.X ^ 3 - Polynomial.C 1 by rfl]
      exact Polynomial.degree_X_pow_sub_C (by omega) (1 : ZMod 4)
    have hle : ((3 : Polynomial (ZMod 4)) * a).natDegree ≤ 2 := by
      rw [h3eq]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq ha2)
    have hprod : ((3 : Polynomial (ZMod 4)) * a).natDegree = 3 + q.natDegree := by
      rw [hq, hmon.natDegree_mul' hq_ne, hDdeg]
    omega
  exact iff_of_false Audit.A2504.refute_claim_9 hright

end Sub.S2504s9
