import Mathlib
import Audit.A2925
import Audit.A2925s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2925s8

theorem solution : Audit.A2925.claim_8 ↔ Audit.A2925s8.claim_1 := by
  constructor
  · intro h c hc p q r ht hcol
    have hnone : ¬ Audit.A2925.eapAP c := by
      rintro ⟨x, u, hu, he⟩
      exact hc x u hu he
    have red (a b d : EuclideanSpace ℝ (Fin 2))
        (hab : dist a b = 1) (had : dist a d = 1) (hbd : dist b d = 1)
        (ha : c a = true) (hb : c b = false) (hd : c d = false) :
        c ((1 / 3 : ℝ) • (a + b + d)) = false := by
      have hne := ne_of_ne_of_eq (Bool.ne_false_iff.mpr ha) hb.symm
      exact (h c hnone a b d hab had hbd (hb.trans hd.symm) hne).trans hb
    unfold Audit.A2925s8.UnitEquilateralTri at ht
    simp only [← dist_eq_norm] at ht
    obtain ⟨hpq, hpr, hqr⟩ := ht
    unfold Audit.A2925s8.triCentroid
    rcases hcol with ⟨hp, hq, hr⟩ | ⟨hq, hp, hr⟩ | ⟨hr, hp, hq⟩
    · exact red p q r hpq hpr hqr hp hq hr
    · rw [add_comm p q]
      exact red q p r ((dist_comm q p).trans hpq) hqr hpr hq hp hr
    · rw [add_comm (p + q) r, ← add_assoc]
      exact red r p q ((dist_comm r p).trans hpr) ((dist_comm r q).trans hqr) hpq hr hp hq
  · intro h c hc p q r hpq hpr hqr he hn
    let d := fun x => c x ^^ c q
    have hd : Audit.A2925s8.NoMonoEll3 d := by
      intro x u hu heq
      exact hc ⟨x, u, hu, Bool.xor_left_inj.mp heq.1, Bool.xor_left_inj.mp heq.2⟩
    have ht : Audit.A2925s8.UnitEquilateralTri p q r := by
      simp only [dist_eq_norm] at hpq hpr hqr
      exact ⟨hpq, hpr, hqr⟩
    have hq : d q = false := Bool.xor_self (c q)
    have hr : d r = false := (congrArg (fun b => b ^^ c q) he.symm).trans hq
    have hcol : Audit.A2925s8.RedBlueBlueColoring d p q r :=
      Or.inl ⟨Bool.xor_iff_ne.mpr hn, hq, hr⟩
    exact Bool.xor_left_inj.mp ((h d hd p q r ht hcol).trans hq.symm)

end Sub.S2925s8
