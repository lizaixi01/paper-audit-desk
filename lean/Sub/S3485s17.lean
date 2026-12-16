import Mathlib
import Audit.A3485
import Audit.A3485s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s17

theorem solution : Audit.A3485.claim_17 ↔ Audit.A3485s17.claim_1 := by
  constructor
  · intro h
    intro n δ d r hδ hd hr
    have hcop : Nat.Coprime r.natAbs d := by
      simpa [Nat.Coprime, Int.gcd] using hr
    have hg1 : ((Nat.gcd δ d : ℤ) ∣ r) → Nat.gcd δ d = 1 := by
      intro hg
      have h1 : Nat.gcd δ d ∣ r.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hg
      have h2 : Nat.gcd δ d ∣ Nat.gcd r.natAbs d :=
        Nat.dvd_gcd h1 (Nat.gcd_dvd_right δ d)
      have h3 : Nat.gcd r.natAbs d = 1 := hcop
      rw [h3] at h2
      exact Nat.dvd_one.mp h2
    by_cases hn : n = 0
    · subst hn
      have key : (∃ j : ℤ, (δ : ℤ) * j ≡ r [ZMOD (d : ℤ)]) ↔ ((Nat.gcd δ d : ℤ) ∣ r) := by
        constructor
        · rintro ⟨j, hj⟩
          have hdvd : ((d : ℤ) ∣ r - (δ : ℤ) * j) := Int.modEq_iff_dvd.mp hj
          have hgδ : ((Nat.gcd δ d : ℤ) ∣ (δ : ℤ)) := by
            exact_mod_cast Nat.gcd_dvd_left δ d
          have hgd : ((Nat.gcd δ d : ℤ) ∣ (d : ℤ)) := by
            exact_mod_cast Nat.gcd_dvd_right δ d
          have h1 : ((Nat.gcd δ d : ℤ) ∣ r - (δ : ℤ) * j) := dvd_trans hgd hdvd
          have h2 : ((Nat.gcd δ d : ℤ) ∣ (δ : ℤ) * j) := dvd_mul_of_dvd_left hgδ j
          have h3 := dvd_add h1 h2
          simpa using h3
        · intro hg
          obtain ⟨k, hk⟩ := hg
          refine ⟨(Nat.gcdA δ d) * k, ?_⟩
          rw [Int.modEq_iff_dvd]
          refine ⟨(Nat.gcdB δ d) * k, ?_⟩
          have hbez := Nat.gcd_eq_gcd_ab δ d
          rw [hk, hbez]
          ring
      exact key.trans ⟨fun hg => ⟨hg, hg1 hg⟩, fun hg => hg.1⟩
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      obtain ⟨h1, h2⟩ := h n d δ hn0 hd hδ r hcop
      exact h1.trans ⟨fun hg => ⟨hg, hg1 hg⟩, fun hg => hg.1⟩
  · intro h
    intro n d δ hn hd hδ r hcop
    have hr : Int.gcd r (d : ℤ) = 1 := by
      simpa [Nat.Coprime, Int.gcd] using hcop
    have hg1 : ((Nat.gcd δ d : ℤ) ∣ r) → Nat.gcd δ d = 1 := by
      intro hg
      have h1 : Nat.gcd δ d ∣ r.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hg
      have h2 : Nat.gcd δ d ∣ Nat.gcd r.natAbs d :=
        Nat.dvd_gcd h1 (Nat.gcd_dvd_right δ d)
      have h3 : Nat.gcd r.natAbs d = 1 := hcop
      rw [h3] at h2
      exact Nat.dvd_one.mp h2
    have hiff := h n δ d r hδ hd hr
    constructor
    · exact hiff.trans ⟨fun hg => hg.1, fun hg => ⟨hg, hg1 hg⟩⟩
    · constructor
      · intro hg
        exact hg1 hg
      · intro hg
        have hg' : Nat.gcd δ d = 1 := hg
        rw [hg']
        simp

end Sub.S3485s17
