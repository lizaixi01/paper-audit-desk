import Mathlib
import Audit.A1634

set_option autoImplicit false

namespace Sub.S2027

theorem solution : Audit.A1634.claim_5 := by
  intro p a k hp hodd ha hk hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hnot : ¬ p ∣ a := by
    intro hpa
    have hdvdI : (p : ℤ) ∣ (a : ℤ) - 1 := by
      have e : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by
        rw [Int.ofNat_sub (by omega)]
        simp
      rw [← e]
      exact_mod_cast hdvd
    have hpaI : (p : ℤ) ∣ (a : ℤ) := by exact_mod_cast hpa
    have h1I : (p : ℤ) ∣ (1 : ℤ) := by
      have h := dvd_sub hpaI hdvdI
      rwa [show (a : ℤ) - ((a : ℤ) - 1) = 1 by ring] at h
    have h1 : p ∣ 1 := by exact_mod_cast h1I
    have hp1 : p = 1 := Nat.dvd_one.mp h1
    have := hp.two_le
    omega
  have key := Nat.multiplicity_pow_sub_pow hodd (x := a) (y := 1) (n := k) ha hdvd hnot (by omega)
  simp only [one_pow] at key
  simp only [Nat.factorization_def _ hp]
  exact key

end Sub.S2027
