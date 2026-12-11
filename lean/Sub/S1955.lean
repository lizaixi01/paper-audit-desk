import Mathlib
import Audit.A1636

set_option autoImplicit false

namespace Sub.S1955

theorem solution : Audit.A1636.claim_7 := by
  intro p α hp
  have hp2 : 2 ≤ p := hp.two_le
  have hfac : (p ^ α).factorization = Finsupp.single p α := hp.factorization_pow
  have hv0 : α = 0 → Audit.A1636.vFun (p ^ α) = 0 := by
    intro h
    subst h
    simp [Audit.A1636.vFun]
  have hv1 : α = 1 → Audit.A1636.vFun (p ^ α) = p := by
    intro h
    subst h
    unfold Audit.A1636.vFun
    rw [hfac, Finsupp.support_single p (by norm_num : (1 : ℕ) ≠ 0)]
    simp
  have hvgt : 1 < α → Audit.A1636.vFun (p ^ α) = p + α := by
    intro hgt
    have hne : α ≠ 0 := by omega
    unfold Audit.A1636.vFun
    rw [hfac, Finsupp.support_single p hne]
    simp [hgt]
  have hpow : ∀ k : ℕ, 2 ≤ k → p + k ≤ p ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
      rw [pow_two]
      omega
    | succ k hk ih =>
      rw [pow_succ]
      have hge : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp2
      have hpos : 0 < p ^ k := pow_pos (by omega) k
      omega
  constructor
  · intro hα
    rcases hα with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [hv0 rfl]
        simp
      · simp only [pow_zero, add_zero]
        omega
    · refine ⟨?_, ?_⟩
      · rw [hv1 rfl]
        simp
      · simp only [pow_one]
        omega
  · intro hgt
    exact ⟨hvgt hgt, hpow α (by omega)⟩

end Sub.S1955
