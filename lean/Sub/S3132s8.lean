import Mathlib
import Audit.A3132
import Audit.A3132s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3132s8

theorem solution : Audit.A3132.claim_8 ↔ Audit.A3132s8.claim_1 := by
  have hdelta : ∀ (n : ℕ) (g : Equiv.Perm (Fin n)),
      Audit.A3132s8.groupDelta n g = ((Audit.A3132.gDelta g : ℚ) : ℝ) := by
    intro n g
    by_cases h : g = 1 <;> simp [Audit.A3132s8.groupDelta, Audit.A3132.gDelta, h]
  have hsym : ∀ (n : ℕ) (p : Nat.Partition n),
      Audit.A3132s8.SymPart n p = Audit.A3132.symP n p := by
    intro n p
    rfl
  have hZ : ∀ n : ℕ,
      Audit.A3132s8.Z3sc n = ((Audit.A3132.Z_sc 3 n : ℚ) : ℝ) := by
    intro n
    simp only [Audit.A3132s8.Z3sc, Audit.A3132.Z_sc, hdelta, Fin.prod_univ_three]
    push_cast
    norm_num [Nat.factorial]
  have hR : ∀ n : ℕ,
      (1 / (6 * (Nat.factorial n : ℝ))) *
        (∑ p : Nat.Partition n, (Audit.A3132s8.SymPart n p : ℝ)) +
      (1 / (2 * (Nat.factorial n : ℝ))) *
        (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          Audit.A3132s8.groupDelta n (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹)) +
      (1 / (3 * (Nat.factorial n : ℝ))) *
        (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          Audit.A3132s8.groupDelta n (γ ^ 3 * σ ^ 3))
      = (((1 / (6 * (n.factorial : ℚ))) * (∑ p : Nat.Partition n, (Audit.A3132.symP n p : ℚ)) +
        (1 / (2 * (n.factorial : ℚ))) *
          (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
            Audit.A3132.gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹)) +
        (1 / (3 * (n.factorial : ℚ))) *
          (∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
            Audit.A3132.gDelta (γ ^ 3 * σ ^ 3)) : ℚ) : ℝ) := by
    intro n
    simp only [hsym, hdelta]
    push_cast
    ring
  apply forall_congr'
  intro n
  rw [hZ n, hR n, Rat.cast_inj]

end Sub.S3132s8
