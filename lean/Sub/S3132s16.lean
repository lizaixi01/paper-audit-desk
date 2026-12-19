import Mathlib
import Audit.A3132
import Audit.A3132s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3132s16

set_option maxHeartbeats 100000 in
theorem count_cast (n : ℕ) (p : Nat.Partition n) :
    (Audit.A3132.Zpow 2 n p : ℂ) = Audit.A3132s16.Z2 n p := by
  unfold Audit.A3132.Zpow Audit.A3132s16.Z2
  have hfilter :
      Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => Audit.A3132.permPartition (γ ^ 2) = p) =
        Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => Audit.A3132s16.cycleMultiset n (γ ^ 2) = p.parts) := by
    apply Finset.filter_congr
    intro γ _
    constructor
    · intro h
      exact congrArg Nat.Partition.parts h
    · intro h
      exact Nat.Partition.ext h
  rw [hfilter]

set_option maxHeartbeats 100000 in
theorem left_cast (n : ℕ) :
    ((∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
      Audit.A3132.gDelta (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹) : ℚ) : ℂ) = Audit.A3132s16.S321 n := by
  unfold Audit.A3132s16.S321
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro σ _
  unfold Audit.A3132.gDelta Audit.A3132s16.gdelta
  by_cases h : γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹ = 1
  · rw [if_pos h, if_pos h, Rat.cast_one]
  · rw [if_neg h, if_neg h, Rat.cast_zero]

set_option maxHeartbeats 100000 in
theorem right_cast (n : ℕ) :
    (((1 / (n.factorial : ℚ)) * ∑ p : Nat.Partition n,
      (Audit.A3132.Zpow 2 n p : ℚ) * (Audit.A3132.symP n p : ℚ) : ℚ) : ℂ) =
      (1 / (n.factorial : ℂ)) * ∑ p : Nat.Partition n, Audit.A3132s16.Z2 n p * (Audit.A3132s16.SymP n p : ℂ) := by
  rw [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, count_cast]
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3132.claim_16 ↔ Audit.A3132s16.claim_1 := by
  unfold Audit.A3132.claim_16 Audit.A3132s16.claim_1
  constructor
  · intro h n
    rw [← left_cast, ← right_cast, h n]
  · intro h n
    apply Rat.cast_injective (α := ℂ)
    rw [left_cast, right_cast]
    exact h n

end Sub.S3132s16
