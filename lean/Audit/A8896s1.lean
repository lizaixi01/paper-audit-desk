import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8896s1

def claim_1 : Prop :=
  ∀ (State Action : Type) [Fintype State] [Nonempty State] [Fintype Action]
    (α : ℝ) (t : ℕ) (π πtilde : State → Action → ℝ)
    (Aπ : State → Action → ℝ) (dπ dπtilde : State → ℝ),
    0 ≤ α → α ≤ 1 →
    (∀ s, (∀ a, 0 ≤ π s a) ∧ (∑ a ∈ Finset.univ, π s a = 1)) →
    (∀ s, (∀ a, 0 ≤ πtilde s a) ∧ (∑ a ∈ Finset.univ, πtilde s a = 1)) →
    (∀ s, (1 / 2 : ℝ) * (∑ a ∈ Finset.univ, |π s a - πtilde s a|) ≤ α) →
    (∀ s, (∑ a ∈ Finset.univ, π s a * Aπ s a) = 0) →
    (∀ s, 0 ≤ dπ s ∧ 0 ≤ dπtilde s) →
    (∑ s ∈ Finset.univ, dπ s = 1) →
    (∑ s ∈ Finset.univ, dπtilde s = 1) →
    ((1 / 2 : ℝ) * (∑ s ∈ Finset.univ, |dπ s - dπtilde s|) ≤
      1 - (1 - α) ^ t) →
    let meanadv : State → ℝ := fun s =>
      ∑ a ∈ Finset.univ, πtilde s a * Aπ s a
    let maxMean : ℝ := sSup (Set.range meanadv)
    let maxAdv : ℝ := sSup (Set.range (fun p : State × Action => |Aπ p.1 p.2|))
    |(∑ s ∈ Finset.univ, dπtilde s * meanadv s) -
      (∑ s ∈ Finset.univ, dπ s * meanadv s)| ≤ 2 * α * maxMean ∧
    2 * α * maxMean ≤ 4 * α * (1 - (1 - α) ^ t) * maxAdv

end Audit.A8896s1
