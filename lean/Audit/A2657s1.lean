import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2657s1

def claim_1 : Prop :=
  letI := Classical.propDecidable
  ∀ (α β : Type) (P : Finset α) (L : Finset β)
    (I : Finset (α × β)) (C₀ : ℝ),
    1 ≤ C₀ →
    I ⊆ P.product L →
    (∀ (p : α) (l l' : β), l ≠ l' →
      ((P.filter (fun q => (q, l) ∈ I ∧ (q, l') ∈ I)).card : ℝ) ≤ C₀) →
    (∀ (p p' : α) (l : β), p ≠ p' →
      ((L.filter (fun m => (p, m) ∈ I ∧ (p', m) ∈ I)).card : ℝ) ≤ C₀) →
    (I.card : ℝ) ≤
        Real.sqrt C₀ * (P.card : ℝ) * Real.sqrt (L.card : ℝ) + (L.card : ℝ) ∧
      (I.card : ℝ) ≤
        Real.sqrt C₀ * (L.card : ℝ) * Real.sqrt (P.card : ℝ) + (P.card : ℝ)

end Audit.A2657s1
