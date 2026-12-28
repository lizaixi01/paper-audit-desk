import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s6

noncomputable def vecSupNorm {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin n => |u i|))

noncomputable def matSupNorm {n : ℕ} (C : Fin n → Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun p : Fin n × Fin n => |C p.1 p.2|))

noncomputable def totalMass {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, a i

noncomputable def rQty (n : ℕ) (η : ℝ) (a b : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) : ℝ :=
  max (vecSupNorm (fun i : Fin n => Real.log (a i)))
      (vecSupNorm (fun i : Fin n => Real.log (b i)))
  + max (Real.log (n : ℝ))
        ((1 / η) * matSupNorm C - Real.log (n : ℝ))

noncomputable def dualObjective (n : ℕ) (η τ : ℝ)
    (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) : ℝ :=
  η * (∑ i : Fin n, ∑ j : Fin n,
        Real.exp ((u i + v j - C i j) / η))
  + τ * (∑ i : Fin n, a i * Real.exp ((-u i) / τ))
  + τ * (∑ j : Fin n, b j * Real.exp ((-v j) / τ))

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (η τ : ℝ), 0 < η → 0 < τ →
  ∀ (a b : Fin n → ℝ),
    (∀ i : Fin n, 0 < a i) →
    (∀ j : Fin n, 0 < b j) →
    (0 < totalMass a) →
    (0 < totalMass b) →
  ∀ (C : Fin n → Fin n → ℝ),
    (∀ i j : Fin n, 0 ≤ C i j) →
  ∀ (uStar vStar : Fin n → ℝ),
    (∀ u v : Fin n → ℝ,
      dualObjective n η τ a b C uStar vStar ≤
        dualObjective n η τ a b C u v) →
    max (vecSupNorm uStar) (vecSupNorm vStar) ≤ τ * rQty n η a b C

end Audit.A2710s6
