import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s1

def HasClique {V : Type} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ X : Finset V, X.card = s ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y

def HasIndependentSet {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ X : Finset V, X.card = t ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ G.Adj x y

def RamseyProperty (s t n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), HasClique G s ∨ HasIndependentSet G t

noncomputable def RamseyNumber (s t : ℕ) : ℕ :=
  sInf {n : ℕ | RamseyProperty s t n}

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, 2 ≤ T ∧
    ∀ t : ℕ, T ≤ t →
      c * (((t : ℝ) ^ 3) / (Real.log (t : ℝ)) ^ 4) ≤
        (RamseyNumber 4 t : ℝ)

end Audit.A2686s1
