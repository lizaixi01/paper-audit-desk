import Mathlib

set_option autoImplicit false

namespace Audit.A1727s1

open Classical in
noncomputable def lagrangian (n : ℕ) (G : SimpleGraph (Fin n)) (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then z i * z j else 0
def inSimplex (n : ℕ) (z : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ z i) ∧ ∑ i : Fin n, z i = 1
def supportOf (n : ℕ) (z : Fin n → ℝ) : Set (Fin n) :=
  {i | z i ≠ 0}
def isCliqueNumber (n : ℕ) (G : SimpleGraph (Fin n)) (ω : ℕ) : Prop :=
  (∃ s : Finset (Fin n), s.card = ω ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) ∧
    ∀ s : Finset (Fin n), (∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) → s.card ≤ ω
def isCompleteMultipartiteOn (n : ℕ) (G : SimpleGraph (Fin n)) (ω : ℕ) (S : Set (Fin n)) : Prop :=
  ∃ f : ↥S → Fin ω, Function.Surjective f ∧
    ∀ u : ↥S, ∀ v : ↥S, (G.induce S).Adj u v ↔ f u ≠ f v
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ω : ℕ), isCliqueNumber n G ω →
    ∀ z : Fin n → ℝ, inSimplex n z →
      (lagrangian n G z = 1 - 1 / (ω : ℝ) ↔
        isCompleteMultipartiteOn n G ω (supportOf n z))

end Audit.A1727s1
