import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s11

def ip {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) : ℝ :=
  Finset.sum Finset.univ fun k => v i k * v j k

def adjE {d N : ℕ} (alpha : ℝ) (v : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) : Prop :=
  i ≠ j ∧ ip v i j = -alpha

noncomputable def cxSet {d N : ℕ} (alpha : ℝ) (v : Fin N → EuclideanSpace ℝ (Fin d)) (X A : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun w => w ∉ X ∧ (∀ a ∈ A, adjE alpha v w a) ∧ ∀ a ∈ X \ A, ¬ adjE alpha v w a

noncomputable def degreeIn {d N : ℕ} (alpha : ℝ) (v : Fin N → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin N)) (w : Fin N) : ℕ := by
  classical
  exact (S.filter fun u => adjE alpha v w u).card

def claim_1 : Prop :=
  ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
    ∃ M1 M2 : ℕ, 0 < M1 ∧ 0 < M2 ∧
      ∀ (d N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖v i‖ = 1) →
        (∀ i j, i ≠ j → ip v i j = alpha ∨ ip v i j = -alpha) →
        ∀ X : Finset (Fin N),
          (∀ i ∈ X, ∀ j ∈ X, ¬ adjE alpha v i j) →
          M1 ≤ X.card →
          (∀ w ∈ cxSet alpha v X Finset.empty, degreeIn alpha v (cxSet alpha v X Finset.empty) w ≤ Nat.ceil (((1 - alpha) / (2 * alpha)) ^ 2)) ∧
          (∀ Y : Finset (Fin N), Y ⊆ X → Y.Nonempty → Y ≠ X → (cxSet alpha v X Y).card ≤ M2)

end Audit.A3522s11
