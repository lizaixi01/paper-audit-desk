import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s4

noncomputable def numCliques {V : Type} [Fintype V] [DecidableEq V] (s : ℕ) (G : SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard s).filter (fun t => ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b)).card

noncomputable def muGraph {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ := by
  classical
  exact sSup {y : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ y = (∑ i, x i * (∑ j, (if G.Adj i j then (1 : ℝ) else 0) * x j)) / (∑ i, x i * x i)}

def IsTuranGraph (n r : ℕ) (T : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin r,
    (∀ a b, T.Adj a b ↔ f a ≠ f b) ∧
    ∀ i j,
      (Finset.univ.filter (fun v => f v = i)).card ≤ (Finset.univ.filter (fun v => f v = j)).card + 1 ∧
      (Finset.univ.filter (fun v => f v = j)).card ≤ (Finset.univ.filter (fun v => f v = i)).card + 1

def claim_1 : Prop :=
  ∀ (n r : ℕ) (G T : SimpleGraph (Fin n)),
    IsTuranGraph n r T →
    G ≠ T →
    (∀ s : Set (Fin n), s.ncard = r + 1 → ¬ G.IsClique s) →
    ∃ x : ℝ,
      x ^ r = ∑ s ∈ Finset.Icc 2 r, ((s - 1 : ℕ) : ℝ) * (numCliques s T : ℝ) * x ^ (r - s) ∧
      (∀ y : ℝ, y ^ r = ∑ s ∈ Finset.Icc 2 r, ((s - 1 : ℕ) : ℝ) * (numCliques s T : ℝ) * y ^ (r - s) → y ≤ x) ∧
      muGraph G < x ∧
      x = muGraph T

end Audit.A3835s4
