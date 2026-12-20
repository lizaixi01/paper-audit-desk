import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8808s4

def claim_1 : Prop :=
  ∃ L₀ : ℝ, ∀ (X : Type) [Fintype X] [DecidableEq X]
    (ℓ : ℕ) (H : Finset (Finset X))
    (hbounded : ∀ S ∈ H, S.card ≤ ℓ)
    (L : ℝ) (hL : L₀ < L) (p : ℝ) (hp : 0 < p) (w : ℕ)
    (hw : (w : ℝ) = L * p * (Fintype.card X : ℝ))
    (hws : w ≤ Fintype.card X)
    (T : Finset X → Finset X → Finset X)
    (hT : ∀ S ∈ H, ∀ W : Finset X, W.card = w →
      (∃ S' ∈ H, S' ⊆ W ∪ S ∧ T S W = S' \ W) ∧
      ∀ S' ∈ H, S' ⊆ W ∪ S → (T S W).card ≤ (S' \ W).card),
    (∑ W ∈ (Finset.univ.filter (fun W : Finset X => W.card = w)),
      ∑ U ∈ ((H.filter (fun S => 9 * ℓ ≤ 10 * (T S W).card)).image (fun S => T S W)),
        p ^ U.card) /
      ( ((Finset.univ.filter (fun W : Finset X => W.card = w)).card : ℝ)) <
        Real.rpow L (-((4 : ℝ) / 5 * (ℓ : ℝ)))

end Audit.A8808s4
