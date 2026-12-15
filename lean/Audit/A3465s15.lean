import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s15

def claim_1 : Prop :=
  ∀ (n m : ℕ) (V : Type) [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]
    (u : V) (V₁ V₂ : Finset V),
    1000 ≤ n →
    n + 2 ≤ m →
    2 * m ≤ 3 * n + 1 →
    Fintype.card V = 3 * n →
    (∀ v : V, n ≤ B.degree v) →
    ¬ B.Colorable 2 →
    ¬ B.Connected →
    ¬ (B.induce (({u} : Finset V)ᶜ : Set V)).Connected →
    u ∉ V₁ →
    u ∉ V₂ →
    V₁.Nonempty →
    V₂.Nonempty →
    Disjoint V₁ V₂ →
    V₁ ∪ V₂ = (Finset.univ : Finset V).erase u →
    (B.induce (V₁ : Set V)).Connected →
    (B.induce (V₂ : Set V)).Connected →
    (∀ x ∈ V₁, ∀ y ∈ V₂, ¬ B.Adj x y) →
    V₁.card ≤ V₂.card →
    n ≤ V₁.card →
    V₁.card ≤ m - 1 →
    3 * n - m ≤ V₂.card →
    V₂.card ≤ 2 * n - 1 →
    (∀ w ∈ V₂, (B.induce ((V₂.erase w : Finset V) : Set V)).Connected) →
    ∃ f : ZMod m → V, Function.Injective f ∧ (∀ i : ZMod m, f i ∈ V₂) ∧
      ∀ i : ZMod m, B.Adj (f i) (f (i + 1))

end Audit.A3465s15
