import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s7

structure BHG (α : Type*) where
  V : Set α
  E : Set (Set α)
  B : Set (Set α × Set α)

def bhgFrame {α : Type*} (M : BHG α) : Set (Set α) :=
  {K ∈ M.E | K.ncard = 2}

def subBHG {α : Type*} (M : BHG α) (L : Set α) : BHG α where
  V := L
  E := {K ∈ M.E | K ⊆ L}
  B := {p ∈ M.B | p.1 ⊆ L ∧ p.2 ⊆ L}

def rBHG {α : Type*} (M : BHG α) (L X : Set α) : BHG α where
  V := M.V
  E := M.E ∪ (subBHG M L).E ∪
    {K | ∃ K₁ ∈ M.E, ∃ K₂ ∈ (subBHG M L).E, X ⊆ K₁ ∧ X ⊆ K₂ ∧ K = K₁ ∪ K₂}
  B := M.B ∪ (subBHG M L).B ∪
    {p | ∃ K₁ ∈ M.E, ∃ K₂ ∈ (subBHG M L).E, X ⊆ K₁ ∧ X ⊆ K₂ ∧ p = (K₁, K₂)}

def IsReflectionComplex {α : Type*} (M : BHG α) : Prop :=
  ∃ (n : ℕ) (seq : ℕ → BHG α) (picks : ℕ → Set α × Set α),
    (∃ (a b : α), a ≠ b ∧ seq 0 = ⟨{a, b}, {{a, b}}, ∅⟩) ∧
    (∀ i < n, let (L, X) := picks i;
      L ∈ (seq i).E ∧ X ⊆ L ∧ seq (i + 1) = rBHG (seq i) L X) ∧
    seq n = M

def tau1 {α : Type*} (M : BHG α) : Set α → Set α := id
def tau2 {α : Type*} (L : Set α) : Set α → Set α := id

def claim_1 : Prop :=
  ∀ {α : Type*} (M : BHG α) (hM : IsReflectionComplex M)
    (L X : Set α) (hL : L ∈ M.E) (hX : X ⊆ L),
    let N := subBHG M L
    bhgFrame (rBHG M L X) = tau1 M '' bhgFrame M ∪ tau2 L '' bhgFrame N

end Audit.A3076s7
