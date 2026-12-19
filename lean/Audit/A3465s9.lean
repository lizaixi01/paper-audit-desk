import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s9

def IsCycleLength_1 {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  3 ≤ m ∧ ∃ f : ZMod m → V,
    Function.Injective f ∧
    ∀ i : ZMod m, G.Adj (f i) (f (i + 1))

def IsBipartite_1 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ color : V → Bool, ∀ x y : V, G.Adj x y → color x ≠ color y

noncomputable def edgeCount_1 {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

noncomputable def countInSubgraphs_1 {n : ℕ}
    (G' G'' : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {p : Fin n × Fin n //
    p.1 < p.2 ∧ (G'.Adj p.1 p.2 ∨ G''.Adj p.1 p.2)}

def IsSubgraphOn_1 {n : ℕ}
    (G H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x y : Fin n, H.Adj x y → G.Adj x y ∧ x ∈ S ∧ y ∈ S

def claim_1 : Prop :=
  ∀ (δ α : ℝ),
    0 < δ →
    δ < ((10 : ℝ) ^ 15)⁻¹ →
    2 * δ < α →
    ∀ (n : ℕ),
      Real.exp ((δ ^ 16)⁻¹ / α) ≤ (n : ℝ) →
      ∀ G : SimpleGraph (Fin n),
        (¬ ∃ m : ℕ,
          α * (n : ℝ) < (m : ℝ) ∧
          m % 2 = 1 ∧
          IsCycleLength_1 G m) →
        ∃ (V' V'' : Finset (Fin n))
          (G' G'' : SimpleGraph (Fin n)),
          V' ∪ V'' = Finset.univ ∧
          V' ∩ V'' = ∅ ∧
          IsSubgraphOn_1 G G' V' ∧
          IsSubgraphOn_1 G G'' V'' ∧
          (V'.card = 0 ∨
            α * δ * (n : ℝ) / 2 ≤ (V'.card : ℝ)) ∧
          (V''.card = 0 ∨
            α * δ * (n : ℝ) / 2 ≤ (V''.card : ℝ)) ∧
          IsBipartite_1 G' ∧
          (edgeCount_1 G'' : ℝ) ≤
            α * (n : ℝ) * (V''.card : ℝ) / 2 ∧
          (edgeCount_1 G : ℝ) ≤
            (countInSubgraphs_1 G' G'' : ℝ) +
              δ * (n : ℝ) ^ 2

end Audit.A3465s9
