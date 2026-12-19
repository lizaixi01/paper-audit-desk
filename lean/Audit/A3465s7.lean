import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s7

noncomputable def edgeCount {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V) : ℕ := by
  classical
  exact ((X.product Y).filter (fun p : V × V => G.Adj p.1 p.2)).card

noncomputable def edgeDensity {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V) : ℝ :=
  (edgeCount G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

def EpsilonRegular {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (U W : Finset V) (ε : ℝ) : Prop :=
  U.Nonempty ∧ W.Nonempty ∧
  ∀ X Y : Finset V, X ⊆ U → Y ⊆ W →
    ε * (U.card : ℝ) ≤ (X.card : ℝ) →
    ε * (W.card : ℝ) ≤ (Y.card : ℝ) →
    |edgeDensity G X Y - edgeDensity G U W| ≤ ε

noncomputable def vertexDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact ((Finset.univ : Finset V).filter (fun x => G.Adj v x)).card

def IsBipartition {V : Type} (G : SimpleGraph V)
    (U W : Finset V) : Prop :=
  (∀ x : V, x ∈ U → x ∈ W → False) ∧
  (∀ x : V, x ∈ U ∨ x ∈ W) ∧
  (∀ x y : V, G.Adj x y →
    (x ∈ U ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ U))

def HasPathOfLength {V : Type} (G : SimpleGraph V)
    (u w : V) (L : ℕ) : Prop :=
  ∃ f : Fin (L + 1) → V,
    Function.Injective f ∧
    f ⟨0, Nat.zero_lt_succ L⟩ = u ∧
    f ⟨L, Nat.lt_succ_self L⟩ = w ∧
    ∀ i : Fin L, G.Adj
      (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

noncomputable def claim_1 : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 →
    ∃ n0 : ℕ, ∀ (n : ℕ), n0 < n →
      ∀ ε : ℝ, 0 < ε → ε < β / 100 →
        ∀ (V : Type) [Fintype V] [DecidableEq V]
          (G : SimpleGraph V) (U W : Finset V),
            U.card = n →
            W.card = n →
            IsBipartition G U W →
            EpsilonRegular G U W ε →
            β ≤ edgeDensity G U W →
            ∀ ℓ : ℕ, 1 ≤ ℓ →
              (ℓ : ℝ) ≤ (n : ℝ) - 5 * ε * (n : ℝ) / β →
              ∀ u w : V,
                u ∈ U → w ∈ W →
                (4 * β * (n : ℝ)) / 5 ≤ (vertexDegree G u : ℝ) →
                (4 * β * (n : ℝ)) / 5 ≤ (vertexDegree G w : ℝ) →
                HasPathOfLength G u w (2 * ℓ + 1)

end Audit.A3465s7
