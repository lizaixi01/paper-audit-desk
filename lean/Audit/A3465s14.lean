import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s14

def HasNonEdge {α : Type} (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v

def IsThreeComponentGraph {α : Type} (G : SimpleGraph α)
    (V1 V2 V3 : Finset α) : Prop :=
  V1.Nonempty ∧ V2.Nonempty ∧ V3.Nonempty ∧
  (∀ x, x ∈ V1 → x ∈ V2 → False) ∧
  (∀ x, x ∈ V1 → x ∈ V3 → False) ∧
  (∀ x, x ∈ V2 → x ∈ V3 → False) ∧
  (∀ x : α, x ∈ V1 ∨ x ∈ V2 ∨ x ∈ V3) ∧
  (∀ x ∈ V1, ∀ y ∈ V2, ¬ G.Adj x y) ∧
  (∀ x ∈ V1, ∀ y ∈ V3, ¬ G.Adj x y) ∧
  (∀ x ∈ V2, ∀ y ∈ V3, ¬ G.Adj x y) ∧
  (∀ x ∈ V1, ∀ y ∈ V1, G.Reachable x y) ∧
  (∀ x ∈ V2, ∀ y ∈ V2, G.Reachable x y) ∧
  (∀ x ∈ V3, ∀ y ∈ V3, G.Reachable x y)

def ContainsBook {α : Type} (H : SimpleGraph α) (n : ℕ) : Prop :=
  ∃ x y : α, x ≠ y ∧ H.Adj x y ∧
    ∃ S : Finset α, S.card = n ∧ x ∉ S ∧ y ∉ S ∧
      ∀ z ∈ S, H.Adj x z ∧ H.Adj y z

def claim_1 : Prop :=
  ∀ (α : Type) (G : SimpleGraph α) (V1 V2 V3 : Finset α) (n : ℕ),
    IsThreeComponentGraph G V1 V2 V3 →
      ((V1.card ≥ n ∨ V2.card ≥ n ∨ V3.card ≥ n) →
        ContainsBook (Gᶜ) n) ∧
      (((HasNonEdge G V1 ∧ V2.card + V3.card ≥ n) ∨
        (HasNonEdge G V2 ∧ V1.card + V3.card ≥ n) ∨
        (HasNonEdge G V3 ∧ V1.card + V2.card ≥ n)) →
        ContainsBook (Gᶜ) n)

end Audit.A3465s14
