import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s15

structure Coloration (V : Type*) where
  red : V → V → Prop
  blue : V → V → Prop
  red_irreflexive : ∀ v, ¬ red v v
  blue_irreflexive : ∀ v, ¬ blue v v
  red_symmetric : ∀ v w, red v w → red w v
  blue_symmetric : ∀ v w, blue v w → blue w v
  red_blue_disjoint : ∀ v w, ¬ (red v w ∧ blue v w)
  complete : ∀ v w, v ≠ w → red v w ∨ blue v w

inductive AdjPath {V : Type*} (adj : V → V → Prop) : V → V → Prop where
  | refl (v : V) : AdjPath adj v v
  | tail {v w x : V} : adj v w → AdjPath adj w x → AdjPath adj v x

def ConnectedOn {V : Type*} (adj : V → V → Prop) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, AdjPath adj x y

def TwoConnectedOn {V : Type*} (adj : V → V → Prop) (S : Set V) : Prop :=
  ∀ v ∈ S, ConnectedOn adj (S \ {v})

noncomputable def SetCard {V : Type*} (S : Set V) : Nat :=
  Nat.card S

noncomputable def DegreeOn {V : Type*} (adj : V → V → Prop) (S : Set V) (v : V) : Nat :=
  Nat.card {x // x ∈ S ∧ x ≠ v ∧ adj v x}

def BipartiteOn {V : Type*} (adj : V → V → Prop) (S : Set V) : Prop :=
  ∃ color : V → Bool,
    ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → adj x y → color x ≠ color y

def IsTwoComponentPartition {V : Type*}
    (c : Coloration V) (u : V) (V₁ V₂ : Set V) : Prop :=
  u ∉ V₁ ∧
  u ∉ V₂ ∧
  V₁ ∩ V₂ = ∅ ∧
  (∀ x, x = u ∨ x ∈ V₁ ∨ x ∈ V₂) ∧
  ConnectedOn c.blue V₁ ∧
  ConnectedOn c.blue V₂ ∧
  (∀ x ∈ V₁, ∀ y ∈ V₂, ¬ c.blue x y)

noncomputable def claim_1 : Prop :=
  ∀ (n m : Nat),
    1000 ≤ n →
    n + 2 ≤ m →
    2 * m ≤ 3 * n + 1 →
    ∀ (c : Coloration (Fin (3 * n))) (u : Fin (3 * n))
      (V₁ V₂ : Set (Fin (3 * n))),
      IsTwoComponentPartition c u V₁ V₂ →
      n ≤ SetCard V₁ →
      SetCard V₁ ≤ m - 1 →
      3 * n - m ≤ SetCard V₂ →
      SetCard V₂ ≤ 2 * n - 1 →
      ¬ BipartiteOn (fun x y => x ∈ V₂ ∧ y ∈ V₂ ∧ c.blue x y) V₂ →
      TwoConnectedOn (fun x y => x ∈ V₂ ∧ y ∈ V₂ ∧ c.blue x y) V₂ →
      (∀ v ∈ V₂,
        n - 1 ≤ DegreeOn (fun x y => x ∈ V₂ ∧ y ∈ V₂ ∧ c.blue x y) V₂ v) →
      ∃ f : Nat → Fin (3 * n),
        (∀ i < m, f i ∈ V₂) ∧
        (∀ i < m, ∀ j < m, i ≠ j → f i ≠ f j) ∧
        (∀ i, i + 1 < m → c.blue (f i) (f (i + 1))) ∧
        c.blue (f (m - 1)) (f 0)

end Audit.A3465s15
