import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s5

def HamPath {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, Function.Bijective f ∧
    ∀ i : Fin n, ∀ h : i.val + 1 < n, G.Adj (f i) (f ⟨i.val + 1, h⟩)

def HamCycle {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, Function.Bijective f ∧
    (∀ i : Fin n, ∀ h : i.val + 1 < n, G.Adj (f i) (f ⟨i.val + 1, h⟩)) ∧
    (∀ h : 0 < n, G.Adj (f ⟨n - 1, by omega⟩) (f ⟨0, h⟩))

noncomputable def edgeCount {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  Nat.card {p : Fin n × Fin n // p.1.val < p.2.val ∧ G.Adj p.1 p.2}

def IsKnm1PlusK1 {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n, ∀ a b : Fin n, G.Adj a b ↔ (a ≠ b ∧ a ≠ v ∧ b ≠ v)

def IsKnm1PlusE {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ ∀ x y : Fin n,
    G.Adj x y ↔ ((x ≠ y ∧ x ≠ a ∧ y ≠ a) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))

def claim_1 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)),
    Nat.choose (n - 1) 2 ≤ edgeCount G →
    (HamPath G ∨ IsKnm1PlusK1 G) ∧
    (Nat.choose (n - 1) 2 < edgeCount G → HamCycle G ∨ IsKnm1PlusE G)

end Audit.A2765s5
