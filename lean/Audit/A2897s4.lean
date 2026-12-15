import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s4

def IsMatchingSet {V : Type} [DecidableEq V] (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (Sym2.toFinset e) (Sym2.toFinset f)

def arcAux {V : Type} [DecidableEq V] {k : ℕ}
    (G : Fin k → SimpleGraph V) (M : Finset (Sym2 V)) (φ : ↥M → Fin k)
    (x y : V) : Prop :=
  ∃ z : V, ∃ h : s(x, z) ∈ M, y ≠ z ∧
    (s(x, y) : Sym2 V) ∈ (G (φ ⟨s(x, z), h⟩)).edgeSet

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Fin (n / 2) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hn : 2 ≤ n) (hne : Even n) (hV : Fintype.card V = n)
    (hdeg : ∀ i, n / 2 ≤ (G i).minDegree)
    (hno : ¬ ∃ (M : Finset (Sym2 V)) (φ : ↥M → Fin (n / 2)),
      IsMatchingSet M ∧ M.card = n / 2 ∧ Function.Injective φ ∧
      ∀ e : ↥M, (e : Sym2 V) ∈ (G (φ e)).edgeSet),
    ∀ (M : Finset (Sym2 V)) (φ : ↥M → Fin (n / 2)),
      IsMatchingSet M → Function.Injective φ →
      (∀ e : ↥M, (e : Sym2 V) ∈ (G (φ e)).edgeSet) →
      M.card = n / 2 - 1 →
      ∀ x : V, (∀ e ∈ M, x ∉ e) →
      Set.ncard {y : V | arcAux G M φ y x} ≤ n / 2 - 1 - 1

end Audit.A2897s4
