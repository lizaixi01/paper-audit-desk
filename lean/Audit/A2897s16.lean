import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s16

open Classical

def isMatching {V : Type} (M : SimpleGraph V) : Prop :=
  ∀ v : V, ∀ u w : V, M.Adj v u → M.Adj v w → u = w

def inM {V : Type} (M : SimpleGraph V) (v : V) : Prop :=
  ∃ w : V, M.Adj v w

def isMatchingPartialTransversal {V : Type} [Fintype V] (n : ℕ)
    (G : ℕ → SimpleGraph V) (M : SimpleGraph V) (φ : Sym2 V → ℕ) : Prop :=
  isMatching M ∧
  (∀ e ∈ M.edgeFinset, 1 ≤ φ e ∧ φ e ≤ n / 2) ∧
  (∀ e ∈ M.edgeFinset, e ∈ (G (φ e)).edgeSet) ∧
  Set.InjOn φ M.edgeFinset

noncomputable def inNeighbors {V : Type} [Fintype V]
    (G : ℕ → SimpleGraph V) (M : SimpleGraph V) (φ : Sym2 V → ℕ) (x : V) : Finset V :=
  Finset.univ.filter (fun u => ∃ w : V, w ≠ x ∧ M.Adj u w ∧ (G (φ s(u, w))).Adj u x)

noncomputable def inDeg {V : Type} [Fintype V]
    (G : ℕ → SimpleGraph V) (M : SimpleGraph V) (φ : Sym2 V → ℕ) (x : V) : ℕ :=
  (inNeighbors G M φ x).card

noncomputable def swapGraph {V : Type} [Fintype V]
    (M : SimpleGraph V) (x y z_tilde : V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (↑(insert s(y, z_tilde) (M.edgeFinset.erase s(x, y))) : Set (Sym2 V))

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (n : ℕ) (G : ℕ → SimpleGraph V),
    Even n → n ≥ 2 → Fintype.card V = n →
    (∀ i : ℕ, 1 ≤ i → i ≤ n / 2 → ∀ v : V, (G i).degree v ≥ n / 2) →
    let l := n / 2 - 1
    ∀ (M : SimpleGraph V) (φ : Sym2 V → ℕ),
      isMatchingPartialTransversal n G M φ →
      M.edgeFinset.card = l →
      (∀ e ∈ M.edgeFinset, φ e ≠ 1) →
      ∀ (x y z z' : V),
        M.Adj x y → φ s(x, y) = 2 →
        z ≠ z' → (∀ v : V, ¬ inM M v ↔ (v = z ∨ v = z')) →
        inDeg G M φ x ≥ l + 1 →
        ∀ (i : ℕ) (z_tilde : V),
          (i = 1 ∨ i = 2) → (z_tilde = z ∨ z_tilde = z') →
          (G i).Adj y z_tilde →
          let M' := swapGraph M x y z_tilde
          let φ' : Sym2 V → ℕ := fun e => if e = s(y, z_tilde) then i else φ e
          isMatchingPartialTransversal n G M' φ' ∧
          M'.edgeFinset.card = l ∧
          ¬ inM M' x ∧
          inDeg G M' φ' x ≥ l + 1

end Audit.A2897s16
