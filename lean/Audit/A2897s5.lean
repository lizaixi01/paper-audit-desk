import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s5

def ArcD {V : Type*} {m : Nat} (G : Fin m → SimpleGraph V)
    (M : SimpleGraph V) (phi : Sym2 V → Fin m) (a b : V) : Prop :=
  ∃ z : V, M.Adj a z ∧ b ≠ z ∧ (G (phi (Sym2.mk a z))).Adj a b

noncomputable def IndegD {V : Type*} {m : Nat} (G : Fin m → SimpleGraph V)
    (M : SimpleGraph V) (phi : Sym2 V → Fin m) (x : V) : Nat :=
  Nat.card {u : V // ArcD G M phi u x}

def claim_1 : Prop :=
  ∀ (n : Nat), 2 ≤ n → Even n →
  ∀ (V : Type*), Nat.card V = n →
  ∀ (G : Fin (n / 2) → SimpleGraph V),
    (∀ (i : Fin (n / 2)) (v : V), n / 2 ≤ Nat.card ↥((G i).neighborSet v)) →
    ∀ (M : SimpleGraph V),
      (∀ (a b c : V), M.Adj a b → M.Adj a c → b = c) →
      ∀ (phi : Sym2 V → Fin (n / 2)),
        (∀ e₁ : Sym2 V, e₁ ∈ M.edgeSet →
          ∀ e₂ : Sym2 V, e₂ ∈ M.edgeSet → phi e₁ = phi e₂ → e₁ = e₂) →
        (∀ a b : V, M.Adj a b → (G (phi (Sym2.mk a b))).Adj a b) →
        ∀ (ell : Nat), Nat.card ↥M.edgeSet = ell →
        ∀ x : V, IndegD G M phi x ≤ ell

end Audit.A2897s5
