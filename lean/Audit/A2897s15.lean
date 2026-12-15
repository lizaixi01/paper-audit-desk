import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s15

def arcD {V : Type*} (G : ℕ → SimpleGraph V) (M : Finset (Sym2 V))
    (phi : Sym2 V → ℕ) (a b : V) : Prop :=
  ∃ z, Sym2.mk a z ∈ M ∧ z ≠ b ∧ (G (phi (Sym2.mk a z))).Adj a b

def coveredM {V : Type*} (M : Finset (Sym2 V)) (v : V) : Prop :=
  ∃ w, Sym2.mk v w ∈ M

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (n ℓ : ℕ) (G : ℕ → SimpleGraph V)
    (M : Finset (Sym2 V)) (phi : Sym2 V → ℕ) (x x' : V),
    Even n →
    2 ≤ n →
    Fintype.card V = n →
    ℓ = n / 2 - 1 →
    (∀ i : ℕ, 1 ≤ i → i ≤ n / 2 →
      ∀ v : V, ∃ S : Finset V, n ≤ 2 * S.card ∧ ∀ u ∈ S, (G i).Adj v u) →
    (∀ a b : V, Sym2.mk a b ∈ M →
      1 ≤ phi (Sym2.mk a b) ∧ phi (Sym2.mk a b) ≤ n / 2 ∧
      (G (phi (Sym2.mk a b))).Adj a b) →
    (∀ e ∈ M, ∀ f ∈ M, phi e = phi f → e = f) →
    (∀ e ∈ M, phi e ≠ 1) →
    M.card = ℓ →
    (∀ a b c : V, Sym2.mk a b ∈ M → Sym2.mk a c ∈ M → b = c) →
    ¬ coveredM M x →
    ¬ coveredM M x' →
    x ≠ x' →
    (∀ v : V, coveredM M v ∨ v = x ∨ v = x') →
    ¬ (G 1).Adj x x' →
    (∃ S : Finset V, ℓ ≤ S.card ∧ ∀ y ∈ S, arcD G M phi y x) →
    ∃ y y' : V, Sym2.mk y y' ∈ M ∧ arcD G M phi y x ∧ (G 1).Adj x' y'

end Audit.A2897s15
