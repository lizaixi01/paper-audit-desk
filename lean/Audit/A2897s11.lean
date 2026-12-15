import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s11

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V],
    2 ≤ n → Even n → Fintype.card V = n →
    ∀ (G : Fin (n / 2) → SimpleGraph V),
      (∀ i v, n / 2 ≤ ((G i).neighborSet v).ncard) →
      ∀ (M : Finset (Sym2 V)) (φ : ↥M → Fin (n / 2)),
        M.card = n / 2 - 1 →
        (∀ e ∈ M, ¬ e.IsDiag) →
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, ¬ (v ∈ e ∧ v ∈ f)) →
        Function.Injective φ →
        (∀ e : ↥M, e.val ∈ (G (φ e)).edgeSet) →
        ∀ (A : Finset (V × V)),
          (∀ x y : V, (x, y) ∈ A ↔
            ∃ (z : V) (hz : Sym2.mk x z ∈ M), z ≠ y ∧
              Sym2.mk x y ∈ (G (φ ⟨Sym2.mk x z, hz⟩)).edgeSet) →
          (∀ x : V, (∃ e ∈ M, x ∈ e) →
            n / 2 - 1 ≤ (A.filter (fun p => p.1 = x)).card) →
          2 * (n / 2 - 1) ^ 2 ≤ A.card

end Audit.A2897s11
