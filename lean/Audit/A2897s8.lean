import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s8

noncomputable def degreeInGraph {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact Finset.univ.filter (G.Adj v) |>.card

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V],
    2 ≤ n → Even n → Fintype.card V = n →
    ∀ G : Fin (n / 2) → SimpleGraph V,
      (∀ i : Fin (n / 2), ∀ v : V, n / 2 ≤ degreeInGraph (G i) v) →
      ∀ (M : Finset (Sym2 V)) (φ : ↥M → Fin (n / 2)),
        (∀ e : ↥M, (e : Sym2 V) ∈ (G (φ e)).edgeSet) →
        (∀ e f : ↥M, (e : Sym2 V) ≠ (f : Sym2 V) →
          ∀ v : V, ¬ (v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V))) →
        Function.Injective φ →
        M.card = n / 2 - 1 →
        ∀ i : Fin (n / 2), (∀ e : ↥M, φ e ≠ i) →
        ∀ x x' : V, x ≠ x' →
          (∀ e : ↥M, ¬ (x ∈ (e : Sym2 V))) →
          (∀ e : ↥M, ¬ (x' ∈ (e : Sym2 V))) →
          ¬ (G i).Adj x x'

end Audit.A2897s8
