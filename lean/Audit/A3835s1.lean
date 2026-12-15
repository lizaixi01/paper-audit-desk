import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s1

def turanGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val % r ≠ j.val % r
  symm := by
    refine ⟨?_⟩
    intro i j h
    exact ⟨fun hij => h.1 hij.symm, fun h2 => h.2 h2.symm⟩
  loopless := by
    refine ⟨?_⟩
    intro i h
    exact h.1 rfl

def isClique (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j

noncomputable def countCliques (n s : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card { S : Finset (Fin n) // Finset.card S = s ∧ isClique n G S }

def claim_1 : Prop :=
  ∀ (n r s : ℕ), 2 ≤ s → s ≤ r →
    ∀ (G : SimpleGraph (Fin n)),
      (∃ S : Finset (Fin n), isClique n G S ∧ Finset.card S = r) →
      (∀ S : Finset (Fin n), isClique n G S → Finset.card S ≤ r) →
      G ≠ turanGraph n r →
      countCliques n s G < countCliques n s (turanGraph n r)

end Audit.A3835s1
