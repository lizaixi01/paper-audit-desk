import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s33

def claim_1 : Prop :=
  ∀ (n r : ℕ) (F : Finset (Finset (Fin n))),
    1 ≤ r → r < n / 2 →
    (∀ A ∈ F, A.card = r) →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    F ⊂ (Finset.univ : Finset (Fin n)).powersetCard r →
    F.card = Nat.choose (n - 1) (r - 1) →
    ∀ (i j : Fin n),
      let shift : Finset (Fin n) → Finset (Fin n) := fun A =>
        if i ∈ A ∧ j ∉ A then (A.erase i) ∪ {j} else A
      let shiftF : Finset (Finset (Fin n)) :=
        F.image (fun A => if shift A ∈ F then A else shift A)
      shiftF = ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun A => i ∈ A) →
      F = ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun A => i ∈ A) ∨
      F = ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun A => j ∈ A)

end Audit.A3081s33
