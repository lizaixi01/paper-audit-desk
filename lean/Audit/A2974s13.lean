import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s13

def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)),
    m ≥ 2 →
    (∀ A ∈ F, A ⊆ Finset.Icc 1 m) →
    F.biUnion id = Finset.Icc 1 m →
    (∀ A B, A ∈ F → B ∈ F → A ∪ B ∈ F) →
    ∀ A ∈ F, A.card ≥ 1 → ∀ x ∈ A,
      (F.filter (fun G => x ∈ G)).card * (2 ^ (A.card - 1) + 1) ≥ F.card

end Audit.A2974s13
