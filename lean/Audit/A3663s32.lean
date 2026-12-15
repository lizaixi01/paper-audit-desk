import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s32

def csupp {α : Type} {F : Type} [Zero F] (v : α → F) : Set α :=
  {i | v i ≠ 0}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k h q : ℕ),
    IsPrimePow q →
    Fintype.card F = q →
    q ≥ k →
    ∀ (Γ : Fin h → Finset (Fin k)) (c : Fin h → Fin k → F)
      (I : Finset (Fin k)) (J Jpp : Finset (Fin h)) (j0 : Fin h) (μ : Fin h → F),
      (∀ j i, c j i ≠ 0 ↔ i ∈ Γ j) →
      (∀ j ∈ J, ∃ i ∈ I, i ∈ Γ j) →
      (∀ I' ⊆ I, I'.card < (J.filter (fun j => ∃ i ∈ I', i ∈ Γ j)).card) →
      j0 ∈ J →
      Jpp ⊆ J \ {j0} →
      Jpp.card = I.card →
      (∀ j ∈ Jpp, μ j ≠ 0) →
      (∃ i ∈ I, c j0 i ≠ 0) →
      (∀ i ∈ I, c j0 i = ∑ j ∈ Jpp, μ j * c j i) →
      (∀ i ∈ (insert j0 Jpp).biUnion Γ,
        c j0 i - ∑ j ∈ Jpp, μ j * c j i = 0 → i ∈ I) →
      csupp (fun i => c j0 i - ∑ j ∈ Jpp, μ j * c j i) =
        ↑(((insert j0 Jpp).biUnion Γ) \ I)

end Audit.A3663s32
