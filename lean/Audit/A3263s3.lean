import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3263s3

noncomputable def relsD4 : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 2,
   FreeGroup.of 1 ^ 4,
   FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 0 * FreeGroup.of 1 ^ 3)⁻¹}

noncomputable def relsQ : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 2)⁻¹,
   FreeGroup.of 0 ^ 4,
   FreeGroup.of 1 ^ 4,
   (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * ((FreeGroup.of 0)⁻¹)⁻¹}

noncomputable def relsM (p : ℕ) : Set (FreeGroup (Fin 3)) :=
  {FreeGroup.of 0 ^ p,
   FreeGroup.of 1 ^ p,
   FreeGroup.of 2 ^ p,
   FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 2)⁻¹,
   FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹,
   FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ *
     (FreeGroup.of 2)⁻¹}

noncomputable def relsM3 (p : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ (p ^ 2),
   FreeGroup.of 1 ^ p,
   (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0 ^ (1 + p))⁻¹}

def claim_1 : Prop :=
  ∀ (p : ℕ) (G : Type*) [Group G] [Fintype G],
    Nat.Prime p → (∃ a b : G, a * b ≠ b * a) → Fintype.card G = p ^ 3 →
    (p = 2 →
      Nonempty (G ≃* PresentedGroup relsD4) ∨ Nonempty (G ≃* PresentedGroup relsQ)) ∧
    (p ≠ 2 →
      Nonempty (G ≃* PresentedGroup (relsM p)) ∨
      Nonempty (G ≃* PresentedGroup (relsM3 p)))

end Audit.A3263s3
