import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3236s3

open CategoryTheory CategoryTheory.MonoidalCategory

def hasRightDual {C : Type 1} [Category.{0} C] [MonoidalCategory C] (M : C) : Prop :=
  ∃ D : C, Nonempty (ExactPairing M D)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (M D : C) [ExactPairing M D],
    (∀ P : C, Projective P → Projective (D ⊗ P)) ∧
    (hasRightDual D → ∀ I : C, Injective I → Injective (M ⊗ I))

end Audit.A3236s3
