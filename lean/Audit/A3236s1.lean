import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3236s1

open CategoryTheory CategoryTheory.MonoidalCategory
def exact {C : Type 1} [Category.{0} C] [Abelian C] (F : C ⥤ C) [F.PreservesZeroMorphisms] : Prop :=
  ∀ S : ShortComplex C,S.ShortExact → (S.map F).ShortExact
def claim_1 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (M D : C),Nonempty (ExactPairing M D) →
      exact (tensorLeft M) ∧ exact (tensorRight M)

end Audit.A3236s1
