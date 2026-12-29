import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s11

open CategoryTheory
open scoped BigOperators

private def idealIsIdempotent {A : Type} [Ring A] (I : TwoSidedIdeal A) : Prop :=
  ∀ x ∈ I, ∃ (n : ℕ) (a b : Fin n → A),
    (∀ i, a i ∈ I ∧ b i ∈ I) ∧ x = ∑ i, a i * b i

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (S : ObjectProperty (ModuleCat.{0} Aᵐᵒᵖ)),
    S.IsSerreClass → S.ι.IsLeftAdjoint → S.ι.IsRightAdjoint →
    ∃ I : TwoSidedIdeal A, idealIsIdempotent I ∧
      S = (ModuleCat.restrictScalars (RingHom.op I.ringCon.mk')).essImage

end Audit.A3543s11
