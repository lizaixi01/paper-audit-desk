import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s3

open CategoryTheory CategoryTheory.Limits

def rightPerpendicular {A : Type 1} [Category.{0} A] [Abelian A]
    (Y : ObjectProperty A) : ObjectProperty A :=
  fun X =>
    (∀ Z, Y Z → ∀ f : Z ⟶ X, f = 0) ∧
    ∀ S : ShortComplex A, S.ShortExact → S.X₁ = X → Y S.X₃ → Nonempty S.Splitting

def leftPerpendicular {A : Type 1} [Category.{0} A] [Abelian A]
    (Y : ObjectProperty A) : ObjectProperty A :=
  fun X =>
    (∀ Z, Y Z → ∀ f : X ⟶ Z, f = 0) ∧
    ∀ S : ShortComplex A, S.ShortExact → S.X₃ = X → Y S.X₁ → Nonempty S.Splitting

def claim_1 : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [Abelian A] (Y : ObjectProperty A) [Y.IsSerreClass],
    let q := Y.isoModSerre.Q
    let iR := (rightPerpendicular Y).ι
    let iL := (leftPerpendicular Y).ι
    let XR := iR ⋙ q
    let XL := iL ⋙ q
    XR.Full ∧ XR.Faithful ∧ XL.Full ∧ XL.Faithful ∧
    (XR.IsEquivalence ↔ q.IsLeftAdjoint) ∧
    (XL.IsEquivalence ↔ q.IsRightAdjoint) ∧
    (∀ h : XR.IsEquivalence, letI := h
      Nonempty (q ⊣ (XR.asEquivalence.inverse ⋙ iR))) ∧
    (∀ h : XL.IsEquivalence, letI := h
      Nonempty ((XL.asEquivalence.inverse ⋙ iL) ⊣ q))

end Audit.A3543s3
