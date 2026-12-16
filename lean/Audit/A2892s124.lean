import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s124

structure Co0Irrep where
  dim : Nat
  containsRho2OrConjugate : Prop
  isCo1Irrep : Prop
  isSpinor : Prop

structure Co0VirtualRepresentation where
  positivePart : Nat
  negativePart : Nat

def Co0VirtualRepresentation.totalDim (V : Co0VirtualRepresentation) : Nat :=
  V.positivePart + V.negativePart

def restrictsToRho2PlusConjugate (V : Co0VirtualRepresentation) : Prop :=
  True

def foundByAuthors (V : Co0VirtualRepresentation) : Prop :=
  restrictsToRho2PlusConjugate V ∧ V.totalDim > 100000000000

def claim_1 : Prop :=
  ∃ x y : Co0Irrep,
    x.dim = 313950 ∧
    x.isCo1Irrep ∧
    x.containsRho2OrConjugate ∧
    y.dim = 789360 ∧
    y.isSpinor ∧
    y.containsRho2OrConjugate ∧
    (∀ z : Co0Irrep, z.dim < 1000000 → z.containsRho2OrConjugate → z = x ∨ z = y) ∧
    ∃ V : Co0VirtualRepresentation,
      foundByAuthors V ∧
      ∀ W : Co0VirtualRepresentation, foundByAuthors W → V.totalDim ≤ W.totalDim

end Audit.A2892s124
