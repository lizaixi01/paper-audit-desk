import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s13

def IsLineInPlane (F : Type*) [Field F] (ℓ : Set (F × F)) : Prop :=
  ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p : F × F | a * p.1 + b * p.2 = c}

def IsVerticalLine (F : Type*) [Field F] (ℓ : Set (F × F)) : Prop :=
  ∃ c : F, ℓ = {p : F × F | p.1 = c}

def planeProduct (F : Type*) [Field F] (A B : Set F) : Set (F × F) :=
  {p : F × F | p.1 ∈ A ∧ p.2 ∈ B}

def incidenceSet (F : Type*) [Field F] (P : Set (F × F)) (L : Set (Set (F × F))) :
    Set ((F × F) × Set (F × F)) :=
  {z | z.1 ∈ P ∧ z.2 ∈ L ∧ z.1 ∈ z.2}

def affineDualLines (F : Type*) [Field F] (L : Set (Set (F × F))) : Set (F × F) :=
  {cd : F × F | {p : F × F | p.2 = cd.1 * p.1 + cd.2} ∈ L}

def incidenceEnergy (F : Type*) [Field F] (A : Set F) (L : Set (Set (F × F))) :
    Set ((F × (F × F)) × (F × (F × F))) :=
  {z | z.1.1 ∈ A ∧ z.1.2 ∈ affineDualLines F L ∧ z.2.1 ∈ A ∧ z.2.2 ∈ affineDualLines F L ∧
    z.1.1 * z.1.2.1 + z.1.2.2 = z.2.1 * z.2.2.1 + z.2.2.2}

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] (A B : Set F) (L : Set (Set (F × F))),
    A.Finite → B.Finite → L.Finite →
    (∀ ℓ ∈ L, IsLineInPlane F ℓ) →
    (∀ ℓ ∈ L, ¬ IsVerticalLine F ℓ) →
    ((incidenceSet F (planeProduct F A B) L).ncard : ℝ) ≤
      Real.sqrt (B.ncard : ℝ) * Real.sqrt ((incidenceEnergy F A L).ncard : ℝ)

end Audit.A3254s13
