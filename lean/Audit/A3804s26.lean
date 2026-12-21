import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s26

def IsLinearized {F : Type} [CommSemiring F] (q : ℕ) (p : Polynomial F) : Prop :=
  ∀ n : ℕ, p.coeff n ≠ 0 → ∃ i : ℕ, n = q ^ i

noncomputable def LinComp {F : Type} [CommSemiring F] (p q : Polynomial F) : Polynomial F :=
  p.comp q

def LeftDivision {F : Type} [CommSemiring F] (q : ℕ)
    (a b qL rL : Polynomial F) : Prop :=
  IsLinearized q qL ∧ IsLinearized q rL ∧
    a = LinComp qL b + rL ∧
    (rL = 0 ∨ rL.natDegree < b.natDegree)

def RightDivision {F : Type} [CommSemiring F] (q : ℕ)
    (a b qR rR : Polynomial F) : Prop :=
  IsLinearized q qR ∧ IsLinearized q rR ∧
    a = LinComp b qR + rR ∧
    (rR = 0 ∨ rR.natDegree < b.natDegree)

def claim_1 : Prop :=
  ∀ (K L : Type)
    [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [FiniteDimensional K L]
    (a b : Polynomial L),
    IsLinearized (Fintype.card K) a →
    IsLinearized (Fintype.card K) b →
    b ≠ 0 →
    ((∃ qL rL qR rR : Polynomial L,
        LeftDivision (Fintype.card K) a b qL rL ∧
        RightDivision (Fintype.card K) a b qR rR) ∧
     (∀ qL rL qL' rL' : Polynomial L,
        LeftDivision (Fintype.card K) a b qL rL →
        LeftDivision (Fintype.card K) a b qL' rL' →
        qL = qL' ∧ rL = rL') ∧
     (∀ qR rR qR' rR' : Polynomial L,
        RightDivision (Fintype.card K) a b qR rR →
        RightDivision (Fintype.card K) a b qR' rR' →
        qR = qR' ∧ rR = rR'))

end Audit.A3804s26
