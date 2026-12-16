import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s16

def planeSet (F : Type*) [Field F] (x' s t : F) : Set (F × F × F) :=
  {p | x' * p.2.1 + p.2.2 = p.1 * s + t}

def Rset (F : Type*) [Field F] (A : Set F) (Lstar : Set (F × F)) : Set (F × F × F) :=
  {p | p.1 ∈ A ∧ (p.2.1, p.2.2) ∈ Lstar}

def Sset (F : Type*) [Field F] (A : Set F) (Lstar : Set (F × F)) : Set (Set (F × F × F)) :=
  {pl | ∃ x' ∈ A, ∃ st ∈ Lstar, pl = planeSet F x' st.1 st.2}

def Eset (F : Type*) [Field F] (A : Set F) (Lstar : Set (F × F)) :
    Set ((F × F × F) × (F × F × F)) :=
  {q | q.1.1 ∈ A ∧ q.1.2 ∈ Lstar ∧ q.2.1 ∈ A ∧ q.2.2 ∈ Lstar ∧
    q.1.1 * q.1.2.1 + q.1.2.2 = q.2.1 * q.2.2.1 + q.2.2.2}

noncomputable def Iplane (F : Type*) [Field F] (A : Set F) (Lstar : Set (F × F)) : ℕ :=
  Set.ncard {q : (F × F × F) × Set (F × F × F) |
    q.1 ∈ Rset F A Lstar ∧ q.2 ∈ Sset F A Lstar ∧ q.1 ∈ q.2}

noncomputable def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] (A : Set F) (Lstar : Set (F × F)),
    A.Finite → Lstar.Finite →
    (Rset F A Lstar).ncard = A.ncard * Lstar.ncard ∧
    (Sset F A Lstar).ncard = A.ncard * Lstar.ncard ∧
    (Eset F A Lstar).ncard = Iplane F A Lstar

end Audit.A3254s16
