import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s2

structure Quiv where
  V : Type
  A : Type
  s : A → V
  e : A → V

structure TrQuiv where
  V : Type
  A : Type
  s : A → V
  e : A → V
  C : A → Bool

def TrQuiv.toQ (T : TrQuiv) : Quiv where
  V := T.V
  A := T.A
  s := T.s
  e := T.e

def stepStart (Q : Quiv) (st : Q.A × Bool) : Q.V :=
  if st.2 then Q.s st.1 else Q.e st.1

def stepEnd (Q : Quiv) (st : Q.A × Bool) : Q.V :=
  if st.2 then Q.e st.1 else Q.s st.1

def IsWalkFrom (Q : Quiv) : Q.V → List (Q.A × Bool) → Prop
  | _, [] => True
  | x, st :: l => stepStart Q st = x ∧ IsWalkFrom Q (stepEnd Q st) l

def endWalk (Q : Quiv) : Q.V → List (Q.A × Bool) → Q.V
  | x, [] => x
  | x, st :: l => endWalk Q (stepEnd Q st) l

def gC (T : TrQuiv) (a : T.A) : ℤ :=
  if T.C a then 1 else 0

def ZQ (T : TrQuiv) : Quiv where
  V := T.V × ℤ
  A := T.A × ℤ
  s := fun p => (T.s p.1, p.2)
  e := fun p => (T.e p.1, p.2 - gC T p.1)

def projWalk (T : TrQuiv) (w : List ((T.A × ℤ) × Bool)) : List (T.A × Bool) :=
  List.map (fun p => (p.1.1, p.2)) w

def gWalk (T : TrQuiv) (p : List (T.A × Bool)) : ℤ :=
  List.foldr (fun st acc => (if st.2 then gC T st.1 else -(gC T st.1)) + acc) 0 p

def claim_1 : Prop :=
  ∀ (T : TrQuiv) (x₀ : T.V) (p : List (T.A × Bool)),
    IsWalkFrom T.toQ x₀ p →
    ∀ ℓ : ℤ,
      (∃! w : List ((T.A × ℤ) × Bool),
          IsWalkFrom (ZQ T) (x₀, ℓ) w ∧ projWalk T w = p) ∧
      (endWalk T.toQ x₀ p = x₀ →
        ∀ w : List ((T.A × ℤ) × Bool),
          IsWalkFrom (ZQ T) (x₀, ℓ) w →
          projWalk T w = p →
          endWalk (ZQ T) (x₀, ℓ) w = (x₀, ℓ - gWalk T p))

end Audit.A3262s2
