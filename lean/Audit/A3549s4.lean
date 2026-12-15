import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s4

universe u v

structure DupConvention (R : Type u) (T : Type v) [CommRing R] [CommRing T]
    [Algebra R T] where
  E : Submodule R T
  closed : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E

variable {R : Type u} {T : Type v} [CommRing R] [CommRing T] [Algebra R T]

def DupConvention.carrier (C : DupConvention R T) : Set (R × T) :=
  {x | ∃ e ∈ C.E, x.2 = algebraMap R T x.1 + e}

def DupConvention.D (C : DupConvention R T) : Subring (R × T) :=
  Subring.closure C.carrier

def DupConvention.S (C : DupConvention R T) : Subring T :=
  Subring.closure (Set.range (algebraMap R T) ∪ (C.E : Set T))

def DupConvention.v' (C : DupConvention R T) : C.D →+* R :=
  (RingHom.fst R T).comp C.D.subtype

def DupConvention.pi2 (C : DupConvention R T) : C.D →+* T :=
  (RingHom.snd R T).comp C.D.subtype

def DupConvention.O1 (C : DupConvention R T) : Ideal C.D := RingHom.ker C.v'

def DupConvention.O2 (C : DupConvention R T) : Ideal C.D := RingHom.ker C.pi2

def claim_1 : Prop :=
  ∀ (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    [IsLocalization (nonZeroDivisors R) T] (C : DupConvention R T),
    [IsDomain R, IsDomain C.S, C.O1.IsPrime, C.O2.IsPrime,
      IsReduced C.D ∧ C.O1.IsPrime ∧ C.O2.IsPrime].TFAE

end Audit.A3549s4
