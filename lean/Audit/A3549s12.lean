import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s12

open scoped nonZeroDivisors

def amalgamated {R : Type} [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {x | x.2 - x.1 ∈ I}
  zero_mem' := by simpa using I.zero_mem
  one_mem' := by simpa using I.zero_mem
  add_mem' := by
    intro a b ha hb
    change (a.2 + b.2) - (a.1 + b.1) ∈ I
    rw [show (a.2 + b.2) - (a.1 + b.1) = (a.2 - a.1) + (b.2 - b.1) by ring]
    exact I.add_mem ha hb
  mul_mem' := by
    intro a b ha hb
    change a.2 * b.2 - a.1 * b.1 ∈ I
    rw [show a.2 * b.2 - a.1 * b.1 = a.2 * (b.2 - b.1) + b.1 * (a.2 - a.1) by ring]
    exact I.add_mem (I.mul_mem_left a.2 hb) (I.mul_mem_left b.1 ha)
  neg_mem' := by
    intro a ha
    change -a.2 - -a.1 ∈ I
    rw [show -a.2 - -a.1 = -(a.2 - a.1) by ring]
    exact I.neg_mem ha

abbrev TotalRing (R : Type) [CommRing R] := Localization R⁰

def inclusion {R : Type} [CommRing R] (I : Ideal R) :
    amalgamated I →+* TotalRing R × TotalRing R :=
  ((algebraMap R (TotalRing R)).prodMap (algebraMap R (TotalRing R))).comp (amalgamated I).subtype

def almostIntegralOver {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (x : A) : Prop :=
  ∃ d : R, d ∈ R⁰ ∧ ∀ n : ℕ, ∃ a : R, f d * x ^ n = f a

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R),
    let D := amalgamated I
    let K := TotalRing R
    letI : Algebra D (K × K) := (inclusion I).toAlgebra
    ringKrullDim D = ringKrullDim R ∧
    (IsNoetherianRing R ↔ IsNoetherianRing D) ∧
    (∀ x : K × K, let rhs := IsIntegral R x.1 ∧ IsIntegral R x.2
      (IsIntegral R x ↔ rhs) ∧ (IsIntegral D x ↔ rhs)) ∧
    ((∃ a ∈ I, a ∈ R⁰) → IsFractionRing D (K × K) ∧
      ∀ x : K × K, let rhs := almostIntegralOver (algebraMap R K) x.1 ∧
        almostIntegralOver (algebraMap R K) x.2
      (almostIntegralOver (inclusion I) x ↔ rhs) ∧
      (almostIntegralOver ((algebraMap R K).prodMap (algebraMap R K)) x ↔ rhs))

end Audit.A3549s12
