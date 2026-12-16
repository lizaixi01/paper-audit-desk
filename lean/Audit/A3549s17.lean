import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s17

abbrev totalRing (R : Type*) [CommRing R] : Type _ :=
  Localization (nonZeroDivisors R)

def dupSubring (R : Type*) [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {p | p.2 - p.1 ∈ I}
  add_mem' := by
    intro a b ha hb
    show (a + b).2 - (a + b).1 ∈ I
    simp only [Prod.fst_add, Prod.snd_add]
    have h : a.2 + b.2 - (a.1 + b.1) = (a.2 - a.1) + (b.2 - b.1) := by ring
    rw [h]
    exact I.add_mem ha hb
  zero_mem' := by
    show (0 : R × R).2 - (0 : R × R).1 ∈ I
    simp
  neg_mem' := by
    intro a ha
    show (-a).2 - (-a).1 ∈ I
    simp only [Prod.fst_neg, Prod.snd_neg]
    have h : -a.2 - -a.1 = -(a.2 - a.1) := by ring
    rw [h]
    exact I.neg_mem ha
  mul_mem' := by
    intro a b ha hb
    show (a * b).2 - (a * b).1 ∈ I
    simp only [Prod.fst_mul, Prod.snd_mul]
    have h : a.2 * b.2 - a.1 * b.1 =
        a.1 * (b.2 - b.1) + b.1 * (a.2 - a.1) + (a.2 - a.1) * (b.2 - b.1) := by ring
    rw [h]
    apply I.add_mem
    apply I.add_mem
    · exact I.mul_mem_left _ hb
    · exact I.mul_mem_left _ ha
    · exact I.mul_mem_left _ hb
  one_mem' := by
    show (1 : R × R).2 - (1 : R × R).1 ∈ I
    simp

def dupToTotal {R : Type*} [CommRing R] (I : Ideal R) :
    (dupSubring R I) →+* (totalRing R × totalRing R) :=
  (RingHom.prodMap (algebraMap R (totalRing R)) (algebraMap R (totalRing R))).comp
    (dupSubring R I).subtype

instance {R : Type*} [CommRing R] (I : Ideal R) :
    Algebra (dupSubring R I) (totalRing R × totalRing R) :=
  RingHom.toAlgebra (dupToTotal I)

def prodToTotal {R : Type*} [CommRing R] : (R × R) →+* (totalRing R × totalRing R) :=
  RingHom.prodMap (algebraMap R (totalRing R)) (algebraMap R (totalRing R))

def integralClosureSet {R : Type*} [CommRing R] (I : Ideal R) :
    Set (totalRing R × totalRing R) :=
  {x | IsIntegral (dupSubring R I) x}

def seminormalInIntegralClosure {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  ∀ x : totalRing R × totalRing R, IsIntegral (dupSubring R I) x →
    x ^ 2 ∈ Set.range (dupToTotal I) → x ^ 3 ∈ Set.range (dupToTotal I) →
    x ∈ Set.range (dupToTotal I)

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (M : Ideal R),
    M.IsMaximal → M ≠ ⊥ → M ≠ ⊤ → (∀ x : R, x ∉ M → IsUnit x) →
    (∀ x : totalRing R, IsIntegral R x → ∃ r : R, algebraMap R (totalRing R) r = x) →
    integralClosureSet M = Set.range (prodToTotal (R := R)) ∧
      seminormalInIntegralClosure M

end Audit.A3549s17
