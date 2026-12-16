import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s13

def RJoinI (R : Type) [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {p | p.2 - p.1 ∈ I}
  mul_mem' := by
    intro a b ha hb
    have h1 : a.2 * (b.2 - b.1) ∈ I := I.mul_mem_left a.2 hb
    have h2 : b.1 * (a.2 - a.1) ∈ I := I.mul_mem_left b.1 ha
    have heq : a.2 * b.2 - a.1 * b.1 = a.2 * (b.2 - b.1) + b.1 * (a.2 - a.1) := by ring
    change a.2 * b.2 - a.1 * b.1 ∈ I
    rw [heq]
    exact I.add_mem h1 h2
  one_mem' := by
    change (1 : R) - 1 ∈ I
    simp
  add_mem' := by
    intro a b ha hb
    have heq : (a.2 + b.2) - (a.1 + b.1) = (a.2 - a.1) + (b.2 - b.1) := by ring
    change (a.2 + b.2) - (a.1 + b.1) ∈ I
    rw [heq]
    exact I.add_mem ha hb
  zero_mem' := by
    change (0 : R) - 0 ∈ I
    simp
  neg_mem' := by
    intro a ha
    have heq : (-a.2) - (-a.1) = -(a.2 - a.1) := by ring
    change (-a.2) - (-a.1) ∈ I
    rw [heq]
    exact I.neg_mem ha

def diagHom (R : Type) [CommRing R] (I : Ideal R) : R →+* RJoinI R I where
  toFun r := ⟨(r, r), by simp [RJoinI]⟩
  map_one' := by
    apply Subtype.ext
    rfl
  map_mul' := by
    intro x y
    apply Subtype.ext
    rfl
  map_zero' := by
    apply Subtype.ext
    rfl
  map_add' := by
    intro x y
    apply Subtype.ext
    rfl

def vPrime (R : Type) [CommRing R] (I : Ideal R) : RJoinI R I →+* R :=
  (RingHom.fst R R).comp (Subring.subtype (RJoinI R I))

def uPrime (R : Type) [CommRing R] (I : Ideal R) : RJoinI R I →+* R × R :=
  Subring.subtype (RJoinI R I)

def JOne (R : Type) [CommRing R] (I J : Ideal R) : Ideal (RJoinI R I) :=
  Ideal.comap (vPrime R I) J

def JTwo (R : Type) [CommRing R] (I J : Ideal R) : Ideal (RJoinI R I) :=
  Ideal.comap (uPrime R I) (Ideal.prod ⊤ J)

def JZero (R : Type) [CommRing R] (I J : Ideal R) : Ideal (RJoinI R I) :=
  Ideal.map (diagHom R I) J

def JCal (R : Type) [CommRing R] (I J : Ideal R) : Ideal (RJoinI R I) :=
  JOne R I J ⊓ JTwo R I J

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I J : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    ((JOne R I J = Ideal.comap (uPrime R I) (Ideal.prod J ⊤)) ∧
     (JOne R I J = Ideal.comap (uPrime R I) (Ideal.prod J (J ⊔ I))) ∧
     (∀ x : RJoinI R I, x ∈ JOne R I J ↔ ∃ j ∈ J, ∃ i ∈ I, x.1 = (j, j + i)) ∧
     (J = I → ∀ x : RJoinI R I, x ∈ JOne R I J ↔ x.1 ∈ Ideal.prod I I)) ∧
    ((JTwo R I J = Ideal.comap (uPrime R I) (Ideal.prod ⊤ J)) ∧
     (∀ x : RJoinI R I, x ∈ JTwo R I J ↔ ∃ j ∈ J, ∃ i ∈ I, x.1 = (j + i, j))) ∧
    ((JCal R I J = Ideal.comap (uPrime R I) (Ideal.prod J J)) ∧
     (∀ x : RJoinI R I, x ∈ JCal R I J ↔ ∃ j ∈ J, ∃ i' ∈ I ⊓ J, x.1 = (j, j + i')) ∧
     (∀ x : RJoinI R I, x ∈ JCal R I J ↔ ∃ j₁ ∈ J, ∃ j₂ ∈ J, x.1 = (j₁, j₂) ∧ j₁ - j₂ ∈ I)) ∧
    (∀ x : RJoinI R I, x ∈ JZero R I J ↔ ∃ j ∈ J, ∃ i'' ∈ J * I, x.1 = (j, j + i'')) ∧
    (JZero R I J ≤ JOne R I J ⊓ JTwo R I J) ∧
    ((JOne R I J = JTwo R I J) ↔ I ≤ J) ∧
    ((I ⊔ J = ⊤) → JZero R I J = JOne R I J ⊓ JTwo R I J) ∧
    (Ideal.comap (diagHom R I) (JOne R I J) = J ∧
     Ideal.comap (diagHom R I) (JTwo R I J) = J ∧
     Ideal.comap (diagHom R I) (JZero R I J) = J ∧
     Ideal.comap (diagHom R I) (JCal R I J) = J)

end Audit.A3549s13
