import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s10

def RPlusE (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (E : Submodule R S) : Set S :=
  {z | ∃ r : R, ∃ e : E, z = algebraMap R S r + (e : S)}

def JoinSet (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (E : Submodule R S) : Set (R × S) :=
  {x | ∃ r : R, ∃ e : E,
    x = (r, algebraMap R S r + (e : S))}

def JE (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (E : Submodule R S) (J : Ideal R) : Submodule R S :=
  Submodule.span R
    {z | ∃ j : R, j ∈ J ∧ ∃ e : E,
      z = algebraMap R S j * (e : S)}

def JExtensionSet (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (E : Submodule R S) (J : Ideal R) : Set S :=
  {z | ∃ j : R, j ∈ J ∧ ∃ a : JE R S E J,
    z = algebraMap R S j + (a : S)}

def JOneSet (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (E : Submodule R S) (J : Ideal R) : Set (R × S) :=
  {x | x ∈ JoinSet R S E ∧ x.1 ∈ J}

def JTwoSet (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (E : Submodule R S) (J : Ideal R) : Set (R × S) :=
  {x | x ∈ JoinSet R S E ∧ x.2 ∈ JExtensionSet R S E J}

def JZeroSet (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (E : Submodule R S) (J : Ideal R) : Set (R × S) :=
  {x | ∃ j : R, j ∈ J ∧ ∃ a : JE R S E J,
    x = (j, algebraMap R S j + (a : S))}

def claim_1 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (E : Submodule R S),
    (∀ x ∈ E, ∀ y ∈ E, x * y ∈ E) →
    ∀ (J : Ideal R),
      (JOneSet R S E J =
          {x | x ∈ JoinSet R S E ∧ x.1 ∈ J ∧
            x.2 ∈ RPlusE R S E}) ∧
        (JOneSet R S E J =
          {x | x ∈ JoinSet R S E ∧ x.1 ∈ J ∧
            x.2 ∈ JExtensionSet R S E J}) ∧
        (JOneSet R S E J =
          {x | ∃ j : R, j ∈ J ∧ ∃ e : E,
            x = (j, algebraMap R S j + (e : S))}) ∧
      (JZeroSet R S E J =
        {x | ∃ j : R, j ∈ J ∧ ∃ a : JE R S E J,
          x = (j, algebraMap R S j + (a : S))}) ∧
      ((JOneSet R S E J ∩ JTwoSet R S E J) =
        {x | x ∈ JoinSet R S E ∧ x.1 ∈ J ∧
          x.2 ∈ JExtensionSet R S E J}) ∧
      (JZeroSet R S E J ⊆ JOneSet R S E J ∩ JTwoSet R S E J)

end Audit.A3549s10
