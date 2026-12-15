import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s3

def diagSet {T : Type} [CommRing T] (R : Subring T) : Set (T × T) :=
  {p | ∃ r : T, r ∈ R ∧ p = (r, r)}

def REset {T : Type} [CommRing T] (R : Subring T) (E : Submodule ↥R T) : Set (T × T) :=
  {p | ∃ r : T, r ∈ R ∧ ∃ e : T, e ∈ E ∧ p = (r, r + e)}

def sumESet {T : Type} [CommRing T] (R : Subring T) (E : Submodule ↥R T) : Set T :=
  {z | ∃ r : T, r ∈ R ∧ ∃ e : T, e ∈ E ∧ z = r + e}

def claim_1 : Prop :=
  ∀ (T : Type) [CommRing T] (R : Subring T) (E : Submodule ↥R T),
    (∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) →
    ∃ (Δ : Subring (T × T)) (A : Subring (T × T)) (B : Subring T),
      (↑Δ = diagSet R) ∧
      (↑A = REset R E) ∧
      (↑B = sumESet R E) ∧
      Δ ≤ A ∧ A ≤ ⊤ ∧
      Nonempty (↥R ≃+* ↥Δ) ∧
      ∃ (O1 O2 : Ideal ↥A),
        (∀ x : ↥A, x ∈ O1 ↔ ((x : T × T)).1 = 0) ∧
        (∀ x : ↥A, x ∈ O2 ↔ ((x : T × T)).2 = 0) ∧
        Nonempty ((↥A ⧸ O1) ≃+* ↥R) ∧
        Nonempty ((↥A ⧸ O2) ≃+* ↥B) ∧
        O1 ⊓ O2 = ⊥

end Audit.A3549s3
