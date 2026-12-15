import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749s3

def sumCover {F : Type*} [CommRing F] (S : Set F) (k : Nat) : Prop :=
  ∃ ξ : Fin k → F, (∀ i, ξ i ≠ 0) ∧ ∀ y : F, ∃ x : Fin k → F,
    (∀ i, x i ∈ S) ∧ ∑ i, ξ i * x i = y

def tildeB {F : Type*} [CommRing F] (B : Set F) : Set F :=
  {z | ∃ b1 b2 b3 b4 b5 b6 : F, b1 ∈ B ∧ b2 ∈ B ∧ b3 ∈ B ∧
    b4 ∈ B ∧ b5 ∈ B ∧ b6 ∈ B ∧ z = b1 * (b2 - b3) + b4 * (b5 - b6)}

def claim_1 : Prop :=
  ∀ q : Nat, Nat.Prime q → ∀ B : Set (ZMod q), B.Nonempty →
    ∀ k : Nat, k > 1 → sumCover B k → sumCover (tildeB B) (k - 1)

end Audit.A3749s3
