import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4405

abbrev CubeV (n : ℕ) := Fin n → Bool

def onesCount {n : ℕ} (x : CubeV n) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

def CubeAdj {n : ℕ} (x y : CubeV n) : Prop :=
  (Finset.univ.filter fun i => x i ≠ y i).card = 1

abbrev EvenV (n : ℕ) := {x : CubeV n // onesCount x % 2 = 0}

abbrev OddV (n : ℕ) := {x : CubeV n // onesCount x % 2 = 1}

def IsEdgeWeights (n : ℕ) (M : Matrix (EvenV n) (OddV n) (ZMod 3)) : Prop :=
  ∀ (x : EvenV n) (y : OddV n), M x y ≠ 0 ↔ CubeAdj x.1 y.1

def IsEdgeWeightsInv (n : ℕ) (M : Matrix (OddV n) (EvenV n) (ZMod 3)) : Prop :=
  ∀ (y : OddV n) (x : EvenV n), M y x ≠ 0 ↔ CubeAdj x.1 y.1

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ A : Matrix (EvenV n) (OddV n) (ZMod 3), IsEdgeWeights n A ∧
      ∃ B : Matrix (OddV n) (EvenV n) (ZMod 3),
        IsEdgeWeightsInv n B ∧ A * B = 1 ∧ B * A = 1

def IsPerfectMatchingOn (n : ℕ) (s : Finset (CubeV n))
    (f : {v : CubeV n // v ∈ s} → {v : CubeV n // v ∈ s}) : Prop :=
  (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v) ∧ (∀ v, CubeAdj v.1 (f v).1)

def HasUniquePerfectMatching (n : ℕ) (s : Finset (CubeV n)) : Prop :=
  ∃! f : {v : CubeV n // v ∈ s} → {v : CubeV n // v ∈ s},
    IsPerfectMatchingOn n s f

def claim_2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ s : Finset (CubeV n),
    HasUniquePerfectMatching n s → s.card ≤ 2 ^ (n - 1)

end Audit.A4405
