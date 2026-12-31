import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10673s1

open scoped BigOperators

def bxor (a b : Bool) : Bool := a != b

def IsProbability {S : Type} [Fintype S] (w : S → ℝ) : Prop :=
  (∀ s : S, 0 ≤ w s) ∧ ∑ s : S, w s = 1

def BooleanFunction : Type :=
  (n m : ℕ) → BitVec n → BitVec m → Bool

def DistributedProbability
    (f : BooleanFunction) (n m : ℕ)
    (w : ((BitVec n → Bool) × (BitVec m → Bool)) → ℝ)
    (x : BitVec n) (y : BitVec m) : ℝ :=
  ∑ s : ((BitVec n → Bool) × (BitVec m → Bool)),
    w s * (if bxor (s.1 x) (s.2 y) = f n m x y then (1 : ℝ) else 0)

def CanDistributeAtLeast (f : BooleanFunction) (p : ℝ) : Prop :=
  ∀ n m : ℕ, ∃ w : ((BitVec n → Bool) × (BitVec m → Bool)) → ℝ,
    IsProbability w ∧ ∀ x : BitVec n, ∀ y : BitVec m,
      p ≤ DistributedProbability f n m w x y

def BoundedBias (f : BooleanFunction) : Prop :=
  ∃ p : ℝ, (1 : ℝ) / 2 < p ∧ CanDistributeAtLeast f p

def OneBitCorrectProbability
    (f : BooleanFunction) (n m : ℕ)
    (w : ((BitVec m → Bool) × (BitVec n → Bool → Bool)) → ℝ)
    (x : BitVec n) (y : BitVec m) : ℝ :=
  ∑ s : ((BitVec m → Bool) × (BitVec n → Bool → Bool)),
    w s * (if s.2 x (s.1 y) = f n m x y then (1 : ℝ) else 0)

def TrivialProbabilisticCommunicationComplexity (f : BooleanFunction) : Prop :=
  ∃ p : ℝ, (1 : ℝ) / 2 < p ∧
    ∀ n m : ℕ, ∃ w : ((BitVec m → Bool) × (BitVec n → Bool → Bool)) → ℝ,
      IsProbability w ∧ ∀ x : BitVec n, ∀ y : BitVec m,
        p ≤ OneBitCorrectProbability f n m w x y

def NLBBox : Type := Bool → Bool → Bool → Bool → ℝ

def NLBIsProbability (box : NLBBox) (x y : Bool) : Prop :=
  (∀ a b : Bool, 0 ≤ box x y a b) ∧
  (∑ a : Bool, ∑ b : Bool, box x y a b) = 1 ∧
  (∑ b : Bool, box x y false b) = (1 : ℝ) / 2 ∧
  (∑ b : Bool, box x y true b) = (1 : ℝ) / 2 ∧
  (∑ a : Bool, box x y a false) = (1 : ℝ) / 2 ∧
  (∑ a : Bool, box x y a true) = (1 : ℝ) / 2

def NLBCorrectProbability (box : NLBBox) (x y : Bool) : ℝ :=
  ∑ a : Bool, ∑ b : Bool,
    if bxor a b = (x && y) then box x y a b else 0

def CanImplementNLBApproximationAbove (c : ℝ) : Prop :=
  ∃ box : NLBBox,
    (∀ x y : Bool, NLBIsProbability box x y) ∧
    ∀ x y : Bool, c < NLBCorrectProbability box x y

def claim_1 : Prop :=
  CanImplementNLBApproximationAbove (((3 : ℝ) + Real.sqrt 6) / 6) →
    ∀ f : BooleanFunction, TrivialProbabilisticCommunicationComplexity f

end Audit.A10673s1
