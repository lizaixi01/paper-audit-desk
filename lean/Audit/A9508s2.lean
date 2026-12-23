import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9508s2

open scoped BigOperators

abbrev BitInput (length : ℕ) := Fin length → Bool

abbrev BooleanFamily := ∀ n m : ℕ, BitInput n → BitInput m → Bool

structure JointOutputLaw where
  weight : ∀ n m : ℕ, BitInput n → BitInput m → Bool → Bool → ℝ
  nonnegative : ∀ n m x y a b, 0 ≤ weight n m x y a b
  total : ∀ n m x y, (∑ a : Bool, ∑ b : Bool, weight n m x y a b) = 1

abbrev AllowedWithoutCommunication := JointOutputLaw → Prop

noncomputable def successProbability
    (law : JointOutputLaw) (f : BooleanFamily)
    (decode : ∀ n m : ℕ, BitInput n → BitInput m → Bool → Bool → Bool)
    (n m : ℕ) (x : BitInput n) (y : BitInput m) : ℝ :=
  ∑ a : Bool, ∑ b : Bool,
    if decode n m x y a b = f n m x y then law.weight n m x y a b else 0

def HasBoundedBias (allowed : AllowedWithoutCommunication) (f : BooleanFamily) : Prop :=
  ∃ p : ℝ, (1 / 2 : ℝ) < p ∧ ∃ law : JointOutputLaw, allowed law ∧
    ∀ n m x y,
      p ≤ successProbability law f (fun _ _ _ _ a b => Bool.xor a b) n m x y

def HasTrivialProbabilisticCommunication
    (allowed : AllowedWithoutCommunication) (f : BooleanFamily) : Prop :=
  ∃ p : ℝ, (1 / 2 : ℝ) < p ∧ ∃ law : JointOutputLaw, allowed law ∧
    ∃ (send : ∀ _n m : ℕ, BitInput m → Bool → Bool)
      (receive : ∀ n _m : ℕ, BitInput n → Bool → Bool → Bool),
      ∀ n m x y, p ≤ successProbability law f
        (fun n m x y a b => receive n m x a (send n m y b)) n m x y

def claim_1 : Prop :=
  ∀ (allowed : AllowedWithoutCommunication) (f : BooleanFamily),
    HasBoundedBias allowed f → HasTrivialProbabilisticCommunication allowed f

end Audit.A9508s2
