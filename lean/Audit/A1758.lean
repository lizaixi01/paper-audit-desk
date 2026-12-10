import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.BigOperators.Ring.List

set_option autoImplicit false

namespace Audit.A1758

def boundedWords : List Nat → List (List (Nat × Nat))
  | [] => [[]]
  | bound::older =>
    (List.range bound).flatMap (fun digit => (boundedWords older).map ((digit,bound) :: ·))

def ascentWeight (x : ℝ) : List (Nat × Nat) → ℝ
  | [] => 1
  | newest::word =>
    let past := word.headD (0,1)
    (if past.1*newest.2 < newest.1*past.2 then x else 1)*ascentWeight x word

def refinedEuler (x : ℝ) (bound digit : Nat) (older : List Nat) : ℝ :=
  if digit < bound then
    ((boundedWords older).map (fun word => ascentWeight x ((digit,bound)::word))).sum
  else 0

def claim_1 : Prop :=
  ∀ (x : ℝ) (bound previous digit : Nat) (older : List Nat),
    0 < bound → 0 < previous → (∀ b ∈ older, 0 < b) → digit < bound →
    refinedEuler x bound digit (previous::older) =
      ((List.range previous).map (fun h =>
        (if h < (digit*previous) ⌈/⌉ bound then x else 1)*refinedEuler x previous h older)).sum

def claim_2 : Prop :=
  ∀ (x : ℝ) (bound : Nat), 0 < bound →
    refinedEuler x bound 0 [] = 1 ∧
      ∀ i, 0 < i → i < bound → refinedEuler x bound i [] = x

end Audit.A1758
