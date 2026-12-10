import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1933

def hexagons : List (List Nat) :=
  (List.range 6).flatMap (fun i =>
    (List.range 6).map (fun len => (List.range (len+1)).map (fun j => (i+j)%6)))

def atRoot : List (List Nat) := hexagons.filter (fun p => p.contains 0)

def countBoth (v : Nat) : Nat :=
  (atRoot.filter (fun p => p.contains v)).length

def hasClockwise (p : List Nat) : Bool :=
  (p.zip (p.drop 1)).contains (0,1)

def hasAnticlockwise (p : List Nat) : Bool :=
  (p.zip (p.drop 1)).contains (5,0)

def claim_1 : Prop :=
  hexagons.length = 36 ∧ atRoot.length = 21 ∧
    countBoth 1 = 16 ∧ countBoth 2 = 13 ∧ countBoth 3 = 12 ∧
    (hexagons.filter (fun p => !(p.contains 0))).length = 15 ∧
    (atRoot.filter (fun p => hasClockwise p && !hasAnticlockwise p)).length = 5 ∧
    (atRoot.filter (fun p => !hasClockwise p && hasAnticlockwise p)).length = 5 ∧
    (atRoot.filter (fun p => hasClockwise p && hasAnticlockwise p)).length = 10

def chainRoot (a : ℚ) : Nat → ℚ
  | 0 => 21
  | n+1 => a*chainRoot a n+21

def chainTotal (a : ℚ) : Nat → ℚ
  | 0 => 36
  | n+1 => chainTotal a n+21*chainRoot a n+36

def spiroRoot (a : ℚ) : Nat → ℚ
  | 0 => 21
  | n+1 => a*spiroRoot a n+21-a

def spiroTotal (a : ℚ) : Nat → ℚ
  | 0 => 36
  | n+1 => spiroTotal a n+20*spiroRoot a n+15

def claim_2 : Prop :=
  ∀ (p q : ℚ) (n : Nat), 0 ≤ p → 0 ≤ q → p+q ≤ 1 →
    let a := 12+4*p+q
    chainTotal a n = 441*(a^(n+1)-1)/(a-1)^2 + (144*p+36*q-45)*(n+1)/(a-1)

def claim_3 : Prop :=
  ∀ (p q : ℚ) (n : Nat), 0 ≤ p → 0 ≤ q → p+q ≤ 1 →
    let a := 12+4*p+q
    spiroTotal a n = 400*(a^(n+1)-1)/(a-1)^2 + (140*p+35*q-15)*(n+1)/(a-1)+1

end Audit.A1933
