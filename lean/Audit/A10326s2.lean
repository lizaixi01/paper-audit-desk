import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10326s2

def Word (n : Nat) := { w : List Bool // w.length = n }

def emptyWord : Word 0 := ⟨[], rfl⟩

def prefixBit {n : Nat} (b : Bool) (w : Word n) : Word (n + 1) :=
  ⟨b :: w.1, by rw [List.length_cons, w.2]⟩

def allOnes (n : Nat) : Word n :=
  ⟨List.replicate n true, by simp⟩

def star001 (n : Nat) : Word n :=
  ⟨(List.range n).map (fun i => decide (i % 3 = 2)), by simp⟩

def zeroStar : (n : Nat) → Word n
  | 0 => emptyWord
  | k + 1 => prefixBit false (star001 k)

def countLeading (b : Bool) : List Bool → Nat
  | [] => 0
  | x :: xs => if x = b then 1 + countLeading b xs else 0

def dropLeading (b : Bool) : List Bool → List Bool
  | [] => []
  | x :: xs => if x = b then dropLeading b xs else x :: xs

def qDecAux (q : Nat) : Nat → List Bool → Bool
  | 0, _ => true
  | fuel + 1, w =>
      let w1 := dropLeading true w
      match w1 with
      | [] => true
      | x :: _ =>
          if x = false then
            let a := countLeading false w1
            let w2 := dropLeading false w1
            let b := countLeading true w2
            let w3 := dropLeading true w2
            decide (q * a > b) && qDecAux q fuel w3
          else
            true

def isQDecreasing (q : Nat) (w : List Bool) : Prop :=
  1 ≤ q ∧ qDecAux q w.length w = true

def hamming : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => (if a = b then 0 else 1) + hamming as bs

def wordHamming {n : Nat} (u v : Word n) : Nat :=
  hamming u.1 v.1

def closeAdjacent (n : Nat) : List (Word n) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => wordHamming x y ≤ 1 ∧ closeAdjacent n (y :: rest)

def firstOpt {α : Type} : List α → Option α
  | [] => none
  | x :: _ => some x

def lastOpt {α : Type} : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: xs => lastOpt xs

def GrayCode (n : Nat) (A : Word n → Prop) (L : List (Word n)) : Prop :=
  L.Nodup ∧ (∀ w : Word n, w ∈ L ↔ A w) ∧ closeAdjacent n L

def startsWithZero (w : List Bool) : Prop :=
  firstOpt w = some false

def Wset1 (n : Nat) : Word n → Prop :=
  fun w => isQDecreasing 1 w.1

def Zset1 (n : Nat) (w : Word n) : Prop :=
  Wset1 n w ∧ startsWithZero w.1

def prefixList {n : Nat} (b : Bool) (L : List (Word n)) : List (Word (n + 1)) :=
  L.map (fun w => prefixBit b w)

def Wlist (Z : (n : Nat) → List (Word n)) : (n : Nat) → List (Word n)
  | 0 => [emptyWord]
  | n + 1 => prefixList true (Wlist Z n) ++ Z (n + 1)

def claim_1 : Prop :=
  ∃ Z : (n : Nat) → List (Word n),
    (∀ n : Nat, 1 ≤ n →
      GrayCode n (Zset1 n) (Z n) ∧
      firstOpt (Z n) = some (zeroStar n) ∧
      lastOpt (Z n) = some (star001 n)) ∧
    Wlist Z 0 = [emptyWord] ∧
    (∀ n : Nat, 1 ≤ n →
      GrayCode n (Wset1 n) (Wlist Z n) ∧
      firstOpt (Wlist Z n) = some (allOnes n) ∧
      lastOpt (Wlist Z n) = some (star001 n))

end Audit.A10326s2
