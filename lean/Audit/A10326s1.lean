import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10326s1

def zeros (n : Nat) : List Bool := List.replicate n false

def ones (n : Nat) : List Bool := List.replicate n true

def periodic001 (m : Nat) : List Bool :=
  (List.range m).map (fun i => i % 3 == 2)

def fillStar001 (p : List Bool) (n : Nat) : List Bool :=
  p ++ periodic001 (n - p.length)

def takePrefixSame (b : Bool) : List Bool -> List Bool × List Bool
  | [] => ([], [])
  | x :: xs =>
      if x = b then
        let q := takePrefixSame b xs
        (x :: q.1, q.2)
      else ([], x :: xs)

def checkRunsAux : Nat -> List Bool -> Bool
  | 0, _ => true
  | fuel + 1, [] => true
  | fuel + 1, true :: xs => checkRunsAux fuel xs
  | fuel + 1, false :: xs =>
      let w := false :: xs
      let z := takePrefixSame false w
      let o := takePrefixSame true z.2
      decide (z.1.length > o.1.length) && checkRunsAux fuel o.2

def isOneDecreasing (w : List Bool) : Bool :=
  checkRunsAux w.length w

def startsWithZero (w : List Bool) : Prop :=
  ∃ v, w = false :: v

def Zset : Nat -> Set (List Bool)
  | 0 => {w : List Bool | w = []}
  | n + 1 =>
      {w : List Bool |
        w.length = n + 1 ∧ isOneDecreasing w = true ∧ startsWithZero w}

def Dset (n r : Nat) : Set (List Bool) :=
  {w : List Bool |
    ∃ j, 1 ≤ j ∧ j ≤ (r - 1) / 2 ∧
      ∃ z, z ∈ Zset (n - r) ∧
        w = (zeros (r - j) ++ ones j) ++ z}

def setUnion (A B : Set (List Bool)) : Set (List Bool) :=
  {w : List Bool | w ∈ A ∨ w ∈ B}

def setDiff (A B : Set (List Bool)) : Set (List Bool) :=
  {w : List Bool | w ∈ A ∧ w ∉ B}

def singletonWord (w : List Bool) : Set (List Bool) :=
  {u : List Bool | u = w}

def hammingDistance (u v : List Bool) : Nat :=
  ((u.zip v).filter (fun p => p.1 != p.2)).length

def consecutiveGray (d : Nat) : List (List Bool) -> Prop
  | [] => True
  | x :: [] => True
  | x :: y :: xs =>
      hammingDistance x y ≤ d ∧ consecutiveGray d (y :: xs)

def isGrayCodeFor (d : Nat) (A : Set (List Bool))
    (L : List (List Bool)) : Prop :=
  L.Nodup ∧ (∀ w, w ∈ L ↔ w ∈ A) ∧ consecutiveGray d L

def firstWord : List (List Bool) -> List Bool
  | [] => []
  | x :: _ => x

def lastWord : List (List Bool) -> List Bool
  | [] => []
  | x :: [] => x
  | _ :: xs => lastWord xs

def hasGrayWithEnds (A : Set (List Bool))
    (u v : List Bool) : Prop :=
  ∃ L, isGrayCodeFor 1 A L ∧ firstWord L = u ∧ lastWord L = v

def w001star (n : Nat) : List Bool :=
  periodic001 n

def w0ThenStar (n : Nat) : List Bool :=
  fillStar001 [false] n

def w0pow1Star (a n : Nat) : List Bool :=
  fillStar001 (zeros a ++ [true]) n

def w0pow10Star (a n : Nat) : List Bool :=
  fillStar001 (zeros a ++ [true, false]) n

def w0010Star (n : Nat) : List Bool :=
  fillStar001 [false, false, true, false] n

def w0pow1000 (a : Nat) : List Bool :=
  zeros a ++ [true, false, false, false]

def w0pow100 (a : Nat) : List Bool :=
  zeros a ++ [true, false, false]

def w0pow10 (a : Nat) : List Bool :=
  zeros a ++ [true, false]

def w0pow1 (a : Nat) : List Bool :=
  zeros a ++ [true]

def claim_1 : Prop :=
  ∀ (n r : Nat) (Zcod : Nat -> List (List Bool)),
    r % 4 = 3 →
    3 < n →
    3 ≤ r →
    r ≤ n →
    (∀ k, (1 ≤ k ∧ k < n) →
      isGrayCodeFor 1 (Zset k) (Zcod k) ∧
      firstWord (Zcod k) = w0ThenStar k ∧
      lastWord (Zcod k) = w001star k) →
    ((r = 3 →
        hasGrayWithEnds (Dset n 3) (w0010Star n) (w001star n)) ∧
     (r = n - 2 →
        hasGrayWithEnds
          (setUnion (Dset n (n - 2)) (Dset n (n - 3)))
          (w0pow1000 (n - 4))
          (w0pow100 (n - 3))) ∧
     (r = n - 1 →
        hasGrayWithEnds
          (setDiff
            (setUnion
              (setUnion (Dset n n) (Dset n (n - 1)))
              (Dset n (n - 2)))
            (singletonWord (w0pow1 (n - 1))))
          (w0pow100 (n - 3))
          (w0pow10 (n - 2))) ∧
     (r = n →
        hasGrayWithEnds
          (setUnion (Dset n n) (Dset n (n - 1)))
          (w0pow10 (n - 2))
          (w0pow1 (n - 1))) ∧
     (¬ (r = 3 ∨ r = n - 2 ∨ r = n - 1 ∨ r = n) →
        hasGrayWithEnds
          (setUnion (Dset n r) (Dset n (r - 1)))
          (w0pow10Star (r - 1) n)
          (w0pow1Star (r - 1) n)))

end Audit.A10326s1
