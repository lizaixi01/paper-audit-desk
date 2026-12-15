import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s8

def spinValues : Set Int := {-1, 1}

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def spinAt (s : List Int) (i : ℕ) : Int :=
  s.getD i 0

def fixedSpin (N m i : ℕ) : Bool :=
  i < m || N - m ≤ i

def correlation (s : List Int) (k : ℕ) : Int :=
  sumInt
    (List.map
      (fun i => spinAt s i * spinAt s (i + k))
      (List.range (s.length - k)))

def fixedCorrelation (s : List Int) (N m k : ℕ) : Int :=
  sumInt
    (List.map
      (fun i =>
        if fixedSpin N m i && fixedSpin N m (i + k) then
          spinAt s i * spinAt s (i + k)
        else
          0)
      (List.range (N - k)))

def freeProductCount (N m k : ℕ) : Int :=
  (N : Int) - (k : Int)
    - 2 * max ((m : Int) - (k : Int)) 0
    - max ((k : Int) - (N : Int) + 2 * (m : Int)) 0

def correlationLowerBound (N k : ℕ) : Int :=
  ((N : Int) - (k : Int)) % 2

def freeSequence (s : List Int) (N m : ℕ) (q : ℕ) : List Int :=
  List.map
    (fun i =>
      if fixedSpin N m i then
        spinAt s i
      else if (q / 2 ^ (i - m)) % 2 = 1 then
        1
      else
        -1)
    (List.range N)

def minFreeAbsCorrelation (s : List Int) (N m k : ℕ) : Int :=
  List.foldl
    (fun acc value => min acc value)
    0
    (List.map
      (fun q => |correlation (freeSequence s N m q) k|)
      (List.range (2 ^ (N - 2 * m))))

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s : List Int),
    s.length = N →
    (∀ i : ℕ, i < s.length → spinAt s i ∈ spinValues) →
    m ≤ N →
    2 * m ≤ N →
    k < N →
    (N - m ≤ k →
      fixedCorrelation s N m k = correlation s k) ∧
    max (correlationLowerBound N k)
        (|fixedCorrelation s N m k| - freeProductCount N m k) ≤
      minFreeAbsCorrelation s N m k

end Audit.A3489s8
