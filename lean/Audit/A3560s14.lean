import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s14

def degOf {n : Nat} (adj : Fin n -> Fin n -> Nat) (v : Fin n) : Nat :=
  ∑ w : Fin n, adj v w

def lapInt {n : Nat} (adj : Fin n -> Fin n -> Nat) (f : Fin n -> Int) (v : Fin n) : Int :=
  ∑ w : Fin n, (adj v w : Int) * (f v - f w)

def chiOf {n : Nat} (A : Finset (Fin n)) (v : Fin n) : Int :=
  if v ∈ A then 1 else 0

def outdegOf {n : Nat} (adj : Fin n -> Fin n -> Nat) (A : Finset (Fin n)) (v : Fin n) : Nat :=
  ∑ w ∈ Finset.univ \ A, adj v w

def qReduced {n : Nat} (adj : Fin n -> Fin n -> Nat) (q : Fin n) (D : Fin n -> Int) : Prop :=
  (∀ v : Fin n, v ≠ q -> 0 ≤ D v) ∧
    ∀ A : Finset (Fin n), A.Nonempty -> (∀ v : Fin n, v ∈ A -> v ≠ q) ->
      ∃ v : Fin n, v ∈ A ∧ D v < (outdegOf adj A v : Int)

inductive Reach {n : Nat} (adj : Fin n -> Fin n -> Nat) : Fin n -> Fin n -> Prop where
  | refl (v : Fin n) : Reach adj v v
  | step {a b c : Fin n} : adj a b ≠ 0 -> Reach adj b c -> Reach adj a c

def lapMatrixRat {n : Nat} (adj : Fin n -> Fin n -> Nat) : Matrix (Fin n) (Fin n) Rat :=
  Matrix.of fun i j => if i = j then (degOf adj i : Rat) else -(adj i j : Rat)

def groundedMatrix {n : Nat} (adj : Fin n -> Fin n -> Nat) (q : Fin n) : Matrix (Fin n) (Fin n) Rat :=
  Matrix.of fun i j =>
    if i = q then (if j = q then 1 else 0)
    else if j = q then 0
    else (lapMatrixRat adj) i j

noncomputable def jfun {n : Nat} (adj : Fin n -> Fin n -> Nat) (q p v : Fin n) : Rat :=
  ((groundedMatrix adj q)⁻¹) v p - ((groundedMatrix adj q)⁻¹) v q

noncomputable def bfun {n : Nat} (adj : Fin n -> Fin n -> Nat) (q : Fin n) (D : Fin n -> Int) : Rat :=
  ∑ v : Fin n, ∑ p : Fin n, jfun adj q p v * (D v : Rat)

def Kplus {n : Nat} (adj : Fin n -> Fin n -> Nat) : Fin n -> Int :=
  fun v => (degOf adj v : Int) - 1

noncomputable def step1Of {n : Nat} (adj : Fin n -> Fin n -> Nat) (q : Fin n) (D : Fin n -> Int) : Fin n -> Int :=
  fun v =>
    D v - lapInt adj
      (fun u => ⌊∑ w : Fin n, ((groundedMatrix adj q)⁻¹) u w * (D w : Rat)⌋) v

def step2Next {n : Nat} (adj : Fin n -> Fin n -> Nat) (q : Fin n) (D : Fin n -> Int) : Option (Fin n -> Int) :=
  let S : Finset (Fin n) := Finset.univ.filter fun v => v ≠ q ∧ D v < 0
  if h : S.Nonempty then
    some fun v => D v + lapInt adj (chiOf {S.min' h}) v
  else
    none

def dharRemoveOne {n : Nat} (adj : Fin n -> Fin n -> Nat) (D : Fin n -> Int) (A : Finset (Fin n)) : Finset (Fin n) :=
  let S : Finset (Fin n) := A.filter fun v => D v < (outdegOf adj A v : Int)
  if h : S.Nonempty then A.erase (S.min' h) else A

def dharIter {n : Nat} (adj : Fin n -> Fin n -> Nat) (D : Fin n -> Int) : Nat -> Finset (Fin n) -> Finset (Fin n)
  | 0, A => A
  | (k + 1), A => dharIter adj D k (dharRemoveOne adj D A)

def dharSet {n : Nat} (adj : Fin n -> Fin n -> Nat) (q : Fin n) (D : Fin n -> Int) : Finset (Fin n) :=
  dharIter adj D (n + 1) (Finset.univ \ {q})

def step3Next {n : Nat} (adj : Fin n -> Fin n -> Nat) (q : Fin n) (D : Fin n -> Int) : Option (Fin n -> Int) :=
  let A : Finset (Fin n) := dharSet adj q D
  if h : A.Nonempty then
    some fun v => D v - lapInt adj (chiOf A) v
  else
    none

inductive Runs {V : Type} (next : (V -> Int) -> Option (V -> Int)) : (V -> Int) -> (V -> Int) -> Nat -> Prop where
  | refl (D : V -> Int) : Runs next D D 0
  | step {D E F : V -> Int} {k : Nat} : next D = some E -> Runs next E F k -> Runs next D F (k + 1)

def claim_1 : Prop :=
  ∀ (n : Nat) (adj : Fin n -> Fin n -> Nat),
    (∀ i j : Fin n, adj i j = adj j i) ->
    (∀ i : Fin n, adj i i = 0) ->
    (∀ u v : Fin n, Reach adj u v) ->
    ∀ (q : Fin n) (D : Fin n -> Int),
      let D1 : Fin n -> Int := step1Of adj q D
      (∃ (D2 : Fin n -> Int) (c : Nat),
        Runs (step2Next adj q) D1 D2 c ∧
        step2Next adj q D2 = none ∧
        (c : Rat) ≤ bfun adj q (Kplus adj - D1)) ∧
      (∀ (D2 : Fin n -> Int) (c2 : Nat),
        Runs (step2Next adj q) D1 D2 c2 ->
        step2Next adj q D2 = none ->
        ∃ (D3 : Fin n -> Int) (c3 : Nat),
          Runs (step3Next adj q) D2 D3 c3 ∧
          step3Next adj q D3 = none ∧
          (c3 : Rat) ≤ bfun adj q D2 ∧
          qReduced adj q D3)

end Audit.A3560s14
