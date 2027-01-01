import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3722s24

def mOf (t : ℕ) : ℕ := 8 * t + 4

def nOf (t : ℕ) : ℕ := 2 ^ (8 * t + 4) + 1

def twoPowMOf (t : ℕ) : ℕ := 2 ^ (8 * t + 4)

def bOf (t : ℕ) : ℕ :=
  2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 2 ^ (4 * t + 1)

def delta1 (t : ℕ) : ℕ := (3 * nOf t) / 17

def delta2 (t : ℕ) : ℕ :=
  if t = 1 then
    delta1 t - 6
  else
    delta1 t - (delta1 t + 45) / 128

def delta3 (t : ℕ) : ℕ :=
  if t = 1 then
    delta2 t - 24
  else
    delta2 t - 90

def delta4 (t : ℕ) : ℕ :=
  if t = 1 then
    delta3 t - 2
  else if t = 2 then
    delta3 t - 6
  else
    delta3 t - 22950

def delta5 (t : ℕ) : ℕ :=
  if t = 1 then
    delta4 t - 38
  else if t = 2 then
    delta4 t - 384
  else
    delta4 t - 90

def deltaAt (t i : ℕ) : ℕ :=
  if i = 1 then
    delta1 t
  else if i = 2 then
    delta2 t
  else if i = 3 then
    delta3 t
  else if i = 4 then
    delta4 t
  else
    delta5 t

def cyclotomicCoset (n x : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun e : ℕ => (x * 2 ^ e) % n)

def definingSet (n d b : ℕ) : Finset ℕ :=
  (Finset.Icc b (b + d - 2)).biUnion (fun x : ℕ => cyclotomicCoset n x)

def bchDim (n d b : ℕ) : ℕ :=
  n - (definingSet n d b).card

def hammingWeight (n : ℕ) (v : Fin n → ZMod 2) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => v i ≠ 0)).card

noncomputable def evalWord (n : ℕ) (v : Fin n → ZMod 2)
    (alpha : AlgebraicClosure (ZMod 2)) : AlgebraicClosure (ZMod 2) :=
  ∑ i : Fin n,
    (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) (v i)) *
      alpha ^ (i : ℕ)

noncomputable def bchParameters (n d b k dist : ℕ) : Prop :=
  bchDim n d b = k ∧
    ∀ (xi : AlgebraicClosure (ZMod 2)),
      IsPrimitiveRoot xi n →
        ∀ (v : Fin n → ZMod 2),
          v ≠ 0 →
            (∀ j : ℕ, j ∈ definingSet n d b → evalWord n v (xi ^ j) = 0) →
              dist ≤ hammingWeight n v

def narrowConclusion (t δ : ℕ) : Prop :=
  ((2 ^ (4 * t + 2) + 3 ≤ δ ∧
      δ ≤ 2 ^ (4 * t + 3) - 5) →
    bchParameters (nOf t) δ 1
      (nOf t - mOf t * δ + 3 * mOf t) δ) ∧
  ((2 ^ (4 * t + 3) + 5 ≤ δ ∧
      δ ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) - 3) →
    bchParameters (nOf t) δ 1
      (nOf t - mOf t * δ + 11 * mOf t) δ) ∧
  ((2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) + 3 ≤ δ ∧
      δ ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) - 3) →
    bchParameters (nOf t) δ 1
      (nOf t - mOf t * δ + 15 * mOf t) δ) ∧
  ((2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 5 ≤ δ ∧
      δ ≤ bOf t - 3) →
    bchParameters (nOf t) δ 1
      (nOf t - mOf t * δ + 21 * mOf t) δ) ∧
  ((bOf t - 1 ≤ δ ∧ δ ≤ bOf t + 3) →
    bchParameters (nOf t) δ 1
      (nOf t - mOf t * bOf t + 22 * mOf t) (bOf t + 3)) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
    (deltaAt t (i + 1) + 2 ≤ δ ∧ δ ≤ deltaAt t i) →
      bchParameters (nOf t) δ 1
        (2 * mOf t * (i - 1) + 9) (deltaAt t i)) ∧
  ((delta1 t + 2 ≤ δ ∧ δ ≤ nOf t) →
    bchParameters (nOf t) δ 1 1 (nOf t))

def nonNarrowConclusion (t δ : ℕ) : Prop :=
  ((2 ^ (4 * t + 2) + 3 ≤ δ ∧
      δ ≤ 2 ^ (4 * t + 3) - 5) →
    bchParameters (nOf t) (δ + 1) 0
      (twoPowMOf t - mOf t * δ + 3 * mOf t) (2 * δ)) ∧
  ((2 ^ (4 * t + 3) + 5 ≤ δ ∧
      δ ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) - 5) →
    bchParameters (nOf t) (δ + 1) 0
      (twoPowMOf t - mOf t * δ + 11 * mOf t) (2 * δ)) ∧
  ((2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) + 3 ≤ δ ∧
      δ ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) - 3) →
    bchParameters (nOf t) (δ + 1) 0
      (twoPowMOf t - mOf t * δ + 15 * mOf t) (2 * δ)) ∧
  ((2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 5 ≤ δ ∧
      δ ≤ bOf t - 3) →
    bchParameters (nOf t) (δ + 1) 0
      (twoPowMOf t - mOf t * δ + 21 * mOf t) (2 * δ)) ∧
  ((bOf t - 1 ≤ δ ∧ δ ≤ bOf t + 3) →
    bchParameters (nOf t) (δ + 1) 0
      (twoPowMOf t - mOf t * bOf t + 22 * mOf t) (2 * (bOf t + 3))) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
    (deltaAt t (i + 1) + 2 ≤ δ ∧ δ ≤ deltaAt t i) →
      bchParameters (nOf t) (δ + 1) 0
        (2 * mOf t * (i - 1) + 8) (2 * deltaAt t i))

def claim_1 : Prop :=
  ∀ (t δ : ℕ), 1 ≤ t → δ % 2 = 1 →
    narrowConclusion t δ ∧ nonNarrowConclusion t δ

end Audit.A3722s24
