import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s15

open scoped BigOperators Classical

abbrev GF3 : Type := ZMod 3

def hammingWeight {m : ℕ} (x : Fin m → GF3) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card

def inS (m k : ℕ) (x : Fin m → GF3) : Prop :=
  x ≠ 0 ∧ hammingWeight x ≤ k

noncomputable def g (m k : ℕ) (x : Fin m → GF3) : GF3 :=
  if inS m k x then 1 else 0

def dot (m : ℕ) (v x : Fin m → GF3) : GF3 :=
  ∑ i : Fin m, v i * x i

noncomputable def codeword (m k : ℕ) (u : GF3) (v : Fin m → GF3)
    (x : Fin m → GF3) : GF3 :=
  u * g m k x + dot m v x

noncomputable def codeSet (m k : ℕ) : Set ((Fin m → GF3) → GF3) :=
  {y | ∃ (u : GF3) (v : Fin m → GF3), y = codeword m k u v}

noncomputable def codewordWeight (m : ℕ)
    (y : (Fin m → GF3) → GF3) : ℕ :=
  (Finset.univ.filter
    (fun x : Fin m → GF3 => x ≠ 0 ∧ y x ≠ 0)).card

def coordinateCount (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin m → GF3 => x ≠ 0)).card

noncomputable def countWeight (m k w : ℕ) : ℕ :=
  (Finset.univ.filter
    (fun y : (Fin m → GF3) → GF3 =>
      y ∈ codeSet m k ∧ codewordWeight m y = w)).card

def lloyd (m k x : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (k + 1),
    (∑ j ∈ Finset.range (t + 1),
      (-1 : ℤ) ^ j * (2 : ℤ) ^ (t - j) *
        (Nat.choose x j : ℤ) *
        (Nat.choose (m - x) (t - j) : ℤ))

def rowWeight (m k i : ℕ) : ℤ :=
  (3 : ℤ) ^ m - (3 : ℤ) ^ (m - 1) + lloyd m k i - 1

def baseWeight (m : ℕ) : ℕ :=
  (3 : ℕ) ^ m - (3 : ℕ) ^ (m - 1)

def sumS (m k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, (2 : ℕ) ^ j * Nat.choose m j

def expectedCount (m k w : ℕ) : ℕ :=
  (if w = 0 then 1 else 0) +
  (∑ i ∈ Finset.Icc 1 m,
    if (w : ℤ) = rowWeight m k i then
      (2 : ℕ) ^ (i + 1) * Nat.choose m i
    else 0) +
  (if w = sumS m k then 2 else 0) +
  (if w = baseWeight m then (3 : ℕ) ^ m - 1 else 0)

def hasWeightDistribution (m k : ℕ) : Prop :=
  ∀ w : ℕ, countWeight m k w = expectedCount m k w

def claim_1 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k → k ≤ m →
    coordinateCount m = (3 : ℕ) ^ m - 1 ∧
    Module.finrank (ZMod 3)
      (Submodule.span (ZMod 3) (codeSet m k)) = m + 1 ∧
    hasWeightDistribution m k

end Audit.A2498s15
