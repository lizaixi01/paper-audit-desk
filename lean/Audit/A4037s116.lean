import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s116

open scoped Classical

inductive GF4 : Type
  | zero
  | one
  | omega
  | omega2
  deriving DecidableEq

def gf4Add : GF4 → GF4 → GF4
  | .zero, x => x
  | x, .zero => x
  | .one, .one => .zero
  | .omega, .omega => .zero
  | .omega2, .omega2 => .zero
  | .one, .omega => .omega2
  | .omega, .one => .omega2
  | .one, .omega2 => .omega
  | .omega2, .one => .omega
  | .omega, .omega2 => .one
  | .omega2, .omega => .one

def gf4Mul : GF4 → GF4 → GF4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, x => x
  | x, .one => x
  | .omega, .omega => .omega2
  | .omega, .omega2 => .one
  | .omega2, .omega => .one
  | .omega2, .omega2 => .omega

def gf4Conj : GF4 → GF4
  | .zero => .zero
  | .one => .one
  | .omega => .omega2
  | .omega2 => .omega

def gf4Tr : GF4 → ZMod 2
  | .zero => 0
  | .one => 0
  | .omega => 1
  | .omega2 => 1

def vecAdd {ι : Type} (u v : ι → GF4) : ι → GF4 :=
  fun i => gf4Add (u i) (v i)

def vecSmul {ι : Type} (a : GF4) (u : ι → GF4) : ι → GF4 :=
  fun i => gf4Mul a (u i)

def vecZero {ι : Type} : ι → GF4 := fun _ => .zero

def traceInner {ι : Type} [Fintype ι] (u v : ι → GF4) : ZMod 2 :=
  ∑ i : ι, gf4Tr (gf4Mul (u i) (gf4Conj (v i)))

def hammingWeight {ι : Type} [Fintype ι] (u : ι → GF4) : ℕ :=
  (Finset.univ.filter (fun i : ι => u i ≠ .zero)).card

def isAdditive {ι : Type} (C : Set (ι → GF4)) : Prop :=
  vecZero ∈ C ∧ ∀ u ∈ C, ∀ v ∈ C, vecAdd u v ∈ C

def isGF4Linear {ι : Type} (C : Set (ι → GF4)) : Prop :=
  isAdditive C ∧ ∀ a : GF4, ∀ u ∈ C, vecSmul a u ∈ C

def dualCode {ι : Type} [Fintype ι] (C : Set (ι → GF4)) : Set (ι → GF4) :=
  {u | ∀ v ∈ C, traceInner u v = 0}

def isSelfOrthogonal {ι : Type} [Fintype ι] (C : Set (ι → GF4)) : Prop :=
  ∀ u ∈ C, u ∈ dualCode C
def extLen (m : ℕ) : ℕ :=
  if Even m then ∑ i ∈ Finset.range (m / 2 + 1), 2 ^ (2 * i)
  else ∑ i ∈ Finset.Icc 1 ((m - 1) / 2), 2 ^ (2 * i + 1)

def claim_1 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let n := extLen m
    ∃ C : Finset (Fin n → GF4),
      isAdditive (C : Set (Fin n → GF4)) ∧
      isSelfOrthogonal (C : Set (Fin n → GF4)) ∧
      C.card = 2 ^ (m + 2) ∧
      (∀ w ∈ dualCode (C : Set (Fin n → GF4)), w ∉ C → 3 ≤ hammingWeight w) ∧
      ∀ x y : ℤ,
        (∑ c ∈ C, x ^ (n - hammingWeight c) * y ^ (hammingWeight c)) =
          if Even m then
            x ^ n + (2 ^ (m + 2) - 1 : ℤ) * x ^ (n - 2 ^ m) * y ^ (2 ^ m)
          else
            x ^ n + (2 ^ (m + 2) - 2 ^ m : ℤ) * x ^ (n - 2 ^ m + 2) * y ^ (2 ^ m - 2) +
              (2 ^ m - 1 : ℤ) * x ^ (n - 2 ^ m) * y ^ (2 ^ m)

end Audit.A4037s116
