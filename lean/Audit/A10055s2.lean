import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10055s2

open Polynomial
open scoped Classical

def length3 (m : ℕ) : ℕ := 3^m - 1

def code (K : Type) [Field K] [Algebra (ZMod 3) K] (a : K) (m e : ℕ)
    (c : Fin (length3 m) → ZMod 3) : Prop :=
  minpoly (ZMod 3) a * minpoly (ZMod 3) (a ^ e) ∣
    ∑ i : Fin (length3 m), Polynomial.C (c i) * Polynomial.X ^ (i.val)

def weight {n : ℕ} (c : Fin n → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

def hasParams (K : Type) [Field K] [Algebra (ZMod 3) K] (a : K) (m e : ℕ) : Prop :=
  let n := length3 m
  let W := code K a m e
  2*m ≤ n ∧ Nat.card {c // W c} = 3^(n - 2*m) ∧
  (∀ c, W c → c ≠ 0 → 4 ≤ weight c) ∧
  ∃ c, W c ∧ weight c = 4

def sphereExcludesFive (m : ℕ) : Prop :=
  let n := length3 m
  3^n < 3^(n-2*m) * (1 + 2*n + 4*n.choose 2)

def claim_1 : Prop :=
  ∀ m h : ℕ, Nat.Prime m → 5 ≤ m → h ≤ m-1 →
    ((m ≠ 5 ∧ 2*h = m+3) ∨ 2*h+3 = m ∨ (m%3 = 2 ∧ 3*h = m+1)) →
    let e := (3^(m-1)-1)/2 + 3^h + 1
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 3) K] (a : K),
      Fintype.card K = 3^m → a ≠ 0 → IsPrimitiveRoot a (length3 m) →
      hasParams K a m e ∧ sphereExcludesFive m

end Audit.A10055s2
