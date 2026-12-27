import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10055s1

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

def coset3 (m t : ℕ) : Finset ℕ :=
  (Finset.range m).image (fun j => (t * 3^j) % length3 m)

def claim_1 : Prop :=
  ∀ m e : ℕ, 0 < m → 1 ≤ e → e ≤ length3 m →
    e % length3 m ∉ coset3 m 1 → (coset3 m e).card = m →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 3) K] (a : K),
      Fintype.card K = 3^m → a ≠ 0 → IsPrimitiveRoot a (length3 m) →
      (hasParams K a m e ↔ Even e ∧
        (∀ x : K, (x+1)^e + x^e + 1 = 0 ↔ x = 1) ∧
        (∀ x : K, (x+1)^e - x^e - 1 = 0 ↔ x = 0))

end Audit.A10055s1
