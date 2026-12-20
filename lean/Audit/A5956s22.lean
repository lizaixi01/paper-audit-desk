import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5956s22

open Polynomial

-- Each tuple gives the exponent of lambda, k, the exponent of a,
-- and the exponent in the displayed polynomial factor, in print order.
def printedFive : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1,3,4,5), (5,3,23,5), (9,3,6,21), (13,3,1,14),
   (17,3,2,13), (21,3,3,9), (3,1,0,15), (7,1,1,11),
   (11,1,2,7), (15,1,3,3), (19,1,4,23), (23,1,5,19)]

def printedSix : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2,1,23,5), (6,1,6,15), (10,1,1,1),
   (14,1,2,23), (18,1,3,18), (22,1,4,11)]

-- The class in the caption uses Theorem 3.2(ii) in exponent coordinates.
def printedRow {F : Type} [Field F] (ξ : F) (r m k a : ℕ)
    (ι : Type) (g : ι → Polynomial F) (d : ι → ℕ) : Prop :=
  let f : Polynomial F := X ^ 20 - C (ξ ^ m)
  let code : ι → Ideal (AdjoinRoot f) :=
    fun i => Ideal.span {AdjoinRoot.mk f (g i)}
  Nat.gcd (Nat.gcd m 20) 24 = Nat.gcd (Nat.gcd r 20) 24 ∧
  (ξ ^ a) ^ 20 * ξ ^ m = ξ ^ (r * k) ∧
  (∀ i, g i ∣ f ∧ Nat.card ↥(code i) = 25 ^ (20 - d i)) ∧
  Function.Surjective code

-- Table 6 uses j_o in the size column for the first index j_0.
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 25 →
  ∀ ξ : F, IsPrimitiveRoot ξ 24 →
  (∀ m k a b : ℕ, (m,k,a,b) ∈ printedFive →
    printedRow ξ 3 m k a (Fin 6)
      (fun j => (X ^ 4 - C (ξ ^ b)) ^ j.val)
      (fun j => 4 * j.val)) ∧
  (∀ m k a b : ℕ, (m,k,a,b) ∈ printedSix →
    printedRow ξ 6 m k a (Fin 6 × Fin 6)
      (fun j => (X ^ 2 - C (ξ ^ b)) ^ j.1.val * (X ^ 2 + C (ξ ^ b)) ^ j.2.val)
      (fun j => 2 * j.1.val + 2 * j.2.val))

end Audit.A5956s22
