import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s29

open Finset

def r1 (q p i : ℕ) : ℤ := -(-1:ℤ)^(i/p)*((q/p-1).choose (i/p):ℤ)
def S {F : Type} [Field F] [DecidableEq F] [Fintype F] (p : ℕ) (k : ℤ) (b : F) : ℤ :=
  if 0 ≤ k then ∑ i ∈ range (k.toNat+1) with (↑(i:ℕ):F)=b, r1 (Fintype.card F) p i else 0
def binom (a j : ℤ) : ℤ := if 0 ≤ j then Ring.choose a j.toNat else 0
def claim_1 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
  ∀ (k : ℤ) (b : F), S p k b ≤ binom ((Fintype.card F/p:ℕ)-2:ℤ) (k/(p:ℤ))

end Audit.A3922s29
