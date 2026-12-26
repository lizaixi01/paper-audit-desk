import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9809s1

def bin (m k : ℤ) : ℤ :=
  if m < 0 ∨ k < 0 then 0 else (m.toNat.choose k.toNat : ℤ)

def claim_1 : Prop :=
  ∀ N a b j : ℕ, a + b ≤ N → 1 ≤ j →
  ∀ F H : Finset (Finset (Fin N)),
  (∀ s ∈ F, s.card = a) → (∀ t ∈ H, t.card = b) →
  (∀ s ∈ F, ∀ t ∈ H, ∃ i, i ∈ s ∧ i ∈ t) →
    let n : ℤ := N
    let x : ℤ := a
    let y : ℤ := b
    let t : ℤ := j
    let f : ℤ := F.card
    let p := bin (n-t) (x-t)
    ((x < y ∧ p ≤ f) ∨
     (x ≥ y ∧ p ≤ f ∧ f ≤ bin (n+y-1-x) (y-1) + bin (n+y-2-x) (y-1)) ∨
     (x ≥ y ∧ bin (n-x+y-3) (y-3) + bin (n-x+y-4) (y-3) ≤ f ∧ f ≤ p)) →
    f + (H.card : ℤ) ≤ bin n y + p - bin (n-t) y

end Audit.A9809s1
