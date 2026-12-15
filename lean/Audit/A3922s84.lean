import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s84

def Dset (p : ℕ) : Finset (ZMod p) :=
  ((Finset.range p).image (fun i : ℕ => (i : ZMod p))).filter (fun x : ZMod p => x ≠ 0)

def isCodeword (p k : ℕ) (v : ZMod p → ZMod p) : Prop :=
  ∃ f : Polynomial (ZMod p), f.natDegree ≤ k - 1 ∧
    ∀ x : ZMod p, x ∈ Dset p → Polynomial.eval x f = v x

def wordDist (p : ℕ) (u v : ZMod p → ZMod p) : ℕ :=
  ((Dset p).filter (fun x : ZMod p => u x ≠ v x)).card

def isDeepHole (p k : ℕ) (u : ZMod p → ZMod p) : Prop :=
  (∃ v : ZMod p → ZMod p, isCodeword p k v ∧ wordDist p u v = (p - 1) - k) ∧
    ∀ v : ZMod p → ZMod p, isCodeword p k v → (p - 1) - k ≤ wordDist p u v

def interpDegEq (p k : ℕ) (u : ZMod p → ZMod p) : Prop :=
  ∃ f : Polynomial (ZMod p), f.natDegree = k ∧ f.natDegree ≤ (p - 1) - 1 ∧
    ∀ x : ZMod p, x ∈ Dset p → Polynomial.eval x f = u x

def claim_1 : Prop :=
  ∃ N : ℕ → ℕ, ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, Nat.Prime p → N k < p → k ≤ p - 1 →
    ∀ u : ZMod p → ZMod p, isDeepHole p k u ↔ interpDegEq p k u

end Audit.A3922s84
