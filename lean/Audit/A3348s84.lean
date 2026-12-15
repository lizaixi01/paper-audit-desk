import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s84

open Classical in
noncomputable def rsPoints (p : ℕ) [NeZero p] : Finset (ZMod p) := Finset.univ.erase 0

noncomputable def rsCode (p k : ℕ) [Fact (Nat.Prime p)] :
    Set (↥(rsPoints p) → ZMod p) :=
  {v | ∃ f : Polynomial (ZMod p), f.natDegree ≤ k - 1 ∧
    ∀ x : ↥(rsPoints p), f.eval x.val = v x}

open Classical in
noncomputable def hammingDist (p : ℕ) [Fact (Nat.Prime p)]
    (u v : ↥(rsPoints p) → ZMod p) : ℕ :=
  (Finset.univ.filter (fun x => u x ≠ v x)).card

def wordDegreeEq (p k : ℕ) [Fact (Nat.Prime p)]
    (u : ↥(rsPoints p) → ZMod p) : Prop :=
  ∃ f : Polynomial (ZMod p), f.natDegree = k ∧
    ∀ x : ↥(rsPoints p), f.eval x.val = u x

noncomputable def isDeepHole (p k : ℕ) [Fact (Nat.Prime p)]
    (u : ↥(rsPoints p) → ZMod p) : Prop :=
  (∃ v ∈ rsCode p k, hammingDist p u v = p - 1 - k) ∧
    ∀ v ∈ rsCode p k, p - 1 - k ≤ hammingDist p u v

def claim_1 : Prop :=
  ∃ C : ℕ → ℕ, ∀ (k p : ℕ) [Fact (Nat.Prime p)],
    1 ≤ k → k ≤ p - 1 → C k ≤ p →
      ∀ u : ↥(rsPoints p) → ZMod p,
        isDeepHole p k u ↔ wordDegreeEq p k u

end Audit.A3348s84
