import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s84

noncomputable def interpPoly (p : ℕ) [Fact p.Prime] (u : {x : ZMod p // x ≠ 0} → ZMod p) : Polynomial (ZMod p) :=
  ∑ x : {x : ZMod p // x ≠ 0}, Polynomial.C (u x * (∏ y ∈ Finset.univ.filter (fun y => y ≠ x), (x.1 - y.1))⁻¹) * ∏ y ∈ Finset.univ.filter (fun y => y ≠ x), (Polynomial.X - Polynomial.C y.1)

def hammingDist (p : ℕ) [Fact p.Prime] (u v : {x : ZMod p // x ≠ 0} → ZMod p) : ℕ :=
  (Finset.univ.filter (fun x => u x ≠ v x)).card

def isCodewordValue (p k : ℕ) [Fact p.Prime] (v : {x : ZMod p // x ≠ 0} → ZMod p) : Prop :=
  ∃ f : Polynomial (ZMod p), f.natDegree ≤ k - 1 ∧ ∀ x : {x : ZMod p // x ≠ 0}, v x = Polynomial.eval x.1 f

def deepHole (p k : ℕ) [Fact p.Prime] (u : {x : ZMod p // x ≠ 0} → ZMod p) : Prop :=
  (∀ v : {x : ZMod p // x ≠ 0} → ZMod p, isCodewordValue p k v → p - 1 - k ≤ hammingDist p u v) ∧
    ∃ v : {x : ZMod p // x ≠ 0} → ZMod p, isCodewordValue p k v ∧ hammingDist p u v = p - 1 - k

def claim_1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, B < p → 1 ≤ k → k ≤ p - 1 →
    ∀ u : {x : ZMod p // x ≠ 0} → ZMod p,
      ((@interpPoly p ⟨hp⟩ u).natDegree = k ↔ @deepHole p k ⟨hp⟩ u)

end Audit.A3348s84
