import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s83

open Classical in
noncomputable def wordDegree (p : ℕ) [Fact (Nat.Prime p)]
    (u : {x : ZMod p // x ≠ 0} → ZMod p) : ℕ :=
  sInf {d : ℕ | ∃ f : Polynomial (ZMod p), f.natDegree = d ∧
    ∀ i : {x : ZMod p // x ≠ 0}, f.eval i.val = u i}

def rsCode (p k : ℕ) [Fact (Nat.Prime p)] :
    Set ({x : ZMod p // x ≠ 0} → ZMod p) :=
  {w | ∃ f : Polynomial (ZMod p), f.natDegree ≤ k - 1 ∧
    ∀ i : {x : ZMod p // x ≠ 0}, w i = f.eval i.val}

noncomputable def wordDist (p : ℕ) [Fact (Nat.Prime p)]
    (u v : {x : ZMod p // x ≠ 0} → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i : {x : ZMod p // x ≠ 0} => u i ≠ v i)).card

noncomputable def codeDist (p k : ℕ) [Fact (Nat.Prime p)]
    (u : {x : ZMod p // x ≠ 0} → ZMod p) : ℕ :=
  sInf {d : ℕ | ∃ v ∈ rsCode p k, wordDist p u v = d}

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ), 1 ≤ k → k ≤ p - 1 →
    {u : {x : ZMod p // x ≠ 0} → ZMod p | wordDegree p u = k} =
      {u : {x : ZMod p // x ≠ 0} → ZMod p | codeDist p k u = (p - 1) - k}

end Audit.A3269s83
