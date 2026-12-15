import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s83

def is_codeword (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ)
    (u : (ZMod p)ˣ → ZMod p) : Prop :=
  ∃ f : Polynomial (ZMod p), f.degree ≤ ↑(k - 1) ∧
    ∀ x : (ZMod p)ˣ, Polynomial.eval (x : ZMod p) f = u x

def hamming_dist (p : ℕ) [Fact (Nat.Prime p)]
    (u v : (ZMod p)ˣ → ZMod p) : ℕ :=
  Finset.card (Finset.univ.filter (fun x : (ZMod p)ˣ => u x ≠ v x))

def is_deep_hole (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ)
    (u : (ZMod p)ˣ → ZMod p) : Prop :=
  (∀ v : (ZMod p)ˣ → ZMod p, is_codeword p k v →
    p - 1 - k ≤ hamming_dist p u v) ∧
  ∃ v : (ZMod p)ˣ → ZMod p, is_codeword p k v ∧
    hamming_dist p u v = p - 1 - k

def has_associated_degree (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ)
    (u : (ZMod p)ˣ → ZMod p) : Prop :=
  ∃ f : Polynomial (ZMod p), f.degree ≤ ↑((p - 1) - 1) ∧
    f.degree = ↑k ∧
    ∀ x : (ZMod p)ˣ, Polynomial.eval (x : ZMod p) f = u x

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ),
    1 ≤ k → k ≤ p - 1 →
    ∀ u : (ZMod p)ˣ → ZMod p,
      is_deep_hole p k u ↔ has_associated_degree p k u

end Audit.A3348s83
