import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s84

def pt (p : ℕ) (n : ℕ) (i : Fin n) : ZMod p := ((i.val + 1 : ℕ) : ZMod p)

def wordDegreeEq (p n : ℕ) (u : Fin n → ZMod p) (k : ℕ) : Prop :=
  ∃ f : Polynomial (ZMod p), f.natDegree = k ∧ ∀ i : Fin n, f.eval (pt p n i) = u i

def isCodeword (p n : ℕ) (v : Fin n → ZMod p) (k : ℕ) : Prop :=
  ∃ f : Polynomial (ZMod p), f.natDegree ≤ k - 1 ∧ ∀ i : Fin n, f.eval (pt p n i) = v i

def hammingDist (p n : ℕ) (u v : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card

def isDeepHole (p n : ℕ) (u : Fin n → ZMod p) (k : ℕ) : Prop :=
  (∃ v : Fin n → ZMod p, isCodeword p n v k ∧ hammingDist p n u v = n - k) ∧
    ∀ v : Fin n → ZMod p, isCodeword p n v k → n - k ≤ hammingDist p n u v

def chengMurrayConjecture (p k : ℕ) : Prop :=
  ∀ u : Fin (p - 1) → ZMod p, wordDegreeEq p (p - 1) u k ↔ isDeepHole p (p - 1) u k

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p → k ≤ p - 1 →
    chengMurrayConjecture p k

end Audit.A3269s84
