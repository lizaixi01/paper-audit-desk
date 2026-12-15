import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1736s1

def feasibleSeq (n : ℕ) (d : Fin n → ℕ) : Prop :=
  ∃ a : Fin n → Fin n → Bool,
    (∀ i j, a i j = a j i) ∧
    (∀ i, a i i = false) ∧
    ∀ i, (Finset.univ.filter (fun j => a i j = true)).card = d i

def numDeg1 (n : ℕ) (d : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => d i = 1)).card

def halfEdgeMatchings (N : ℕ) : Finset (Fin N → Fin N) :=
  Finset.univ.filter (fun f => (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x))

def oneEdgeCompCount (n N : ℕ) (d : Fin n → ℕ) (vert : Fin N → Fin n)
    (f : Fin N → Fin N) : ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin N =>
    p.1 < p.2 ∧ f p.1 = p.2 ∧ d (vert p.1) = 1 ∧ d (vert p.2) = 1)).card

noncomputable def configExpectedOneEdgeComps (n N : ℕ) (d : Fin n → ℕ)
    (vert : Fin N → Fin n) : ℝ :=
  (((halfEdgeMatchings N).sum (fun f => oneEdgeCompCount n N d vert f) : ℕ) : ℝ)
    / ((halfEdgeMatchings N).card : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (n m : ℕ) (d : Fin n → ℕ),
    feasibleSeq n d →
    (∀ i, d i ≠ 0) →
    (∑ i, d i) = 2 * m →
    ∀ (vert : Fin (2 * m) → Fin n),
      (∀ i, (Finset.univ.filter (fun h => vert h = i)).card = d i) →
      configExpectedOneEdgeComps n (2 * m) d vert
        = ((Nat.choose (numDeg1 n d) 2 : ℕ) : ℝ) / ((m : ℝ) - 1)

end Audit.A1736s1
