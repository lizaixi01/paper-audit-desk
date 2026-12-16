import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2878s5

def completeMultipartiteEdges {n p : ℕ} (parts : Fin n → Fin p) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun xy => xy.1.val < xy.2.val ∧ parts xy.1 ≠ parts xy.2)

def edgeCount {n p : ℕ} (parts : Fin n → Fin p) : ℕ :=
  (completeMultipartiteEdges parts).card

def turanEdgeMax (n p : ℕ) : ℕ :=
  Finset.sup (Finset.univ : Finset (Fin n → Fin p)) (fun parts => edgeCount parts)

def editDistance {n p : ℕ} (parts turanParts : Fin n → Fin p) : ℕ :=
  ((completeMultipartiteEdges parts \ completeMultipartiteEdges turanParts) ∪
    (completeMultipartiteEdges turanParts \ completeMultipartiteEdges parts)).card

def claim_1 : Prop :=
  ∀ (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (t : ℝ) (ht : 0 ≤ t)
    (parts : Fin n → Fin p),
    (turanEdgeMax n p : ℝ) - 2 * t ≤ (edgeCount parts : ℝ) →
    ∃ turanParts : Fin n → Fin p,
      edgeCount turanParts = turanEdgeMax n p ∧
      (editDistance parts turanParts : ℝ) ≤ (n : ℝ) * Real.sqrt (t / (p : ℝ))

end Audit.A2878s5
