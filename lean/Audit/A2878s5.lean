import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2878s5

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  @Finset.card (Fin n × Fin n)
    (@Finset.filter (Fin n × Fin n)
      (fun xy => xy.1 < xy.2 ∧ G.Adj xy.1 xy.2)
      (fun xy => Classical.propDecidable _)
      (Finset.univ ×ˢ Finset.univ))

def multipartiteGraph {n : ℕ} (c : Fin n → ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.comap c ⊤

def turanColor (n p : ℕ) : Fin n → ℕ :=
  fun x => x.val * p / n

def turanGraph (n p : ℕ) : SimpleGraph (Fin n) :=
  multipartiteGraph (turanColor n p)

noncomputable def editDistance {n : ℕ} (G H : SimpleGraph (Fin n)) : ℕ :=
  @Finset.card (Fin n × Fin n)
    (@Finset.filter (Fin n × Fin n)
      (fun xy => xy.1 < xy.2 ∧
        ((G.Adj xy.1 xy.2 ∧ ¬ H.Adj xy.1 xy.2) ∨
          (¬ G.Adj xy.1 xy.2 ∧ H.Adj xy.1 xy.2)))
      (fun xy => Classical.propDecidable _)
      (Finset.univ ×ˢ Finset.univ))

def claim_1 : Prop :=
  ∀ (n p : ℕ) (t : ℝ),
    1 ≤ n → 1 ≤ p → 0 ≤ t →
    ∀ parts : Fin n → Fin p,
      ((edgeCount (multipartiteGraph (fun x => (parts x).val)) : ℝ) ≥
        (edgeCount (turanGraph n p) : ℝ) - 2 * t) →
      (editDistance (multipartiteGraph (fun x => (parts x).val))
        (turanGraph n p) : ℝ) ≤
        (n : ℝ) * Real.sqrt (t / (p : ℝ))

end Audit.A2878s5
