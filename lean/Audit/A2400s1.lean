import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2400s1

noncomputable def adjacencyMatrixReal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  fun u v => @ite ℝ (G.Adj u v) (Classical.propDecidable _) 1 0

noncomputable def lambda1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  sSup (spectrum ℝ (adjacencyMatrixReal G))

def subdividedCompleteBipartite (a b : ℕ) :
    SimpleGraph (Option (Fin (a + 1) ⊕ Fin (b + 1))) :=
  SimpleGraph.fromRel fun x y =>
    (∃ i j, x = some (Sum.inl i) ∧ y = some (Sum.inr j) ∧ ¬ (i = 0 ∧ j = 0)) ∨
      (x = none ∧ (y = some (Sum.inl 0) ∨ y = some (Sum.inr 0)))

def claim_1 : Prop :=
  ∀ s t n : ℕ, 1 ≤ s → s ≤ t → s + t = n - 5 →
    lambda1 (subdividedCompleteBipartite ((n - 1) / 2 - 1) (n / 2 - 1)) ≥
      lambda1 (subdividedCompleteBipartite (s + 1) (t + 1)) ∧
    (lambda1 (subdividedCompleteBipartite ((n - 1) / 2 - 1) (n / 2 - 1)) =
      lambda1 (subdividedCompleteBipartite (s + 1) (t + 1)) ↔
      s = (n - 1) / 2 ∧ t = n / 2)

end Audit.A2400s1
