import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889s2

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (α : ℝ),
    e ∈ G.edgeSet →
    (1 / 2 : ℝ) ≤ α →
    α ≤ 1 →
    ∀ i : Fin n,
      let a : SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun H =>
        letI : DecidableRel H.Adj := Classical.decRel H.Adj
        α • Matrix.diagonal (fun v =>
          letI : Fintype (H.neighborSet v) := Fintype.ofFinite _
          (H.degree v : ℝ)) +
        (1 - α) • (fun v w => if H.Adj v w then 1 else 0)
      let eigval : SimpleGraph (Fin n) → Fin n → ℝ := fun H j =>
        ((a H).charpoly.roots.sort).getD (n - 1 - j.val) 0
      eigval G i ≥ eigval (G.deleteEdges {e}) i

end Audit.A8889s2
