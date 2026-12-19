import Mathlib
import Audit.A7035

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7974

theorem refute_claim_1 : ¬ Audit.A7035.claim_1 := by
  intro h
  have h2 : (⊥ : SimpleGraph (Fin 2)).edist 0 1 ≤ 2 :=
    h (V := Fin 2) (G := ⊥) (x := 0)
      (by intro w x y z hwx; exact absurd hwx (by simp))
      (by intro y; simp)
      1
  rw [SimpleGraph.edist_eq_top_of_not_reachable] at h2
  · simp at h2
  · simp

end Sub.S7974
