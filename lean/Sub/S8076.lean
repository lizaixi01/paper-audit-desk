import Mathlib
import Audit.A1734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8076

open Audit.A1734

-- Project a clique through the duplication map. Irreflexivity keeps its
-- projected vertices distinct, even though the ambient map identifies u and v.
theorem prove_claim_1 : Audit.A1734.claim_1 := by
  intro n r adj u v loopless _ _ _ free clique
  obtain ⟨w,_,edges⟩ := clique
  apply free
  refine ⟨fun i => replaceVertex u v (w i),?_,edges⟩
  intro i j eq
  by_contra ne
  have e : adj (replaceVertex u v (w i)) (replaceVertex u v (w j)) := edges i j ne
  change replaceVertex u v (w i) = replaceVertex u v (w j) at eq
  rw [eq] at e
  exact loopless _ e

end Sub.S8076
