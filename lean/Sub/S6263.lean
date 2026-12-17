import Mathlib
import Audit.A4033
import Audit.A4033s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6263

lemma subsetGraph_eq_johnsonGraph (M : Finset ℕ) (s : ℕ) :
    Audit.A4033.subsetGraph M s = Audit.A4033s33.johnsonGraph M s := by
  ext u v
  simp only [Audit.A4033.subsetGraph, Audit.A4033s33.johnsonGraph]
  constructor
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    simp at h
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [symmDiff_comm]

theorem solution : Audit.A4033.claim_33 ↔ Audit.A4033s33.claim_1 := by
  constructor
  · intro h M s hs
    rw [← subsetGraph_eq_johnsonGraph M s]
    exact h M s hs
  · intro h M s hs
    rw [subsetGraph_eq_johnsonGraph M s]
    exact h M s hs

end Sub.S6263
