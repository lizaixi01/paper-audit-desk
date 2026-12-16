import Mathlib
import Audit.A3222
import Audit.A3222s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3222s53

theorem solution : Audit.A3222.claim_53 ↔ Audit.A3222s53.claim_1 := by
  constructor
  · intro h53
    have hF : False := by
      have hGraph : ∀ i : Fin 2, Audit.A3222.rdGraph (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
        intro i
        refine ⟨?_, ?_, ?_⟩
        · intro x
          rfl
        · intro x y
          rfl
        · intro x y hxy
          simp at hxy
      have hres := h53 (Fin 2) (fun _ => Fin 2) (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) hGraph (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
      obtain ⟨-, b, hb, -⟩ := hres
      have hb0 := hb (0 : Fin 2)
      unfold Audit.A3222.rdEdge at hb0
      cases hbb : b 0 <;> simp [hbb] at hb0
    cases hF
  · intro h1
    have hF : False := by
      have hres := h1 1 (fun _ _ _ => False) (fun _ => 0) (fun _ => 1) (fun _ => 0) (by intro j hj; left; rfl) (by intro j hj hed; exact hed)
      obtain ⟨-, β', ⟨hbin', hadj'⟩, -⟩ := hres
      have hadj0 := hadj' 0
      have hb0 := hbin' 0 Nat.zero_lt_one
      rcases hb0 with h0c | h0c
      · have heq := hadj0.1 h0c
        norm_num at heq
      · exact hadj0.2 h0c
    cases hF

end Sub.S3222s53
