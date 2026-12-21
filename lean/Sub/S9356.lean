import Mathlib
import Audit.A7529

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9356

theorem refute_claim_3 : ¬ Audit.A7529.claim_3 := by
  intro h
  have hroot : Audit.A7529.rootedRound 1 1 (fun _ => 1) := by
    refine ⟨fun _ _ => 0, 0, fun _ _ => 0, ?_, ?_⟩
    · intro x y hxy
      exact absurd (Subsingleton.elim x y) hxy
    · intro i hi
      refine ⟨fun x => by simp, fun j hj => ⟨0, by simp at hj ⊢; omega⟩,
        fun x => by simp [Subsingleton.elim x 0], ?_⟩
      intro x y hxy _
      exact absurd (Subsingleton.elim x y) hxy
  obtain ⟨C, o, part, hpal, hpart⟩ :=
    h 1 1 (fun _ => 1) (by norm_num) (by norm_num)
      (fun i _ => by norm_num) hroot
  obtain ⟨_, hsurj, _, _⟩ := hpart 0 (by norm_num)
  obtain ⟨x, hx⟩ := hsurj 1 (by norm_num)
  obtain ⟨y, hy⟩ := hsurj 2 (by norm_num)
  have hxy : x = y := by
    apply Fin.ext
    have hx2 := x.2
    have hy2 := y.2
    omega
  rw [hxy] at hx
  omega

end Sub.S9356
