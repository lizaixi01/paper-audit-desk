import Mathlib
import Audit.A3591
import Audit.A3591s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3591s53

theorem solution : Audit.A3591.claim_53 ↔ Audit.A3591s53.claim_1 := by
  constructor
  · intro hA
    have hg : ∀ i : Fin 1, Audit.A3591.rdGraph ((0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      intro i
      refine ⟨fun x => by simp, fun x y => by simp, ?_⟩
      intro x y h
      simp at h
    have hinst := hA (Fin 1) (fun _ => Fin 2) (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) hg
      (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    have hfalse : False := by
      have hedge := (hinst.1 (Audit.A3591.rdDiff (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)))).mpr rfl
      have hne : ((0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 2) (1 : Fin 2) ≠ 0) := by
        have h01 := hedge (0 : Fin 1)
        simpa [Audit.A3591.rdDiff] using h01
      simp at hne
    cases hfalse
  · intro hB
    have hinst := hB 0 (fun _ _ _ => False) (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ))
      (by intro j hj; simp at hj) (by intro j hj; simp at hj)
    obtain ⟨β0, hβ0, huniq⟩ := hinst.2
    have hadj0 : Audit.A3591s53.adjNEPS (fun _ _ _ => False) (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) := by
      intro j
      constructor
      · intro _
        rfl
      · intro hj
        simp at hj
    have hadj2 : Audit.A3591s53.adjNEPS (fun _ _ _ => False) (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) (fun _ => (2 : ℕ)) := by
      intro j
      constructor
      · intro hj
        simp at hj
      · intro hj
        simp at hj
    have e0 := huniq (fun _ => (0 : ℕ)) ⟨by intro j hj; simp at hj, hadj0⟩
    have e2 := huniq (fun _ => (2 : ℕ)) ⟨by intro j hj; simp at hj, hadj2⟩
    have hfalse : False := by
      have h02 := congrFun (e0.trans e2.symm) 0
      simp at h02
    cases hfalse

end Sub.S3591s53
