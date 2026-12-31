import Mathlib
import Audit.A10236
import Audit.A10236s52

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s52

theorem solution : Audit.A10236.claim_52 ↔ Audit.A10236s52.claim_1 := by
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
  { toFun := fun w => (w 0, w 1, w 2)
    map_add' := by
      intro x y
      ext <;> simp
    map_smul' := by
      intro a x
      ext <;> simp
    invFun := fun x => ![x.1, x.2.1, x.2.2]
    left_inv := by
      intro w
      funext i
      fin_cases i <;> simp
    right_inv := by
      intro x
      rcases x with ⟨a, b, c⟩
      simp }
  constructor
  · rintro ⟨L, hL⟩
    let T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
      e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap)
    refine ⟨T, ?_⟩
    intro w₁ w₂ w₃
    change e (L (e.symm (w₁, w₂, w₃))) = (w₁, w₂ - w₁, w₃ - w₂)
    have harg : e.symm (w₁, w₂, w₃) = ![w₁, w₂, w₃] := by
      simp [e]
    rw [harg, hL]
    simp [e]
  · rintro ⟨T, hT⟩
    let F : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      e.symm.toLinearMap.comp (T.comp e.toLinearMap)
    let G : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun y => ![y 0, y 0 + y 1, y 0 + y 1 + y 2]
    let L : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => F v
      map_add' := by
        intro x y
        exact F.map_add x y
      map_smul' := by
        intro a x
        exact F.map_smul a x
      invFun := G
      left_inv := by
        intro w
        funext i
        fin_cases i <;> simp [F, G, e, hT] <;> ring
      right_inv := by
        intro y
        funext i
        fin_cases i <;> simp [F, G, e, hT] <;> ring }
    refine ⟨L, ?_⟩
    intro w
    change F w = ![w 0, w 1 - w 0, w 2 - w 1]
    funext i
    fin_cases i <;> simp [F, e, hT]

end Sub.S10236s52
