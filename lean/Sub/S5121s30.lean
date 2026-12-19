import Mathlib
import Audit.A5121
import Audit.A5121s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5121s30

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5121.claim_30 ↔ Audit.A5121s30.claim_1 := by
  have key : ∀ v : Fin 3 → ZMod 2,
      Audit.A5121.nz v = Finset.univ.filter (fun i => v i ≠ 0) := by
    intro v
    apply Finset.ext
    intro i
    simp [Audit.A5121.nz]
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    rw [Fin.sum_univ_three] at hx hy
    refine ⟨Audit.A5121.nz x, ⟨x, hx, key x⟩, Audit.A5121.nz y, ⟨y, hy, key y⟩, ?_⟩
    rintro ⟨z, hz, hzS⟩
    apply h
    refine ⟨z, ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      exact hz
    · rw [hzS, key z]
  · rintro ⟨S, ⟨v, hv, hS⟩, T, ⟨w, hw, hT⟩, h⟩
    refine ⟨v, w, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      exact hv
    · rw [Fin.sum_univ_three]
      exact hw
    · rintro ⟨z, hz, hze⟩
      apply h
      refine ⟨z, ?_, ?_⟩
      · rw [Fin.sum_univ_three] at hz
        exact hz
      · rw [hS, hT, ← key v, ← key w, ← hze, key z]

end Sub.S5121s30
