import Audit.A2568
import Audit.A2568s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2568s27

open Matrix

theorem mask_readback {d r : ℕ} (T : Matrix (Fin d) (Fin d) ℂ)
    (c : Fin d → Fin r) (k : Fin r) :
    (Matrix.of fun x y => if c x = k ∧ c y = k then T x y else 0) =
      Audit.A2568s27.compress T c k := by
  ext x y
  unfold Audit.A2568s27.compress
  change (if c x = k ∧ c y = k then T x y else 0) =
    (if c x = k then (if c y = k then T x y else 0) else 0)
  by_cases hx : c x = k
  · rw [if_pos hx]
    by_cases hy : c y = k
    · rw [if_pos ⟨hx,hy⟩,if_pos hy]
    · rw [if_neg (fun h => hy h.2),if_neg hy]
  · rw [if_neg hx,if_neg (fun h => hx h.1)]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2568.claim_27 ↔ Audit.A2568s27.claim_1 := by
  unfold Audit.A2568.claim_27 Audit.A2568s27.claim_1 Audit.A2568.isPaving
  constructor
  · intro h ε hε d T hT hz
    obtain ⟨r,hr,c,hc⟩ := h ε hε d T hT hz
    refine ⟨r,hr,c,?_⟩
    intro k b hb hB
    rw [← mask_readback T c k]
    exact hc k b hb hB
  · intro h ε hε d T hT hz
    obtain ⟨r,hr,c,hc⟩ := h ε hε d T hT hz
    refine ⟨r,hr,c,?_⟩
    intro k b hb hB
    rw [mask_readback T c k]
    exact hc k b hb hB

end Sub.S2568s27
