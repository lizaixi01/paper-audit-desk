import Mathlib
import Audit.A3837
import Audit.A3837s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3837s2

open Audit.A3837
open Audit.A3837s2

private theorem middle {f : ℝ → ℝ}
    (h : StrictConcaveOn ℝ (Set.Ioi 0) f)
    (x y : ℝ) (hx : 0 < x) (hy : x < y) :
    f x + f (y+1) < f (x+1) + f y := by
  let t := (y+1-x)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have hl : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hj : t * (y+1-x) = 1 := inv_mul_cancel₀ (by linarith)
  have z : y+1 ∈ Set.Ioi (0:ℝ) := by simp only [Set.mem_Ioi]; linarith
  have e : x ≠ y+1 := by linarith
  have u := h.2 (show x ∈ Set.Ioi (0:ℝ) from hx) z e ht (sub_pos.mpr hl) (by ring)
  have v := h.2 (show x ∈ Set.Ioi (0:ℝ) from hx) z e (sub_pos.mpr hl) ht (by ring)
  simp only [smul_eq_mul] at u v
  rw [show t*x+(1-t)*(y+1)=y by linarith] at u
  rw [show (1-t)*x+t*(y+1)=x+1 by linarith] at v
  linarith

theorem solution : Audit.A3837.claim_2 ↔ Audit.A3837s2.claim_1 := by
  constructor
  · intro h
    constructor
    · intro p hp x y t hx hy hxy ht ht'
      have u := (h p hp).1.2 (show x ∈ Set.Ioi (0:ℝ) from hx) hy hxy ht
        (sub_pos.mpr ht') (by ring)
      exact u
    · intro p y x hp _ hx hxy
      exact (h p hp).2 hx (lt_trans hx hxy) hxy
  · rintro ⟨h,j⟩ p hp
    have sc : StrictConcaveOn ℝ (Set.Ioi 0) (fun t => Real.log (compK p t)) := by
      refine ⟨convex_Ioi (0:ℝ), ?_⟩
      intro x hx y hy hxy a b ha hb hab
      have w := h p hp x y a hx hy hxy ha (by linarith)
      rw [show 1-a=b by linarith] at w
      exact w
    refine ⟨sc, ?_⟩
    intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    by_cases b : 1 ≤ y
    · exact j p y x hp b hx hxy
    have pos : ∀ t : ℝ, 0 < t → 0 < compK p t := by
      intro t ht
      exact Real.rpow_pos_of_pos (by positivity) _
    apply (Real.log_lt_log_iff (div_pos (pos x hx) (pos (x+1) (by linarith)))
      (div_pos (pos y hy) (pos (y+1) (by linarith)))).mp
    rw [Real.log_div (pos x hx).ne' (pos (x+1) (by linarith)).ne',
        Real.log_div (pos y hy).ne' (pos (y+1) (by linarith)).ne']
    have hw := middle sc x y hx hxy
    linarith

end Sub.S3837s2
