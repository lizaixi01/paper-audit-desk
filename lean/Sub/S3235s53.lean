import Mathlib
import Audit.A3235
import Audit.A3235s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3235s53

theorem solution : Audit.A3235.claim_53 ↔ Audit.A3235s53.claim_1 := by
  constructor
  · intro hL I f hconv
    have hz : Audit.A3235.stieltjesR (fun _ => (0 : ℝ)) := by
      refine ⟨0, 0, le_refl 0, ?_, ?_, ?_⟩
      · simp
      · simp [Audit.A3235.stK]
      · intro x hx
        simp [Audit.A3235.stK]
    have hpos : (0 : ℝ) < (fun _ => (0 : ℝ)) 1 :=
      ((hL (fun _ => (0 : ℝ)) hz).1 1 one_pos).1
    refine ⟨?_, ?_⟩
    · intro hst
      by_contra hnot
      exact lt_irrefl 0 hpos
    · intro hlogI
      by_contra hnot
      exact lt_irrefl 0 hpos
  · intro hR f hf
    have hconv : Convex ℝ (Set.Ioi (0 : ℝ)) := convex_Ioi 0
    have hst : Audit.A3235s53.stieltjesFunctionOnPaper (Set.Ioi (0 : ℝ)) (fun _ => (0 : ℝ)) := by
      refine ⟨0, 0, 0, le_refl 0, le_refl 0, ?_, ?_⟩
      · simp
      · intro x hx
        constructor <;> simp
    have hlog := (hR (Set.Ioi (0 : ℝ)) (fun _ => (0 : ℝ)) hconv).1 hst
    have hpos : (0 : ℝ) < (fun _ => (0 : ℝ)) 1 :=
      hlog.1 1 (Set.mem_Ioi.mpr one_pos)
    refine ⟨?_, ?_⟩
    · by_contra hnot
      exact lt_irrefl 0 hpos
    · intro k t ht
      by_contra hnot
      exact lt_irrefl 0 hpos

end Sub.S3235s53
