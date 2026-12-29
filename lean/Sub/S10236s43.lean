import Mathlib
import Audit.A10236
import Audit.A10236s43

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s43

open Audit.A10236 Audit.A10236s43

private theorem penalty43 (a l x : ℝ) :
    scadWeight a l x = |scadD a l (|x|)| := by
  by_cases e : |x| ≤ l
  · simp [scadWeight,scadDeriv,scadD,e,not_lt.mpr e]
  · simp [scadWeight,scadDeriv,scadD,e,lt_of_not_ge e]

private theorem rewrite43 {n d : ℕ} (X : Design n d) (y : Col n) (a l : ℝ) (b : Col d) :
    scadLlaObjective n d y X a l 0 b = lassoObjective n d y X l b ↔
      weighted X y (fun i => |scadD a l (|(0:Col d) i|)|) b = weighted X y (fun _ => l) b := by
  simp only [scadLlaObjective,lassoObjective,weightedL1Objective,weighted,
    penalty43,Finset.mul_sum,add_right_inj]

theorem solution : Audit.A10236.claim_43 ↔ Audit.A10236s43.claim_1 := by
  constructor
  · intro h n d y X a l hn _ ha hl
    have e := fun b => (rewrite43 X y a l b).mpr (h n d hn X y a (fun _ => l) b ha (fun _ => hl))
    exact ⟨e,fun b => by rw [show scadLlaObjective n d y X a l 0 =
      lassoObjective n d y X l from funext e]⟩
  · intro h n d hn X y a l b ha hl
    have e (i : Fin d) : |scadD a (l i) (|(0:Col d) i|)| = l i := by
      have w := (rewrite43 (0:Design 1 1) 0 a (l i) 1).mp
        ((h 1 1 0 0 a (l i) one_pos one_pos ha (hl i)).1 1)
      simpa [weighted] using w
    rw [show (fun i => |scadD a (l i) (|(0:Col d) i|)|) = l from funext e]

end Sub.S10236s43
