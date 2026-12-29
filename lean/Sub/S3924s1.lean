import Mathlib
import Audit.A3924
import Audit.A3924s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3924s1

open Audit.A3924
open Audit.A3924s1 (IsHexagon coordinateDirection)

-- Swap the second and fifth coordinates because the two lists orient
-- these edges oppositely. A common offset does not affect any torsion.
private def reorder (l : Fin 6 → ℝ) (t : ℝ) : Fin 6 → ℝ :=
  ![l 0 + t, l 4 + t, l 2 + t, l 3 + t, l 1 + t, l 5 + t]

private theorem rearr (l : Fin 6 → ℝ) (t : ℝ) :
    (∑ i : Fin 6, reorder l t i • hexDir i) = 0 ↔
    (∑ i : Fin 6, l i • coordinateDirection i) = (0,0,0) := by
  have hn : sin60 ≠ 0 := div_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne' (by norm_num)
  rw [Fin.sum_univ_six,Fin.sum_univ_six]
  simp [reorder,hexDir,coordinateDirection]
  constructor
  · rintro ⟨x,y⟩
    have e : l 1 - l 2 - l 4 + l 5 = 0 := by
      apply (mul_eq_zero.mp (show sin60 * (l 1 - l 2 - l 4 + l 5) = 0 from by
        linear_combination x)).resolve_left hn
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨x,y,z⟩
    constructor
    · linear_combination sin60 * x
    · linarith

theorem solution : Audit.A3924.claim_1 ↔ Audit.A3924s1.claim_1 := by
  constructor
  · intro p l hl
    have hp : ∀ i, 0 < reorder l 1 i := by
      intro i
      fin_cases i <;> simp [reorder] <;> linarith [hl.1 0,hl.1 1,hl.1 2,hl.1 3,hl.1 4,hl.1 5]
    obtain ⟨x,y⟩ := p ⟨reorder l 1,hp,(rearr l 1).mpr hl.2⟩
    simp [torsion,reorder,Audit.A3924s1.torsion] at x y ⊢
    constructor <;> linarith
  · intro p η
    have hp : ∀ i, 0 ≤ reorder η.len 0 i := by
      intro i
      fin_cases i <;> simp [reorder] <;> exact (η.len_pos _).le
    have e : reorder (reorder η.len 0) 0 = η.len := by
      funext i
      fin_cases i <;> simp [reorder]
    have good : IsHexagon (reorder η.len 0) :=
      ⟨hp,(rearr (reorder η.len 0) 0).mp (by rw [e]; exact η.closed)⟩
    obtain ⟨x,y⟩ := p _ good
    simp [torsion,reorder,Audit.A3924s1.torsion] at x y ⊢
    constructor <;> linarith

end Sub.S3924s1
