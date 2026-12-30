import Audit.A11238
import Audit.A11238s1
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11249

open Audit.A11238 Audit.A11238s1 Matrix Filter
open scoped Topology

theorem cast172 (n : ℕ) (x : ℝ) (A : Sq172 n) :
    x • A = (x : ℂ) • A := by
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

theorem diag172 (n : ℕ) (r : ℝ) :
    diagonal (Matrix.diag (r • (1 : Sq172 n))) = r • (1 : Sq172 n) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq, Matrix.diag_apply]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem matrix172 (n : ℕ) (l t r v p : ℝ) :
    mmcC p t r v (l • (1 : Sq172 n)) 0 = err172 n l t r v p := by
  unfold mmcC mmcZbar
  rw [diag172,add_zero,Matrix.smul_mul,Matrix.smul_mul,
    cast172 n p,cast172 n (p*(1+t)),cast172 n (p*r),cast172 n l,cast172 n v]
  rfl

theorem denom172 {l t r v p : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hv : 0 ≤ v) (hp : 0 ≤ p) :
    0 < p*l*(1+t+r)+v ↔ 0 < p ∨ 0 < v := by
  constructor
  · intro h
    by_cases h₁ : 0 < p
    · exact Or.inl h₁
    · rw [le_antisymm (le_of_not_gt h₁) hp,zero_mul,zero_mul,zero_add] at h
      exact Or.inr h
  · rintro (h|h) <;> positivity

theorem solution : Audit.A11238.claim_1 ↔ Audit.A11238s1.claim_1 := by
  constructor
  · intro h n hn l t r v hl ht hr hv
    obtain ⟨hf,hi⟩ := h n hn l t r v hl ht hr hv
    constructor
    · intro p hp hd
      have e := hf p hp ((denom172 hl ht hr hv hp).mp hd)
      rw [matrix172,cast172] at e
      exact e
    · simp only [matrix172] at hi
      rw [cast172] at hi
      exact hi
  · intro h n hn l t r v hl ht hr hv
    obtain ⟨hf,hi⟩ := h n hn l t r v hl ht hr hv
    dsimp only
    constructor
    · intro p hp hd
      rw [matrix172,cast172]
      exact hf p hp ((denom172 hl ht hr hv hp).mpr hd)
    · simp only [matrix172]
      rw [cast172]
      exact hi

end Sub.S11249
