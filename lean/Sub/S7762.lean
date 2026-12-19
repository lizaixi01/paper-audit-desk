import Mathlib
import Audit.A4336

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7762

open Audit.A4336

open Matrix Polynomial
open scoped Classical ComplexConjugate

def fourSquare (a b c d A B C D : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,a,0,D; A,0,b,0; 0,B,0,c; d,0,C,0]

theorem four_det (a b c d A B C D z : ℂ) :
    (scalar (Fin 4) z - fourSquare a b c d A B C D).det =
      z^4 - (a*A+b*B+c*C+d*D)*z^2 + (a*A)*(c*C) + (b*B)*(d*D) -
        (a*b*c*d + A*B*C*D) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,det_fin_three,Fin.succAbove,fourSquare,Matrix.scalar_apply,
    Matrix.diagonal_apply,Matrix.submatrix_apply]
  ring

variable {V : Type} [Fintype V] [DecidableEq V]

theorem unit_arc {E : V → V → Prop} {u v : V} (h : underAdj E u v) :
    hermAdj E u v * hermAdj E v u = 1 ∧ hermAdj E u v ^ 4 = 1 := by
  obtain ⟨ne,or⟩ := h
  have m : (-Complex.I)^4 = 1 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,neg_sq,Complex.I_sq]; norm_num
  by_cases a : E u v <;> by_cases b : E v u <;>
    simp [hermAdj,ne,ne.symm,a,b,m,Complex.I_mul_I,show Complex.I ^ 4 = 1 by
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num] at or ⊢

theorem zero_arc {E : V → V → Prop} {u v : V} (h : ¬ underAdj E u v) :
    hermAdj E u v = 0 := by
  by_cases p : u = v
  · simp [hermAdj,p]
  simp [underAdj,p] at h
  simp [hermAdj,p,h.1,h.2]

theorem phase_cases {z t : ℂ} (four : z^4 = 1) (prod : z*t = 1) :
    z+t = 2 ∨ z+t = -2 ∨ z+t = 0 := by
  have q : (z-1)*(z+1)*(z^2+1) = 0 := by linear_combination four
  rcases mul_eq_zero.mp q with e|e
  · rcases mul_eq_zero.mp e with e|e
    · rw [sub_eq_zero.mp e] at prod ⊢
      left; linear_combination prod
    right; left
    rw [eq_neg_of_add_eq_zero_left e] at prod ⊢
    linear_combination -prod
  right; right
  have ne := left_ne_zero_of_mul_eq_one prod
  apply mul_left_cancel₀ ne
  linear_combination e + prod

theorem square_eval (E : V → V → Prop) (cycle : cycleUnderlying E 4) :
    ∃ s : ℂ, (s = 2 ∨ s = -2 ∨ s = 0) ∧
      ∀ z : ℂ, Polynomial.eval z (hermAdj E).charpoly = z^4 - 4*z^2 + 2 - s := by
  obtain ⟨e,h⟩ := cycle
  let M := Matrix.reindex e e (hermAdj E)
  have adj (i j : Fin 4) : underAdj E (e.symm i) (e.symm j) ↔ cycleAdj 4 i j := by
    rw [h,e.apply_symm_apply,e.apply_symm_apply]
  have pos (i j : Fin 4) (w : cycleAdj 4 i j) : M i j * M j i = 1 ∧ M i j ^ 4 = 1 :=
    unit_arc ((adj i j).mpr w)
  have zero (i j : Fin 4) (w : ¬ cycleAdj 4 i j) : M i j = 0 :=
    zero_arc (mt (adj i j).mp w)
  have shape : M = fourSquare (M 0 1) (M 1 2) (M 2 3) (M 3 0)
      (M 1 0) (M 2 1) (M 3 2) (M 0 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | apply zero; simp [cycleAdj]
  have a := pos 0 1 (by simp [cycleAdj])
  have b := pos 1 2 (by simp [cycleAdj])
  have c := pos 2 3 (by simp [cycleAdj])
  have d := pos 3 0 (by simp [cycleAdj])
  let p := M 0 1 * M 1 2 * M 2 3 * M 3 0
  let q := M 1 0 * M 2 1 * M 3 2 * M 0 3
  have e1 : p^4 = 1 := by simp [p,mul_pow,a.2,b.2,c.2,d.2]
  have e2 : p*q = 1 := by
    calc
      _ = (M 0 1 * M 1 0) * (M 1 2 * M 2 1) * (M 2 3 * M 3 2) * (M 3 0 * M 0 3) := by
        unfold p q; ring
      _ = 1 := by rw [a.1,b.1,c.1,d.1]; norm_num
  refine ⟨p+q,phase_cases e1 e2,?_⟩
  intro z
  rw [← Matrix.charpoly_reindex e]
  change Polynomial.eval z M.charpoly = _
  conv_lhs => rw [shape,Matrix.eval_charpoly,four_det,a.1,b.1,c.1,d.1]
  unfold p q
  ring

theorem four_roots (P : Polynomial ℂ) (a b c d : ℂ)
    (eval : ∀ z : ℂ, Polynomial.eval z P = (z-a)*(z-b)*(z-c)*(z-d)) :
    P.roots = ([a,b,c,d] : Multiset ℂ) := by
  let s : Multiset ℂ := [a,b,c,d]
  have p : P = (s.map fun x => X - C x).prod := by
    apply Polynomial.funext
    intro z
    rw [eval]
    simp [s]
    ring
  rw [p,Polynomial.roots_multiset_prod_X_sub_C]

theorem pair_product (x a b : ℂ) :
    (x-a)*(x+a)*(x-b)*(x+b) = (x^2-a^2)*(x^2-b^2) := by ring

-- Corollary 9.3. The product around a 4-cycle is a fourth root of unity.
theorem prove_claim_26 : Audit.A4336.claim_26 := by
  intro V f d E cycle
  obtain ⟨s,h,formula⟩ := square_eval E cycle
  let u := (Real.sqrt 2 : ℂ)
  let v := (Real.sqrt (2 + Real.sqrt 2) : ℂ)
  let w := (Real.sqrt (2 - Real.sqrt 2) : ℂ)
  have pu : u^2 = 2 := by
    unfold u
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have pv : v^2 = 2 + u := by
    unfold v u
    norm_cast
    exact Real.sq_sqrt (by positivity)
  have pw : w^2 = 2 - u := by
    unfold w u
    norm_cast
    exact Real.sq_sqrt (by have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2); nlinarith)
  rcases h with rfl|rfl|rfl
  · left
    apply four_roots
    intro z
    rw [formula]
    ring
  · right; left
    apply four_roots _ u u (-u) (-u)
    intro z
    rw [formula]
    calc
      _ = (z^2-u^2)^2 := by rw [pu]; ring
      _ = _ := by ring
  right; right
  apply four_roots _ v (-v) w (-w)
  intro z
  rw [formula,sub_neg_eq_add,sub_neg_eq_add,pair_product,pv,pw]
  linear_combination pu

end Sub.S7762
