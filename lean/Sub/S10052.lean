import Audit.A2678
import Audit.A2678s21
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10052

open Audit.A2678 Audit.A2678s21 MvPolynomial
open scoped ComplexOrder

variable {ι : Type} [DecidableEq ι]

theorem derivative_at (p : MvPolynomial ι ℂ) (z : ι → ℂ) (i : ι) :
    HasDerivAt (fun t : ℂ => eval (z + Pi.single i t) p) (eval z (pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa using hasDerivAt_const (𝕜 := ℂ) (0 : ℂ) a
  | add p q hp hq =>
    simpa only [map_add] using! hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t : ℂ => (z + Pi.single i t : ι → ℂ) j)
        (eval z (pderiv i (X j))) 0 := by
      by_cases he : j = i
      · subst j
        simpa [Pi.single_apply] using (hasDerivAt_id' (0 : ℂ)).const_add (z i)
      · simpa [Pi.single_apply,he, pderiv_X_of_ne he] using hasDerivAt_const (𝕜 := ℂ) (0 : ℂ) (z j)
    simp only [pderiv_mul, map_add, map_mul, eval_X]
    simpa only [Pi.single_zero, add_zero] using! hp.mul hj

theorem apply_append (s t : List ι) (p : MvPolynomial ι ℂ) :
    applyList (s ++ t) p = applyList t (applyList s p) := by
  induction s generalizing p with
  | nil => rfl
  | cons i s ih => exact ih _

theorem same_operator_list {s t : List ι} (h : s.Perm t) (p : MvPolynomial ι ℂ) :
    applyList s p = applyList t p := by
  induction h generalizing p with
  | nil => rfl
  | cons i l ih => exact ih _
  | swap i j l =>
    simp only [applyList, map_sub, pderiv_comm i j p]
    apply congrArg (applyList l)
    abel
  | trans h g ih ig => exact (ih p).trans (ig p)

theorem index_order (m : ℕ) :
    ((List.finRange m).reverse).Perm (Finset.univ : Finset (Fin m)).toList := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
  · exact List.nodup_reverse.mpr (List.nodup_finRange m)
  · exact Finset.nodup_toList _
  · intro i
    simp

noncomputable def roll {D J : Type} (move : J → D → ℂ → D) (i : J) (f : D → ℂ) (x : D) : ℂ :=
  f x - deriv (fun t => f (move i x t)) 0

theorem transfer_eval {D J : Type} (move : J → D → ℂ → D)
    (ρ : J → ι) (B : (ι → ℂ) → D)
    (he : ∀ z i t, B (z + Pi.single (ρ i) t) = move i (B z) t)
    (F : D → ℂ) (p : MvPolynomial ι ℂ) (hp : ∀ z, eval z p = F (B z))
    (l : List J) (z : ι → ℂ) :
    eval z (applyList (l.reverse.map ρ) p) = (l.foldr (roll move) F) (B z) := by
  induction l generalizing z with
  | nil => exact hp z
  | cons i s ih =>
    rw [List.reverse_cons, List.map_append, apply_append]
    let q := applyList (s.reverse.map ρ) p
    change eval z (q - pderiv (ρ i) q) =
      (s.foldr (roll move) F) (B z) - deriv (fun t => (s.foldr (roll move) F) (move i (B z) t)) 0
    rw [map_sub, ← (derivative_at q z (ρ i)).deriv]
    have it : ∀ u, eval u q = (s.foldr (roll move) F) (B u) := ih
    simp only [it, he]

variable {m d : ℕ}

noncomputable def varMat (A : Fin m → Mat d) (z : Option (Fin m) → ℂ) : Mat d :=
  z none • (1 : Mat d) + ∑ i, z (some i) • A i

theorem mat_move (A : Fin m → Mat d) (z : Option (Fin m) → ℂ) (i : Fin m) (t : ℂ) :
    varMat A (z + Pi.single (some i) t) = varMat A z + t • A i := by
  have h : ∑ j, (Pi.single (M := fun _ : Option (Fin m) => ℂ) (some i) t) (some j) • A j =
      t • A i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  unfold varMat
  simp only [Pi.add_apply,add_smul, Finset.sum_add_distrib,h]
  simp [add_assoc]

theorem det_XZ_eval (A : Fin m → Mat d) (z : Option (Fin m) → ℂ) :
    eval z (detXZPoly A) = Matrix.det (varMat A z) := by
  unfold detXZPoly
  refine (RingHom.map_det (eval z) _).trans ?_
  apply congrArg Matrix.det
  ext i j
  change (eval z ((if i = j then X none else 0) +
    ∑ k : Fin m, X (some k) * C (A k i j))) = _
  by_cases hi : i = j <;>
    simp [varMat, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, hi]

theorem det_Y_eval (A : Fin m → Mat d) (z : Fin m → ℂ) :
    eval z (detYPoly A) = Matrix.det (∑ i, z i • A i) := by
  unfold detYPoly
  refine (RingHom.map_det (eval z) _).trans ?_
  apply congrArg Matrix.det
  ext i j
  change (eval z (∑ k : Fin m, X k * C (A k i j))) = _
  simp [Matrix.sum_apply, Matrix.smul_apply]

theorem translateXZ (A : Fin m → Mat d) (x : ℂ) : mixedEval A x = mixed A x := by
  let z : Option (Fin m) → ℂ := fun v => match v with
    | none => x
    | some _ => 0
  have e := transfer_eval (fun i M t => M + t • A i) some (varMat A) (mat_move A)
    Matrix.det (detXZPoly A) (det_XZ_eval A) (List.finRange m) z
  rw [same_operator_list ((index_order m).map some)] at e
  have ea : varMat A z = x • (1 : Mat d) := by simp [varMat,z]
  rw [ea] at e
  exact e

theorem translateY (A : Fin m → Mat d) (x : ℂ) :
    rhsEval A x = ((List.finRange m).foldr varAct
      (fun y => Matrix.det (∑ i, y i • A i))) (fun _ => x) := by
  have e := transfer_eval (D := Vec m) (J := Fin m) (fun i y t => y + Pi.single i t)
    id id (by intros; rfl) (fun y => Matrix.det (∑ i, y i • A i))
    (detYPoly A) (det_Y_eval A) (List.finRange m) (fun _ => x)
  rw [List.map_id, same_operator_list (index_order m)] at e
  exact e

theorem solution : Audit.A2678.claim_21 ↔ Audit.A2678s21.claim_1 := by
  constructor
  · intro h m d A _ hp hsum x
    rw [translateXZ, translateY]
    exact h d m A hp hsum x
  · intro h d m A hp hsum x
    rw [← translateXZ, ← translateY]
    exact h m d A (fun i => (hp i).isHermitian) hp hsum x

end Sub.S10052
