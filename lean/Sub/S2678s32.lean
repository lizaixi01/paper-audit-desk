import Mathlib
import Audit.A2678
import Audit.A2678s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s32

open Audit.A2678 MvPolynomial

private noncomputable def inc {ι : Type} [DecidableEq ι] (z : ι → ℂ) (i : ι) (t : ℂ) :=
  fun j => z j + if j = i then t else 0

private theorem partialEval {ι : Type} [DecidableEq ι] (z : ι → ℂ) (i : ι)
    (p : MvPolynomial ι ℂ) :
    HasDerivAt (fun t => eval (inc z i t) p) (eval z (pderiv i p)) (0:ℂ) := by
  have vz : inc z i 0 = z := by funext j; simp [inc]
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0:ℂ) a
  | add p q hp hq =>
    simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t => eval (inc z i t) (X j)) (eval z (pderiv i (X j))) (0:ℂ) := by
      by_cases eq : j = i
      · subst j
        simpa [inc] using (hasDerivAt_id' (0:ℂ)).const_add (z i)
      · simpa [inc,eq,pderiv_X_of_ne eq] using hasDerivAt_const (0:ℂ) (z j)
    simpa only [pderiv_mul,map_add,map_mul,Pi.mul_def,vz] using hp.mul hj

private noncomputable def atMat {d} {ι : Type} [Fintype ι]
    (M : Mat d) (A : ι → Mat d) (z : ι → ℂ) := M + ∑ i, z i • A i

private theorem shift {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Mat d) (A : ι → Mat d) (z : ι → ℂ) (i : ι) (t : ℂ) :
    atMat M A (inc z i t) = atMat M A z + t • A i := by
  simp [atMat,inc,add_smul,ite_smul,Finset.sum_add_distrib,add_assoc]

private theorem dir {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Mat d} {A : ι → Mat d} {F : Mat d → ℂ} {p : MvPolynomial ι ℂ}
    (eq : ∀ z, F (atMat M A z) = eval z p) (z : ι → ℂ) (i : ι) :
    deriv (fun t : ℂ => F (atMat M A z + t • A i)) 0 = eval z (pderiv i p) := by
  have f : (fun t : ℂ => F (atMat M A z + t • A i)) = fun t => eval (inc z i t) p := by
    funext t
    rw [← shift,eq]
  rw [f]
  exact (partialEval z i p).deriv

private noncomputable def D {ι : Type} (i : ι) (p : MvPolynomial ι ℂ) := p - pderiv i p

private theorem commute {ι : Type} (i j : ι) (p : MvPolynomial ι ℂ) : D i (D j p) = D j (D i p) := by
  unfold D
  rw [map_sub,map_sub,pderiv_comm i j p]
  abel

private theorem pushD {ι : Type} (l : List ι) (i : ι) (p : MvPolynomial ι ℂ) :
    l.foldl (fun q j => D j q) (D i p) = D i (l.foldl (fun q j => D j q) p) := by
  induction l generalizing p with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [commute j i,ih]

private theorem productD {d} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Mat d} {A : ι → Mat d} {p : MvPolynomial ι ℂ}
    (eq : ∀ z, Matrix.det (atMat M A z) = eval z p) (l : List ι) (z : ι → ℂ) :
    (l.foldr (fun i F => act (A i) F) Matrix.det) (atMat M A z) =
    eval z (l.foldl (fun q i => D i q) p) := by
  induction l generalizing z with
  | nil => exact eq z
  | cons i l ih =>
    rw [List.foldr_cons,List.foldl_cons,pushD]
    exact (congrArg₂ (fun a b : ℂ => a - b) (ih z) (dir ih z i)).trans (map_sub (eval z) _ _).symm

open Audit.A2678s32

private theorem evalD {d} (x : ℂ) (l : List (Fin d)) (q : MvPolynomial (Fin d) (Polynomial ℂ)) :
    MvPolynomial.map (Polynomial.evalRingHom x) (l.foldl (fun p i => p - pderiv i p) q) =
      l.foldl (fun p i => D i p) (MvPolynomial.map (Polynomial.evalRingHom x) q) := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,map_sub,← pderiv_map]
    rfl

private theorem detEq {d} (x : ℂ) (A : Fin d → Mat d) (z : Fin d → ℂ) :
    Matrix.det (atMat (x • (1 : Mat d)) A z) =
      eval z (MvPolynomial.map (Polynomial.evalRingHom x) (mixedDet d A)) := by
  unfold mixedDet
  rw [RingHom.map_det,RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  by_cases eq : i = j <;>
    simp [atMat,Matrix.sum_apply,Matrix.one_apply,eq,RingHom.mapMatrix_apply,map_sum]

private theorem charEq {d} (A : Fin d → Mat d) (x : ℂ) :
    mixed A x = (mixedCharacteristicPolynomial d A).eval x := by
  let l := List.finRange d
  change mixed A x = Polynomial.evalRingHom x
    (eval (fun _ => 0) (l.foldl (fun p i => p - pderiv i p) (mixedDet d A)))
  rw [map_eval,evalD,← productD (detEq x A)]
  simp [mixed,l,atMat,Function.comp_def]

private theorem matchingEq {d} (A : Fin d → Mat d) (x : ℂ) :
    matchPoly A x = (matchingPolynomial d (fun i j => A i j j)).eval x := by
  classical
  change matchPoly A x = Polynomial.evalRingHom x _
  unfold matchPoly matchingPolynomial
  have eq (S : Finset (Fin d × Fin d)) :
      (S.image (fun e => e.1)).card = S.card ∧ (S.image (fun e => e.2)).card = S.card ↔ matching S := by
    simp only [Finset.card_image_iff,matching]
  rw [map_sum]
  refine Finset.sum_congr ?_ ?_
  · exact Finset.filter_congr (fun S _ => (eq S).symm)
  · intro S _
    rw [map_mul,map_pow,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X]
    rw [mul_right_comm]

theorem solution : Audit.A2678.claim_32 ↔ Audit.A2678s32.claim_1 := by
  constructor
  · intro h d A diag
    apply Polynomial.funext
    intro x
    rw [← charEq,← matchingEq]
    exact h d A diag x
  · intro h d A diag x
    rw [charEq,matchingEq,h d A diag]

end Sub.S2678s32
