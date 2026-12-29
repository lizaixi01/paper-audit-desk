import Mathlib
import Audit.A2568
import Audit.A2568s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2568s29

open Audit.A2568 Audit.A2568s29 Matrix MvPolynomial
open scoped BigOperators

private theorem directional {d : ℕ} (p : MvPolynomial (Fin d) ℂ)
    (i : Fin d) (z : Fin d → ℂ) :
    HasDerivAt (fun t : ℂ => eval (fun j => z j + if j = i then t else 0) p)
      (eval z (pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C,pderiv_C,map_zero]
    exact hasDerivAt_const _ _
  | add a b ha hb =>
    simpa only [map_add] using! ha.add hb
  | mul_X p j hp =>
    have dx : HasDerivAt (fun t : ℂ => z j + if j = i then t else 0)
        (if j = i then 1 else 0) 0 := by
      by_cases h : j = i
      · simpa [h] using (hasDerivAt_id' (0 : ℂ)).const_add (z j)
      · simp only [if_neg h,add_zero]
        exact hasDerivAt_const _ _
    have hz : (fun j => z j + if j = i then (0 : ℂ) else 0) = z := by
      funext j; simp
    by_cases h : j = i
    · subst j
      simpa [pderiv_mul, pderiv_X, hz, add_comm, mul_comm] using! hp.mul dx
    · simpa [pderiv_mul, pderiv_X, Pi.single_eq_of_ne h,h,hz, mul_comm] using! hp.mul dx

private theorem bridge {d : ℕ} (A : Fin d → Mat d) (p : MvPolynomial (Fin d) ℂ)
    (F : Mat d → ℂ) (rep : ∀ z : Fin d → ℂ, eval z p = F (∑ j, z j • A j))
    (i : Fin d) (z : Fin d → ℂ) :
    eval z (pderiv i p) = deriv (fun t : ℂ => F ((∑ j, z j • A j) + t • A i)) 0 := by
  have shift : (fun t : ℂ => F ((∑ j, z j • A j) + t • A i)) =
      fun t : ℂ => eval (fun j => z j + if j = i then t else 0) p := by
    funext t
    rw [rep]
    simp [add_smul,Finset.sum_add_distrib,ite_smul]
  rw [shift, (directional p i z).deriv]

private theorem permuteOps {ι X : Type} (op : ι → X → X)
    (h : ∀ i j x, op i (op j x) = op j (op i x)) (l : List ι) (x : X) :
    l.foldl (fun y i => op i y) x = l.foldr op x := by
  have move (t : List ι) (i : ι) (v : X) :
      t.foldr op (op i v) = op i (t.foldr op v) := by
    induction t with
    | nil => rfl
    | cons a t ih => rw [List.foldr_cons,List.foldr_cons, ih, h a i]
  induction l generalizing x with
  | nil => rfl
  | cons a t ih => rw [List.foldl_cons,List.foldr_cons, ih,move]

private theorem sumDet (d : ℕ) (A : Fin d → Mat d) (z : Fin d → ℂ) :
    eval z (detSumZ d A) = det (∑ i, z i • A i) := by
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℂ) :=
    Matrix.of fun j k => ∑ i, C (A i j k) * X i
  change (eval z) (det M) = _
  rw [RingHom.map_det]
  apply congrArg det
  ext i j
  change (eval z) (∑ k, C (A k i j) * X k) = (∑ k, z k • A k) i j
  rw [map_sum,Matrix.sum_apply]
  simp only [map_mul,eval_X,eval_C,Matrix.smul_apply,smul_eq_mul,mul_comm]

private theorem iterated (d : ℕ) (A : Fin d → Mat d) (l : List (Fin d)) (z : Fin d → ℂ) :
    eval z (l.foldr (fun i p => pderiv i p) (detSumZ d A)) =
      (l.foldr (fun i (F : Mat d → ℂ) M => deriv (fun t : ℂ => F (M + t • A i)) 0)
        Matrix.det) (∑ j, z j • A j) := by
  induction l generalizing z with
  | nil => exact sumDet d A z
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact bridge A _ _ ih a z

private theorem iteratedMixed (d : ℕ) (A : Fin d → Mat d) (l : List (Fin d)) (z : Fin d → ℂ) :
    eval z (l.foldr (fun i p => p - pderiv i p) (detSumZ d A)) =
      (l.foldr (fun i F => act (A i) F) Matrix.det) (∑ j, z j • A j) := by
  induction l generalizing z with
  | nil => exact sumDet d A z
  | cons a t ih =>
    rw [List.foldr_cons,List.foldr_cons,map_sub,bridge A _ _ ih a z,ih z]
    rfl

private theorem rightSide (d : ℕ) (A : Fin d → Mat d) :
    mixedDiscriminant d A = md (List.ofFn A) := by
  have h := iterated d A (List.finRange d) 0
  rw [mixedDiscriminant,prodPderivApp,
    permuteOps (fun i (p : MvPolynomial (Fin d) ℂ) => pderiv i p) pderiv_comm]
  simpa only [md,List.length_map,List.length_finRange,Nat.sub_self,List.replicate_zero,List.append_nil,
    Nat.factorial_zero,Nat.cast_one,div_one,List.ofFn_eq_map,List.foldr_map,
    eval_zero, Pi.zero_apply,zero_smul,Finset.sum_const_zero] using! h

private theorem leftSide (d : ℕ) (A : Fin d → Mat d) :
    mixedCharConstantCoeff d A = mixed A 0 := by
  have hz : detSumZX d A 0 = detSumZ d A := by
    simp [detSumZX, detSumZ]
  let op := fun i (p : MvPolynomial (Fin d) ℂ) => p - pderiv i p
  have hc (i j) (p : MvPolynomial (Fin d) ℂ) : op i (op j p) = op j (op i p) := by
    unfold op
    rw [map_sub,map_sub,pderiv_comm i j]
    abel
  rw [mixedCharConstantCoeff,hz,prodOneMinusPderivApp,permuteOps op hc]
  simpa only [mixed,eval_zero,Pi.zero_apply,zero_smul,Finset.sum_const_zero]
    using! iteratedMixed d A (List.finRange d) 0

theorem solution : Audit.A2568.claim_29 ↔ Audit.A2568s29.claim_1 := by
  constructor
  · intro h d A
    rw [leftSide,rightSide]
    exact h d A
  · intro h d A
    rw [← leftSide,← rightSide]
    exact h d A

end Sub.S2568s29
