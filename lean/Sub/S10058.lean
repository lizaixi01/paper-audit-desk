import Audit.A2678
import Audit.A2678s18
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
namespace Sub.S10058

open Audit.A2678 Audit.A2678s18 MvPolynomial
open scoped ComplexOrder Matrix

noncomputable def applyList {ι : Type} [DecidableEq ι] : List ι → MvPolynomial ι ℂ → MvPolynomial ι ℂ
  | [], p => p
  | i :: rest, p => applyList rest (p - MvPolynomial.pderiv i p)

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

theorem apply_specialize (l : List (Fin m)) (q : MvPolynomial (Fin m) (Polynomial ℂ)) (x : ℂ) :
    map (Polynomial.evalRingHom x) (l.foldl (fun p i => p - pderiv i p) q) =
      applyList l (map (Polynomial.evalRingHom x) q) := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,ih, applyList,map_sub,pderiv_map]

noncomputable def varBase (A : Fin m → Mat d) (x : ℂ) (z : Fin m → ℂ) : Mat d :=
  x • (1 : Mat d) + ∑ i, z i • A i

theorem matStep (A : Fin m → Mat d) (x : ℂ) (z : Fin m → ℂ) (i : Fin m) (t : ℂ) :
    varBase A x (z + Pi.single i t) = varBase A x z + t • A i := by
  have h : ∑ j, (Pi.single (M := fun _ : Fin m => ℂ) i t) j • A j = t • A i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  unfold varBase
  simp only [Pi.add_apply,add_smul, Finset.sum_add_distrib,h, add_assoc]

theorem specialized_det (A : Fin m → Mat d) (x : ℂ) (z : Fin m → ℂ) :
    eval z (map (Polynomial.evalRingHom x) (mixedDetPoly A)) = Matrix.det (varBase A x z) := by
  unfold mixedDetPoly
  refine (RingHom.map_det ((eval z).comp (map (Polynomial.evalRingHom x))) _).trans ?_
  apply congrArg Matrix.det
  ext i j
  change (eval z (map (Polynomial.evalRingHom x)
    (C (if i = j then Polynomial.X else 0) +
    ∑ k : Fin m, X k * C (Polynomial.C (A k i j))))) = _
  by_cases hi : i = j <;>
    simp [varBase, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,hi]

theorem atScalar (A : Fin m → Mat d) (x : ℂ) :
    (mixedCharPoly A).eval x = mixed A x := by
  have he := transfer_eval (fun i M t => M + t • A i) id (varBase A x) (matStep A x)
    Matrix.det (map (Polynomial.evalRingHom x) (mixedDetPoly A)) (specialized_det A x)
    (List.finRange m) (fun _ => 0)
  rw [List.map_id, same_operator_list (List.reverse_perm (List.finRange m))] at he
  have hz : varBase A x (fun _ => 0) = x • (1 : Mat d) := by simp [varBase]
  rw [hz] at he
  change Polynomial.evalRingHom x (mixedCharPoly A) = _
  rw [mixedCharPoly, map_eval, apply_specialize]
  have base : (Polynomial.evalRingHom x) ∘ (fun _ : Fin m => (0 : Polynomial ℂ)) =
      (fun _ : Fin m => (0:ℂ)) := by funext i; exact map_zero _
  rw [base]
  exact he

theorem psdEqual (A : Mat d) : psdMat A ↔ A.PosSemidef := by
  have e (x : Fin d → ℂ) : (∑ i, ∑ j, star (x i) * A i j * x j) = star x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [psdMat, e, Complex.nonneg_iff, eq_comm (a := (0:ℝ))]

theorem factorReal (p : Polynomial ℂ) {a : Fin d → ℝ}
    (h : factored (fun z => p.eval z) a) : realRootedPoly p := by
  obtain ⟨_,k,hk,hp⟩ := h
  dsimp only at hp
  let q : Polynomial ℝ := Polynomial.C k * ∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))
  have he : p = Polynomial.map Complex.ofRealHom q := by
    apply Polynomial.funext
    intro z
    rw [hp, Polynomial.eval_map]
    simp [q, Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd]
  constructor
  · intro n
    rw [he, Polynomial.coeff_map]
    rfl
  · intro z hz
    rw [hp] at hz
    rcases mul_eq_zero.mp hz with hh | hh
    · exact (hk.ne' (Complex.ofReal_eq_zero.mp hh)).elim
    · obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hh
      rw [sub_eq_zero.mp hi]
      rfl

theorem solution : Audit.A2678.claim_18 ↔ Audit.A2678s18.claim_1 := by
  constructor
  · intro h d m A hps
    obtain ⟨a,ha⟩ := h d m A (fun i => (psdEqual _).mp (hps i))
    apply factorReal (mixedCharPoly A) (a := a)
    simp only [atScalar]
    exact ha
  · intro h d m A hp
    have hr := (h d m A (fun i => (psdEqual _).mpr (hp i))).2
    obtain ⟨p,hmon,hdeg,he⟩ := Audit.A2678.mixedPoly18 A
    have pe : p = mixedCharPoly A := by
      apply Polynomial.funext
      intro z
      exact (he z).symm.trans (atScalar A z).symm
    subst p
    obtain ⟨a,ha⟩ := Audit.A2678.sortedRoots18 d _ hmon hdeg hr
    refine ⟨a,?_⟩
    simp only [atScalar] at ha
    exact ha

end Sub.S10058
