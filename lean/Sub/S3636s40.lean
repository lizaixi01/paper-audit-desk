import Mathlib
import Audit.A3636
import Audit.A3636s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s40

open Audit.A3636 Audit.A3636s40 Matrix Finset
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def realMat (M : Matrix V V ℤ) : SgM V := Matrix.of fun i j => (M i j : ℝ)

theorem lift_eq (M N : Matrix V V ℤ) : M = N ↔ realMat M = realMat N := by
  constructor
  · rintro rfl; rfl
  · intro h
    ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun h i) j)

theorem lift_deg (A : SgM V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ha : ∀ i j, |A i j| = if G.Adj i j then (1:ℝ) else 0) :
    realMat (degreeMatrix G) = sgD A := by
  have h (i : V) : sgDeg A i = (G.degree i : ℝ) := by
    have hc : (univ.filter fun j => G.Adj i j) = G.neighborFinset i := by
      ext j
      simp
    unfold sgDeg
    simp_rw [ha]
    rw [← sum_filter,hc,sum_const,G.card_neighborFinset_eq_degree]
    simp
  ext i j
  by_cases hij : i = j
  · subst j
    simp [realMat,degreeMatrix,sgD,h]
    congr 1
    exact Subsingleton.elim _ _
  · simp [realMat,degreeMatrix,sgD,hij]

theorem matrix_forms (A : SgM V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ha : ∀ i j, |A i j| = if G.Adj i j then (1:ℝ) else 0) :
    (sgU A = sgU (sgU A) ∧ sgL (sgU A) = sgD A - sgU A ∧
      sgL (-sgU A) = sgD A + sgU A) ↔
    (allPositiveAdjacency G = ordinaryAdjacency G ∧ allPositiveLaplacian G = ordinaryLaplacian G ∧
      allNegativeLaplacian G = signlessLaplacian G) := by
  have hp (i j : V) :
      ((signedAdjacencyMatrix G (fun _ _ _ => true) i j : ℤ) : ℝ) = |A i j| := by
    rw [ha]
    by_cases e : G.Adj i j <;> simp [signedAdjacencyMatrix,e,signToInt]
  have hn (i j : V) :
      ((signedAdjacencyMatrix G (fun _ _ _ => false) i j : ℤ) : ℝ) = -|A i j| := by
    rw [ha]
    by_cases e : G.Adj i j <;> simp [signedAdjacencyMatrix,e,signToInt]
  have ho (i j : V) : ((ordinaryAdjacency G i j : ℤ) : ℝ) = |A i j| := by
    rw [ha]
    by_cases e : G.Adj i j <;> simp [ordinaryAdjacency,e]
  have hu : realMat (ordinaryAdjacency G) = sgU (sgU A) := by
    ext i j
    simp [realMat,sgU,ho]
  have hv : realMat (allPositiveAdjacency G) = sgU A := by
    ext i j
    exact hp i j
  have hd (i j : V) : ((degreeMatrix G i j : ℤ) : ℝ) = sgD A i j :=
    congrFun (congrFun (lift_deg A G ha) i) j
  have h₁ : realMat (allPositiveLaplacian G) = sgL (sgU A) := by
    have he : sgD (sgU A) = sgD A := by simp [sgD,sgDeg,sgU]
    ext i j
    simp only [allPositiveLaplacian,signedLaplacianMatrix,realMat,of_apply,Matrix.sub_apply,
      Int.cast_sub,hp,hd,sgL,he]
    rfl
  have h₂ : realMat (ordinaryLaplacian G) = sgD A - sgU A := by
    ext i j
    simp only [ordinaryLaplacian,realMat,of_apply,Matrix.sub_apply,Int.cast_sub,ho,hd]
    rfl
  have h₃ : realMat (allNegativeLaplacian G) = sgL (-sgU A) := by
    have he : sgD (-sgU A) = sgD A := by simp [sgD,sgDeg,sgU]
    ext i j
    simp only [allNegativeLaplacian,signedLaplacianMatrix,realMat,of_apply,Matrix.sub_apply,
      Int.cast_sub,hn,hd,sgL,he]
    rfl
  have h₄ : realMat (signlessLaplacian G) = sgD A + sgU A := by
    ext i j
    simp only [signlessLaplacian,realMat,of_apply,Matrix.add_apply,Int.cast_add,ho,hd]
    rfl
  rw [lift_eq (allPositiveAdjacency G),lift_eq (allPositiveLaplacian G),
    lift_eq (allNegativeLaplacian G),hu,hv,h₁,h₂,h₃,h₄]

theorem solution : Audit.A3636.claim_40 ↔ Audit.A3636s40.claim_1 := by
  classical
  constructor
  · intro h V ft G
    let A : SgM V := Matrix.of fun i j => if G.Adj i j then 1 else 0
    have g : sgGraph A := by
      refine ⟨fun i => by simp [A],?_,?_⟩
      · intro i j
        simp only [A,of_apply]
        rw [G.adj_comm i j]
      · intro i j
        by_cases he : G.Adj i j <;> simp [A,he,sgEntry,sgSign]
    apply (matrix_forms A G ?_).mp (h V A g)
    intro i j
    by_cases he : G.Adj i j <;> simp [A,he]
  · intro h V ft de A g
    let G : SimpleGraph V := {
      Adj := fun i j => A i j ≠ 0
      symm := ⟨fun i j hij hji => hij ((g.2.1 i j).trans hji)⟩
      loopless := ⟨fun i hii => hii (g.1 i)⟩ }
    apply (matrix_forms A G ?_).mpr (h V G)
    intro i j
    change |A i j| = if A i j ≠ 0 then 1 else 0
    rcases g.2.2 i j with he | (he|he) <;> simp [he]

end Sub.S3636s40
