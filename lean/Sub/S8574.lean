import Mathlib
import Audit.A7281

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8574

open Audit.A7281

-- Counterexample for Lemma 2, part (b): the empty graph on two vertices,
-- B = {0}, C = {1}, k = 0.  The constant vector 1 is an eigenvector of
-- the normalized Laplacian with eigenvalue 0, since that matrix is zero
-- here, but bPart minus cPart is the vector (1, -1), which is not an
-- eigenvector with eigenvalue 2 - 0 = 2.
theorem refute_claim_2 : ¬ Audit.A7281.claim_2 := by
  intro h
  have hunion : ({0} : Set (Fin 2)) ∪ ({1} : Set (Fin 2)) = Set.univ := by
    ext x
    fin_cases x <;> simp
  have hinter : ({0} : Set (Fin 2)) ∩ ({1} : Set (Fin 2)) = ∅ := by
    ext x
    fin_cases x <;> simp
  have hbip : BipartiteBetween (⊥ : SimpleGraph (Fin 2)) {0} {1} := by
    intro x y hadj
    simp at hadj
  have hreg : RegularOn (⊥ : SimpleGraph (Fin 2)) {0} 0 := by
    intro v hv
    simp [RegularOn]
  obtain ⟨-, hpart, -⟩ := h (⊥ : SimpleGraph (Fin 2)) {0} {1} 0 hunion hinter hbip hreg
  have hnorm : normLap (⊥ : SimpleGraph (Fin 2)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normLap, invSqrtDeg, Matrix.mul_apply]
  have heig : IsEigen (normLap (⊥ : SimpleGraph (Fin 2))) (fun _ => (1 : ℝ)) 0 := by
    rw [IsEigen, hnorm]
    simp
  have hcon := hpart (fun _ => (1 : ℝ)) 0 heig
  have h0 : (Matrix.mulVec (normLap (⊥ : SimpleGraph (Fin 2)))
      (bPart {0} (fun _ => (1 : ℝ)) - cPart {1} (fun _ => (1 : ℝ)))) 0 =
      ((2 - (0 : ℝ)) • ((bPart {0} (fun _ => (1 : ℝ)) - cPart {1} (fun _ => (1 : ℝ))) : Fin 2 → ℝ)) 0 :=
    congrFun hcon 0
  rw [hnorm] at h0
  simp [bPart, cPart] at h0

-- Counterexample for Lemma 4, part (c): the empty graph on two vertices,
-- B = {0}, C = {1}, k = l = 0, m = 3.  Both prescribed outer vectors are
-- zero because sqrt 0 = 0, the middle vector is the constant vector 1,
-- all three are adjacency eigenvectors with eigenvalue 0 and pairwise
-- orthogonal, yet the sum of the B part of the middle vector is 1.
theorem refute_claim_4 : ¬ Audit.A7281.claim_4 := by
  intro h
  have hunion : ({0} : Set (Fin 2)) ∪ ({1} : Set (Fin 2)) = Set.univ := by
    ext x
    fin_cases x <;> simp
  have hinter : ({0} : Set (Fin 2)) ∩ ({1} : Set (Fin 2)) = ∅ := by
    ext x
    fin_cases x <;> simp
  have hbip : BipartiteBetween (⊥ : SimpleGraph (Fin 2)) {0} {1} := by
    intro x y hadj
    simp at hadj
  have hregB : RegularOn (⊥ : SimpleGraph (Fin 2)) {0} 0 := by
    intro v hv
    simp [RegularOn]
  have hregC : RegularOn (⊥ : SimpleGraph (Fin 2)) {1} 0 := by
    intro v hv
    simp [RegularOn]
  obtain ⟨-, -, hpart⟩ :=
    h (⊥ : SimpleGraph (Fin 2)) {0} {1} 0 0 hunion hinter hbip hregB hregC
  have hadj : adjMat (⊥ : SimpleGraph (Fin 2)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjMat, SimpleGraph.adjMatrix]
  have heig : ∀ i : Fin 3,
      IsAdjEigen (⊥ : SimpleGraph (Fin 2))
        ((fun (i : Fin 3) (_ : Fin 2) => if i.val = 1 then (1 : ℝ) else 0) i) ((fun _ => (0 : ℝ)) i) := by
    intro i
    rw [IsAdjEigen, hadj]
    simp
  have hx0 : (fun (i : Fin 3) (_ : Fin 2) => if i.val = 1 then (1 : ℝ) else 0) ⟨0, by omega⟩ =
      Real.sqrt ((0 : ℕ) : ℝ) • oneOn ({0} : Set (Fin 2)) +
        Real.sqrt ((0 : ℕ) : ℝ) • oneOn ({1} : Set (Fin 2)) := by
    funext v
    simp [oneOn]
  have hx2 : (fun (i : Fin 3) (_ : Fin 2) => if i.val = 1 then (1 : ℝ) else 0) ⟨3 - 1, by omega⟩ =
      Real.sqrt ((0 : ℕ) : ℝ) • oneOn ({0} : Set (Fin 2)) -
        Real.sqrt ((0 : ℕ) : ℝ) • oneOn ({1} : Set (Fin 2)) := by
    funext v
    simp [oneOn]
  have horth : ∀ i j : Fin 3, i ≠ j →
      (∑ v, (fun (i : Fin 3) (_ : Fin 2) => if i.val = 1 then (1 : ℝ) else 0) i v *
        (fun (i : Fin 3) (_ : Fin 2) => if i.val = 1 then (1 : ℝ) else 0) j v) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two]
  obtain ⟨hsum, -⟩ := hpart 3 (by norm_num)
    (fun (i : Fin 3) (_ : Fin 2) => if i.val = 1 then (1 : ℝ) else 0) (fun _ => (0 : ℝ))
    heig hx0 hx2 horth ⟨1, by norm_num⟩ (by norm_num) (by norm_num)
  rw [Fin.sum_univ_two] at hsum
  simp [bPart] at hsum

end Sub.S8574
