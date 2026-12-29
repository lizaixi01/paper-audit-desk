import Mathlib
import Audit.A7690

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10878

/- At the included endpoint α = 1, even a positive unit vector need not be fixed
   by the transposition of the vertices of K₂. No assertion is made about α < 1. -/
open Audit.A7690 SimpleGraph Matrix Finset
open scoped Matrix
universe w

lemma unequal_entries :
    ∃ (u v : ULift.{w} (Fin 2)) (x : ULift.{w} (Fin 2) → ℝ),
      (∃ e : (⊤ : SimpleGraph (ULift.{w} (Fin 2))) ≃g ⊤, e u = v) ∧
      vectorFor (aMatrix (⊤ : SimpleGraph (ULift.{w} (Fin 2))) 1) (lambdaMaxG (⊤ : SimpleGraph (ULift.{w} (Fin 2))) 1) x ∧
      (∀ i, 0 < x i) ∧ (∑ i, x i ^ 2) = 1 ∧ x u ≠ x v := by
  let V := ULift.{w} (Fin 2)
  let u : V := ⟨0⟩
  let v : V := ⟨1⟩
  let x : V → ℝ := fun i => if i.down = 0 then 3/5 else 4/5
  let e : (⊤ : SimpleGraph V) ≃g ⊤ :=
    { toEquiv := Equiv.swap u v
      map_rel_iff' := by
        intro i j
        rw [top_adj,top_adj]
        exact (Equiv.swap u v).injective.ne_iff }
  have d : ∀ i : V, ((⊤ : SimpleGraph V).degree i : ℝ) = 1 := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree,neighborFinset_top,Finset.card_compl]
    simp [V]
  have mat : aMatrix (⊤ : SimpleGraph V) 1 = 1 := by
    rw [aMatrix,one_smul,sub_self,zero_smul,add_zero,degMatrix,funext d,diagonal_one]
  have xpos : ∀ i, 0 < x i := by
    intro i
    unfold x
    split <;> norm_num
  have ne : x ≠ 0 := fun h => (xpos u).ne' (congrFun h u)
  have spectrum_one : eigenSet (1 : Matrix V V ℝ) = {1} := by
    ext t
    constructor
    · rintro ⟨y,ny,hy⟩
      rw [one_mulVec] at hy
      exact (smul_left_inj ny).mp (show t • y = (1 : ℝ) • y by rw [← hy, one_smul])
    · rintro (rfl : t = 1)
      exact ⟨x,ne,by rw [one_mulVec,one_smul]⟩
  refine ⟨u,v,x,⟨e,Equiv.swap_apply_left u v⟩,⟨ne,?_⟩,xpos,?_,?_⟩
  · rw [lambdaMaxG,lambdaMax,mat,spectrum_one,csSup_singleton,one_mulVec,one_smul]
  · rw [← (Equiv.ulift.symm : Fin 2 ≃ V).sum_comp (fun i => x i ^ 2),Fin.sum_univ_two]
    norm_num [x]
  · norm_num [x,u,v]

theorem refute_claim_14 : ¬ Audit.A7690.claim_14 := by
  intro h
  obtain ⟨u,v,x,e,hx,_,_,ne⟩ := unequal_entries
  exact ne (h (ULift (Fin 2)) ⊤ 1 zero_le_one le_rfl connected_top u v e x hx)

theorem refute_claim_15 : ¬ Audit.A7690.claim_15 := by
  intro h
  obtain ⟨u,v,x,e,hx,_,_,ne⟩ := unequal_entries
  exact ne (h (ULift (Fin 2)) ⊤ 1 zero_le_one le_rfl connected_top x hx u v e)

end Sub.S10878
