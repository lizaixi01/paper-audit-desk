import Mathlib
import Audit.A10232
import Audit.A10232s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s11

open Audit.A10232 Audit.A10232s11 Matrix

private theorem col_norms {n p : ℕ} (X : Mat n p) :
    (∀ j, l2Norm (fun i => X i j) = 1) ↔ unitCols X := by
  simp only [unitCols,l2Norm,e2sum,Real.sqrt_eq_one]
  rfl

private theorem by_matrix {m n : ℕ} (U : Mat m n) :
    U.conjTranspose * U = 1 ↔ orthogonal U := by
  rw [conjTranspose_eq_transpose_of_trivial]
  constructor
  · intro h v
    rw [mulVec_mulVec,h,one_mulVec]
  · intro h
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec,h,one_mulVec]

private theorem feasible_eq {n p : ℕ} [Nonempty (Fin p)] (X : Mat n p)
    (y : V n) (lam σ : ℝ) (v : V p) :
    v ∈ dantzigFeasible X y lam σ ↔ feasible X y (lam*σ) v := by
  simp only [dantzigFeasible,Set.mem_setOf_eq,conjTranspose_eq_transpose_of_trivial,
    Audit.A10232s11.residual,lInfNorm,feasible,cap]
  exact ciSup_le_iff (Finite.bddAbove_range _)

private theorem selects_eq {n p : ℕ} [Nonempty (Fin p)] (X : Mat n p)
    (y : V n) (lam σ : ℝ) (v : V p) :
    isDantzigSelector X y lam σ v ↔ ds X y (lam*σ) v := by
  simp only [isDantzigSelector,ds,feasible_eq,mass,l1Norm]

theorem solution : Audit.A10232.claim_11 ↔ Audit.A10232s11.claim_1 := by
  constructor
  · intro h n p hn hp X hx y lam σ hl hs U hu
    let : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
    have t := fun v => h U X y v lam σ ((by_matrix U).mp hu) ((col_norms X).mp hx) hl hs
    refine ⟨fun v => ?_,Set.ext fun v => ?_,fun v => ?_⟩
    · rw [selects_eq,selects_eq]
      exact (t v).2.2
    · rw [feasible_eq,feasible_eq]
      exact (t v).2.1
    · rw [conjTranspose_eq_transpose_of_trivial]
      exact (t v).1
  · intro h m n p U X y b lam σ hu hx hl hs
    by_cases square : m = n ∧ 0 < n ∧ 0 < p
    · obtain ⟨rfl,hn,hp⟩ := square
      let : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
      obtain ⟨hs',he,hr⟩ := h _ _ hn hp X ((col_norms X).mpr hx) y lam σ hl hs U
        ((by_matrix U).mpr hu)
      refine ⟨?_,?_,?_⟩
      · simpa only [conjTranspose_eq_transpose_of_trivial] using hr b
      · rw [←feasible_eq,←feasible_eq,he]
      · rw [←selects_eq,←selects_eq]
        exact hs' b
    · have f (v : V p) : feasible (U*X) (U *ᵥ y) (lam*σ) v ↔ feasible X y (lam*σ) v := by
        unfold feasible
        rw [← mulVec_mulVec,← mulVec_sub,transpose_mul,← mulVec_mulVec,hu]
      refine ⟨?_,f _,?_⟩
      · rw [← mulVec_mulVec,← mulVec_sub,transpose_mul,← mulVec_mulVec,hu]
      · simp only [ds,f]

end Sub.S10232s11
