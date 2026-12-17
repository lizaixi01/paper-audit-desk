import Mathlib
import Audit.A3540
import Audit.A3540s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3540s1

open Matrix
open scoped Matrix

private def axis (w : ℝ) : Fin 1 → ℝ := fun _ => w

private theorem axis_at_zero (w : Fin 1 → ℝ) : axis (w 0) = w :=
  funext fun i => congrArg w (Subsingleton.elim (0 : Fin 1) i)

private theorem axis_cost (c : ℝ) (w : Fin 1 → ℝ) : axis c ⬝ᵥ w = c * w 0 := by
  rw [dotProduct, Fin.sum_univ_one]
  rfl

private def feasible : Set (Fin 1 → ℝ) :=
  {w | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2}

private theorem image_cost (S : Set ℝ) (c : ℝ) :
    ((fun w : Fin 1 → ℝ => axis c ⬝ᵥ w) '' (axis '' S)) =
      (fun w : ℝ => c * w) '' S := by
  rw [Set.image_image]
  apply congrArg (fun f : ℝ → ℝ => f '' S)
  funext x
  exact axis_cost c (axis x)

private theorem feasible_agrees : feasible = axis '' Audit.A3540s1.spoFeasibleRegion := by
  ext w
  constructor
  · intro hw
    exact ⟨w 0,hw,axis_at_zero w⟩
  · rintro ⟨t,ht,rfl⟩
    exact ht

private theorem minimum_agrees (c : ℝ) :
    Audit.A3540.optVal feasible (axis c) = Audit.A3540s1.spoOptimalValue c := by
  unfold Audit.A3540.optVal Audit.A3540s1.spoOptimalValue
  rw [feasible_agrees, image_cost]

private theorem scalar_minimum (c x : ℝ) (hx : x ∈ Audit.A3540s1.spoFeasibleRegion) :
    (∀ y ∈ Audit.A3540s1.spoFeasibleRegion, c * x ≤ c * y) ↔
      c * x = Audit.A3540s1.spoOptimalValue c := by
  unfold Audit.A3540s1.spoOptimalValue
  have hCompact : IsCompact ((fun w : ℝ => c * w) '' Audit.A3540s1.spoFeasibleRegion) :=
    isCompact_Icc.image (continuous_const.mul continuous_id)
  have hMem : c * x ∈ (fun w : ℝ => c * w) '' Audit.A3540s1.spoFeasibleRegion :=
    Set.mem_image_of_mem _ hx
  constructor
  · intro h
    refine le_antisymm (le_csInf ⟨_,hMem⟩ ?_) (csInf_le hCompact.bddBelow hMem)
    rintro _ ⟨y,hy,rfl⟩
    exact h y hy
  · intro h y hy
    rw [h]
    exact csInf_le hCompact.bddBelow (Set.mem_image_of_mem _ hy)

private theorem solutions_agree (c : ℝ) :
    Audit.A3540.optSolSet feasible (axis c) = axis '' Audit.A3540s1.spoOptimalSet c := by
  ext w
  unfold Audit.A3540.optSolSet Audit.A3540s1.spoOptimalSet
  constructor
  · rintro ⟨hFeasible,hOpt⟩
    have hFeas : w 0 ∈ Audit.A3540s1.spoFeasibleRegion := hFeasible
    refine ⟨w 0, ⟨hFeas,(scalar_minimum c (w 0) hFeas).mp ?_⟩,axis_at_zero w⟩
    intro y hy
    have h := hOpt (axis y) (show axis y ∈ feasible from hy)
    rw [axis_cost c w, axis_cost c (axis y)] at h
    exact h
  · rintro ⟨x,⟨hx,hEq⟩,rfl⟩
    refine ⟨hx,fun y hy => ?_⟩
    rw [axis_cost c (axis x), axis_cost c y]
    exact (scalar_minimum c x hx).mpr hEq (y 0) hy

private theorem loss_agrees (chat c : ℝ) :
    Audit.A3540.spoLoss feasible (axis chat) (axis c) = Audit.A3540s1.ellSPO chat c := by
  unfold Audit.A3540.spoLoss Audit.A3540s1.ellSPO
  rw [solutions_agree, image_cost, minimum_agrees]

private theorem signs_agree (x : ℝ) : Audit.A3540.realSgn x = Audit.A3540s1.sgnFn x := by
  unfold Audit.A3540.realSgn Audit.A3540s1.sgnFn
  by_cases h : x < 0
  · rw [if_neg (not_lt_of_ge h.le), if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3540.claim_1 ↔ Audit.A3540s1.claim_1 := by
  unfold Audit.A3540.claim_1 Audit.A3540s1.claim_1
  constructor
  · intro first chat c hc
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    have h := first chat c hc
    change Audit.A3540.spoLoss feasible (axis chat) (axis c) = _ at h
    rw [loss_agrees, signs_agree] at h
    exact h
  · intro second chat c hc
    have h := second chat c (Set.mem_insert_iff.mpr (hc.imp id Set.mem_singleton_iff.mpr))
    change Audit.A3540.spoLoss feasible (axis chat) (axis c) = _
    rw [loss_agrees, signs_agree]
    exact h

end Sub.S3540s1
