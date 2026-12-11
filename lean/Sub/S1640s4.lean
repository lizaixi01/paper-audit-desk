import Mathlib
import Audit.A1640
import Audit.A1640s4

set_option autoImplicit false

namespace Sub.S1640s4

theorem solution : Audit.A1640.claim_4 ↔ Audit.A1640s4.claim_1 := by
  have hfalse_s4 : ¬ Audit.A1640s4.claim_1 := by
    intro h
    have hs : StrictMono (fun _ : Fin 1 => (0 : Fin 1)) := by
      intro a b hab
      exfalso
      have hab' : a.val < b.val := hab
      have ha : a.val < 1 := a.2
      have hb : b.val < 1 := b.2
      omega
    have hEq := h 1 1 (fun _ : Fin 1 => (0 : Fin 1)) hs
    have hyL : (fun i : Fin 1 => if i ∈ Set.range (fun _ : Fin 1 => (0 : Fin 1)) then (1 : ℝ) else 0) ∈ Audit.A1640s4.schubertPolytope 1 1 (fun _ : Fin 1 => (0 : Fin 1)) := by
      refine subset_convexHull ℝ _ ⟨(fun _ : Fin 1 => (0 : Fin 1)), hs, fun j => le_rfl, rfl⟩
    rw [hEq] at hyL
    obtain ⟨-, -, hpre⟩ := hyL
    specialize hpre 0
    have hpre0 : Audit.A1640s4.prefixSum 1 (fun i : Fin 1 => if i ∈ Set.range (fun _ : Fin 1 => (0 : Fin 1)) then (1 : ℝ) else 0) ((fun _ : Fin 1 => (0 : Fin 1)) 0).val = 0 := by
      unfold Audit.A1640s4.prefixSum
      apply Finset.sum_eq_zero
      intro i _
      have hi : ¬ i.val + 1 ≤ ((fun _ : Fin 1 => (0 : Fin 1)) 0).val := by
        have h0 : ((fun _ : Fin 1 => (0 : Fin 1)) 0).val = 0 := by simp
        rw [h0]
        omega
      rw [if_neg hi]
    rw [hpre0] at hpre
    have hval : ((0 : Fin 1).val : ℝ) = 0 := by simp
    rw [hval] at hpre
    norm_num at hpre
  have hfalse_a : ¬ Audit.A1640.claim_4 := by
    intro h
    have hEq := h 2 Finset.univ
    set pt : Fin 2 → ℝ := fun i => if i.val = 0 then 2 else 0 with hptdef
    have hpt0 : pt 0 = 2 := by
      have h0eq : (0 : Fin 2).val = 0 := by decide
      rw [hptdef]
      show (if (0 : Fin 2).val = 0 then (2 : ℝ) else 0) = 2
      rw [if_pos h0eq]
    have hpt1 : pt 1 = 0 := by
      have hne : ¬ (1 : Fin 2).val = 0 := by decide
      rw [hptdef]
      show (if (1 : Fin 2).val = 0 then (2 : ℝ) else 0) = 0
      rw [if_neg hne]
    have hpt_nonneg : ∀ i : Fin 2, 0 ≤ pt i := by
      intro i
      by_cases hi : i.val = 0
      · have hpi : pt i = 2 := by
          rw [hptdef]
          show (if i.val = 0 then (2 : ℝ) else 0) = 2
          rw [if_pos hi]
        rw [hpi]
        norm_num
      · have hpi : pt i = 0 := by
          rw [hptdef]
          show (if i.val = 0 then (2 : ℝ) else 0) = 0
          rw [if_neg hi]
        rw [hpi]
    have hsum : ∑ i : Fin 2, pt i = 2 := by
      rw [Fin.sum_univ_two, hpt0, hpt1]
      norm_num
    have huniv_indep : (Audit.A1640.schubertMatroid 2 Finset.univ).indep Finset.univ := by
      intro x
      show (Finset.univ.filter (fun y : Fin 2 => x ≤ y)).card ≤ (Finset.univ.filter (fun y : Fin 2 => x ≤ y)).card
      exact le_rfl
    have huniv_basis : Audit.A1640.isBasis (Audit.A1640.schubertMatroid 2 Finset.univ) Finset.univ := by
      refine ⟨huniv_indep, ?_⟩
      intro I _ hsub
      exact Finset.Subset.antisymm (Finset.subset_univ I) hsub
    have hpoly : Audit.A1640.matroidPolytope (Audit.A1640.schubertMatroid 2 Finset.univ) = {fun _ : Fin 2 => (1 : ℝ)} := by
      have hset : {x : Fin 2 → ℝ | ∃ B : Finset (Fin 2), Audit.A1640.isBasis (Audit.A1640.schubertMatroid 2 Finset.univ) B ∧ x = Audit.A1640.basisVec B} = {fun _ : Fin 2 => (1 : ℝ)} := by
        ext y
        constructor
        · rintro ⟨B, hB, rfl⟩
          have hBuniv : B = Finset.univ := (hB.2 Finset.univ huniv_indep (Finset.subset_univ B)).symm
          rw [Set.mem_singleton_iff]
          ext i
          simp only [Audit.A1640.basisVec, hBuniv, Finset.mem_univ, if_true]
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          refine ⟨Finset.univ, huniv_basis, ?_⟩
          rw [hy]
          ext i
          simp only [Audit.A1640.basisVec, Finset.mem_univ, if_true]
      unfold Audit.A1640.matroidPolytope
      rw [hset]
      exact convexHull_singleton _
    have hptNot : pt ∉ Audit.A1640.matroidPolytope (Audit.A1640.schubertMatroid 2 Finset.univ) := by
      rw [hpoly, Set.mem_singleton_iff]
      intro hmemPt
      have h1 := congrFun hmemPt 0
      rw [hpt0] at h1
      norm_num at h1
    have hptMem : pt ∈ Audit.A1640.matroidPolytope (Audit.A1640.schubertMatroid 2 Finset.univ) := by
      rw [hEq]
      refine ⟨hpt_nonneg, ?_, ?_⟩
      · rw [hsum, Finset.card_univ, Fintype.card_fin]
        norm_num
      · intro j
        have hjlt : j.val < 2 := by simpa using j.2
        have hjR : (j.val : ℝ) ≤ 1 := by
          have hjle : j.val ≤ 1 := by omega
          exact_mod_cast hjle
        have hmem : (0 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 => i ≤ Finset.univ.orderEmbOfFin rfl j) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          show (0 : Fin 2).val ≤ (Finset.univ.orderEmbOfFin rfl j).val
          exact Nat.zero_le _
        have hsingle : pt 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => i ≤ Finset.univ.orderEmbOfFin rfl j), pt i :=
          Finset.single_le_sum (fun i _ => hpt_nonneg i) hmem
        refine le_trans ?_ hsingle
        rw [hpt0]
        push_cast
        linarith
    exact hptNot hptMem
  exact iff_of_false hfalse_a hfalse_s4

end Sub.S1640s4
