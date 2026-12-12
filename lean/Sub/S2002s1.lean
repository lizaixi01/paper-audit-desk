import Mathlib
import Audit.A2002
import Audit.A2002s1

set_option autoImplicit false

namespace Sub.S2002s1

open Metric

theorem solution : Audit.A2002.claim_1 ↔ Audit.A2002s1.claim_1 := by
  have hnot1 : ¬ Audit.A2002.claim_1 := by
    intro hclaim
    have hprem : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - 0| < δ → ∃ y : ℝ, Audit.A2002.inDisk x y := by
      refine ⟨1, one_pos, ?_⟩
      intro x hx
      refine ⟨0, ?_⟩
      have hxabs : |x| < 1 := by simpa using hx
      have hxl : -1 < x := (abs_lt.mp hxabs).1
      have hxr : x < 1 := (abs_lt.mp hxabs).2
      have hsq : x ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - x by linarith) (show (0 : ℝ) ≤ 1 + x by linarith)]
      simpa [Audit.A2002.inDisk] using hsq
    obtain ⟨a, b, hab, hall⟩ := hclaim 0 hprem
    have h0 := hall 0 (by unfold Audit.A2002.inDisk; norm_num)
    have h1 := hall (1 / 2) (by unfold Audit.A2002.inDisk; norm_num)
    have h2 := hall (-1 / 2) (by unfold Audit.A2002.inDisk; norm_num)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all <;> linarith
  have hnot2 : ¬ Audit.A2002s1.claim_1 := by
    intro hclaim
    obtain ⟨u, hu_norm⟩ : ∃ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = 1 := by
      refine ⟨EuclideanSpace.single 0 1, ?_⟩
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_one]
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0] at hu_norm
      simp at hu_norm
    have hfin_span : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 := by
      rw [finrank_span_singleton hu_ne]
    have hfin_amb : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
      simp [finrank_euclideanSpace]
    have hspan_top : Submodule.span ℝ {u} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hfin_span, hfin_amb]
    have hbot : (Submodule.span ℝ {u})ᗮ = ⊥ := by
      rw [hspan_top]
      simp
    have hzero_of : ∀ z : (Submodule.span ℝ {u})ᗮ, z = 0 := by
      intro z
      obtain ⟨w, hw⟩ := z
      apply Subtype.ext
      rw [hbot] at hw
      have hw0 : w = 0 := by simpa using hw
      simp [hw0]
    have hproj_eq_zero : ∀ x : EuclideanSpace ℝ (Fin 1), Audit.A2002s1.orthProjFun u x = 0 := by
      intro x
      exact hzero_of _
    have hball_int : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆
        interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      interior_maximal ball_subset_closedBall isOpen_ball
    have hnorm_coord : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := by
      intro v
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
    have hbody : Audit.A2002s1.IsStrictlyConvexBody 1
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
      unfold Audit.A2002s1.IsStrictlyConvexBody
      refine ⟨isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ?_, ?_⟩
      · exact ⟨0, hball_int (by simp)⟩
      · have hnorm_frontier : ∀ v : EuclideanSpace ℝ (Fin 1),
            v ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) → ‖v‖ = 1 := by
          intro v hv
          unfold frontier at hv
          obtain ⟨hvcl, hvnot⟩ := hv
          have hv_mem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
            rwa [isClosed_closedBall.closure_eq] at hvcl
          have hv_le : ‖v‖ ≤ 1 := by simpa using hv_mem
          have hv_ge : 1 ≤ ‖v‖ := by
            by_contra hlt
            push_neg at hlt
            exact hvnot (hball_int (by simpa using hlt))
          exact le_antisymm hv_le hv_ge
        intro x hx y hy hxy t ht0 ht1
        have hx_norm : ‖x‖ = 1 := hnorm_frontier x hx
        have hy_norm : ‖y‖ = 1 := hnorm_frontier y hy
        have hx_abs : |x 0| = 1 := by
          rw [← hnorm_coord x]
          exact hx_norm
        have hy_abs : |y 0| = 1 := by
          rw [← hnorm_coord y]
          exact hy_norm
        have hx_cases : x 0 = 1 ∨ x 0 = -1 :=
          (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hx_abs
        have hy_cases : y 0 = 1 ∨ y 0 = -1 :=
          (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hy_abs
        have hw0_eq : ((1 - t) • x + t • y) 0 = (1 - t) * (x 0) + t * (y 0) := by simp
        have hw_norm_lt : ‖(1 - t) • x + t • y‖ < 1 := by
          rcases hx_cases with hx1 | hx1 <;> rcases hy_cases with hy1 | hy1
          · exfalso
            apply hxy
            ext i
            obtain rfl : i = 0 := Subsingleton.elim i 0
            rw [hx1, hy1]
          · rw [hnorm_coord, hw0_eq, hx1, hy1]
            apply abs_lt.mpr
            constructor <;> linarith
          · rw [hnorm_coord, hw0_eq, hx1, hy1]
            apply abs_lt.mpr
            constructor <;> linarith
          · exfalso
            apply hxy
            ext i
            obtain rfl : i = 0 := Subsingleton.elim i 0
            rw [hx1, hy1]
        intro hfront
        unfold frontier at hfront
        obtain ⟨-, hnot⟩ := hfront
        exact hnot (hball_int (by simpa using hw_norm_lt))
    have hmem_image : (0 : (Submodule.span ℝ {u})ᗮ) ∈
        Audit.A2002s1.orthProjFun u '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨0, by simp, hproj_eq_zero 0⟩
    have hiff := hclaim 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) u
      hbody hu_norm 0 hmem_image
    have himage_univ : Audit.A2002s1.orthProjFun u ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      obtain rfl : z = 0 := hzero_of z
      exact hmem_image
    have hLHS : (0 : (Submodule.span ℝ {u})ᗮ) ∈
        interior (Audit.A2002s1.orthProjFun u ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
      simp [himage_univ]
    obtain ⟨xa, xb, hxaS, hxbS, hxaxb, hpa, hpb, hall⟩ := hiff.mp hLHS
    have hmS : (1 / 2 : ℝ) • xa + (1 / 2 : ℝ) • xb ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 hxaS hxbS
        (by norm_num) (by norm_num) (by norm_num)
    have hm_proj : Audit.A2002s1.orthProjFun u
        ((1 / 2 : ℝ) • xa + (1 / 2 : ℝ) • xb) = 0 := hproj_eq_zero _
    rcases hall _ hmS hm_proj with hm | hm
    · have h3 : (1 / 2 : ℝ) • xb = (1 / 2 : ℝ) • xa := by
        have h4 : (1 / 2 : ℝ) • xa + (1 / 2 : ℝ) • xb =
            (1 / 2 : ℝ) • xa + (1 / 2 : ℝ) • xa := by
          rw [hm, ← add_smul, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, one_smul]
        exact add_left_cancel h4
      have h5 : xb = xa := by
        have h6 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => (2 : ℝ) • v) h3
        have hmul : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        simp only [smul_smul, hmul, one_smul] at h6
        exact h6
      exact hxaxb h5.symm
    · have h3 : (1 / 2 : ℝ) • xa = (1 / 2 : ℝ) • xb := by
        have h4 : (1 / 2 : ℝ) • xa + (1 / 2 : ℝ) • xb =
            (1 / 2 : ℝ) • xb + (1 / 2 : ℝ) • xb := by
          rw [hm, ← add_smul, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, one_smul]
        exact add_right_cancel h4
      have h5 : xa = xb := by
        have h6 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => (2 : ℝ) • v) h3
        have hmul : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        simp only [smul_smul, hmul, one_smul] at h6
        exact h6
      exact hxaxb h5
  exact ⟨fun h => absurd h hnot1, fun h => absurd h hnot2⟩

end Sub.S2002s1
