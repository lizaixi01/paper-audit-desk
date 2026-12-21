import Mathlib
import Audit.A7572

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9363

open Audit.A7572

theorem refute_claim_11 : ¬ Audit.A7572.claim_11 := by
  intro h
  obtain ⟨c, hc⟩ := h 1 0
  have hempty : ¬ exceeds
      (solutions (fun _ : Fin 1 => (0 : LinearRow 1)) (fun _ : Fin 1 => (-1 : ℝ))
        Finset.univ) 0 := by
    rintro ⟨W, hW, hsub⟩
    obtain ⟨z, hzW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    have hzsol := hsub (Finset.mem_coe.mpr hzW)
    have hle := hzsol 0 (Finset.mem_univ 0)
    simp only [ContinuousLinearMap.zero_apply] at hle
    norm_num at hle
  rcases c with _ | _ | c
  · apply hempty
    apply hc 1 (fun _ : Fin 1 => (0 : LinearRow 1)) (fun _ : Fin 1 => (-1 : ℝ))
    intro S hS
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSempty
    refine ⟨{0}, by simp, ?_⟩
    intro z _hz i hi
    exact (Finset.notMem_empty i hi).elim
  · -- c = 1: two rows x ≤ -1 and -x ≤ -1, each alone feasible, jointly empty
    have hconcl := hc 2
      (fun i : Fin 2 => if i = 0 then
        (ContinuousLinearMap.proj (0 : Fin 1) : LinearRow 1)
        else -(ContinuousLinearMap.proj (0 : Fin 1) : LinearRow 1))
      (fun _ : Fin 2 => (-1 : ℝ)) (by
      intro S hS
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS
      subst hi
      have hi01 : i = 0 ∨ i = 1 := by
        have hlt : i.val < 2 := i.isLt
        have hval : i.val = 0 ∨ i.val = 1 := by omega
        rcases hval with hval | hval
        · exact Or.inl (Fin.ext hval)
        · exact Or.inr (Fin.ext hval)
      rcases hi01 with rfl | rfl
      · refine ⟨{fun _ : Fin 1 => -1}, by simp, ?_⟩
        intro z hz
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        subst hz
        intro j hj
        simp only [Finset.mem_singleton] at hj
        subst hj
        simp [realPt]
      · refine ⟨{fun _ : Fin 1 => 1}, by simp, ?_⟩
        intro z hz
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        subst hz
        intro j hj
        simp only [Finset.mem_singleton] at hj
        subst hj
        simp [realPt])
    obtain ⟨W, hW, hsub⟩ := hconcl
    obtain ⟨z, hzW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    have hzsol := hsub (Finset.mem_coe.mpr hzW)
    have h0 := hzsol 0 (Finset.mem_univ 0)
    have h1 := hzsol 1 (Finset.mem_univ 1)
    simp only [if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)] at h0 h1
    simp [realPt] at h0 h1
    linarith
  · -- c ≥ 2: take m = 1 < c, hypothesis vacuous, conclusion false
    apply hempty
    apply hc 1 (fun _ : Fin 1 => (0 : LinearRow 1)) (fun _ : Fin 1 => (-1 : ℝ))
    intro S hS
    exfalso
    have hle : S.card ≤ 1 := by
      calc S.card ≤ Finset.univ.card := Finset.card_le_univ S
        _ = 1 := by simp
    omega

end Sub.S9363
