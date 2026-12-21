import Mathlib
import Audit.A7572

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9361

open Audit.A7572

theorem refute_claim_15 : ¬ Audit.A7572.claim_15 := by
  intro h
  have hrank : ranked (fun _ : Fin 1 => (0 : LinearRow 0)) (fun _ : Fin 1 => (-1 : ℝ))
      (0 : LinearRow 0) 1 (fun _ _ : ZPoint 0 => True)
      (fun G : Finset (Fin 1) => if G = ∅ then {0} else ∅) := by
    haveI : Std.Refl (fun _ _ : ZPoint 0 => True) := ⟨fun _ => trivial⟩
    haveI : IsTrans (ZPoint 0) (fun _ _ : ZPoint 0 => True) :=
      ⟨fun _ _ _ _ _ => trivial⟩
    haveI : Std.Antisymm (fun _ _ : ZPoint 0 => True) :=
      ⟨fun a b _ _ => by funext i; exact Fin.elim0 i⟩
    haveI : Std.Total (fun _ _ : ZPoint 0 => True) :=
      ⟨fun a b => Or.inl trivial⟩
    haveI : IsPreorder (ZPoint 0) (fun _ _ : ZPoint 0 => True) := ⟨⟩
    haveI : IsPartialOrder (ZPoint 0) (fun _ _ : ZPoint 0 => True) := ⟨⟩
    haveI : IsLinearOrder (ZPoint 0) (fun _ _ : ZPoint 0 => True) := ⟨⟩
    refine ⟨inferInstance, ?_, ?_⟩
    · intro x y hxy
      simp only [ContinuousLinearMap.zero_apply] at hxy
      exact absurd hxy (lt_irrefl 0)
    · intro G
      by_cases hG : G = ∅
      · left
        subst hG
        simp only [if_pos rfl]
        refine ⟨by simp, ?_, fun x _ y _ _ => trivial⟩
        intro z _
        simp only [solutions, Finset.notMem_empty, false_implies, implies_true,
          Set.mem_setOf_eq]
      · right
        have h0G : (0 : Fin 1) ∈ G := by
          by_contra h0
          apply hG
          ext i
          simp only [Finset.notMem_empty, iff_false]
          have hi : i = 0 := Subsingleton.elim i 0
          rw [hi]
          exact h0
        simp only [if_neg hG]
        refine ⟨by simp [hG], ?_⟩
        rintro ⟨W, hW, hsub⟩
        have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨z, hzW⟩ := hWne
        have hzsol : z ∈ solutions (fun _ : Fin 1 => (0 : LinearRow 0))
            (fun _ : Fin 1 => (-1 : ℝ)) G := hsub (Finset.mem_coe.mpr hzW)
        have hle := hzsol 0 h0G
        simp only [ContinuousLinearMap.zero_apply] at hle
        norm_num at hle
  have hu : IsLeast {d | admissible 0 1 d} 0 := by
    constructor
    · intro m A b Z hcard _hsol
      refine ⟨∅, by simp, ?_⟩
      ext z
      simp only [solutions, Finset.notMem_empty, false_implies, implies_true,
        Set.mem_setOf_eq, Finset.mem_coe, true_iff]
      have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hwZ⟩ := hZne
      have hzw : z = w := by
        funext i
        exact Fin.elim0 i
      rw [hzw]
      exact hwZ
    · intro d _
      exact Nat.zero_le d
  have hcond : ∀ F : Finset (Fin 1), F ⊂ Finset.univ →
      ¬ Disjoint Finset.univ
        (violators (fun _ : Fin 1 => (0 : LinearRow 0)) (fun _ : Fin 1 => (-1 : ℝ))
          (fun G : Finset (Fin 1) => if G = ∅ then {0} else ∅) F) := by
    intro F hF hdisj
    have hFempty : F = ∅ := by
      by_contra hne
      have h0F : (0 : Fin 1) ∈ F := by
        by_contra h0
        apply hne
        ext i
        simp only [Finset.notMem_empty, iff_false]
        have hi : i = 0 := Subsingleton.elim i 0
        rw [hi]
        exact h0
      have huniv : F = Finset.univ := by
        ext i
        simp only [Finset.mem_univ, iff_true]
        have hi : i = 0 := Subsingleton.elim i 0
        rw [hi]
        exact h0F
      exact absurd huniv (Finset.ssubset_iff_subset_ne.mp hF).2
    subst hFempty
    have hmem : (0 : Fin 1) ∈
        violators (fun _ : Fin 1 => (0 : LinearRow 0)) (fun _ : Fin 1 => (-1 : ℝ))
          (fun G : Finset (Fin 1) => if G = ∅ then {0} else ∅) ∅ := by
      simp only [violators, Finset.mem_filter, Finset.mem_univ, true_and, if_pos rfl,
        Finset.mem_singleton]
      exact ⟨0, by simp, by simp⟩
    exact Finset.disjoint_left.mp hdisj (Finset.mem_univ 0) hmem
  have hle := h 0 1 1 (by norm_num) (fun _ : Fin 1 => (0 : LinearRow 0))
    (fun _ : Fin 1 => (-1 : ℝ)) (0 : LinearRow 0) (fun _ _ : ZPoint 0 => True)
    (fun G : Finset (Fin 1) => if G = ∅ then {0} else ∅) hrank 0 hu Finset.univ hcond
  simp at hle

end Sub.S9361
