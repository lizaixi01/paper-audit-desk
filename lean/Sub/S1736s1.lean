import Mathlib
import Audit.A1736
import Audit.A1736s1

set_option autoImplicit false

namespace Sub.S1736s1

theorem solution : Audit.A1736.claim_1 ↔ Audit.A1736s1.claim_1 := by
  have hAfalse : ¬ Audit.A1736.claim_1 := by
    intro h
    have hdeg : ∀ u : Fin 4, @Audit.A1736.halfEdgeDegree 4 2 (fun a : Fin (2 * 2) => a) u = 1 := by
      intro u
      have hfilt : Finset.univ.filter (fun a : Fin (2 * 2) => a = u) = {u} := by
        ext a
        simp
      simp [Audit.A1736.halfEdgeDegree, hfilt]
    have hedge : ∀ f : Fin (2 * 2) → Fin (2 * 2), (∀ a, f (f a) = a ∧ f a ≠ a) → @Audit.A1736.edgeComponents 4 2 (fun a : Fin (2 * 2) => a) f = 2 := by
      intro f hf
      have hinj : Function.Injective f := by
        intro a b hab
        have h := congrArg f hab
        rw [(hf a).1, (hf b).1] at h
        exact h
      have heqcard : @Audit.A1736.edgeComponents 4 2 (fun a : Fin (2 * 2) => a) f = (Finset.univ.filter (fun a : Fin (2 * 2) => a < f a)).card := by
        simp [Audit.A1736.edgeComponents, hdeg]
      rw [heqcard]
      have hcomp : Finset.univ.filter (fun a : Fin (2 * 2) => ¬ a < f a) = (Finset.univ.filter (fun a : Fin (2 * 2) => a < f a)).image f := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hb
          refine ⟨f b, ?_, (hf b).1⟩
          rw [(hf b).1]
          exact lt_of_le_of_ne (not_lt.mp hb) (hf b).2
        · rintro ⟨a, ha, rfl⟩
          rw [(hf a).1]
          exact not_lt.mpr (le_of_lt ha)
      have htotal := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun a : Fin (2 * 2) => a < f a)
      have hcardimage : (Finset.univ.filter (fun a : Fin (2 * 2) => ¬ a < f a)).card = (Finset.univ.filter (fun a : Fin (2 * 2) => a < f a)).card := by
        rw [hcomp]
        apply Finset.card_image_of_injective
        exact hinj
      rw [hcardimage] at htotal
      simp only [Finset.card_univ, Fintype.card_fin] at htotal
      omega
    have hcardposA : 0 < (Audit.A1736.configurationMatchings 2).card := by
      apply Finset.card_pos.mpr
      refine ⟨⇑((Equiv.swap (0 : Fin (2 * 2)) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin (2 * 2)))), ?_⟩
      unfold Audit.A1736.configurationMatchings
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro a
      fin_cases a <;> decide
    have hsumA : Finset.sum (Audit.A1736.configurationMatchings 2) (fun f => @Audit.A1736.edgeComponents 4 2 (fun a : Fin (2 * 2) => a) f) = (Audit.A1736.configurationMatchings 2).card * 2 := by
      have h1 : Finset.sum (Audit.A1736.configurationMatchings 2) (fun f => @Audit.A1736.edgeComponents 4 2 (fun a : Fin (2 * 2) => a) f) = Finset.sum (Audit.A1736.configurationMatchings 2) (fun _ => (2 : ℕ)) := by
        apply Finset.sum_congr rfl
        intro f hf
        apply hedge f
        intro a
        have hf2 := hf
        unfold Audit.A1736.configurationMatchings at hf2
        rw [Finset.mem_filter] at hf2
        exact hf2.2 a
      rw [h1]
      simp
    have hfeasA : Audit.A1736.feasibleDegreeSequence (fun a : Fin (2 * 2) => a) := by
      unfold Audit.A1736.feasibleDegreeSequence
      refine ⟨fun u v => decide (u.val / 2 = v.val / 2 ∧ u ≠ v), ?_, ?_, ?_⟩
      · intro u
        fin_cases u <;> decide
      · intro u v
        fin_cases u <;> fin_cases v <;> decide
      · intro u
        rw [hdeg u]
        fin_cases u <;> decide
    have hexpA : @Audit.A1736.expectedEdgeComponents 4 2 (fun a : Fin (2 * 2) => a) = 2 := by
      have hcQ : ((Audit.A1736.configurationMatchings 2).card : ℚ) ≠ 0 := by
        exact_mod_cast hcardposA.ne'
      unfold Audit.A1736.expectedEdgeComponents
      rw [hsumA]
      push_cast
      rw [div_eq_iff hcQ]
      ring
    have honeA : @Audit.A1736.oneDegreeCount 4 2 (fun a : Fin (2 * 2) => a) = 4 := by
      simp [Audit.A1736.oneDegreeCount, hdeg]
    have hchoose : Nat.choose 4 2 = 6 := by decide
    have hspec := h 4 2 (fun a : Fin (2 * 2) => a) (by norm_num) (by intro u; rw [hdeg u]; norm_num) hfeasA
    rw [hexpA, honeA, hchoose] at hspec
    norm_num at hspec
  have hSfalse : ¬ Audit.A1736s1.claim_1 := by
    intro h
    have hterm : ∀ f : (Σ i : Fin 4, Fin ((fun _ : Fin 4 => 1) i)) ≃ (Σ i : Fin 4, Fin ((fun _ : Fin 4 => 1) i)), Audit.A1736s1.oneEdgeHalfEndpoints (fun _ : Fin 4 => 1) f = 4 := by
      intro f
      simp [Audit.A1736s1.oneEdgeHalfEndpoints, Fintype.card_sigma]
    have hcardposS : 0 < (Audit.A1736s1.matchings (fun _ : Fin 4 => 1)).card := by
      apply Finset.card_pos.mpr
      have hcardeq : Fintype.card (Σ i : Fin 4, Fin ((fun _ : Fin 4 => 1) i)) = Fintype.card (Fin 4) := by
        simp [Fintype.card_sigma]
      let e : (Σ i : Fin 4, Fin ((fun _ : Fin 4 => 1) i)) ≃ Fin 4 := Fintype.equivOfCardEq hcardeq
      have hg : ∀ x : Fin 4, (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x) = x ∧ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x ≠ x := by
        intro x
        fin_cases x <;> decide
      refine ⟨e.trans ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)).trans e.symm), ?_⟩
      unfold Audit.A1736s1.matchings
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro a
        have h1 := (hg (e a)).1
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        rw [h1]
        simp
      · intro a hfa
        have h2 := congrArg e hfa
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h2
        exact (hg (e a)).2 h2
    have hsumS : (Audit.A1736s1.matchings (fun _ : Fin 4 => 1)).sum (fun f => (Audit.A1736s1.oneEdgeHalfEndpoints (fun _ : Fin 4 => 1) f : ℝ)) = ((Audit.A1736s1.matchings (fun _ : Fin 4 => 1)).card : ℝ) * 4 := by
      have h1 : (Audit.A1736s1.matchings (fun _ : Fin 4 => 1)).sum (fun f => (Audit.A1736s1.oneEdgeHalfEndpoints (fun _ : Fin 4 => 1) f : ℝ)) = Finset.sum (Audit.A1736s1.matchings (fun _ : Fin 4 => 1)) (fun _ => (4 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro f hf
        simp [hterm f]
      rw [h1]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hexpS : Audit.A1736s1.expectedOneEdgeComponents (fun _ : Fin 4 => 1) = 2 := by
      have hcR : ((Audit.A1736s1.matchings (fun _ : Fin 4 => 1)).card : ℝ) ≠ 0 := by
        exact_mod_cast hcardposS.ne'
      have hinner : (((Audit.A1736s1.matchings (fun _ : Fin 4 => 1)).card : ℝ) * 4) / ((Audit.A1736s1.matchings (fun _ : Fin 4 => 1)).card : ℝ) = 4 := by
        rw [div_eq_iff hcR]
        ring
      unfold Audit.A1736s1.expectedOneEdgeComponents
      rw [hsumS, hinner]
      norm_num
    have hchoose : Nat.choose 4 2 = 6 := by decide
    have hspec := h 4 (fun _ : Fin 4 => 1) 2 4 (by simp) (by simp) (by intro i; simp) (by intro a b hab; simp) (by norm_num)
    rw [hexpS, hchoose] at hspec
    norm_num at hspec
  constructor
  · intro hA
    exact absurd hA hAfalse
  · intro hS
    exact absurd hS hSfalse

end Sub.S1736s1
