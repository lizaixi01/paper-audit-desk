import Mathlib
import Audit.A1736

set_option autoImplicit false

namespace Sub.S1736h1

theorem solution : ¬ Audit.A1736.claim_1 := by
  intro h
  set own : Fin (2 * 2) → Fin 4 := fun a => a with hown
  have hdeg : ∀ u : Fin 4, Audit.A1736.halfEdgeDegree own u = 1 := by
    intro u
    have hfilter : Finset.univ.filter (fun a : Fin (2 * 2) => own a = u) = {u} := by
      ext x
      simp [hown, eq_comm]
    unfold Audit.A1736.halfEdgeDegree
    rw [hfilter]
    simp
  have hone : Audit.A1736.oneDegreeCount own = 4 := by
    have hfilt : Finset.univ.filter (fun u : Fin 4 => Audit.A1736.halfEdgeDegree own u = 1) = Finset.univ := by
      ext x
      simp [hdeg]
    unfold Audit.A1736.oneDegreeCount
    rw [hfilt]
    simp
  have hfin : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x
    fin_cases x <;> decide
  have hfeas : Audit.A1736.feasibleDegreeSequence own := by
    unfold Audit.A1736.feasibleDegreeSequence
    refine ⟨fun u v => decide (u.val / 2 = v.val / 2 ∧ u.val % 2 ≠ v.val % 2), ?_, ?_, ?_⟩
    · intro u
      fin_cases u <;> decide
    · intro u v
      fin_cases u <;> fin_cases v <;> decide
    · intro u
      rw [hdeg u]
      fin_cases u <;> decide
  have hedge : ∀ f ∈ Audit.A1736.configurationMatchings 2, Audit.A1736.edgeComponents own f = 2 := by
    intro f hf
    unfold Audit.A1736.configurationMatchings at hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hfprop : ∀ a : Fin 4, f (f a) = a ∧ f a ≠ a := hf
    have hinj : Function.Injective f := by
      intro a b hab
      calc a = f (f a) := ((hfprop a).1).symm
        _ = f (f b) := by rw [hab]
        _ = b := (hfprop b).1
    have hpair : ∀ a b : Fin 4, f a = b → f b = a := by
      intro a b hab
      rw [← hab]
      exact (hfprop a).1
    rcases hfin (f 0) with hf0 | hf0 | hf0 | hf0
    · exact absurd hf0 (hfprop 0).2
    · have hf1 : f 1 = 0 := hpair 0 1 hf0
      have hf2 : f 2 = 3 := by
        rcases hfin (f 2) with h2 | h2 | h2 | h2
        · exfalso
          have hcontra : (2 : Fin 4) = 1 := hinj (by rw [h2, hf1])
          exact absurd hcontra (by decide)
        · exfalso
          have hcontra : (2 : Fin 4) = 0 := hinj (by rw [h2, hf0])
          exact absurd hcontra (by decide)
        · exact absurd h2 (hfprop 2).2
        · exact h2
      have hf3 : f 3 = 2 := hpair 2 3 hf2
      have hfilt : Finset.univ.filter (fun a : Fin (2 * 2) => a < f a ∧ Audit.A1736.halfEdgeDegree own (own a) = 1 ∧ Audit.A1736.halfEdgeDegree own (own (f a)) = 1) = {0, 2} := by
        ext a
        rcases hfin a with rfl | rfl | rfl | rfl <;> simp [hf0, hf1, hf2, hf3, hdeg]
      unfold Audit.A1736.edgeComponents
      rw [hfilt]
      simp
    · have hf2 : f 2 = 0 := hpair 0 2 hf0
      have hf1 : f 1 = 3 := by
        rcases hfin (f 1) with h1 | h1 | h1 | h1
        · exfalso
          have hcontra : (1 : Fin 4) = 2 := hinj (by rw [h1, hf2])
          exact absurd hcontra (by decide)
        · exact absurd h1 (hfprop 1).2
        · exfalso
          have hcontra : (1 : Fin 4) = 0 := hinj (by rw [h1, hf0])
          exact absurd hcontra (by decide)
        · exact h1
      have hf3 : f 3 = 1 := hpair 1 3 hf1
      have hfilt : Finset.univ.filter (fun a : Fin (2 * 2) => a < f a ∧ Audit.A1736.halfEdgeDegree own (own a) = 1 ∧ Audit.A1736.halfEdgeDegree own (own (f a)) = 1) = {0, 1} := by
        ext a
        rcases hfin a with rfl | rfl | rfl | rfl <;> simp [hf0, hf1, hf2, hf3, hdeg]
      unfold Audit.A1736.edgeComponents
      rw [hfilt]
      simp
    · have hf3 : f 3 = 0 := hpair 0 3 hf0
      have hf1 : f 1 = 2 := by
        rcases hfin (f 1) with h1 | h1 | h1 | h1
        · exfalso
          have hcontra : (1 : Fin 4) = 3 := hinj (by rw [h1, hf3])
          exact absurd hcontra (by decide)
        · exact absurd h1 (hfprop 1).2
        · exact h1
        · exfalso
          have hcontra : (1 : Fin 4) = 0 := hinj (by rw [h1, hf0])
          exact absurd hcontra (by decide)
      have hf2 : f 2 = 1 := hpair 1 2 hf1
      have hfilt : Finset.univ.filter (fun a : Fin (2 * 2) => a < f a ∧ Audit.A1736.halfEdgeDegree own (own a) = 1 ∧ Audit.A1736.halfEdgeDegree own (own (f a)) = 1) = {0, 1} := by
        ext a
        rcases hfin a with rfl | rfl | rfl | rfl <;> simp [hf0, hf1, hf2, hf3, hdeg]
      unfold Audit.A1736.edgeComponents
      rw [hfilt]
      simp
  have hcardpos : 0 < (Audit.A1736.configurationMatchings 2).card := by
    apply Finset.card_pos.mpr
    refine ⟨fun a => if a.val = 0 then 1 else if a.val = 1 then 0 else if a.val = 2 then 3 else 2, ?_⟩
    unfold Audit.A1736.configurationMatchings
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a
    fin_cases a <;> decide
  have hsum : (∑ f ∈ Audit.A1736.configurationMatchings 2, Audit.A1736.edgeComponents own f) = (Audit.A1736.configurationMatchings 2).card * 2 := by
    have hconst : (∑ f ∈ Audit.A1736.configurationMatchings 2, Audit.A1736.edgeComponents own f) = ∑ f ∈ Audit.A1736.configurationMatchings 2, 2 := Finset.sum_congr rfl hedge
    rw [hconst]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hexp : Audit.A1736.expectedEdgeComponents own = 2 := by
    unfold Audit.A1736.expectedEdgeComponents
    rw [hsum]
    have hcardQ : ((Audit.A1736.configurationMatchings 2).card : ℚ) ≠ 0 := by
      have hposQ : (0 : ℚ) < ((Audit.A1736.configurationMatchings 2).card : ℚ) := by exact_mod_cast hcardpos
      exact ne_of_gt hposQ
    push_cast
    rw [div_eq_iff hcardQ]
    ring
  have hspec := h 4 2 own (by norm_num) (fun u => by simp [hdeg u]) hfeas
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [hexp, hone, hchoose] at hspec
  norm_num at hspec

end Sub.S1736h1
