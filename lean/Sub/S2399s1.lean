import Mathlib
import Audit.A2399
import Audit.A2399s1

set_option autoImplicit false

namespace Sub.S2399s1

theorem solution : Audit.A2399.claim_1 ↔ Audit.A2399s1.claim_1 := by
  constructor
  · intro h
    exfalso
    exact Audit.A2399.refute_claim_1 h
  · intro h
    exfalso
    have key := h 2 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun j => ∑ k ∈ Finset.Icc j 2, ((1 : ℝ) + (1 : ℝ))) (by intro j hj; norm_num) (by intro j hj; norm_num) (by intro j hj; rfl) (by intro j hj hjlt; norm_num) (by intro j hj; rfl)
    have eq := key.2.1
    have hset : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        interval_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨le_refl 1, by norm_num⟩
        · exact ⟨by norm_num, le_refl 2⟩
    rw [hset] at eq
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton] at eq

end Sub.S2399s1
