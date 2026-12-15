import Mathlib
import Audit.A2675
import Audit.A2675s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2675s1

theorem solution : Audit.A2675.claim_1 ↔ Audit.A2675s1.claim_1 := by
  constructor
  · intro h
    intro d hd phi hcont hwron
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨1, 1, one_pos, one_pos, ?_⟩
      intro t ht
      have hdet : Matrix.det (fun i j => deriv (phi i) (t j)) = 1 := by
        have hmat : (fun i j => deriv (phi i) (t j) : Matrix (Fin 0) (Fin 0) ℝ) =
            (1 : Matrix (Fin 0) (Fin 0) ℝ) := by
          ext i j
          exact Fin.elim0 i
        rw [hmat]
        exact Matrix.det_one
      have hprod : (∏ i : Fin 0, ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), |t i - t j|) = 1 := by
        simp
      rw [hdet, hprod]
      norm_num
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hwron' : ∀ t : Fin d → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) →
          (Audit.A2675.wronskianMatrix phi t).det ≠ 0 := by
        intro t ht
        exact hwron t ht
      obtain ⟨c1, hc1, c2, hc2, h⟩ := h d hd hdpos phi hcont hwron'
      refine ⟨c1, c2, hc1, hc2, ?_⟩
      intro t ht
      have h1 := (h t ht).1
      have h2 := (h t ht).2
      have hprod : (∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), |t i - t j|) =
          ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, |t i - t j| := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr
        · ext j
          simp
        · intro j _
          rfl
      rw [hprod]
      exact ⟨h1, h2⟩
  · intro h
    intro d hd hdpos phi hcont hwron
    have hwron' : ∀ ts : Fin d → ℝ, (∀ s, ts s ∈ Set.Icc (0 : ℝ) 1) →
        Matrix.det (fun j s => iteratedDeriv (s.val + 1) (phi j) (ts s)) ≠ 0 := by
      intro t ht
      exact hwron t ht
    obtain ⟨c1, c2, hc1, hc2, h⟩ := h d hd phi hcont hwron'
    refine ⟨c1, hc1, c2, hc2, ?_⟩
    intro t ht
    have h1 := (h t ht).1
    have h2 := (h t ht).2
    have hprod : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, |t i - t j|) =
        ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), |t i - t j| := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr
      · ext j
        simp
      · intro j _
        rfl
    rw [hprod]
    exact ⟨h1, h2⟩

end Sub.S2675s1
