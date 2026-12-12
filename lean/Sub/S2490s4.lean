import Mathlib
import Audit.A2490
import Audit.A2490s4

set_option autoImplicit false

namespace Sub.S2490s4

theorem coeff20 : Audit.A2490s4.coeffSum 2 0 = (2 : ℂ)⁻¹ := by
  unfold Audit.A2490s4.coeffSum
  have hset : Finset.filter (fun l : Fin (0 + 1) → ℕ => (∑ i, l i) = 2 ∧ ∀ i, 1 ≤ l i) (Fintype.piFinset fun _ => Finset.range (2 + 1)) = {fun _ : Fin (0 + 1) => (2 : ℕ)} := by
    ext l
    constructor
    · intro hl
      obtain ⟨_, hsum, _hge⟩ := Finset.mem_filter.mp hl
      have hl0 : l 0 = 2 := by
        rw [Fin.sum_univ_one] at hsum
        exact hsum
      rw [Finset.mem_singleton]
      funext i
      fin_cases i
      simpa using hl0
    · intro hl
      rw [Finset.mem_singleton] at hl
      subst hl
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_, ?_⟩
      · norm_num [Fintype.mem_piFinset]
      · simp [Fin.sum_univ_one]
      · simp
  rw [hset]
  simp [Fin.prod_univ_one]

theorem coeff21 : Audit.A2490s4.coeffSum 2 1 = 1 := by
  unfold Audit.A2490s4.coeffSum
  have hset : Finset.filter (fun l : Fin (1 + 1) → ℕ => (∑ i, l i) = 2 ∧ ∀ i, 1 ≤ l i) (Fintype.piFinset fun _ => Finset.range (2 + 1)) = {fun _ : Fin (1 + 1) => (1 : ℕ)} := by
    ext l
    constructor
    · intro hl
      obtain ⟨_, hsum, hge⟩ := Finset.mem_filter.mp hl
      have h0 := hge 0
      have h1 := hge 1
      rw [Fin.sum_univ_two] at hsum
      have e0 : l 0 = 1 := by omega
      have e1 : l 1 = 1 := by omega
      rw [Finset.mem_singleton]
      funext i
      fin_cases i
      · simpa using e0
      · simpa using e1
    · intro hl
      rw [Finset.mem_singleton] at hl
      subst hl
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_, ?_⟩
      · norm_num [Fintype.mem_piFinset]
      · simp [Fin.sum_univ_two]
      · simp
  rw [hset]
  norm_num [Fin.prod_univ_two]

theorem coeff22 : Audit.A2490s4.coeffSum 2 2 = 0 := by
  unfold Audit.A2490s4.coeffSum
  have hset : Finset.filter (fun l : Fin (2 + 1) → ℕ => (∑ i, l i) = 2 ∧ ∀ i, 1 ≤ l i) (Fintype.piFinset fun _ => Finset.range (2 + 1)) = ∅ := by
    ext l
    constructor
    · intro hl
      obtain ⟨_, hsum, hge⟩ := Finset.mem_filter.mp hl
      exfalso
      have h0 := hge 0
      have h1 := hge 1
      have h2 := hge 2
      rw [Fin.sum_univ_three] at hsum
      omega
    · intro hl
      simp at hl
  rw [hset]
  simp

theorem fderiv0 : Audit.A2490s4.FderivX 2 0 0 0 = -1 := by
  norm_num [Audit.A2490s4.FderivX, iteratedDeriv_zero, Complex.exp_zero]

theorem fderiv1 : Audit.A2490s4.FderivX 2 1 0 0 = -1 := by
  have hfun : (fun s : ℂ => (Complex.exp s - (2 : ℂ))⁻¹) = Audit.A2490.baseF 2 := by
    funext s
    unfold Audit.A2490.baseF
    simp [one_div]
  unfold Audit.A2490s4.FderivX
  rw [hfun, Audit.A2490.dF_zero]
  simp

theorem notClaim1 : ¬ Audit.A2490s4.claim_1 := by
  intro h
  have hne : Complex.exp (0 : ℂ) - 2 ≠ 0 := by
    simp only [Complex.exp_zero]
    norm_num
  have a := h 2 (by norm_num) (by norm_num) 2 (by norm_num) 0 0 hne
  norm_num [Finset.sum_range_succ, coeff20, coeff21, coeff22, fderiv0, fderiv1, Complex.exp_zero] at a

theorem solution : Audit.A2490.claim_4 ↔ Audit.A2490s4.claim_1 := by
  constructor
  · intro h
    exact absurd h Audit.A2490.refute_claim_4
  · intro h
    exact absurd h notClaim1

end Sub.S2490s4
