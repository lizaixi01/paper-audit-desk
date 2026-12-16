import Mathlib
import Audit.A2490
import Audit.A2490s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2490s4

private lemma parts_one (N : ℕ) :
    Audit.A2490.parts 1 N = if N = 0 then 0 else (N : ℂ)⁻¹ := by
  cases N with
  | zero => simp [Audit.A2490.parts]
  | succ n =>
    simp only [Audit.A2490.parts, Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp [Nat.cast_add_one]
    · intro j hj hjn
      have hjlt : j < n + 1 := Finset.mem_range.mp hj
      simp [show n - j ≠ 0 by omega]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

private lemma coeffSum_zero (N : ℕ) :
    Audit.A2490s4.coeffSum N 0 = if N = 0 then 0 else (N : ℂ)⁻¹ := by
  unfold Audit.A2490s4.coeffSum
  cases N with
  | zero =>
    simp only [↓reduceIte]
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_filter] at hl
    have h1 := hl.2.2 0
    have h0 := hl.2.1
    rw [Fin.sum_univ_one] at h0
    omega
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_eq_single (fun _ : Fin 1 => n + 1)]
    · rw [Fin.prod_univ_one]
    · intro l hl hne
      rw [Finset.mem_filter] at hl
      exfalso
      apply hne
      funext i
      fin_cases i
      have h0 := hl.2.1
      rw [Fin.sum_univ_one] at h0
      exact h0
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _), ?_, ?_⟩
      · rw [Fin.sum_univ_one]
      · intro _; exact Nat.succ_pos n

private lemma parts_eq_coeffSum (k N : ℕ) :
    Audit.A2490.parts (k + 1) N = Audit.A2490s4.coeffSum N k := by
  induction k generalizing N with
  | zero => rw [parts_one, coeffSum_zero]
  | succ k ih =>
    rw [Audit.A2490.parts]
    simp_rw [ih, div_eq_mul_inv, mul_comm _ (((_ : ℂ) + 1)⁻¹)]
    unfold Audit.A2490s4.coeffSum
    simp_rw [Finset.mul_sum]
    trans ∑ p ∈ (Finset.range N).sigma (fun j => Finset.filter
        (fun l : Fin (k + 1) → ℕ => (∑ i, l i) = N - (j + 1) ∧ ∀ i, 1 ≤ l i)
        (Fintype.piFinset fun _ => Finset.range (N - (j + 1) + 1))),
        ((p.1 : ℂ) + 1)⁻¹ * ∏ i, (p.2 i : ℂ)⁻¹
    · rw [Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun p _ => Fin.cons (p.1 + 1) p.2)
      (fun l _ => ⟨l 0 - 1, Fin.tail l⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
      rcases hp with ⟨hp1, hp2_pi, hp2_sum, hp2_pos⟩
      rw [Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
          exact Finset.mem_range.mpr (by omega)
        · intro j
          have hj := Fintype.mem_piFinset.mp hp2_pi j
          rw [Finset.mem_range] at hj ⊢
          simp only [Fin.cons_succ]
          omega
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; exact hp2_pos j
    · intro l hl
      rw [Finset.mem_filter] at hl
      rcases hl with ⟨_, hl_sum, hl_pos⟩
      have hle : l 0 ≤ N := by
        rw [← hl_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      have hpos0 : 1 ≤ l 0 := hl_pos 0
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      refine ⟨by dsimp only; omega, Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩
      · intro j
        have hlt : Fin.tail l j ≤ N - (l 0 - 1 + 1) := by
          have h1 : Fin.tail l j ≤ ∑ i, Fin.tail l i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          rw [Fin.sum_univ_succ] at hl_sum
          change l 0 + ∑ i, Fin.tail l i = N at hl_sum
          omega
        dsimp only
        exact Finset.mem_range.mpr (by omega)
      · rw [Fin.sum_univ_succ] at hl_sum
        change l 0 + ∑ i, Fin.tail l i = N at hl_sum
        dsimp only
        omega
      · intro j
        exact hl_pos (Fin.succ j)
    · intro p _
      ext
      · simp
      · simp
    · intro l hl
      rw [Finset.mem_filter] at hl
      have hpos0 : 1 ≤ l 0 := hl.2.2 0
      have h0 : l 0 - 1 + 1 = l 0 := by omega
      rw [h0]
      exact Fin.cons_self_tail l
    · intro p _
      conv_rhs => rw [Fin.prod_univ_succ]
      simp [Nat.cast_add_one]

theorem solution : Audit.A2490.claim_4 ↔ Audit.A2490s4.claim_1 := by
  constructor
  · intro h u hu1 hu0 N hN t x ht
    have huN : u ^ (N - 1) ≠ 0 := pow_ne_zero (N - 1) hu0
    have h4 := h u hu1 N hN huN t x (sub_ne_zero.mp ht)
    have hbase : Audit.A2490.baseF u = fun s => (Complex.exp s - u)⁻¹ := by
      funext s; simp [Audit.A2490.baseF]
    rw [hbase] at h4
    rw [h4]
    congr 1
    unfold Audit.A2490.weighted Audit.A2490s4.FderivX
    apply Finset.sum_congr rfl
    intro k _
    rw [parts_eq_coeffSum]
    ring
  · intro h u hu1 N hN huN t x ht
    by_cases hu0 : u = 0
    · have hN1 : N = 1 := by
        by_contra hne
        have hpos : 0 < N - 1 := by omega
        have : u ^ (N - 1) = 0 := by
          rw [hu0, zero_pow (Nat.ne_of_gt hpos)]
        exact huN this
      subst hN1
      simp [Audit.A2490.weighted, Audit.A2490.parts, Finset.sum_range_succ, Nat.factorial,
        iteratedDeriv_zero]
    · have h1 := h u hu1 hu0 N hN t x (sub_ne_zero.mpr ht)
      have hbase : Audit.A2490.baseF u = fun s => (Complex.exp s - u)⁻¹ := by
        funext s; simp [Audit.A2490.baseF]
      rw [hbase]
      rw [h1]
      congr 1
      unfold Audit.A2490.weighted Audit.A2490s4.FderivX
      apply Finset.sum_congr rfl
      intro k _
      rw [parts_eq_coeffSum]
      ring

end Sub.S2490s4
