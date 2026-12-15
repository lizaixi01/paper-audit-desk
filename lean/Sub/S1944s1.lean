import Mathlib
import Audit.A1944
import Audit.A1944s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1944s1

theorem solution : Audit.A1944.claim_1 ↔ Audit.A1944s1.claim_1 := by
  constructor
  · intro h
    intro n hn x hx
    have hfloor : Nat.floor (∑ i, x i) < n := h n x hn hx
    have hsumnonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => (hx i).1)
    have hfloorle : (Nat.floor (∑ i, x i) : ℝ) ≤ ∑ i, x i := Nat.floor_le hsumnonneg
    have hfloorlt : ∑ i, x i < (Nat.floor (∑ i, x i) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnR' : (n : ℝ) ≠ 0 := ne_of_gt hnR
    have hz : ∀ i : Fin n,
        Audit.A1944s1.gradf n x i - ((Nat.floor (∑ j, x j) : ℝ) / (n : ℝ))
          = (((∑ j, x j) - (Nat.floor (∑ j, x j) : ℝ)) - x i) / (n : ℝ) := by
      intro i
      simp only [Audit.A1944s1.gradf]
      field_simp
      ring
    have hbound : ∀ i : Fin n,
        (Audit.A1944s1.gradf n x i - ((Nat.floor (∑ j, x j) : ℝ) / (n : ℝ))) ^ 2
          ≤ 1 / (n : ℝ) ^ 2 := by
      intro i
      rw [hz i]
      have hx0 : 0 ≤ x i := (hx i).1
      have hx1 : x i ≤ 1 := (hx i).2
      have hnum : ((((∑ j, x j) - (Nat.floor (∑ j, x j) : ℝ)) - x i) / (n : ℝ)) ^ 2
          ≤ 1 / (n : ℝ) ^ 2 := by
        rw [div_pow]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [hfloorle, hfloorlt, hx0, hx1]
      exact hnum
    have hsum : ∑ i : Fin n,
        (Audit.A1944s1.gradf n x i - ((Nat.floor (∑ j, x j) : ℝ) / (n : ℝ))) ^ 2
        ≤ 1 / (n : ℝ) := by
      calc ∑ i : Fin n, (Audit.A1944s1.gradf n x i - ((Nat.floor (∑ j, x j) : ℝ) / (n : ℝ))) ^ 2
          ≤ ∑ _i : Fin n, (1 / (n : ℝ) ^ 2) := Finset.sum_le_sum (fun i _ => hbound i)
        _ = (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 / (n : ℝ) := by field_simp
    have hsqrt : Real.sqrt (∑ i : Fin n,
        (Audit.A1944s1.gradf n x i - ((Nat.floor (∑ j, x j) : ℝ) / (n : ℝ))) ^ 2)
        ≤ 1 / Real.sqrt (n : ℝ) := by
      calc Real.sqrt (∑ i : Fin n, (Audit.A1944s1.gradf n x i - ((Nat.floor (∑ j, x j) : ℝ) / (n : ℝ))) ^ 2)
          ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_le_sqrt hsum
        _ = 1 / Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    refine ⟨fun _ => (Nat.floor (∑ j, x j) : ℝ) / (n : ℝ), ?_, ?_, ?_⟩
    · intro i; rfl
    · refine ⟨(Nat.floor (∑ j, x j) : ℤ), ?_, ?_, ?_⟩
      · exact Int.ofNat_nonneg _
      · have h1 : (Nat.floor (∑ j, x j) : ℤ) < (n : ℤ) := by exact_mod_cast hfloor
        omega
      · intro i
        simp only [Int.cast_natCast]
    · calc Real.sqrt (∑ i : Fin n, (Audit.A1944s1.gradf n x i - (fun _ => (Nat.floor (∑ j, x j) : ℝ) / (n : ℝ)) i) ^ 2)
          ≤ 1 / Real.sqrt (n : ℝ) := hsqrt
        _ ≤ 2 / Real.sqrt (n : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
            norm_num
  · intro h n x hn hx
    obtain ⟨z, hz1, ⟨k, hk0, hkn, hz2⟩, _⟩ := h n hn x hx
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnR' : (n : ℝ) ≠ 0 := ne_of_gt hnR
    have hkfloor : (k : ℝ) = (Nat.floor (∑ j, x j) : ℝ) := by
      have h1 := hz1 ⟨0, hn⟩
      have h2 := hz2 ⟨0, hn⟩
      rw [h1] at h2
      have h2' : (Nat.floor (∑ j, x j) : ℝ) = (k : ℝ) := by
        field_simp at h2
        linarith
      linarith
    have hklt : k < (n : ℤ) := by omega
    have hfloorlt : (Nat.floor (∑ j, x j) : ℤ) < (n : ℤ) := by
      have h3 : ((Nat.floor (∑ j, x j) : ℤ) : ℝ) = (k : ℝ) := by
        push_cast
        exact hkfloor.symm
      have h4 : (Nat.floor (∑ j, x j) : ℤ) = k := by exact_mod_cast h3
      omega
    have h5 : Nat.floor (∑ j, x j) < n := by exact_mod_cast hfloorlt
    exact h5

end Sub.S1944s1
