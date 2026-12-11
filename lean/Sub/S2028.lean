import Mathlib
import Audit.A1634

set_option autoImplicit false

namespace Sub.S2028

theorem solution : Audit.A1634.claim_6 := by
  intro a k ha hk hodd
  have hnot2a : ¬ 2 ∣ a := by
    intro hdvd
    have heven : Even a := even_iff_two_dvd.mpr hdvd
    exact Nat.not_even_iff_odd.mpr hodd heven
  have ha1 : 1 < a := by omega
  have hkne : k ≠ 0 := by omega
  have ha1ne : a - 1 ≠ 0 := by omega
  constructor
  · intro hkodd
    have hSodd : Odd (∑ i ∈ Finset.range k, a ^ i) := by
      rw [Finset.odd_sum_iff_odd_card_odd]
      have hf : (Finset.range k).filter (fun i => Odd (a ^ i)) = Finset.range k := by
        apply Finset.filter_true_of_mem
        intro i _
        exact hodd.pow
      rw [hf, Finset.card_range]
      exact hkodd
    have hSne : (∑ i ∈ Finset.range k, a ^ i) ≠ 0 := by
      obtain ⟨m, hm⟩ := hSodd
      omega
    have hfact : a ^ k - 1 = (∑ i ∈ Finset.range k, a ^ i) * (a - 1) :=
      (geom_sum_mul_of_one_le (show (1 : ℕ) ≤ a by omega) k).symm
    rw [hfact, Nat.factorization_mul hSne ha1ne, Finsupp.add_apply]
    have hS0 : (∑ i ∈ Finset.range k, a ^ i).factorization 2 = 0 := by
      rw [Nat.factorization_def _ Nat.prime_two]
      apply multiplicity_eq_zero_of_not_dvd
      intro hdvd
      have heven : Even (∑ i ∈ Finset.range k, a ^ i) := even_iff_two_dvd.mpr hdvd
      exact Nat.not_even_iff_odd.mpr hSodd heven
    rw [hS0, zero_add]
  · intro hkeven
    have hmk := Nat.multiplicity_pow_two_sub_one (x := a) (n := k) ha1 hnot2a hkne hkeven
    have h2fact : a ^ 2 - 1 = (a + 1) * (a - 1) := by
      have h := geom_sum_mul_of_one_le (show (1 : ℕ) ≤ a by omega) 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        zero_add] at h
      rw [← h, add_comm]
    have hm2 : multiplicity 2 (a ^ 2 - 1) = multiplicity 2 (a + 1) + multiplicity 2 (a - 1) := by
      rw [h2fact]
      have hfin : FiniteMultiplicity 2 ((a + 1) * (a - 1)) :=
        Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, mul_pos (by omega) (by omega)⟩
      exact multiplicity_mul Nat.prime_two.prime hfin
    simp only [← Nat.multiplicity_eq_factorization Nat.prime_two]
    rw [hm2]
    push_cast
    have hmkZ : ((multiplicity 2 (a ^ k - 1) : ℕ) : ℤ) + 1 =
        ((multiplicity 2 (a + 1) : ℕ) : ℤ) + ((multiplicity 2 (a - 1) : ℕ) : ℤ) +
          ((multiplicity 2 k : ℕ) : ℤ) := by
      exact_mod_cast hmk
    push_cast at hmkZ
    linear_combination hmkZ

end Sub.S2028
