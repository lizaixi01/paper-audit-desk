import Mathlib
import Audit.A3385
import Audit.A3385s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3385s1

theorem solution : Audit.A3385.claim_1 ↔ Audit.A3385s1.claim_1 := by
  unfold Audit.A3385.claim_1 Audit.A3385s1.claim_1
  constructor
  · intro h m s X ks ⟨_, _, _, _, hsum⟩
    have hr := h m s ks hsum
    apply Rat.cast_injective (α := ℝ)
    simp only [Audit.A3385s1.bijectionProbability, Audit.A3385s1.splitProbability,
      Audit.A3385s1.partBijectionProbability, Audit.A3385s1.multinomial,
      Audit.A3385s1.factorialRat, Audit.A3385s1.natPowRat]
    push_cast
    simp only [Audit.A3385.probBij, Audit.A3385.probSplit] at hr
    calc (Nat.factorial m : ℝ) / (m : ℝ) ^ m
        = (Nat.factorial m : ℝ) / ((m : ℝ) ^ m * ∏ i, (Nat.factorial (ks i) : ℝ)) *
            (∏ i, (ks i : ℝ) ^ (ks i)) *
            ∏ i, (Nat.factorial (ks i) : ℝ) / (ks i : ℝ) ^ (ks i) := hr
      _ = 1 / (m : ℝ) ^ m * ((Nat.factorial m : ℝ) / ∏ i, (Nat.factorial (ks i) : ℝ)) *
            (∏ i, (ks i : ℝ) ^ (ks i)) *
            ∏ i, (Nat.factorial (ks i) : ℝ) / (ks i : ℝ) ^ (ks i) := by ring
  · intro h m s k hsum
    by_cases hm : m = 0
    · subst hm
      have hk : ∀ i, k i = 0 := by
        intro i
        have := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
        omega
      simp [Audit.A3385.probBij, Audit.A3385.probSplit, hk]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hex : ∃ i, 0 < k i := by
        by_contra hne
        push_neg at hne
        have h0 : (∑ i, k i) = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hne i))
        omega
      let S := Finset.univ.filter (fun i : Fin s => 0 < k i)
      let s' := S.card
      have hs' : 0 < s' := by
        obtain ⟨i, hi⟩ := hex
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let e : Fin s' ≃ S := (S.equivFin).symm
      let ks' : Fin s' → ℕ := fun j => k (e j).1
      have hks' : ∀ j, 0 < ks' j := fun j => (Finset.mem_filter.mp (e j).2).2
      have hsum' : ∑ j, ks' j = m := by
        calc ∑ j, ks' j
            = ∑ p : S, k p.1 := Fintype.sum_equiv e _ (fun p => k p.1) (fun _ => rfl)
          _ = ∑ i ∈ S, k i := Finset.sum_coe_sort S (fun i => k i)
          _ = ∑ i, k i := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < k i)]
              have hz : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < k i), k i = 0 := by
                apply Finset.sum_eq_zero
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
                exact hi
              rw [hz, add_zero]
          _ = m := hsum
      have hq := h m s' (Finset.range m) ks' ⟨hm_pos, hs', Finset.card_range m, hks', hsum'⟩
      have hr : ((Audit.A3385s1.bijectionProbability m : ℚ) : ℝ) =
          ((Audit.A3385s1.splitProbability m s' ks' *
            Audit.A3385s1.partBijectionProbability s' ks' : ℚ) : ℝ) :=
        congrArg (Rat.cast (K := ℝ)) hq
      simp only [Audit.A3385s1.bijectionProbability, Audit.A3385s1.splitProbability,
        Audit.A3385s1.partBijectionProbability, Audit.A3385s1.multinomial,
        Audit.A3385s1.factorialRat, Audit.A3385s1.natPowRat] at hr
      push_cast at hr
      have prod_eq : ∀ (f : ℕ → ℝ), f 0 = 1 → (∏ j : Fin s', f (ks' j)) = ∏ i : Fin s, f (k i) := by
        intro f hf0
        calc ∏ j : Fin s', f (ks' j)
            = ∏ p : S, f (k p.1) := Fintype.prod_equiv e _ (fun p => f (k p.1)) (fun _ => rfl)
          _ = ∏ i ∈ S, f (k i) := Finset.prod_coe_sort S (fun i => f (k i))
          _ = ∏ i : Fin s, f (k i) := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => 0 < k i)]
              have h1 : ∏ i ∈ Finset.univ.filter (fun i => ¬ 0 < k i), f (k i) = 1 := by
                apply Finset.prod_eq_one
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
                rw [hi, hf0]
              rw [h1, mul_one]
      have hfac : (∏ j : Fin s', (Nat.factorial (ks' j) : ℝ)) =
          ∏ i : Fin s, (Nat.factorial (k i) : ℝ) :=
        prod_eq (fun t => (Nat.factorial t : ℝ)) (by simp)
      have hpow : (∏ j : Fin s', (ks' j : ℝ) ^ (ks' j)) =
          ∏ i : Fin s, (k i : ℝ) ^ (k i) :=
        prod_eq (fun t => (t : ℝ) ^ t) (by simp)
      have hbij : (∏ j : Fin s', (Nat.factorial (ks' j) : ℝ) / (ks' j : ℝ) ^ (ks' j)) =
          ∏ i : Fin s, (Nat.factorial (k i) : ℝ) / (k i : ℝ) ^ (k i) :=
        prod_eq (fun t => (Nat.factorial t : ℝ) / (t : ℝ) ^ t) (by simp)
      rw [hfac, hpow, hbij] at hr
      simp only [Audit.A3385.probBij, Audit.A3385.probSplit]
      calc (Nat.factorial m : ℝ) / (m : ℝ) ^ m
          = 1 / (m : ℝ) ^ m * ((Nat.factorial m : ℝ) / ∏ i, (Nat.factorial (k i) : ℝ)) *
              (∏ i, (k i : ℝ) ^ (k i)) *
              ∏ i, (Nat.factorial (k i) : ℝ) / (k i : ℝ) ^ (k i) := hr
        _ = (Nat.factorial m : ℝ) / ((m : ℝ) ^ m * ∏ i, (Nat.factorial (k i) : ℝ)) *
              (∏ i, (k i : ℝ) ^ (k i)) *
              ∏ i, (Nat.factorial (k i) : ℝ) / (k i : ℝ) ^ (k i) := by ring

end Sub.S3385s1
