import Mathlib
import Audit.A3489
import Audit.A3489s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3489s5

theorem solution : Audit.A3489.claim_5 ↔ Audit.A3489s5.claim_1 := by
  have hnat : ∀ N m k : ℕ, 1 ≤ N → 2 * m ≤ N → 1 ≤ k → k < N →
      Audit.A3489.freeSpinCount N m k =
        (if N - m ≤ k then 0 else if N ≤ 2 * k then 2 * (N - m - k) else N - 2 * m) := by
    intro N m k hN hm hk hkN
    have hmN : m ≤ N := by omega
    have hconv : Audit.A3489.freeSpinCount N m k =
        ((Finset.range N).filter fun i =>
          (m ≤ i ∧ i < N - m) ∧ (i + k < N ∨ k ≤ i)).card := by
      unfold Audit.A3489.freeSpinCount
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp [Audit.A3489.isFixed] at hi ⊢
        omega
      · intro a _ b _ hab
        ext
        exact hab
      · intro j hj
        simp at hj
        refine ⟨⟨j, by omega⟩, ?_, rfl⟩
        simp [Audit.A3489.isFixed]
        omega
    have hset : (Finset.range N).filter (fun i =>
          (m ≤ i ∧ i < N - m) ∧ (i + k < N ∨ k ≤ i)) =
        (Finset.Ico m (N - m)).filter (fun i => i + k < N ∨ k ≤ i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hconv, hset]
    by_cases hc1 : N - m ≤ k
    · rw [if_pos hc1]
      have hempty : (Finset.Ico m (N - m)).filter (fun i => i + k < N ∨ k ≤ i) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro i hi
        simp at hi
        omega
      rw [hempty]
      simp
    · rw [if_neg hc1]
      by_cases hc2 : N ≤ 2 * k
      · rw [if_pos hc2]
        have hunion : (Finset.Ico m (N - m)).filter (fun i => i + k < N ∨ k ≤ i) =
            Finset.Ico m (N - k) ∪ Finset.Ico k (N - m) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
          omega
        have hdisj : Disjoint (Finset.Ico m (N - k)) (Finset.Ico k (N - m)) := by
          rw [Finset.disjoint_left]
          intro i hi hj
          simp only [Finset.mem_Ico] at hi hj
          omega
        rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
        omega
      · rw [if_neg hc2]
        have hall : (Finset.Ico m (N - m)).filter (fun i => i + k < N ∨ k ≤ i) =
            Finset.Ico m (N - m) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Ico]
          omega
        rw [hall, Nat.card_Ico]
        omega
  have hf : ∀ N m k : ℕ, Audit.A3489.mertensFHat N m k =
      (if (k : ℤ) ≥ (N : ℤ) - (m : ℤ) then 0
       else if 2 * (k : ℤ) ≥ (N : ℤ) ∧ (k : ℤ) < (N : ℤ) - (m : ℤ) then
         2 * ((N : ℤ) - (m : ℤ) - (k : ℤ))
       else (N : ℤ) - 2 * (m : ℤ)) := by
    intro N m k
    unfold Audit.A3489.mertensFHat
    split_ifs <;> omega
  have hcountZ : ∀ N m k : ℕ, 1 ≤ N → 2 * m ≤ N → 1 ≤ k → k < N →
      (Audit.A3489.freeSpinCount N m k : ℤ) =
        (if (k : ℤ) ≥ (N : ℤ) - (m : ℤ) then 0
         else if 2 * (k : ℤ) ≥ (N : ℤ) ∧ (k : ℤ) < (N : ℤ) - (m : ℤ) then
           2 * ((N : ℤ) - (m : ℤ) - (k : ℤ))
         else (N : ℤ) - 2 * (m : ℤ)) := by
    intro N m k hN hm hk hkN
    rw [hnat N m k hN hm hk hkN]
    split_ifs <;> omega
  constructor
  · intro h5 N m k
    by_cases hb : 1 ≤ N ∧ 2 * m ≤ N ∧ 1 ≤ k ∧ k < N
    · exact ((hf N m k).symm.trans
        (h5 N m k hb.1 hb.2.1 hb.2.2.1 hb.2.2.2).symm).trans
        (hcountZ N m k hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
    · exact (hf N m k).symm.trans (hf N m k)
  · intro h1 N m k hN hm hk hkN
    have hspec := h1 N m k
    exact (hcountZ N m k hN hm hk hkN).trans (hspec.trans (hf N m k).symm)

end Sub.S3489s5
