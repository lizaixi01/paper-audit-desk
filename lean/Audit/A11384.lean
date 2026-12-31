import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.NumberTheory.Harmonic.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11384

variable {C : Type} [DecidableEq C] {n : ℕ}

-- Section 2.1. harmonic j sums the reciprocals from 1 through j, with empty sum zero.
def pavScore (A : Fin n → Finset C) (W : Finset C) : ℚ :=
  ∑ i, harmonic (W ∩ A i).card

def pavWinner (A : Fin n → Finset C) (k : ℕ) (W : Finset C) : Prop :=
  W.card = k ∧ ∀ U : Finset C, U.card = k → pavScore A U ≤ pavScore A W

def commonApprovals [Fintype C] (A : Fin n → Finset C) (G : Finset (Fin n)) : Finset C :=
  Finset.univ.filter fun c => ∀ i ∈ G, c ∈ A i

-- Section 5. For positive k the exact quota |G| ≥ ℓ n / k is n ℓ ≤ |G| k.
def extendedJR [Fintype C] (A : Fin n → Finset C) (k : ℕ) (W : Finset C) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k → ∀ G : Finset (Fin n),
    n * ℓ ≤ G.card * k → ℓ ≤ (commonApprovals A G).card →
    ∃ i ∈ G, ℓ ≤ (W ∩ A i).card

-- Theorem 10 (thm:pav-ejr). All maximizing committees, including all ties.
def claim_1 : Prop :=
  -- [REPAIR] The electorate is implicitly nonempty. With zero voters the empty
  -- group would meet the quota and have no voter to witness representation.
  ∀ (n : ℕ), 0 < n →
  -- [REPAIR] Use the paper's implicit finite candidate universe (m candidates
  -- in Section 2.1). Decidable equality lets Finset compute intersections.
  ∀ (C : Type) [Fintype C] [DecidableEq C]
    (A : Fin n → Finset C) (k : ℕ), 1 ≤ k → k ≤ Fintype.card C →
    ∀ W : Finset C, pavWinner A k W → extendedJR A k W

-- The maximizing correspondence is nonempty for each feasible committee size.
theorem pavWinner_exists [Fintype C] (A : Fin n → Finset C) {k : ℕ}
    (hk : k ≤ Fintype.card C) : ∃ W, pavWinner A k W := by
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset C).powersetCard k) (pavScore A)
    (Finset.powersetCard_nonempty.mpr (by rwa [Finset.card_univ]))
  exact ⟨W, Finset.mem_powersetCard_univ.mp hW,
    fun U hU => hmax U (Finset.mem_powersetCard_univ.mpr hU)⟩

-- A voter approving j members loses 1/j on deleting any one of these j members.
theorem pavLoss (A : Fin n → Finset C) (T : Finset C) {x : C} (hx : x ∈ T) :
    pavScore A T - pavScore A (T.erase x) =
      ∑ i, if x ∈ A i then 1 / ((T ∩ A i).card : ℚ) else 0 := by
  rw [pavScore, pavScore, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.erase_inter]
  by_cases hi : x ∈ A i
  · rw [ite_eq_left hi, ← Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hx, hi⟩),
      harmonic_succ, add_sub_cancel_left, one_div]
  · have h : x ∉ T ∩ A i := fun hm => hi (Finset.mem_inter.mp hm).2
    rw [ite_eq_right hi, Finset.erase_eq_of_notMem h, sub_self]

theorem pavTotalLoss (A : Fin n → Finset C) (T : Finset C) :
    (∑ x ∈ T, (pavScore A T - pavScore A (T.erase x))) ≤ (n : ℚ) := by
  calc
    _ = ∑ x ∈ T, ∑ i, if x ∈ A i then 1 / ((T ∩ A i).card : ℚ) else 0 :=
      Finset.sum_congr rfl fun _ hx => pavLoss A T hx
    _ ≤ ∑ _i : Fin n, (1 : ℚ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
      by_cases h : ((T ∩ A i).card : ℚ) = 0
      · rw [h, zero_mul]
        exact zero_le_one
      · exact (mul_div_cancel₀ 1 h).le
    _ = n := by simp

-- In the enlarged set T, deleting the new common candidate costs at least n/k.
theorem pavGroupLoss (A : Fin n → Finset C) (T : Finset C) {c : C} (hc : c ∈ T)
    {k ℓ : ℕ} (hk : 0 < k) (hl : 0 < ℓ) (G : Finset (Fin n))
    (hq : n * ℓ ≤ G.card * k) (hcommon : ∀ i ∈ G, c ∈ A i)
    (hsmall : ∀ i ∈ G, (T.erase c ∩ A i).card < ℓ) :
    (n : ℚ) / k ≤ pavScore A T - pavScore A (T.erase c) := by
  rw [pavLoss A T hc]
  calc
    _ ≤ (G.card : ℚ) / ℓ := by
      apply (div_le_div_iff₀ (by exact_mod_cast hk) (by exact_mod_cast hl)).mpr
      exact_mod_cast hq
    _ = ∑ _i ∈ G, (1 : ℚ) / ℓ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ ∑ i ∈ G, if c ∈ A i then 1 / ((T ∩ A i).card : ℚ) else 0 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hci := hcommon i hi
      have hm : c ∈ T ∩ A i := Finset.mem_inter.mpr ⟨hc, hci⟩
      have hj : (T ∩ A i).card ≤ ℓ := by
        rw [← Finset.card_erase_add_one hm, ← Finset.erase_inter]
        exact hsmall i hi
      have hjpos : 0 < (T ∩ A i).card := Finset.card_pos.mpr ⟨c, hm⟩
      rw [ite_eq_left hci, div_le_div_iff₀ (by exact_mod_cast hl) (by exact_mod_cast hjpos),
        one_mul, one_mul]
      exact_mod_cast hj
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
      intro i _ _
      split
      · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      · exact le_rfl

theorem prove_claim_1 : claim_1 := by
  intro n hn C instFin instEq A k hk _ W hW ℓ hl _ G hq hshared
  by_contra hfail
  have hsmall (i : Fin n) (hi : i ∈ G) : (W ∩ A i).card < ℓ :=
    lt_of_not_ge fun h => hfail ⟨i, hi, h⟩
  have hg : 0 < G.card := Nat.pos_of_mul_pos_right ((Nat.mul_pos hn hl).trans_le hq)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hg
  have hout : ¬ commonApprovals A G ⊆ W := by
    intro hsub
    apply (hsmall i hi).not_ge
    refine hshared.trans (Finset.card_le_card ?_)
    intro x hx
    exact Finset.mem_inter.mpr ⟨hsub hx, (Finset.mem_filter.mp hx).2 i hi⟩
  obtain ⟨c, hc, hcw⟩ := Finset.not_subset.mp hout
  let T := insert c W
  have ht : T.card = k + 1 := (Finset.card_insert_of_notMem hcw).trans (congrArg Nat.succ hW.1)
  have hdel : T.erase c = W := Finset.erase_insert hcw
  have hgain := pavGroupLoss A T (Finset.mem_insert_self c W) hk hl G hq
    (Finset.mem_filter.mp hc).2 (by rw [hdel]; exact hsmall)
  rw [hdel] at hgain
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  -- All k+1 deletions yield competitors of size k. Each loss is at least n/k.
  apply lt_irrefl (n : ℚ)
  calc
    (n : ℚ) < n + (n : ℚ) / k := lt_add_of_pos_right _ (div_pos hnq hkq)
    _ = ∑ _x ∈ T, (n : ℚ) / k := by
      rw [Finset.sum_const, nsmul_eq_mul, ht, Nat.cast_add, Nat.cast_one,
        add_mul, mul_div_cancel₀ _ hkq.ne', one_mul]
    _ ≤ ∑ x ∈ T, (pavScore A T - pavScore A (T.erase x)) := by
      refine Finset.sum_le_sum fun x hx => hgain.trans (sub_le_sub_left (hW.2 _ ?_) _)
      exact Nat.succ.inj ((Finset.card_erase_add_one hx).trans ht)
    _ ≤ n := pavTotalLoss A T

end Audit.A11384
