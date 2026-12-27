import Audit.A9838
import Audit.A9838s1
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10025

open Audit.A9838 Finset

def prefixOnes {n : ℕ} (w : Bits (Fin n)) (i : ℕ) : Finset (Fin n) :=
  univ.filter fun k : Fin n => k.val < i ∧ w k = true

theorem prefixFull {n : ℕ} (w : Bits (Fin n)) : prefixOnes w n = ones w := by
  ext i
  simp [prefixOnes, ones]

theorem prefixBound {n : ℕ} (w : Bits (Fin n)) (i : Fin n) :
    (prefixOnes w i.val).card ≤ i.val := by
  refine le_trans ?_ (Fin.card_Iio i).le
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_Iio.mpr (show x.val < i.val from (Finset.mem_filter.mp hx).2.1)

theorem prefixSucc {n : ℕ} (w : Bits (Fin n)) (i : Fin n) :
    (prefixOnes w (i.val + 1)).card =
      (prefixOnes w i.val).card + if w i = true then 1 else 0 := by
  by_cases h : w i = true
  · have he : prefixOnes w (i.val + 1) = insert i (prefixOnes w i.val) := by
      ext x
      simp only [prefixOnes, mem_insert, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨ha,hb⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hl|he
        · exact Or.inr ⟨hl,hb⟩
        · exact Or.inl (Fin.ext he)
      · rintro (rfl|⟨ha,hb⟩)
        · exact ⟨Nat.lt_succ_self _,h⟩
        · exact ⟨Nat.lt_succ_of_lt ha,hb⟩
    have hn : i ∉ prefixOnes w i.val := by simp [prefixOnes]
    rw [he, Finset.card_insert_of_notMem hn, ite_eq_left h]
  · have he : prefixOnes w (i.val + 1) = prefixOnes w i.val := by
      ext x
      simp only [prefixOnes, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨ha,hb⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hl|he
        · exact ⟨hl,hb⟩
        · exact (h ((congrArg w (Fin.ext he)).symm.trans hb)).elim
      · exact fun p => ⟨Nat.lt_succ_of_lt p.1,p.2⟩
    rw [he, ite_eq_right h, Nat.add_zero]

def countTable {n : ℕ} (w : Bits (Fin n)) (i j : ℕ) : Prop :=
  j ≤ (prefixOnes w i).card

theorem satisfies {n : ℕ} (w : Bits (Fin n)) : matrixRules w (countTable w) := by
  refine ⟨fun i _ => Nat.zero_le _, ?_, ?_⟩
  · intro i j hi hj
    have hb := prefixBound w ⟨i,hi.trans_le hj⟩
    exact fun h => Nat.not_le_of_gt hi (le_trans h hb)
  · intro i j _
    unfold countTable
    rw [prefixSucc]
    by_cases h : w i = true
    · simp only [h, ↓reduceIte, and_true]
      omega
    · simp [h]

theorem determined {n : ℕ} {w : Bits (Fin n)} {c : ℕ → ℕ → Prop}
    (hc : matrixRules w c) (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) :
    c i j ↔ countTable w i j := by
  have hr := satisfies w
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact iff_of_true (hc.1 0 hi) (hr.1 0 hi)
    | succ k => exact iff_of_false (hc.2.1 _ _ (Nat.succ_pos k) hj)
                  (hr.2.1 _ _ (Nat.succ_pos k) hj)
  | succ i ih =>
    cases j with
    | zero => exact iff_of_true (hc.1 _ hi) (hr.1 _ hi)
    | succ j =>
      by_cases hn : j ≤ i
      · let x : Fin n := ⟨i,hi⟩
        have hle : i ≤ n := Nat.le_of_succ_le hi
        rw [hc.2.2 x j hn, hr.2.2 x j hn]
        change (c i j ∧ w x = true ∨ c i (j+1)) ↔ _
        exact or_congr (and_congr (ih hle j (Nat.le_of_succ_le hj)) Iff.rfl) (ih hle _ hj)
      · have hl : i+1 < j+1 := by omega
        exact iff_of_false (hc.2.1 _ _ hl hj) (hr.2.1 _ _ hl hj)

theorem antiBits {n : ℕ} (a : Bits (Fin n)) :
    Antitone a ↔ ∀ i j, i ≤ j → a j = true → a i = true := by
  constructor
  · intro h i j hij hj
    have hv := h hij
    rw [hj] at hv
    cases he : a i
    · rw [he] at hv
      exact (by decide : ¬ true ≤ false) hv |>.elim
    · rfl
  · intro h i j hij
    cases hj : a j
    · exact Bool.false_le _
    · rw [h i j hij hj]

def leading {n : ℕ} (w : Bits (Fin n)) (i : Fin n) : Bool :=
  decide (i.val + 1 ≤ (ones w).card)

theorem leadingSorted {n : ℕ} (w : Bits (Fin n)) : sortedBits w (leading w) := by
  constructor
  · have hl : (ones w).card ≤ n := by
      simpa using Finset.card_le_univ (ones w)
    rcases hl.lt_or_eq with h|h
    · let j : Fin n := ⟨(ones w).card,h⟩
      have he : ones (leading w) = Finset.Iio j := by
        ext i
        rw [ones, Finset.mem_filter, Finset.mem_Iio, and_iff_right (mem_univ _), leading, decide_eq_true_iff]
        exact Iff.rfl
      rw [he, Fin.card_Iio]
    · have he : ones (leading w) = Finset.univ := by
        ext i
        rw [ones, Finset.mem_filter, and_iff_right (mem_univ _), leading, decide_eq_true_iff, show (i ∈ (univ : Finset (Fin n))) = True from eq_true (mem_univ i), iff_true]
        change i.val + 1 ≤ (ones w).card
        rw [h]
        exact i.isLt
      rw [he, Finset.card_univ, Fintype.card_fin, h]
  · intro i j hij hj
    simp only [leading, decide_eq_true_eq] at hj ⊢
    exact (Nat.succ_le_succ (Fin.le_def.mp hij)).trans hj

theorem lastColumn {n : ℕ} {w a : Bits (Fin n)} {c : ℕ → ℕ → Prop}
    (hc : matrixRules w c) (row : ∀ i : Fin n, a i = true ↔ c n (i.val+1)) :
    (∀ i : Fin n, a i = true ↔ c (i.val+1) n) ↔ n ≤ 1 ∨ (ones w).card = 0 := by
  constructor
  · intro col
    by_cases h : n ≤ 1
    · exact Or.inl h
    right
    by_contra hm
    let z : Fin n := ⟨0,by omega⟩
    have hn : c n (z.val+1) := by
      apply (determined hc _ le_rfl _ z.isLt).mpr
      unfold countTable
      rw [prefixFull]
      exact Nat.pos_of_ne_zero hm
    exact hc.2.1 (z.val+1) n (show 1 < n by omega) le_rfl
      ((col z).mp ((row z).mpr hn))
  · intro h i
    rw [row i]
    by_cases he : i.val+1 = n
    · rw [he]
    have hi := i.isLt
    have hl : i.val+1 < n := by omega
    refine iff_of_false ?_ (hc.2.1 _ _ hl le_rfl)
    intro ht
    have v := (determined hc n le_rfl _ hi).mp ht
    unfold countTable at v
    rw [prefixFull] at v
    omega

theorem solution : Audit.A9838.claim_1 ↔ Audit.A9838s1.claim_1 := by
  classical
  constructor
  · intro h n a b c ha he hc i
    have row := ((h n b _ (satisfies b)).2.1 a).mp ⟨he,(antiBits a).mp ha⟩ i
    have cut := hc n (i.val+1) le_rfl i.isLt
    exact Bool.eq_iff_iff.mpr (row.trans cut.symm)
  · intro h n w c hc
    have row : ∀ a, sortedBits w a → ∀ i : Fin n, a i = true ↔ c n (i.val+1) := by
      intro a ha i
      let entries := fun u v => decide (c u v)
      have counts : ∀ u v, u ≤ n → v ≤ n → (entries u v = true ↔
          v ≤ (prefixOnes w u).card) := by
        intro u v hu hv
        exact decide_eq_true_iff.trans (determined hc u hu v hv)
      have v := h n a w entries ((antiBits a).mpr ha.2) ha.1 counts i
      rw [v]
      exact decide_eq_true_iff
    have base := leadingSorted w
    have unique : ∀ a : Bits (Fin n), (∀ i : Fin n, a i = true ↔ c n (i.val+1)) →
        a = leading w := by
      intro a hr
      funext i
      exact Bool.eq_iff_iff.mpr ((hr i).trans (row _ base i).symm)
    refine ⟨⟨leading w,base, fun a ha => unique a (row a ha)⟩,
      fun a => ⟨row a, fun hr => (unique a hr).symm ▸ base⟩, ?_⟩
    exact fun a ha => lastColumn hc (row a ha)

end Sub.S10025
