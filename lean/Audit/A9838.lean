import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9838

open Finset

abbrev Bits (X : Type*) := X → Bool
variable {n : ℕ}

def ones (w : Bits (Fin n)) : Finset (Fin n) := univ.filter fun i => w i = true
def firstBits (w : Bits (Fin n)) (i : ℕ) := (ones w).filter fun a => a.val < i
def entry (w : Bits (Fin n)) (i j : ℕ) : Prop := j ≤ (firstBits w i).card

def matrixRules (w : Bits (Fin n)) (c : ℕ → ℕ → Prop) : Prop :=
  (∀ i, i ≤ n → c i 0) ∧ (∀ i j, i < j → j ≤ n → ¬ c i j) ∧
  (∀ (i : Fin n) (j : ℕ), j ≤ i.val →
    (c (i.val+1) (j+1) ↔ (c i.val j ∧ w i = true) ∨ c i.val (j+1)))

theorem earlyLe (w : Bits (Fin n)) (i : ℕ) : (firstBits w i).card ≤ i := by
  by_cases h : i < n
  · let a : Fin n := ⟨i,h⟩
    have hh : firstBits w i ⊆ Iio a := fun _ hx => mem_Iio.mpr (mem_filter.mp hx).2
    exact (card_le_card hh).trans_eq (Fin.card_Iio a)
  · exact (card_le_univ _).trans ((Fintype.card_fin n).trans_le (by omega))

theorem throughLast (w : Bits (Fin n)) : firstBits w n = ones w :=
  filter_eq_self.mpr fun i _ => i.isLt

theorem stepCount (w : Bits (Fin n)) (i : Fin n) :
    (firstBits w (i.val+1)).card = (firstBits w i.val).card + if w i then 1 else 0 := by
  by_cases hw : w i = true
  · have he : firstBits w (i.val+1) = insert i (firstBits w i.val) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [firstBits,ones,hw]
      · have hn : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp only [firstBits,mem_filter,mem_insert,hj,false_or,show j.val < i.val + 1 ↔ j.val < i.val by omega]
    rw [he,card_insert_of_notMem (by simp [firstBits]),ite_eq_left hw]
  · have he : firstBits w (i.val+1) = firstBits w i.val := by
      ext j
      by_cases hj : j = i
      · subst j; simp [firstBits,ones,hw]
      · have hn : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp only [firstBits,mem_filter,show j.val < i.val + 1 ↔ j.val < i.val by omega]
    rw [he,ite_eq_right hw,add_zero]

def matrixSemantics : Prop := ∀ (n : ℕ) (w : Bits (Fin n)),
  matrixRules w (entry w) ∧ ∀ c, matrixRules w c →
    ∀ i j, i ≤ n → j ≤ n → (c i j ↔ entry w i j)

theorem prove_matrixSemantics : matrixSemantics := by
  intro n w
  have h : matrixRules w (entry w) := by
    refine ⟨fun _ _ => Nat.zero_le _,?_,?_⟩
    · intro i j h _
      exact Nat.not_le_of_gt (lt_of_le_of_lt (earlyLe w i) h)
    · intro i j _
      unfold entry
      rw [stepCount]
      by_cases h : w i = true <;> simp [h]
      omega
  refine ⟨h,?_⟩
  intro c hc i
  induction i with
  | zero =>
    rintro (_|j) _ hj
    · exact iff_of_true (hc.1 _ (Nat.zero_le _)) (h.1 _ (Nat.zero_le _))
    · exact iff_of_false (hc.2.1 _ _ (by omega) hj) (h.2.1 _ _ (by omega) hj)
  | succ i ih =>
    intro j hi hj
    by_cases hj' : i+1 < j
    · exact iff_of_false (hc.2.1 _ _ hj' hj) (h.2.1 _ _ hj' hj)
    cases j with
    | zero => exact iff_of_true (hc.1 _ hi) (h.1 _ hi)
    | succ j =>
      let a : Fin n := ⟨i,hi⟩
      have h₁ := hc.2.2 a j (by dsimp [a]; omega)
      have h₂ := h.2.2 a j (by dsimp [a]; omega)
      dsimp only [a] at h₁ h₂
      rw [h₁,h₂,ih j (by omega) (by omega),ih (j+1) (by omega) hj]

def sortedBits (w a : Bits (Fin n)) : Prop :=
  (ones a).card = (ones w).card ∧ ∀ i j, i ≤ j → a j = true → a i = true

def unary (w : Bits (Fin n)) : Bits (Fin n) := fun i => decide (i.val < (ones w).card)

theorem unarySorted (w : Bits (Fin n)) : sortedBits w (unary w) := by
  constructor
  · by_cases h : (ones w).card < n
    · let i : Fin n := ⟨(ones w).card,h⟩
      have hh : ones (unary w) = Iio i := by
        ext j
        rw [ones,mem_filter,mem_Iio,unary,decide_eq_true_eq]
        exact and_iff_right (mem_univ j)
      rw [hh,Fin.card_Iio]
    · have hn : (ones w).card = n := le_antisymm ((card_le_univ _).trans_eq (Fintype.card_fin _))
        (Nat.le_of_not_lt h)
      have he : ones (unary w) = univ := by
        apply eq_univ_of_forall
        intro i
        rw [ones,mem_filter,unary,decide_eq_true_eq,hn]
        exact ⟨mem_univ _,i.isLt⟩
      rw [he,card_univ,Fintype.card_fin,hn]
  · intro i j hij hh
    simp only [unary,decide_eq_true_eq] at hh ⊢
    exact lt_of_le_of_lt hij hh

theorem position {w a : Bits (Fin n)} (h : sortedBits w a) (i : Fin n) :
    a i = true ↔ i.val + 1 ≤ (ones w).card := by
  rw [← h.1]
  constructor
  · intro hi
    have hs : Iic i ⊆ ones a :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,h.2 j i (mem_Iic.mp hj) hi⟩
    exact (Fin.card_Iic i).symm.trans_le (card_le_card hs)
  · intro hh
    by_contra hi
    have hs : ones a ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (lt_of_not_ge fun h' => hi (h.2 _ _ h' (mem_filter.mp hj).2))
    have := (card_le_card hs).trans_eq (Fin.card_Iio i)
    omega

def rowSorting : Prop := ∀ (n : ℕ) (w : Bits (Fin n)) (c : ℕ → ℕ → Prop), matrixRules w c →
  (∃ a, sortedBits w a) ∧ ∀ a, sortedBits w a ↔ ∀ i : Fin n, (a i = true ↔ c n (i.val+1))

theorem prove_rowSorting : rowSorting := by
  intro n w c hc
  refine ⟨⟨unary w,unarySorted w⟩,?_⟩
  have hh (i : Fin n) : c n (i.val+1) ↔ i.val+1 ≤ (ones w).card := by
    rw [(prove_matrixSemantics n w).2 c hc n _ le_rfl i.isLt,entry,throughLast]
  intro a
  constructor
  · exact fun h i => (position h i).trans (hh i).symm
  · intro h
    have he : a = unary w := by
      funext i
      have ht := ((h i).trans (hh i)).trans (position (unarySorted w) i).symm
      exact Bool.eq_iff_iff.mpr ht
    rw [he]
    exact unarySorted w

-- [REPAIR] The prose says last row, so the output of the recurrence
-- uses c n (i+1). The printed display c (i+1) n instead takes the last
-- column. Retain both orientations, proving the exact agreement condition
-- for the printed one. The Fin indices of the bits are zero-based.
-- Existence and uniqueness of the ordered output are included explicitly.
def claim_1 : Prop :=
  ∀ (n : ℕ) (w : Bits (Fin n)) (c : ℕ → ℕ → Prop), matrixRules w c →
    (∃! a, sortedBits w a) ∧
    (∀ a, sortedBits w a ↔ ∀ i : Fin n, (a i = true ↔ c n (i.val+1))) ∧
    ∀ a, sortedBits w a →
      ((∀ i : Fin n, (a i = true ↔ c (i.val+1) n)) ↔ n ≤ 1 ∨ (ones w).card = 0)

theorem prove_claim_1 : claim_1 := by
  intro n w c hc
  obtain ⟨⟨a,ha⟩,hr⟩ := prove_rowSorting n w c hc
  refine ⟨⟨a,ha,?_⟩,hr,?_⟩
  · intro b hb
    funext i
    exact Bool.eq_iff_iff.mpr (((hr b).mp hb i).trans ((hr a).mp ha i).symm)
  intro b hb
  constructor
  · intro h
    by_cases hsmall : n ≤ 1
    · exact Or.inl hsmall
    right
    by_contra hpos
    let i : Fin n := ⟨0,by omega⟩
    have ht : b i = true := (position hb i).mpr (by dsimp [i]; omega)
    exact hc.2.1 1 n (by omega) le_rfl ((h i).mp ht)
  intro h i
  rcases h with hs | h0
  · have hi : i.val+1 = n := by omega
    rw [hi]
    simpa only [hi] using (hr b).mp hb i
  have hs : (firstBits w (i.val+1)).card ≤ (ones w).card :=
    card_le_card (filter_subset _ _)
  rw [position hb i, (prove_matrixSemantics n w).2 c hc _ _ i.isLt le_rfl, entry]
  constructor
  · intro hu
    have : i.val+1 ≤ 0 := hu.trans_eq h0
    omega
  intro hu
  have : n ≤ 0 := hu.trans (hs.trans_eq h0)
  omega

end Audit.A9838
