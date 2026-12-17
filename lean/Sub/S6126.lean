import Mathlib
import Audit.A5831
import Audit.A5831s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6126

-- A5831.claim_4 与 A5831s4.claim_1 的等价证明。
-- 桥接：循环长度多重集 luoLengths = fullType（partition.parts），
-- 以及 luoType 的 typeOne/typeTwo 与第二版三类条件的逐项对应。

theorem a5831_lengths3 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Audit.A5831.luoLengths w = Audit.A5831s4.fullType w := by
  unfold Audit.A5831.luoLengths Audit.A5831s4.fullType
  rw [Equiv.Perm.parts_partition]
  simp

theorem a5831_evenCount3 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Audit.A5831s4.evenCycleCount w = (w.cycleType.filter Even).card := by
  unfold Audit.A5831s4.evenCycleCount Audit.A5831s4.fullType
  rw [Equiv.Perm.parts_partition]
  have hrep0 : ∀ k : ℕ, (Multiset.replicate k (1 : ℕ)).filter
      (fun j : ℕ => j % 2 = 0) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Multiset.replicate_succ, Multiset.filter_cons]
      simp [ih]
  have hrep := hrep0 (Fintype.card (Fin n) - w.support.card)
  rw [Multiset.filter_add, Multiset.card_add, hrep, Multiset.card_zero, add_zero]
  have hc : w.cycleType.filter (fun k : ℕ => k % 2 = 0) = w.cycleType.filter Even := by
    apply Multiset.filter_congr
    intro k _
    exact Nat.even_iff.symm
  rw [hc]

theorem a5831_ee_iff3 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Audit.A5831.luoEE w ↔ Audit.A5831s4.inEE w := by
  unfold Audit.A5831.luoEE Audit.A5831s4.inEE
  rw [a5831_evenCount3 w]
  exact Nat.even_iff

theorem a5831_typeOne_even3 {n : ℕ} (hn : n % 2 = 0) (w : Equiv.Perm (Fin n)) :
    ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)
      ↔ Audit.A5831s4.allEven w := by
  rw [hn, Multiset.replicate_zero, a5831_lengths3]
  unfold Audit.A5831s4.allEven
  rw [Multiset.filter_eq_nil]
  constructor
  · intro h m hm
    exact Nat.not_odd_iff.mp (h m hm)
  · intro h m hm
    exact Nat.not_odd_iff.mpr (h m hm)

theorem a5831_typeOne_odd3 {n : ℕ} (hn : n % 2 = 1) (w : Equiv.Perm (Fin n)) :
    ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)
      ↔ Audit.A5831s4.oneFixedRestEven w := by
  rw [hn, a5831_lengths3]
  unfold Audit.A5831s4.oneFixedRestEven
  constructor
  · intro h
    constructor
    · have hc := congrArg (fun s : Multiset ℕ => Multiset.count 1 s) h
      simpa using hc
    · intro m hm
      by_cases ho : Odd m
      · left
        have hmem : m ∈ (Audit.A5831s4.fullType w).filter Odd := Multiset.mem_filter.mpr ⟨hm, ho⟩
        rw [h] at hmem
        simpa using (Multiset.mem_replicate.mp hmem).2
      · right
        exact Nat.not_odd_iff.mp ho
  · intro h
    rcases h with ⟨hcnt, hall⟩
    have hfilter : (Audit.A5831s4.fullType w).filter Odd =
        (Audit.A5831s4.fullType w).filter (· = 1) := by
      apply Multiset.filter_congr
      intro m hm
      constructor
      · intro ho
        rcases hall m hm with hm1 | hmeven
        · exact hm1
        · exact absurd ho (Nat.not_odd_iff.mpr hmeven)
      · intro heq
        rw [heq]
        norm_num
    rw [hfilter, Multiset.filter_eq']
    rw [hcnt]

theorem a5831_typeTwo3 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∀ m ∈ Audit.A5831.luoLengths w, Odd m) ↔ Audit.A5831s4.allOdd w := by
  rw [a5831_lengths3]
  unfold Audit.A5831s4.allOdd
  constructor
  · intro h m hm
    exact Nat.odd_iff.mp (h m hm)
  · intro h m hm
    exact Nat.odd_iff.mpr (h m hm)

theorem a5831_not_typeTwo3 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ¬ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)
      ↔ ∃ k ∈ Audit.A5831s4.fullType w, k % 2 = 0 := by
  rw [a5831_lengths3]
  constructor
  · intro h
    by_contra hcon
    apply h
    intro m hm
    rw [Nat.odd_iff]
    by_contra hne
    exact hcon ⟨m, hm, by omega⟩
  · intro h htwo
    rcases h with ⟨k, hk, hke⟩
    have ho := htwo k hk
    rw [Nat.odd_iff] at ho
    omega

theorem a5831_not_typeOne_even3 {n : ℕ} (hn : n % 2 = 0) (w : Equiv.Perm (Fin n)) :
    ¬ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)
      ↔ ∃ k ∈ Audit.A5831s4.fullType w, k % 2 = 1 := by
  rw [a5831_typeOne_even3 hn w]
  unfold Audit.A5831s4.allEven
  constructor
  · intro h
    by_contra hcon
    apply h
    intro k hk
    by_contra hne
    exact hcon ⟨k, hk, by omega⟩
  · intro h hall
    rcases h with ⟨k, hk, hke⟩
    have := hall k hk
    omega

theorem a5831_not_typeOne_odd3 {n : ℕ} (hn : n % 2 = 1) (w : Equiv.Perm (Fin n)) :
    ¬ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)
      ↔ ¬ Audit.A5831s4.oneFixedRestEven w := by
  rw [a5831_typeOne_odd3 hn w]

theorem a5831_sum3 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Audit.A5831s4.fullType w).sum = n := by
  unfold Audit.A5831s4.fullType
  have h := w.partition.parts_sum
  simpa using h

theorem a5831_sum_even3 {L : Multiset ℕ} (h : ∀ k ∈ L, k % 2 = 0) : L.sum % 2 = 0 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have ha : a % 2 = 0 := h a (Multiset.mem_cons_self ..)
    have hs : ∀ k ∈ s, k % 2 = 0 := fun k hk => h k (Multiset.mem_cons_of_mem hk)
    have hsi := ih hs
    omega

theorem a5831_hasOdd3 {n : ℕ} (hn : n % 2 = 1) (w : Equiv.Perm (Fin n))
    (he : ∃ k ∈ Audit.A5831s4.fullType w, k % 2 = 0) :
    ∃ k ∈ Audit.A5831s4.fullType w, k % 2 = 1 := by
  by_contra hcon
  push_neg at hcon
  have hall : ∀ k ∈ Audit.A5831s4.fullType w, k % 2 = 0 := by
    intro k hk
    have hne := hcon k hk
    omega
  have hsum := a5831_sum_even3 hall
  rw [a5831_sum3 w] at hsum
  omega

theorem a5831_luoType_iff3 {n i : ℕ} (hn : 0 < n) (hi : 1 ≤ i) (hi3 : i ≤ 3)
    (w : Equiv.Perm (Fin n)) :
    Audit.A5831.luoType i w ↔ Audit.A5831s4.eeType i n w := by
  unfold Audit.A5831.luoType Audit.A5831s4.eeType
  dsimp only
  rw [a5831_ee_iff3 w]
  have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hD : ((1 = 1 ∧ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)) ∨
        (1 = 2 ∧ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)) ∨
        (1 = 3 ∧ ¬ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1) ∧
          ¬ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)))
        ↔ (if n % 2 = 0 then Audit.A5831s4.allEven w else Audit.A5831s4.oneFixedRestEven w) := by
      by_cases h2 : n % 2 = 0
      · rw [if_pos h2]
        constructor
        · intro h
          rcases h with h | h | h
          · exact (a5831_typeOne_even3 h2 w).mp h.2
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
        · intro h
          left
          exact ⟨rfl, (a5831_typeOne_even3 h2 w).mpr h⟩
      · have h2' : n % 2 = 1 := by omega
        rw [if_neg h2]
        constructor
        · intro h
          rcases h with h | h | h
          · exact (a5831_typeOne_odd3 h2' w).mp h.2
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
        · intro h
          left
          exact ⟨rfl, (a5831_typeOne_odd3 h2' w).mpr h⟩
    exact and_congr_right (fun _ => hD)
  · have hD : ((2 = 1 ∧ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)) ∨
        (2 = 2 ∧ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)) ∨
        (2 = 3 ∧ ¬ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1) ∧
          ¬ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)))
        ↔ Audit.A5831s4.allOdd w := by
      constructor
      · intro h
        rcases h with h | h | h
        · exact absurd h.1 (by decide)
        · exact (a5831_typeTwo3 w).mp h.2
        · exact absurd h.1 (by decide)
      · intro h
        right; left
        exact ⟨rfl, (a5831_typeTwo3 w).mpr h⟩
    exact and_congr_right (fun _ => hD)
  · have hD : ((3 = 1 ∧ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)) ∨
        (3 = 2 ∧ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)) ∨
        (3 = 3 ∧ ¬ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1) ∧
          ¬ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)))
        ↔ Audit.A5831s4.hasBoth w ∧ (n % 2 = 0 ∨ ¬ Audit.A5831s4.oneFixedRestEven w) := by
      have hD' : ((3 = 1 ∧ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)) ∨
          (3 = 2 ∧ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)) ∨
          (3 = 3 ∧ ¬ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1) ∧
            ¬ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)))
          ↔ (¬ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1) ∧
            ¬ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)) := by
        constructor
        · intro h
          rcases h with h | h | h
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · exact h.2
        · intro h
          right; right
          exact ⟨rfl, h⟩
      rw [hD']
      unfold Audit.A5831s4.hasBoth
      have hB := a5831_not_typeTwo3 w
      by_cases h2 : n % 2 = 0
      · have hA := a5831_not_typeOne_even3 h2 w
        have hOr : (n % 2 = 0 ∨ ¬ Audit.A5831s4.oneFixedRestEven w) ↔ True := by
          simp [h2]
        rw [hOr]
        simp only [and_true]
        constructor
        · intro h
          exact ⟨hB.mp h.2, hA.mp h.1⟩
        · intro h
          exact ⟨hA.mpr h.2, hB.mpr h.1⟩
      · have h2' : n % 2 = 1 := by omega
        have hA := a5831_not_typeOne_odd3 h2' w
        have hOf : (n % 2 = 0 ∨ ¬ Audit.A5831s4.oneFixedRestEven w)
            ↔ ¬ Audit.A5831s4.oneFixedRestEven w := by
          constructor
          · intro h
            rcases h with h | h
            · exact absurd h h2
            · exact h
          · intro h
            right
            exact h
        rw [hOf]
        constructor
        · intro h
          have he : ∃ k ∈ Audit.A5831s4.fullType w, k % 2 = 0 := hB.mp h.2
          exact ⟨⟨he, a5831_hasOdd3 h2' w he⟩, hA.mp h.1⟩
        · intro h
          exact ⟨hA.mpr h.2, hB.mpr h.1.1⟩
    exact and_congr_right (fun _ => hD)

theorem a5831_card_subtype3 {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    Nat.card {σ : Equiv.Perm (Fin n) // P σ} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem a5831_luoCount3 (n i : ℕ) (hn : 0 < n) (hi : 1 ≤ i) (hi3 : i ≤ 3) :
    Audit.A5831.luoCount n i true = Audit.A5831s4.psCount n i := by
  classical
  unfold Audit.A5831.luoCount Audit.A5831s4.psCount
  rw [a5831_card_subtype3]
  apply congrArg Finset.card
  apply Finset.filter_congr (s := Finset.univ)
  intro w _
  unfold Audit.A5831s4.psType Audit.A5831s4.inPS
  constructor
  · intro h
    exact ⟨(a5831_luoType_iff3 hn hi hi3 w).mp h.1, h.2 rfl⟩
  · intro h
    exact ⟨(a5831_luoType_iff3 hn hi hi3 w).mpr h.1, fun _ => h.2⟩

theorem solution : Audit.A5831.claim_4 ↔ Audit.A5831s4.claim_1 := by
  unfold Audit.A5831.claim_4 Audit.A5831s4.claim_1
  constructor
  · intro h n hn i hi hi3
    have h1 := h n i hn hi hi3
    rw [← a5831_luoCount3 (2 * n + 1) i (by omega) hi hi3,
      ← a5831_luoCount3 (2 * n) i (by omega) hi hi3]
    exact h1
  · intro h n i hn hi hi3
    have h1 := h n hn i hi hi3
    rw [a5831_luoCount3 (2 * n + 1) i (by omega) hi hi3,
      a5831_luoCount3 (2 * n) i (by omega) hi hi3]
    exact h1

end Sub.S6126
