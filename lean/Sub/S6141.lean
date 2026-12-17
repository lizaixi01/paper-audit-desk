import Mathlib
import Audit.A5831
import Audit.A5831s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6141

-- A5831.claim_7 与 A5831s7.claim_1 的等价证明。
-- 桥接：循环长度多重集 luoLengths = fullType（partition.parts），
-- 以及 luoType 的 typeOne/typeTwo 与第二版三类条件的逐项对应。

theorem a5831_lengths3 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Audit.A5831.luoLengths w = Audit.A5831s7.fullType w := by
  unfold Audit.A5831.luoLengths Audit.A5831s7.fullType
  rw [Equiv.Perm.parts_partition]
  simp

theorem a5831_evenCount3 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Audit.A5831s7.evenCycleCount w = (w.cycleType.filter Even).card := by
  unfold Audit.A5831s7.evenCycleCount Audit.A5831s7.fullType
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
    Audit.A5831.luoEE w ↔ Audit.A5831s7.inEE w := by
  unfold Audit.A5831.luoEE Audit.A5831s7.inEE
  rw [a5831_evenCount3 w]
  exact Nat.even_iff

theorem a5831_typeOne_even3 {n : ℕ} (hn : n % 2 = 0) (w : Equiv.Perm (Fin n)) :
    ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)
      ↔ Audit.A5831s7.allEven w := by
  rw [hn, Multiset.replicate_zero, a5831_lengths3]
  unfold Audit.A5831s7.allEven
  rw [Multiset.filter_eq_nil]
  constructor
  · intro h m hm
    exact Nat.not_odd_iff.mp (h m hm)
  · intro h m hm
    exact Nat.not_odd_iff.mpr (h m hm)

theorem a5831_typeOne_odd3 {n : ℕ} (hn : n % 2 = 1) (w : Equiv.Perm (Fin n)) :
    ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)
      ↔ Audit.A5831s7.oneFixedRestEven w := by
  rw [hn, a5831_lengths3]
  unfold Audit.A5831s7.oneFixedRestEven
  constructor
  · intro h
    constructor
    · have hc := congrArg (fun s : Multiset ℕ => Multiset.count 1 s) h
      simpa using hc
    · intro m hm
      by_cases ho : Odd m
      · left
        have hmem : m ∈ (Audit.A5831s7.fullType w).filter Odd := Multiset.mem_filter.mpr ⟨hm, ho⟩
        rw [h] at hmem
        simpa using (Multiset.mem_replicate.mp hmem).2
      · right
        exact Nat.not_odd_iff.mp ho
  · intro h
    rcases h with ⟨hcnt, hall⟩
    have hfilter : (Audit.A5831s7.fullType w).filter Odd =
        (Audit.A5831s7.fullType w).filter (· = 1) := by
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
    (∀ m ∈ Audit.A5831.luoLengths w, Odd m) ↔ Audit.A5831s7.allOdd w := by
  rw [a5831_lengths3]
  unfold Audit.A5831s7.allOdd
  constructor
  · intro h m hm
    exact Nat.odd_iff.mp (h m hm)
  · intro h m hm
    exact Nat.odd_iff.mpr (h m hm)

theorem a5831_not_typeTwo3 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ¬ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)
      ↔ ∃ k ∈ Audit.A5831s7.fullType w, k % 2 = 0 := by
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
      ↔ ∃ k ∈ Audit.A5831s7.fullType w, k % 2 = 1 := by
  rw [a5831_typeOne_even3 hn w]
  unfold Audit.A5831s7.allEven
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
      ↔ ¬ Audit.A5831s7.oneFixedRestEven w := by
  rw [a5831_typeOne_odd3 hn w]

theorem a5831_sum3 {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Audit.A5831s7.fullType w).sum = n := by
  unfold Audit.A5831s7.fullType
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
    (he : ∃ k ∈ Audit.A5831s7.fullType w, k % 2 = 0) :
    ∃ k ∈ Audit.A5831s7.fullType w, k % 2 = 1 := by
  by_contra hcon
  push_neg at hcon
  have hall : ∀ k ∈ Audit.A5831s7.fullType w, k % 2 = 0 := by
    intro k hk
    have hne := hcon k hk
    omega
  have hsum := a5831_sum_even3 hall
  rw [a5831_sum3 w] at hsum
  omega

theorem a5831_luoType_iff7 {n i : ℕ} (hn : 0 < n) (hi : 1 ≤ i) (hi3 : i ≤ 3)
    (w : Equiv.Perm (Fin n)) :
    Audit.A5831.luoType i w ↔ Audit.A5831s7.eeType i n w := by
  unfold Audit.A5831.luoType Audit.A5831s7.eeType
  dsimp only
  rw [a5831_ee_iff3 w]
  have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hD : ((1 = 1 ∧ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1)) ∨
        (1 = 2 ∧ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)) ∨
        (1 = 3 ∧ ¬ ((Audit.A5831.luoLengths w).filter Odd = Multiset.replicate (n % 2) 1) ∧
          ¬ (∀ m ∈ Audit.A5831.luoLengths w, Odd m)))
        ↔ (if n % 2 = 0 then Audit.A5831s7.allEven w else Audit.A5831s7.oneFixedRestEven w) := by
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
        ↔ Audit.A5831s7.allOdd w := by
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
        ↔ Audit.A5831s7.hasBoth w ∧ (n % 2 = 0 ∨ ¬ Audit.A5831s7.oneFixedRestEven w) := by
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
      unfold Audit.A5831s7.hasBoth
      have hB := a5831_not_typeTwo3 w
      by_cases h2 : n % 2 = 0
      · have hA := a5831_not_typeOne_even3 h2 w
        have hOr : (n % 2 = 0 ∨ ¬ Audit.A5831s7.oneFixedRestEven w) ↔ True := by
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
        have hOf : (n % 2 = 0 ∨ ¬ Audit.A5831s7.oneFixedRestEven w)
            ↔ ¬ Audit.A5831s7.oneFixedRestEven w := by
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
          have he : ∃ k ∈ Audit.A5831s7.fullType w, k % 2 = 0 := hB.mp h.2
          exact ⟨⟨he, a5831_hasOdd3 h2' w he⟩, hA.mp h.1⟩
        · intro h
          exact ⟨hA.mpr h.2, hB.mpr h.1.1⟩
    exact and_congr_right (fun _ => hD)

theorem a5831_card_subtype3 {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    Nat.card {σ : Equiv.Perm (Fin n) // P σ} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]


theorem a5831_oddPeriod7 {m : ℕ} (w : Equiv.Perm (Fin m)) (x : Fin m) :
    Odd (Function.minimalPeriod w x) ↔ ∃ k : ℕ, (w ^ (2 * k + 1)) x = x := by
  constructor
  · intro ho
    rcases ho with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hd : Function.minimalPeriod w x ∣ 2 * k + 1 := by rw [hk]
    have hper : Function.IsPeriodicPt w (2 * k + 1) x :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hd
    rw [Equiv.Perm.coe_pow]
    exact hper
  · intro h
    rcases h with ⟨k, hk⟩
    have hk' : w^[2 * k + 1] x = x := by
      rw [Equiv.Perm.coe_pow] at hk
      exact hk
    have hper : Function.IsPeriodicPt w (2 * k + 1) x := hk'
    have hdvd : Function.minimalPeriod w x ∣ 2 * k + 1 :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
    by_contra hcon
    have heven : Even (Function.minimalPeriod w x) := Nat.not_odd_iff_even.mp hcon
    rw [even_iff_two_dvd] at heven
    rcases hdvd with ⟨d, hd⟩
    have hodd : Odd (2 * k + 1) := ⟨k, by ring⟩
    have h2 : 2 ∣ 2 * k + 1 := by
      rw [hd]
      exact dvd_mul_of_dvd_left heven d
    exact Odd.not_two_dvd_nat hodd h2

theorem a5831_oddCycle_eq7 {m : ℕ} (w : Equiv.Perm (Fin m)) (A : Finset (Fin m)) :
    Audit.A5831s7.oddCycleElems w = A ↔ ∀ x, x ∈ A ↔ Odd (Function.minimalPeriod w x) := by
  constructor
  · intro h x
    rw [← h]
    unfold Audit.A5831s7.oddCycleElems
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (a5831_oddPeriod7 w x).symm
  · intro h
    apply Finset.ext
    intro x
    rw [h x]
    unfold Audit.A5831s7.oddCycleElems
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (a5831_oddPeriod7 w x).symm

theorem solution : Audit.A5831.claim_7 ↔ Audit.A5831s7.claim_1 := by
  unfold Audit.A5831.claim_7 Audit.A5831s7.claim_1
  constructor
  · intro h n c hc hcn A hA
    rcases h n c hc hcn A hA with ⟨e⟩
    have hn1 : 0 < 2 * n + 1 := by omega
    have hn2 : 0 < 2 * n - 2 * c := by omega
    have hn3 : 0 < 2 * c + 1 := by omega
    have hL : ∀ w : Equiv.Perm (Fin (2 * n + 1)),
        (Audit.A5831s7.eeType 3 (2 * n + 1) w ∧ Audit.A5831s7.oddCycleElems w = A)
          ↔ (Audit.A5831.luoType 3 w ∧
            ∀ x, x ∈ A ↔ Odd (Function.minimalPeriod w x)) := by
      intro w
      constructor
      · intro hw
        exact ⟨(a5831_luoType_iff7 hn1 (by omega) (by omega) w).mpr hw.1,
          (a5831_oddCycle_eq7 w A).mp hw.2⟩
      · intro hw
        exact ⟨(a5831_luoType_iff7 hn1 (by omega) (by omega) w).mp hw.1,
          (a5831_oddCycle_eq7 w A).mpr hw.2⟩
    have hU : ∀ u : Equiv.Perm (Fin (2 * n - 2 * c)),
        Audit.A5831.luoType 1 u ↔ Audit.A5831s7.eeType 1 (2 * n - 2 * c) u :=
      fun u => a5831_luoType_iff7 hn2 (by omega) (by omega) u
    have hV : ∀ v : Equiv.Perm (Fin (2 * c + 1)),
        Audit.A5831.luoType 2 v ↔ Audit.A5831s7.eeType 2 (2 * c + 1) v :=
      fun v => a5831_luoType_iff7 hn3 (by omega) (by omega) v
    exact ⟨(Equiv.subtypeEquivRight hL).trans
      (e.trans (Equiv.prodCongr (Equiv.subtypeEquivRight hU) (Equiv.subtypeEquivRight hV)))⟩
  · intro h n c hc hcn A hA
    rcases h n c hc hcn A hA with ⟨e⟩
    have hn1 : 0 < 2 * n + 1 := by omega
    have hn2 : 0 < 2 * n - 2 * c := by omega
    have hn3 : 0 < 2 * c + 1 := by omega
    have hL : ∀ w : Equiv.Perm (Fin (2 * n + 1)),
        (Audit.A5831.luoType 3 w ∧ ∀ x, x ∈ A ↔ Odd (Function.minimalPeriod w x))
          ↔ (Audit.A5831s7.eeType 3 (2 * n + 1) w ∧ Audit.A5831s7.oddCycleElems w = A) := by
      intro w
      constructor
      · intro hw
        exact ⟨(a5831_luoType_iff7 hn1 (by omega) (by omega) w).mp hw.1,
          (a5831_oddCycle_eq7 w A).mpr hw.2⟩
      · intro hw
        exact ⟨(a5831_luoType_iff7 hn1 (by omega) (by omega) w).mpr hw.1,
          (a5831_oddCycle_eq7 w A).mp hw.2⟩
    have hU : ∀ u : Equiv.Perm (Fin (2 * n - 2 * c)),
        Audit.A5831s7.eeType 1 (2 * n - 2 * c) u ↔ Audit.A5831.luoType 1 u :=
      fun u => (a5831_luoType_iff7 hn2 (by omega) (by omega) u).symm
    have hV : ∀ v : Equiv.Perm (Fin (2 * c + 1)),
        Audit.A5831s7.eeType 2 (2 * c + 1) v ↔ Audit.A5831.luoType 2 v :=
      fun v => (a5831_luoType_iff7 hn3 (by omega) (by omega) v).symm
    exact ⟨(Equiv.subtypeEquivRight hL).trans
      (e.trans (Equiv.prodCongr (Equiv.subtypeEquivRight hU) (Equiv.subtypeEquivRight hV)))⟩

end Sub.S6141
