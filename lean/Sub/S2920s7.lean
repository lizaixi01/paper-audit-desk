import Mathlib
import Audit.A2920
import Audit.A2920s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2920s7

open Audit.A2920 Audit.A2920s7

set_option maxHeartbeats 100000 in
def boxCount (B : ℕ) : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | a :: A, n => ∑ k ∈ Finset.range (B+1), if a*k ≤ n then boxCount B A (n-a*k) else 0

set_option maxHeartbeats 100000 in
theorem box_match (B : ℕ) (A : List ℕ) (n : ℕ) (hB : n ≤ B)
    (hA : ∀ a ∈ A, 0 < a) : repCount A n = boxCount B A n := by
  induction A generalizing n with
  | nil => rfl
  | cons a A ih =>
    have ha := hA a (List.mem_cons_self)
    have ht : ∀ b ∈ A, 0 < b := fun b hb => hA b (List.mem_cons_of_mem _ hb)
    rw [repCount,if_neg ha.ne',boxCount]
    calc
      _ = ∑ k ∈ Finset.range (n/a+1), if a*k ≤ n then boxCount B A (n-a*k) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hka : k ≤ n/a := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
        have hmul : a*k ≤ n := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le ha).mp hka
        rw [if_pos hmul]
        exact ih (n-a*k) ((Nat.sub_le n (a*k)).trans hB) ht
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ((Nat.div_le_self _ _).trans hB)))
        intro k hk hnot
        have hn : ¬ a*k ≤ n := by
          intro hm
          rw [Nat.mul_comm] at hm
          exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr hm)))
        rw [if_neg hn]

set_option maxHeartbeats 100000 in
theorem last_term (c z m : ℕ) :
    (if c*z ≤ m then if m-c*z=0 then (1:ℕ) else 0 else 0) = if c*z=m then 1 else 0 := by
  by_cases h : c*z = m
  · simp only [h,le_refl,if_true,Nat.sub_self]
  · by_cases hle : c*z ≤ m
    · have hsub : m-c*z ≠ 0 := by omega
      simp only [h,hle,hsub,if_true,if_false]
    · simp only [h,hle,if_false]

set_option maxHeartbeats 100000 in
theorem count_two (a b n : ℕ) (ha : 0<a) (hb : 0<b) :
    repCount [a,b] n = repCount2 a b n := by
  rw [box_match n [a,b] n le_rfl (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro x (rfl|rfl); exact ha; exact hb)]
  simp only [boxCount,repCount2,Finset.card_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxle : a*x ≤ n
  · rw [if_pos hxle]
    apply Finset.sum_congr rfl
    intro y hy
    rw [last_term]
    have h : (b*y = n-a*x) = (a*x+b*y=n) := propext (by omega)
    simp only [h]
  · rw [if_neg hxle]
    symm
    apply Finset.sum_eq_zero
    intro y hy
    rw [if_neg (show a*x+b*y ≠ n by omega)]

set_option maxHeartbeats 100000 in
theorem count_three (a b c n : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    repCount [a,b,c] n = repCount3 a b c n := by
  rw [box_match n [a,b,c] n le_rfl (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro x (rfl|rfl|rfl); exact ha; exact hb; exact hc)]
  simp only [boxCount,repCount3,Finset.card_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxle : a*x ≤ n
  · rw [if_pos hxle]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hyle : b*y ≤ n-a*x
    · rw [if_pos hyle]
      apply Finset.sum_congr rfl
      intro z hz
      rw [last_term]
      have h : (c*z = n-a*x-b*y) = (a*x+b*y+c*z=n) := propext (by omega)
      simp only [h]
    · rw [if_neg hyle]
      symm
      apply Finset.sum_eq_zero
      intro z hz
      rw [if_neg (show a*x+b*y+c*z ≠ n by omega)]
  · rw [if_neg hxle]
    symm
    apply Finset.sum_eq_zero
    intro y hy
    apply Finset.sum_eq_zero
    intro z hz
    rw [if_neg (show a*x+b*y+c*z ≠ n by omega)]

set_option maxHeartbeats 100000 in
theorem count_zero (A : List ℕ) (hA : ∀ a ∈ A, 0<a) : repCount A 0 = 1 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have ha := hA a List.mem_cons_self
    simp only [repCount,ha.ne',if_false,Nat.zero_div,zero_add,Finset.range_one,Finset.sum_singleton,mul_zero,Nat.sub_zero]
    exact ih (fun b hb => hA b (List.mem_cons_of_mem _ hb))

set_option maxHeartbeats 100000 in
theorem sup_bridge (A : List ℕ) (f : ℕ → ℕ) (p : ℕ)
    (hf : ∀ n, repCount A n = f n) (h0 : f 0 ≤ p) :
    pFrob A p = sSup {m : ℤ | ∃ n : ℕ, m = (n : ℤ) ∧ f n ≤ p} := by
  let S : Set ℤ := {z | repCountZ A z ≤ p}
  let T : Set ℤ := {z | ∃ n : ℕ, z = (n : ℤ) ∧ f n ≤ p}
  change sSup S = sSup T
  have hT : T.Nonempty := ⟨0,⟨0,rfl,h0⟩⟩
  have hsub : T ⊆ S := by
    rintro z ⟨n,rfl,hn⟩
    change (if 0 ≤ (n:ℤ) then repCount A (n:ℤ).toNat else 0) ≤ p
    simpa only [Int.natCast_nonneg,if_true,Int.toNat_natCast,hf] using hn
  have hpos (z : ℤ) (hz : z ∈ S) (hn : 0 ≤ z) : z ∈ T := by
    refine ⟨z.toNat,(Int.toNat_of_nonneg hn).symm,?_⟩
    change (if 0 ≤ z then repCount A z.toNat else 0) ≤ p at hz
    rwa [if_pos hn,hf] at hz
  by_cases hB : BddAbove T
  · have hTop : (0:ℤ) ≤ sSup T := le_csSup hB ⟨0,rfl,h0⟩
    have hsbound (z : ℤ) (hz : z ∈ S) : z ≤ sSup T := by
      by_cases hn : 0 ≤ z
      · exact le_csSup hB (hpos z hz hn)
      · omega
    have hsB : BddAbove S := ⟨sSup T,hsbound⟩
    exact le_antisymm (csSup_le (hT.mono hsub) hsbound) (csSup_le_csSup hsB hT hsub)
  · have hsB : ¬ BddAbove S := fun hs => hB (hs.mono hsub)
    rw [Int.csSup_of_not_bddAbove hsB,Int.csSup_of_not_bddAbove hB]

set_option maxHeartbeats 100000 in
theorem fib_bridge (n : ℕ) : Audit.A2920s7.fib n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih ih2 => rw [Audit.A2920s7.fib,Nat.fib_add_two,ih,ih2,add_comm]

set_option maxHeartbeats 100000 in
theorem frob_two (p a b : ℕ) (hp : 1 ≤ p) (ha : 0<a) (hb : 0<b) :
    pFrob [a,b] p = frobenius2 p a b := by
  apply sup_bridge [a,b] (repCount2 a b) p (fun n => count_two a b n ha hb)
  rw [← count_two a b 0 ha hb,count_zero [a,b] (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro x (rfl|rfl); exact ha; exact hb)]
  exact hp

set_option maxHeartbeats 100000 in
theorem frob_three (p a b c : ℕ) (hp : 1 ≤ p) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    pFrob [a,b,c] p = frobenius3 p a b c := by
  apply sup_bridge [a,b,c] (repCount3 a b c) p (fun n => count_three a b c n ha hb hc)
  rw [← count_three a b c 0 ha hb hc,count_zero [a,b,c] (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro x (rfl|rfl|rfl); exact ha; exact hb; exact hc)]
  exact hp

set_option maxHeartbeats 100000 in
theorem formula_bridge (p i k : ℕ) (hp : 1 ≤ p) (hi : 3 ≤ i) :
    (pFrob [Nat.fib i,Nat.fib (i+2),Nat.fib (i+k)] p = pFrob [Nat.fib i,Nat.fib (i+2)] p) ↔
      frobenius3 p (Audit.A2920s7.fib i) (Audit.A2920s7.fib (i+2)) (Audit.A2920s7.fib (i+k)) =
        frobenius2 p (Audit.A2920s7.fib i) (Audit.A2920s7.fib (i+2)) := by
  simp only [fib_bridge]
  rw [frob_three p _ _ _ hp (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega)),
    frob_two p _ _ hp (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2920.claim_7 ↔ Audit.A2920s7.claim_1 := by
  unfold Audit.A2920.claim_7 Audit.A2920s7.claim_1 listProperty
  have hp (p h : ℕ) (hm : (p,h) ∈ ([(3,4),(4,4),(5,5),(6,5),(7,5),(8,5),(9,6),(10,6),(11,6),(12,6),(13,6),(14,6),(15,7),(16,7),(17,7),(18,7),(19,7),(20,7),(21,7),(22,7),(23,7),(24,8)] : List (ℕ × ℕ))) : 1 ≤ p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
    omega
  constructor
  · intro H q hq i k hi hk hih
    exact (formula_bridge q.1 i k (hp q.1 q.2 hq) hi).mp (H q.1 q.2 hq i k hi hk hih)
  · intro H p h hh i k hi hk hih
    exact (formula_bridge p i k (hp p h hh) hi).mpr (H (p,h) hh i k hi hk hih)

end Sub.S2920s7
