import Mathlib
import Audit.A3521
import Audit.A3521s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3521s11

open Audit.A3521 Finset

private def bits {n : ℕ} (x : Fin n → Bool) := univ.filter (fun i => x i = true)

private theorem weight {n : ℕ} (x : Fin n → Bool) : (bits x).card = wt x := by
  rw [bits,card_filter,wt]
  apply sum_congr rfl
  intro i _
  cases x i <;> simp

private def small (n m : ℕ) :=
  ((univ : Finset (Fin n)).powerset.filter (fun s => s.card ≤ m)).card

private theorem countBits (n m : ℕ) :
    (univ.filter (fun x : Fin n → Bool => wt x ≤ m)).card = small n m := by
  unfold small
  refine card_bij (fun x _ => bits x) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),by rw [weight]; exact (mem_filter.mp hx).2⟩
  · intro x _ y _ h
    funext i
    have hs : i ∈ bits x ↔ i ∈ bits y := by rw [h]
    simpa [bits] using hs
  · intro s hs
    let x : Fin n → Bool := fun i => decide (i ∈ s)
    have he : bits x = s := by ext i; simp [bits,x]
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
    rw [← weight,he]
    exact (mem_filter.mp hs).2

private theorem expand (n m : ℕ) :
    (∑ k ∈ range (n+1), if k ≤ m then n.choose k else 0) =
      ∑ k ∈ range (m+1), n.choose k := by
  rw [← sum_filter]
  refine sum_subset ?_ ?_
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)
  · intro k hk h
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    by_contra hn
    have hkn := le_of_not_gt (mt Nat.choose_eq_zero_of_lt hn)
    exact h (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hkn),hk'⟩)

private theorem layer (n m : ℕ) : small n (m+1) = small n m + n.choose (m+1) := by
  let t := (univ : Finset (Fin n)).powerset
  have a : (t.filter fun s => s.card ≤ m+1) =
      (t.filter fun s => s.card ≤ m) ∪ (powersetCard (m+1) (univ : Finset (Fin n))) := by
    rw [powersetCard_eq_filter]
    change _ = _ ∪ t.filter (fun s => s.card = m+1)
    rw [← filter_or]
    apply filter_congr
    intro s _
    omega
  have dis : Disjoint (t.filter fun s => s.card ≤ m) (powersetCard (m+1) (univ : Finset (Fin n))) := by
    refine disjoint_left.mpr ?_
    intro s hs ht
    have h1 := (mem_filter.mp hs).2
    have h2 := (mem_powersetCard.mp ht).2
    omega
  unfold small
  rw [a,card_union_of_disjoint dis,card_powersetCard,card_univ,Fintype.card_fin]

private theorem cutoff (n : ℕ) : small n (n/3) =
    ((univ : Finset (Fin n)).powerset.filter (fun s => 3*s.card ≤ n)).card := by
  unfold small
  congr 1
  apply filter_congr
  intro s _
  omega

theorem solution : Audit.A3521.claim_11 ↔ Audit.A3521s11.claim_1 := by
  constructor
  · intro h n
    rw [← cutoff, ← countBits, h, expand]
  · intro h n m
    rw [countBits, expand]
    let P (k : ℕ) := small n k = ∑ i ∈ range (k+1), n.choose i
    have start : P (n/3) := (cutoff n).trans (h n)
    have step (k : ℕ) : P (k+1) ↔ P k := by
      unfold P
      rw [layer,sum_range_succ, Nat.add_right_cancel_iff]
    rcases le_total m (n/3) with hl|hr
    · exact Nat.decreasingInduction (motive := fun k _ => P k)
        (fun k _ => (step k).mp) start hl
    · exact Nat.le_induction (motive := fun k _ => P k)
        start (fun k _ => (step k).mpr) m hr

end Sub.S3521s11
