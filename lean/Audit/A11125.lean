import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11125

open Finset SimpleGraph
open scoped Classical

-- The indexed parts are the fibers of c. A vertex in a part has exactly
-- as many neighbors in the induced graph as neighbors of its color.
def claim_1 : Prop :=
  ∀ (n t Δ : ℕ) (H : SimpleGraph (Fin n)), H.maxDegree = Δ →
    ∀ d : Fin t → ℕ, (∑ i, d i) + t = Δ + 1 →
      ∃ c : Fin n → Fin t, ∀ v,
        ((H.neighborFinset v).filter fun w => c w = c v).card ≤ d (c v)

-- The cited partition lemma is used in Lemma 2.5. Here is the
-- self-contained potential argument also used there (A8980).
theorem partitionG {n t Δ : ℕ} (H : SimpleGraph (Fin n)) (hdeg : H.maxDegree ≤ Δ)
    (d : Fin t → ℕ) (hs : (∑ i, d i) + t = Δ + 1) :
    ∃ c : Fin n → Fin t, ∀ v,
      ((H.neighborFinset v).filter fun w => c w = c v).card ≤ d (c v) := by
  have ht : 0 < t := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp at hs
  let edge (c : Fin n → Fin t) (a b : Fin n) : ℤ :=
    if H.Adj a b ∧ c b = c a then 1 else 0
  have sym (c : Fin n → Fin t) (a b : Fin n) : edge c a b = edge c b a := by
    simp only [edge, H.adj_comm (u := a) (v := b), eq_comm]
  let cost (c : Fin n → Fin t) : ℤ :=
    (∑ a, ∑ b, edge c a b) - 2 * ∑ a, (d (c a) : ℤ)
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image univ cost
    ⟨fun _ => ⟨0, ht⟩, mem_univ _⟩
  refine ⟨c, fun v => ?_⟩
  let count (i : Fin t) := ((H.neighborFinset v).filter fun w => c w = i).card
  change count (c v) ≤ d (c v)
  have good : ∃ i, count i ≤ d i := by
    by_contra! hh
    have low : (∑ i, (d i + 1)) ≤ ∑ i, count i :=
      Finset.sum_le_sum (fun i _ => hh i)
    have total : (∑ i, count i) = H.degree v := by
      simpa [count] using Finset.sum_card_fiberwise_eq_card_filter (H.neighborFinset v) univ c
    rw [Finset.sum_add_distrib, total] at low
    simp at low
    have top := (H.degree_le_maxDegree v).trans hdeg
    omega
  obtain ⟨i, hi⟩ := good
  let f := Function.update c v i
  have fv : f v = i := Function.update_self _ _ _
  have fw (w : Fin n) (hw : w ≠ v) : f w = c w := Function.update_of_ne hw _ _
  let δ (w : Fin n) := edge f v w - edge c v w
  have changeEdge (a b : Fin n) : edge f a b - edge c a b =
      (if a = v then δ b else 0) + (if b = v then δ a else 0) := by
    by_cases ha : a = v <;> by_cases hb : b = v
    · simp [ha, hb, δ, edge]
    · simp [ha, hb, δ]
    · rw [sym f a b, sym c a b]
      simp [ha, hb, δ]
    · simp [ha, hb, edge, fw _ ha, fw _ hb]
  have changeBoth : (∑ a, ∑ b, edge f a b) - (∑ a, ∑ b, edge c a b) = 2 * ∑ w, δ w := by
    simp only [← Finset.sum_sub_distrib, changeEdge, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => if a = v then δ b else 0)]
    simp [two_mul]
  have changeDegree : (∑ a, (d (f a) : ℤ)) - (∑ a, (d (c a) : ℤ)) =
      (d i : ℤ) - d (c v) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
    · rw [fv]
    · intro a _ ha
      simp [fw _ ha]
    · simp
  have row (g : Fin n → Fin t) (hg : ∀ w, w ≠ v → g w = c w) :
      (∑ w, edge g v w) = (count (g v) : ℤ) := by
    have r (w : Fin n) : edge g v w = if H.Adj v w ∧ c w = g v then (1 : ℤ) else 0 := by
      by_cases hw : w = v
      · simp [hw, edge]
      · simp [edge, hg w hw]
    simp only [r, count, H.neighborFinset_eq_filter, Finset.filter_filter,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have changeRow : (∑ w, δ w) = (count i : ℤ) - count (c v) := by
    unfold δ
    rw [Finset.sum_sub_distrib, row f fw, row c (fun _ _ => rfl), fv]
  have opt := hc f (mem_univ _)
  unfold cost at opt
  omega

theorem prove_claim_1 : claim_1 := by
  intro n t Δ H h d hs
  exact partitionG H h.le d hs

end Audit.A11125
