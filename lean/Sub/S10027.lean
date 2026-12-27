import Audit.A9816
import Audit.A9816s1
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10027

open Audit.A9816 Audit.A9816s1
open scoped Classical

theorem entry_cast {n : ℕ} (s : Samples n) (i j : Fin n) :
    adjT s i j = (entry s i j : ℝ) := by
  rw [adjT, adjacency, SimpleGraph.adjMatrix_apply]
  change (if linked s i j then (1 : ℝ) else 0) = _
  by_cases h : i < j
  · simp [linked, entry, h, apply_ite]
  · by_cases g : j < i
    · simp [linked, entry, h, g, apply_ite]
    · simp [linked, entry, h, g]

theorem mean_cast {n : ℕ} (X : Samples n → ℚ) :
    tossMean (n := n) (fun w => (X w : ℝ)) = (mean X : ℝ) := by
  unfold tossMean mean
  push_cast
  rfl

theorem cyl_cast {n : ℕ} (S : Finset (Up n)) (b : Samples n) :
    tossMean (n := n) (fun w => if ∀ e ∈ S,
      adjT w e.val.1 e.val.2 = (if b e then 1 else 0) then 1 else 0) =
    ((mean (n := n) (fun s => if ∀ e ∈ S,
      entry s e.val.1 e.val.2 = (if b e then 1 else 0) then 1 else 0) : ℚ) : ℝ) := by
  rw [← mean_cast]
  apply congrArg (tossMean (n := n))
  funext w
  have he : ∀ e : Up n, adjT w e.val.1 e.val.2 = (if b e then 1 else 0) ↔
      entry w e.val.1 e.val.2 = (if b e then 1 else 0) := by
    intro e
    rw [entry_cast]
    rw [← Rat.cast_inj (α := ℝ) (p := entry w e.val.1 e.val.2) (q := (if b e then 1 else 0))]
    cases hb : b e <;> simp
  simp only [he]
  split <;> simp_all

theorem graph_transfer (n : ℕ) :
    ((∀ w : Toss n, (adjT w).IsSymm ∧ ∀ i, adjT w i i = 0) ∧ fairCylinder n) ↔
      randomGraph n := by
  constructor
  · rintro ⟨hs,hc⟩
    constructor
    · intro s i j
      have hj : adjT s i j = adjT s j i := (congrFun (congrFun (hs s).1 j) i)
      have hi := (hs s).2 i
      rw [entry_cast] at hi
      rw [entry_cast, entry_cast] at hj
      exact ⟨by exact_mod_cast hi, by exact_mod_cast hj⟩
    · intro S b
      have h := hc S b
      rw [cyl_cast] at h
      apply Rat.cast_injective (α := ℝ)
      rw [h]
      push_cast
      rfl
  · rintro ⟨hs,hc⟩
    constructor
    · intro s
      constructor
      · ext i j
        rw [Matrix.transpose_apply, entry_cast, entry_cast, (hs s j i).2]
      · intro i
        rw [entry_cast, (hs s i i).1]
        simp
    · intro S b
      rw [cyl_cast, hc S b]
      push_cast
      rfl

theorem empty_graph : randomGraph 0 := by
  constructor
  · intro s i
    exact Fin.elim0 i
  · intro S b
    have z : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e _ => Fin.elim0 e.val.1)
    have : IsEmpty (Upper 0) := ⟨fun e => Fin.elim0 e.val.1⟩
    rw [z]
    simp [mean]

theorem solution : Audit.A9816.claim_1 ↔ Audit.A9816s1.claim_1 := by
  constructor
  · intro h n _
    exact (graph_transfer n).mp (h n)
  · intro h n
    apply (graph_transfer n).mpr
    cases n with
    | zero => exact empty_graph
    | succ k => exact h _ (Nat.succ_pos k)

end Sub.S10027
