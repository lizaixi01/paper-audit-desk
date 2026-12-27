import Audit.A9816
import Audit.A9816s2
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10026

open Audit.A9816 Audit.A9816s2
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

theorem moment_transfer {n : ℕ} (i j : Fin n) :
    (let X : Toss n → ℝ := fun s => adjT s i j
     tossMean X = 1/2 ∧ varianceT (fun s => X s ^ 2) = 1/4 ∧
       ∀ k : ℕ, 1 ≤ k → tossMean (fun s => X s ^ (2*k)) = 1 / (4 : ℝ) ^ k) ↔
    (let Y : Samples n → ℚ := fun s => entry s i j
     mean Y = 1/2 ∧ variance (fun s => Y s ^ 2) = 1/4 ∧
       ∀ k : ℕ, 1 ≤ k → mean (fun s => Y s ^ (2*k)) = 1 / (4 : ℚ) ^ k) := by
  let Y : Samples n → ℚ := fun s => entry s i j
  have ev := mean_cast Y
  have powEv : ∀ m : ℕ, tossMean (n := n) (fun s => (Y s : ℝ)^m) =
      (mean (n := n) (fun s => (Y s)^m) : ℝ) := by
    intro m
    simpa only [Rat.cast_pow] using mean_cast (n := n) (fun s => Y s ^ m)
  have var : varianceT (n := n) (fun s => (Y s : ℝ)^2) =
      (variance (n := n) (fun s => (Y s)^2) : ℝ) := by
    unfold varianceT variance
    dsimp only
    rw [powEv, ← mean_cast (n := n) (fun s => (Y s ^ 2 - mean (n := n) (fun t => Y t ^ 2)) ^ 2)]
    push_cast
    rfl
  dsimp only
  simp only [entry_cast]
  change (tossMean (n := n) (fun s => (Y s : ℝ)) = 1/2 ∧
    varianceT (n := n) (fun s => (Y s : ℝ)^2) = 1/4 ∧
    ∀ k : ℕ, 1 ≤ k → tossMean (n := n) (fun s => (Y s : ℝ)^(2*k)) = 1/(4:ℝ)^k) ↔ _
  rw [ev,var]
  refine and_congr ?_ (and_congr ?_ (forall_congr' (fun k => imp_congr_right (fun _ => ?_))))
  · rw [← Rat.cast_inj (α := ℝ) (q := 1/2)]
    push_cast
    rfl
  · rw [← Rat.cast_inj (α := ℝ) (q := 1/4)]
    push_cast
    rfl
  · rw [powEv, ← Rat.cast_inj (α := ℝ) (q := 1/(4:ℚ)^k)]
    push_cast
    rfl

theorem solution : Audit.A9816.claim_2 ↔ Audit.A9816s2.claim_1 := by
  constructor
  · intro h n _
    exact ⟨(graph_transfer n).mp ⟨(h n).1,(h n).2.1⟩,
      fun i j hij => (moment_transfer i j).mp ((h n).2.2 i j hij)⟩
  · intro h n
    cases n with
    | zero =>
      have eg := (graph_transfer 0).mpr empty_graph
      exact ⟨eg.1,eg.2,fun i => Fin.elim0 i⟩
    | succ m =>
      have hg := h (m+1) (Nat.succ_pos _)
      have eg := (graph_transfer _).mpr hg.1
      exact ⟨eg.1,eg.2,fun i j hij => (moment_transfer i j).mpr (hg.2 i j hij)⟩

end Sub.S10026
