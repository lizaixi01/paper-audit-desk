import Mathlib
import Audit.A3006
import Audit.A3006s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s16

open Audit.A3006 Audit.A3006s16

private theorem parts (n : ℕ) :
    boolAdjEdgeCount (turanBipartiteGraph n) = (n - n / 2) * (n / 2) := by
  let L := Finset.univ.filter fun i : Fin n => i.val < (n + 1) / 2
  have sz : L.card = (n + 1) / 2 := by
    unfold L
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have ident :
      Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1.val < p.2.val ∧ turanBipartiteGraph n p.1 p.2 = true) =
        L ×ˢ Lᶜ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_product, Finset.mem_compl, L, Finset.mem_filter, Finset.mem_univ,
      true_and, turanBipartiteGraph, inFirstPart, bne_iff_ne]
    by_cases a : i.val < (n+1)/2 <;> by_cases b : j.val < (n+1)/2 <;>
      simp [a,b] <;> omega
  unfold boolAdjEdgeCount
  rw [ident, Finset.card_product, Finset.card_compl, Fintype.card_fin, sz]
  congr 1 <;> omega

private theorem parity (n k : ℕ) :
    IsCycleFree (turanBipartiteGraph n) (2*k+1) := by
  rintro ⟨hm, f, _, adj⟩
  let idx (i : ℕ) : Fin (2*k+1) := ⟨i % (2*k+1), Nat.mod_lt i hm⟩
  let color (i : ℕ) := inFirstPart n (f (idx i))
  have step (i : ℕ) : color i ≠ color (i+1) := by
    have e : cyclicNext (2*k+1) hm (idx i) = idx (i+1) := by
      apply Fin.ext
      exact Nat.mod_add_mod _ _ _
    have a := adj (idx i)
    rw [e] at a
    exact bne_iff_ne.mp a
  have twice (j : ℕ) : color (2*j) = color 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ]
      have h₁ := step (2*j)
      have h₂ := step (2*j+1)
      rw [← ih]
      revert h₁ h₂
      cases color (2*j) <;> cases color (2*j+1) <;> cases color (2*j+2) <;> decide
  have last : idx (2*k+1) = idx 0 := by
    apply Fin.ext
    simp [idx]
  apply step (2*k)
  rw [twice]
  unfold color
  rw [last]

theorem solution : Audit.A3006.claim_16 ↔ Audit.A3006s16.claim_1 := by
  constructor
  · intro h
    have count (n : ℕ) : boolAdjEdgeCount (turanBipartiteGraph n) = n ^ 2 / 4 := by
      rw [parts, h n, fl4, pow_two]
    refine ⟨count, fun n k _ => ⟨parity n k, ?_⟩⟩
    have st : IsSimpleBoolAdj (turanBipartiteGraph n) := by
      constructor
      · intro i
        simp [turanBipartiteGraph]
      · intro i j
        unfold turanBipartiteGraph
        cases inFirstPart n i <;> cases inFirstPart n j <;> rfl
    have mem : n ^ 2 / 4 ∈ Finset.range (n*n+1) := by
      rw [Finset.mem_range, pow_two]
      exact Nat.lt_succ_of_le (Nat.div_le_self _ _)
    unfold extremalNumber
    dsimp only
    apply Finset.le_sup_of_le mem
    rw [if_pos ⟨turanBipartiteGraph n, st, parity n k, count n⟩]
  · intro h n
    rw [← parts, h.1 n, pow_two, fl4]

end Sub.S3006s16
