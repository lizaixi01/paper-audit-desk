import Mathlib
import Audit.A3649
import Audit.A3649s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3649s25

open Finset SimpleGraph

universe u

variable {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem distinct (h : G.maxDegree = G.minDegree + 1) :
    G.minDegree ≠ G.maxDegree :=
  fun e => (Nat.ne_of_lt (Nat.lt_succ_self _)) (e.trans h)

private theorem degree_cases (h : G.maxDegree = G.minDegree + 1) (v : V) :
    G.degree v = G.minDegree ∨ G.degree v = G.maxDegree := by
  rcases lt_or_eq_of_le (G.minDegree_le_degree v) with he | he
  · exact Or.inr (Nat.le_antisymm (G.degree_le_maxDegree v) (h.le.trans (Nat.succ_le_of_lt he)))
  · exact Or.inl he.symm

variable {W : Type} [Fintype W] [Nonempty W] [DecidableEq W]
  (H : SimpleGraph W) [DecidableRel H.Adj]

private theorem high_membership (v : W) :
    v ∈ Audit.A3649.high H ↔ H.degree v = H.maxDegree := by
  unfold Audit.A3649.high
  rw [Finset.mem_filter, and_iff_right (mem_univ _)]

private theorem low_membership (h : H.maxDegree = H.minDegree + 1) (v : W) :
    v ∈ univ \ Audit.A3649.high H ↔ H.degree v = H.minDegree := by
  rw [Finset.mem_sdiff, and_iff_right (mem_univ _), high_membership]
  exact ⟨fun hv => (degree_cases H h v).resolve_right hv,
    fun hl hm => distinct H h (hl.symm.trans hm)⟩

private theorem unique_degrees (h : H.maxDegree = H.minDegree + 1) :
    ((Audit.A3649.high H).card = 1 ∨ Fintype.card W - (Audit.A3649.high H).card = 1) ↔
      ((∃! v, H.degree v = H.maxDegree) ∨ (∃! v, H.degree v = H.minDegree)) := by
  rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ (Audit.A3649.high H)),
    Finset.card_eq_one_iff_existsUnique, Finset.card_eq_one_iff_existsUnique]
  exact or_congr (existsUnique_congr (high_membership H)) (existsUnique_congr (low_membership H h))



set_option maxHeartbeats 100000 in
theorem solution : Audit.A3649.claim_25 ↔ Audit.A3649s25.claim_1 := by
  unfold Audit.A3649.claim_25 Audit.A3649s25.claim_1
  constructor
  · intro first V _ _ _ G _ hn hgap huniq
    have hshape : Audit.A3649.subregular G := ⟨hgap,(unique_degrees G hgap).mpr huniq.symm⟩
    obtain ⟨hd,hm⟩ := first V G hn hshape
    exact ⟨hd, ((div_lt_iff₀ zero_lt_two).mp hm).trans_eq (mul_comm _ _)⟩
  · intro second V _ _ _ G _ hn ⟨hgap,hcard⟩
    change G.maxDegree = G.minDegree + 1 at hgap
    obtain ⟨hd,hm⟩ := second V G hn hgap ((unique_degrees G hgap).mp hcard).symm
    rw [mul_comm] at hm
    exact ⟨hd,(div_lt_iff₀ zero_lt_two).mpr hm⟩

end Sub.S3649s25
