import Audit.A10764
import Audit.A10764s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11181

open Audit.A10764 Audit.A10764s2

private theorem index_mem (r : Profile) (i : ℕ) :
    i ∈ posIdx r ↔ i ∈ greedyDegrees r := by
  change i ∈ r.support.erase 0 ↔ 0 < i ∧ r i ≠ 0
  rw [Finset.mem_erase, Nat.pos_iff_ne_zero]
  exact and_congr Iff.rfl (r.mem_support_toFun i)

private theorem bounds_match (r : Profile) (a b : ℕ) :
    Ends r a b ↔ IsLeast (greedyDegrees r) a ∧ IsGreatest (greedyDegrees r) b := by
  constructor
  · rintro ⟨ha, hb, h⟩
    exact ⟨⟨(index_mem r a).mp ha, fun i hi => (h i ((index_mem r i).mpr hi)).1⟩,
      ⟨(index_mem r b).mp hb, fun i hi => (h i ((index_mem r i).mpr hi)).2⟩⟩
  · rintro ⟨⟨ha, lo⟩, ⟨hb, hi⟩⟩
    refine ⟨(index_mem r a).mpr ha, (index_mem r b).mpr hb, ?_⟩
    intro i h
    exact ⟨lo ((index_mem r i).mp h), hi ((index_mem r i).mp h)⟩

private theorem call_match (r s : Profile) : Printed r s ↔ greedyCall r s := by
  constructor
  · rintro ⟨a, b, he, step⟩
    exact ⟨a, b, ((bounds_match r a b).mp he).1, ((bounds_match r a b).mp he).2, step⟩
  · rintro ⟨a, b, hl, hu, step⟩
    exact ⟨a, b, (bounds_match r a b).mpr ⟨hl, hu⟩, step⟩

private theorem stop_match (r : Profile) : posIdx r = ∅ ↔ greedyDegrees r = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro i hi
    have m := (index_mem r i).mpr hi
    rw [h] at m
    exact Finset.notMem_empty i m
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have m := (index_mem r i).mp hi
    rw [h] at m
    exact m

private theorem path_to_seq {r t : Profile} (p : Relation.ReflTransGen legal r t) :
    ∃ (n : ℕ) (s : ℕ → Profile), s 0 = r ∧
      (∀ k : ℕ, k < n → greedyCall (s k) (s (k + 1)) ∧ greedyMasses (s (k + 1))) ∧
      s n = t := by
  induction p with
  | refl => exact ⟨0, fun _ => r, rfl, fun k hk => False.elim (Nat.not_lt_zero k hk), rfl⟩
  | @tail u v _ h ih =>
    obtain ⟨n, s, h0, hs, hn⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then s i else v, ?_, ?_, ?_⟩
    · exact (ite_eq_left (Nat.zero_le n)).trans h0
    · intro k hk
      have hkn := Nat.le_of_lt_succ hk
      dsimp only
      rw [ite_eq_left hkn]
      rcases Nat.eq_or_lt_of_le hkn with he | hl
      · subst k
        rw [ite_eq_right (Nat.not_succ_le_self n), hn]
        exact ⟨(call_match u v).mp h.2.1, h.2.2⟩
      · rw [ite_eq_left (Nat.succ_le_of_lt hl)]
        exact hs k hl
    · exact ite_eq_right (Nat.not_succ_le_self n)

private theorem seq_to_path (s : ℕ → Profile) (h0 : Allowed (s 0)) (n : ℕ)
    (hs : ∀ k : ℕ, k < n → greedyCall (s k) (s (k + 1)) ∧ greedyMasses (s (k + 1))) :
    Relation.ReflTransGen legal (s 0) (s n) ∧ Allowed (s n) := by
  induction n with
  | zero => exact ⟨.refl, h0⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih fun k hk => hs k (Nat.lt_succ_of_lt hk)
    obtain ⟨call, ht⟩ := hs n (Nat.lt_succ_self n)
    exact ⟨p.tail ⟨hp, (call_match _ _).mpr call, ht⟩, ht⟩

theorem solution : Audit.A10764.claim_2 ↔ Audit.A10764s2.claim_1 := by
  constructor
  · intro h _ _ r hr
    obtain ⟨decrease, t, p, stop⟩ := h r hr
    obtain ⟨n, s, h0, hs, hn⟩ := path_to_seq p
    refine ⟨fun y hy => decrease y ((call_match r y).mpr hy), n, s, h0, hs, ?_⟩
    rw [hn]
    exact (stop_match t).mp stop
  · intro h r hr
    obtain ⟨decrease, n, s, h0, hs, stop⟩ := h 1 zero_lt_one r hr
    refine ⟨fun y hy => decrease y ((call_match r y).mp hy), s n, ?_, (stop_match _).mpr stop⟩
    subst r
    exact (seq_to_path s hr n hs).1

end Sub.S11181
