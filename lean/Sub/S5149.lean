import Audit.A4421
import Audit.A4421s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5149

open Audit.A4421s2
open Audit.A4421
open scoped Classical

theorem edgePair {X : Type} [DecidableEq X] (e : Finset (Finset X)) (h : e.card = 2) :
    (∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t) ↔ (e : Set (Finset X)).Pairwise Disjoint := by
  obtain ⟨s,t,d,rfl⟩ := Finset.card_eq_two.mp h
  constructor
  · rintro ⟨a,ha,b,hb,n,k⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    have g : Disjoint s t := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (n rfl).elim
      · exact k
      · exact k.symm
      · exact (n rfl).elim
    intro a ha b hb n
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (n rfl).elim
    · exact g
    · exact g.symm
    · exact (n rfl).elim
  intro k
  exact ⟨s,by simp,t,by simp,d,k (by simp) (by simp) d⟩

theorem edgeEq {n : ℕ} (A : Fam n) :
    ((A.powersetCard 2).filter (fun e => ∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t)) =
      edges A := Finset.filter_congr fun e he => edgePair e (Finset.mem_powersetCard.mp he).2

theorem solution : Audit.A4421.claim_2 ↔ Audit.A4421s2.claim_1 := by
  constructor
  · intro h n r _ _ A a
    have k := h n r A a
    rw [edgeEq] at k
    exact k
  intro h n r A a
  rw [edgeEq]
  by_cases g : 1 ≤ r ∧ r ≤ n
  · exact h n r g.1 g.2 A a
  have k : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    have x := (Finset.mem_powersetCard.mp (a hs)).2
    have y := (Finset.mem_powersetCard.mp (a ht)).2
    have l : s.card ≤ n := by simpa using Finset.card_le_univ s
    have z : r = 0 := by omega
    rw [Finset.card_eq_zero.mp (x.trans z),Finset.card_eq_zero.mp (y.trans z)]
  rw [Nat.choose_eq_zero_of_lt (show A.card < 2 by omega)]
  exact Nat.zero_le _

end Sub.S5149
