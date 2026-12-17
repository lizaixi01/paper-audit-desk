import Mathlib
import Audit.A3835
import Audit.A3835s52

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3835s52

open SimpleGraph

private theorem count_agrees {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Audit.A3835.cn G x y = Audit.A3835s52.commonCount G x y := by
  unfold Audit.A3835.cn Audit.A3835s52.commonCount Set.ncard
  exact (Nat.card_eq_fintype_card).symm

private theorem pair_agrees {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (lAdj lNonadj : ℕ) :
    (∀ x y : V, x ≠ y → Audit.A3835.cn G x y = if G.Adj x y then lAdj else lNonadj) ↔
      Audit.A3835s52.pairCounts G lAdj lNonadj := by
  unfold Audit.A3835s52.pairCounts
  constructor
  · intro h x y hxy
    have hxyCount := h x y hxy
    rw [count_agrees] at hxyCount
    exact ⟨fun ha => hxyCount.trans (if_pos ha), fun ha => hxyCount.trans (if_neg ha)⟩
  · intro h x y hxy
    rw [count_agrees]
    by_cases ha : G.Adj x y
    · rw [if_pos ha]
      exact (h x y hxy).1 ha
    · rw [if_neg ha]
      exact (h x y hxy).2 ha

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3835.claim_52 ↔ Audit.A3835s52.claim_1 := by
  unfold Audit.A3835.claim_52 Audit.A3835s52.claim_1 Audit.A3835.coeffA Audit.A3835.coeffB
  constructor
  · intro first V _ _ _ G _ d lAdj lNonadj hp hconn hreg hcount
    have hstrong : G.IsSRGWith (Fintype.card V) d lAdj lNonadj := by
      refine ⟨rfl,hreg,?_,?_⟩
      · intro x y h
        have hc := (hcount x y h.ne).1 h
        rw [← count_agrees] at hc
        exact hc
      · intro x y hxy h
        have hc := (hcount x y hxy).2 h
        rw [← count_agrees] at hc
        exact hc
    obtain ⟨hineq,hpair⟩ := first V G d lAdj lNonadj hp hconn hstrong
    rw [hstrong.regular.maxDegree_eq] at hineq
    exact ⟨hineq,(pair_agrees G lAdj lNonadj).mp hpair⟩
  · intro second V _ _ _ G _ d lAdj lNonadj hp hconn hstrong
    have hcount : Audit.A3835s52.pairCounts G lAdj lNonadj := by
      intro x y hxy
      rw [← count_agrees]
      exact ⟨hstrong.of_adj x y,hstrong.of_not_adj hxy⟩
    obtain ⟨hineq,hpair⟩ := second V G d lAdj lNonadj hp hconn hstrong.regular hcount
    rw [hstrong.regular.maxDegree_eq]
    exact ⟨hineq,(pair_agrees G lAdj lNonadj).mpr hpair⟩

end Sub.S3835s52
