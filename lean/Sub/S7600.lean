import Audit.A4985
import Audit.A4985s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7600

open Audit.A4985

private def embed (x : Fin 6) : D12 := ⟨⟨x.val, by omega⟩⟩

private theorem laws : Neutral (Low r12) e12 base12 ↔ Audit.A4985s21.claim_1 := by
  have mem : ∀ i, embed i ∈ (Low r12) := by change ∀ i, embed i ≤ r12; decide +kernel
  have onto : ∀ x ∈ (Low r12), ∃ i, embed i = x := by
    change ∀ x : D12, x ≤ r12 → ∃ i, embed i = x; decide +kernel
  have inj : ∀ i j, embed i = embed j → i = j := by decide +kernel
  have ord : ∀ i j, Audit.A4985s21.below i j ↔ embed i ≤ embed j := by unfold Audit.A4985s21.below; decide +kernel
  have mul : ∀ i j, embed (Audit.A4985s21.tab i j) = base12 (embed i) (embed j) := by decide +kernel
  have unit : embed 2 = e12 := rfl
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro i j
      apply inj
      rw [mul,mul]
      exact h.comm _ (mem i) _ (mem j)
    · intro i j k
      apply inj
      simp only [mul]
      exact h.assoc _ (mem i) _ (mem j) _ (mem k)
    · intro i j k hij
      rw [ord] at hij
      rw [ord,ord,mul,mul,mul,mul]
      exact ⟨h.toRegular.incL (mem i) (mem j) (mem k) hij, h.inc _ (mem k) _ (mem i) _ (mem j) hij⟩
    · intro i
      constructor <;> apply inj <;> rw [mul,unit]
      · exact h.unit _ (mem i)
      · exact h.right (mem i)
  · rintro ⟨hc,ha,hi,he⟩
    refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,unit ▸ mem 2,?_⟩
    · intro x hx y hy
      obtain ⟨i,rfl⟩ := onto x hx
      obtain ⟨j,rfl⟩ := onto y hy
      rw [← mul]
      exact mem _
    · intro x hx y hy
      obtain ⟨i,rfl⟩ := onto x hx
      obtain ⟨j,rfl⟩ := onto y hy
      rw [← mul,← mul,hc i j]
    · intro x hx y hy z hz
      obtain ⟨i,rfl⟩ := onto x hx
      obtain ⟨j,rfl⟩ := onto y hy
      obtain ⟨k,rfl⟩ := onto z hz
      simp only [← mul,ha i j k]
    · intro x hx y hy z hz h
      obtain ⟨i,rfl⟩ := onto x hx
      obtain ⟨j,rfl⟩ := onto y hy
      obtain ⟨k,rfl⟩ := onto z hz
      rw [← mul,← mul,← ord]
      exact (hi j k i ((ord j k).mpr h)).2
    · intro x hx
      obtain ⟨i,rfl⟩ := onto x hx
      rw [← unit,← mul,(he i).1]

theorem solution : Audit.A4985.claim_21 ↔ Audit.A4985s21.claim_1 := by
  refine ⟨fun h => laws.mp h.2, fun h => ?_⟩
  have u := laws.mpr h
  refine ⟨?_,u⟩
  unfold filled; decide +kernel

end Sub.S7600
