import Audit.A4985
import Audit.A4985s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8584

open Audit.A4985

private def embed (x : Fin 11) : D12 := ⟨x⟩

private theorem laws : Neutral (Set.univ : Set D12) e12 full12 ↔ Audit.A4985s22.claim_1 := by
  have mem : ∀ i, embed i ∈ (Set.univ : Set D12) := by exact fun _ => trivial
  have onto : ∀ x ∈ (Set.univ : Set D12), ∃ i, embed i = x := by
    exact fun x _ => ⟨x.id,rfl⟩
  have inj : ∀ i j, embed i = embed j → i = j := fun _ _ h => congrArg Dot.id h
  have ord : ∀ i j, Audit.A4985s22.below i j ↔ embed i ≤ embed j := by unfold Audit.A4985s22.below; decide +kernel
  have mul : ∀ i j, embed (Audit.A4985s22.tab i j) = full12 (embed i) (embed j) := fun _ _ => rfl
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

theorem solution : Audit.A4985.claim_22 ↔ Audit.A4985s22.claim_1 := by
  refine ⟨fun h => laws.mp h.2, fun h => ?_⟩
  have u := laws.mpr h
  refine ⟨?_,u⟩
  apply exactTable e12 r12 q12 small12 big12
  have cells : ∀ x y : Fin 11, (if x = 2 then y else big12 x y) =
      extendCode fig12 e12.id r12.id q12.id small12 x y := by decide +kernel
  intro x y
  rw [← cells]
  by_cases hx : x = 2
  · subst x
    simp only [↓reduceIte]
    exact congrArg Dot.id (u.unit (⟨y⟩ : D12) trivial)
  · simp [hx]

end Sub.S8584
