import Audit.A4985
import Audit.A4985s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4985s21

-- Structural revalidation and bounded table normalization of Sub.S7600 by weizhi-shu.
open Audit.A4985

private def embed (x : Fin 6) : D12 := ⟨⟨x.val, by omega⟩⟩

private theorem laws : Neutral (Low r12) e12 base12 ↔ Audit.A4985s21.claim_1 := by
  have mem : ∀ i, embed i ∈ (Low r12) := by
    intro i; fin_cases i <;> rfl
  have onto : ∀ x ∈ (Low r12), ∃ i, embed i = x := by
    rintro ⟨x⟩ hx
    fin_cases x
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    all_goals change false = true at hx; contradiction
  have inj : ∀ i j, embed i = embed j → i = j := by
    intro i j h
    have he := congrArg (fun x : D12 => x.id.val) h
    exact Fin.ext he
  have ord : ∀ i j, Audit.A4985s21.below i j ↔ embed i ≤ embed j := by
    intro i j
    let L := (![[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5], [2, 3, 5], [3, 5], [4, 5], [5]] : Fin 6 → List (Fin 6))
    change j ∈ L i ↔ Nat.testBit ((![2047,1918,1644,1576,1584,1568,1600,1152,1280,1536,1024] : Fin 11 → ℕ) (embed i).id) j.val = true
    have hr : (((![2047,1918,1644,1576,1584,1568,1600,1152,1280,1536,1024] : Fin 11 → ℕ) (embed i).id).bitIndices.filter (fun k => k < 6)) = (L i).map Fin.val := by
      fin_cases i <;> rfl
    rw [← Nat.mem_bitIndices]
    constructor
    · intro h
      have hm : j.val ∈ (L i).map Fin.val := List.mem_map.mpr ⟨j,h,rfl⟩
      rw [← hr] at hm
      exact (List.mem_filter.mp hm).1
    · intro h
      have hm : j.val ∈ (((![2047,1918,1644,1576,1584,1568,1600,1152,1280,1536,1024] : Fin 11 → ℕ) (embed i).id).bitIndices.filter (fun k => k < 6)) := List.mem_filter.mpr ⟨h,by simpa using j.isLt⟩
      rw [hr] at hm
      obtain ⟨k,hk,hkj⟩ := List.mem_map.mp hm
      exact (Fin.ext hkj) ▸ hk
  have mul : ∀ i j, embed (Audit.A4985s21.tab i j) = base12 (embed i) (embed j) := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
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

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4985.claim_21 ↔ Audit.A4985s21.claim_1 := by
  refine ⟨fun h => laws.mp h.2, fun h => ?_⟩
  have u := laws.mpr h
  refine ⟨?_,u⟩
  unfold filled
  rintro ⟨i⟩
  fin_cases i <;> exact Iff.rfl

end Sub.S4985s21
