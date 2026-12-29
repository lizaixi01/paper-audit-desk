import Mathlib
import Audit.A10219
import Audit.A10219s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s32

open Audit.A10219 Audit.A10219s32
variable {n : ℕ}

private theorem pivot32 (hn : 0 < n) :
    cornerMatrix n hn (firstIndex n hn) (lastIndex n hn) = 1 ∧
    ∀ i j, i ≠ firstIndex n hn ∨ j ≠ lastIndex n hn → cornerMatrix n hn i j = 0 := by
  refine ⟨by simp [cornerMatrix,canonicalBasisVector],?_⟩
  rintro i j (hi|hj)
  · simp [cornerMatrix,canonicalBasisVector,hi]
  · simp [cornerMatrix,canonicalBasisVector,hj]

private theorem ratio32 (hn : 0 < n) (m : ℕ) (i j : Fin n)
    (hit : cornerMatrix n hn (firstIndex n hn) (lastIndex n hn) = 1)
    (miss : ∀ i j, i ≠ firstIndex n hn ∨ j ≠ lastIndex n hn → cornerMatrix n hn i j = 0) :
    subsetPr n n m (fun S => agrees S (unitEntry i j) 0) = (uniformZeroProbability n m : ℝ) := by
  classical
  let f := Equiv.swap i (firstIndex n hn)
  let g := Equiv.swap j (lastIndex n hn)
  have e (a b : Fin n) : unitEntry i j a b = cornerMatrix n hn (f a) (g b) := by
    have fi : f i = firstIndex n hn := Equiv.swap_apply_left _ _
    have gj : g j = lastIndex n hn := Equiv.swap_apply_left _ _
    by_cases h : a = i ∧ b = j
    · rcases h with ⟨rfl,rfl⟩
      simp [unitEntry,fi,gj,hit]
    · have z : f a ≠ firstIndex n hn ∨ g b ≠ lastIndex n hn := by
        rw [← fi,← gj,ne_eq,ne_eq,f.injective.eq_iff,g.injective.eq_iff]
        tauto
      simp [unitEntry,h,miss _ _ z]
  have eq (S : Edges n n) : agrees S (unitEntry i j) 0 ↔ (i,j) ∉ S := by
    constructor
    · intro he hi
      have q := he i j hi
      simp [unitEntry] at q
    · intro h a b hab
      rw [e]
      apply miss
      by_contra! he
      have ea := f.injective (he.1.trans (Equiv.swap_apply_left i (firstIndex n hn)).symm)
      have eb := g.injective (he.2.trans (Equiv.swap_apply_left j (lastIndex n hn)).symm)
      exact h (by rwa [ea,eb] at hab)
  have fil :
      ((Finset.univ : Finset (Fin n × Fin n)).powersetCard m).filter
        (fun S => agrees S (unitEntry i j) 0) = (Finset.univ.erase (i,j)).powersetCard m := by
    ext S
    simp only [Finset.mem_filter,Finset.mem_powersetCard,eq,Finset.subset_erase]
    tauto
  unfold subsetPr
  rw [fil,Finset.card_powersetCard,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [uniformZeroProbability,zeroOnlySampleSets,totalSampleSets,numberOfEntries,sq]

private theorem gen32 (N m : ℕ) (hn : 0 < N) (hm : m ≤ N) :
    (((N-1).choose m : ℕ) : ℝ) / (N.choose m : ℝ) = 1 - (m:ℝ)/N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hc : 0 < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have e := Nat.choose_mul_succ_eq (N-1) m
  rw [Nat.sub_add_cancel hn] at e
  have a := congrArg (fun x : ℕ => (x:ℝ)) e
  simp only [Nat.cast_mul,Nat.cast_sub hm] at a
  field_simp
  nlinarith

theorem solution : Audit.A10219.claim_32 ↔ Audit.A10219s32.claim_1 := by
  constructor
  · intro h n hn
    obtain ⟨hit,miss⟩ := pivot32 hn
    refine ⟨hit,miss,?_⟩
    intro m hs
    rw [numberOfEntries,sq] at hs
    have hm : m ≤ n*n := by omega
    let i := firstIndex n hn
    let j := lastIndex n hn
    have a := (h n m i j hm).2 hs
    rw [ratio32 hn m i j hit miss] at a
    apply Rat.cast_injective (α := ℝ)
    simpa using a
  · intro h n m i j hm
    have hn := Fin.pos i
    obtain ⟨hit,miss,tenth⟩ := h n hn
    dsimp only
    rw [ratio32 hn m i j hit miss]
    constructor
    · simpa [uniformZeroProbability,zeroOnlySampleSets,totalSampleSets,numberOfEntries,
        sq,Nat.cast_mul] using gen32 (n*n) m (Nat.mul_pos hn hn) hm
    · intro hs
      have z := tenth m (by simpa [numberOfEntries,sq] using hs)
      rw [z];norm_num

end Sub.S10219s32
