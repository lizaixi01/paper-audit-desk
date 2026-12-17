import Audit.A5117
import Audit.A5117s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6166

open scoped BigOperators

private def partitionFamilies (m q : ℕ) : Finset (Finset (Finset (Fin m))) :=
  Finset.univ.filter fun P =>
    P.card = q ∧
      (∀ B ∈ P, B.Nonempty) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin m, ∃ B ∈ P, i ∈ B)

theorem parts_eq_partitionFamilies (m q : ℕ) :
    Audit.A5117.parts Finset.univ q = partitionFamilies m q := by
  classical
  ext P
  rw [Audit.A5117.parts_spec]
  rw [partitionFamilies, Finset.mem_filter, and_iff_right (Finset.mem_univ P)]
  constructor
  · rintro ⟨_, hcard, hne, hunique⟩
    refine ⟨hcard, hne, ?_, ?_⟩
    · intro A hA B hB hAB
      refine Finset.disjoint_left.mpr ?_
      intro i hiA hiB
      exact hAB ((hunique i (Finset.mem_univ i)).unique ⟨hA, hiA⟩ ⟨hB, hiB⟩)
    · intro i
      obtain ⟨B, ⟨hB, hiB⟩⟩ := (hunique i (Finset.mem_univ i)).exists
      exact ⟨B, hB, hiB⟩
  · rintro ⟨hcard, hne, hdisj, hcover⟩
    refine ⟨?_, hcard, hne, ?_⟩
    · intro B hB
      exact Finset.subset_univ B
    · intro i _
      obtain ⟨B, hB, hiB⟩ := hcover i
      refine ⟨B, ⟨hB, hiB⟩, ?_⟩
      intro C hC
      rcases hC with ⟨hC, hiC⟩
      by_contra hneBC
      exact (Finset.disjoint_left.mp (hdisj B hB C hC (Ne.symm hneBC))) hiB hiC

open Finset Audit.A5117

private def withoutBlock {m : ℕ} (P : Finset (Finset (Fin m))) (B : Finset (Fin m)) :=
  P.filter (fun C => C ≠ B)

private theorem erase_filter {m : ℕ} (d : DecidableEq (Finset (Fin m)))
    (P : Finset (Finset (Fin m))) (B : Finset (Fin m)) :
    @Finset.erase _ d P B = withoutBlock P B := by
  ext C
  simp [withoutBlock, and_comm]

-- The second formulation starts at p = 2. At p = 1 the only possible block is univ.
private theorem one_block (m : ℕ) (x : Fin m → ℂ) :
    forestSum univ 0 x + zeroMark univ 1 x = (∑ i, x i) ^ m := by
  let s : Finset (Fin m) := univ
  rw [parts_zero, zeroMark]
  by_cases hs : s = ∅
  · have hm : m = 0 := by simpa [s] using congrArg Finset.card hs
    have h : parts s 1 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro P hP
      obtain ⟨hsub, hc, hn, _⟩ := parts_spec.mp hP
      obtain ⟨B, rfl⟩ := card_eq_one.mp hc
      obtain ⟨i, hi⟩ := hn B (mem_singleton_self _)
      have : i ∈ s := hsub B (mem_singleton_self _) hi
      simp [hs] at this
    rw [ite_eq_left hs, show parts (univ : Finset (Fin m)) 1 = ∅ from h, sum_empty, add_zero]
    subst m
    rw [pow_zero]
  · have h : parts s 1 = {{s}} := by
      ext P
      rw [parts_spec, mem_singleton]
      constructor
      · rintro ⟨hsub, hc, _, hu⟩
        obtain ⟨B, rfl⟩ := card_eq_one.mp hc
        have hb : B = s := by
          refine Subset.antisymm (hsub B (mem_singleton_self B)) ?_
          intro i hi
          obtain ⟨C, ⟨hC, hiC⟩, _⟩ := hu i hi
          rwa [mem_singleton.mp hC] at hiC
        rw [hb]
      · rintro rfl
        refine ⟨?_, card_singleton _, ?_, ?_⟩
        · simp
        · simpa using nonempty_iff_ne_empty.mpr hs
        · intro i hi
          exact ⟨s, ⟨mem_singleton_self _, hi⟩, fun C hc => mem_singleton.mp hc.1⟩
    rw [ite_eq_right hs, show parts (univ : Finset (Fin m)) 1 = {{s}} from h]
    simp [s]

theorem solution : Audit.A5117.claim_2 ↔ Audit.A5117s2.claim_1 := by
  constructor
  · intro h m p hp hpm x
    have e := h m p (by omega) hpm x
    simp only [forestSum, zeroMark, parts_eq_partitionFamilies, erase_filter] at e
    exact e
  · intro h m p hp hpm x
    by_cases hp2 : 2 ≤ p
    · simp only [forestSum, zeroMark, parts_eq_partitionFamilies, erase_filter]
      exact h m p hp2 hpm x
    · have : p = 1 := by omega
      subst p
      simpa using one_block m x

end Sub.S6166
