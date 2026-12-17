import Mathlib
import Audit.A5277
import Audit.A5277s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5832

theorem solution : Audit.A5277.claim_14 ↔ Audit.A5277s14.claim_1 := by
  constructor
  · intro h m n hm hn A b hA hb alphaCheck alphaHat hCheck hHat x hbox htot hmin
    let P : Audit.A5277.DataA :=
      ⟨m, n, hm, hn, A, b, fun i j => ⟨(hA i j).1, (hA i j).2⟩, hb⟩
    have hsol : P.sol x := ⟨hbox, htot⟩
    have hCheckEq : ∀ j, alphaCheck j = P.lower j := by
      intro j
      apply le_antisymm
      · have hmem : alphaCheck j ∈ P.lowerSet j := by
          rcases (hCheck j).2.2 with h0 | ⟨i, hi⟩
          · rw [h0]
            exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
        exact Finset.le_max' (P.lowerSet j) _ hmem
      · have hmem : P.lower j ∈ P.lowerSet j :=
          Finset.max'_mem (P.lowerSet j) (Finset.insert_nonempty _ _)
        rcases Finset.mem_insert.mp hmem with h0 | hmem2
        · rw [h0]
          exact (hCheck j).1
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem2
          exact hi ▸ (hCheck j).2.1 i
    have hHatEq : ∀ j, alphaHat j = P.upper j := by
      intro j
      apply le_antisymm
      · obtain ⟨i, hi⟩ := (hHat j).2
        rw [← hi]
        exact P.a_le_upper i j
      · obtain ⟨i, hi⟩ := P.upper_attained j
        rw [← hi]
        exact (hHat j).1 i
    have hminP : P.minSol x := ⟨hsol,
      fun y hy hle => hmin y ⟨hy.1, hy.2⟩ hle⟩
    obtain ⟨h1, h2⟩ := h P x hminP
    intro j
    constructor
    · rw [hCheckEq j]
      exact h1 j
    · rw [hHatEq j]
      exact h2 j
  · intro h P x hmin
    have hCheck : ∀ j, 0 ≤ P.lower j ∧
        (∀ i, P.b i - ∑ k ∈ Finset.univ.erase j, P.a i k ≤ P.lower j) ∧
        (P.lower j = 0 ∨ ∃ i, P.lower j = P.b i - ∑ k ∈ Finset.univ.erase j, P.a i k) := by
      intro j
      refine ⟨P.lower_nonneg j, fun i => Finset.le_max' (P.lowerSet j) _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))), ?_⟩
      have hmem : P.lower j ∈ P.lowerSet j :=
        Finset.max'_mem (P.lowerSet j) (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.mp hmem with h0 | hmem2
      · exact Or.inl h0
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem2
        exact Or.inr ⟨i, hi.symm⟩
    have hHat : ∀ j, (∀ i, P.a i j ≤ P.upper j) ∧ ∃ i, P.a i j = P.upper j := by
      intro j
      exact ⟨fun i => P.a_le_upper i j, P.upper_attained j⟩
    have hres := h P.m P.n P.hm P.hn P.a P.b
      (fun i j => ⟨(P.ha i j).1, (P.ha i j).2⟩) P.hb P.lower P.upper hCheck hHat
      x hmin.1.1 hmin.1.2
      (fun y hy hle => hmin.2 y ⟨hy.1, hy.2⟩ hle)
    exact ⟨fun j => (hres j).1, fun j => (hres j).2⟩

end Sub.S5832
