import Mathlib
import Audit.A5277
import Audit.A5277s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5834

theorem solution : Audit.A5277.claim_15 ↔ Audit.A5277s15.claim_1 := by
  constructor
  · intro h m n hm hn A b hA hb alphaCheck hCheck hbox htot
    let P : Audit.A5277.DataA :=
      ⟨m, n, hm, hn, A, b, fun i j => ⟨(hA i j).1, (hA i j).2⟩, hb⟩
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
    have hfun : alphaCheck = P.lower := funext hCheckEq
    subst hfun
    obtain ⟨hmin, hunique⟩ := h P ⟨hbox, htot⟩
    exact ⟨⟨hbox, htot, fun y hy hle => hmin.2 y ⟨hy.1, hy.2⟩ hle⟩,
      fun y hy => hunique y ⟨⟨hy.1, hy.2.1⟩, fun z hz hle =>
        hy.2.2 z ⟨hz.1, hz.2⟩ hle⟩⟩
  · intro h P hsol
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
    obtain ⟨hmin, hunique⟩ := h P.m P.n P.hm P.hn P.a P.b
      (fun i j => ⟨(P.ha i j).1, (P.ha i j).2⟩) P.hb P.lower hCheck hsol.1 hsol.2
    refine ⟨⟨⟨hmin.1, hmin.2.1⟩, fun y hy hle =>
      hmin.2.2 y ⟨hy.1, hy.2⟩ hle⟩, fun x hx =>
      hunique x ⟨hx.1.1, hx.1.2, fun y hy hle =>
        hx.2 y ⟨hy.1, hy.2⟩ hle⟩⟩

end Sub.S5834
