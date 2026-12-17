import Mathlib
import Audit.A5277
import Audit.A5277s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5920

open scoped Classical

theorem solution : Audit.A5277.claim_12 ↔ Audit.A5277s12.claim_1 := by
  unfold Audit.A5277.claim_12 Audit.A5277s12.claim_1
  constructor
  · intro h m n hm hn A b hA hb h0 x
    let P : Audit.A5277.DataA :=
      { m := m, n := n, hm := hm, hn := hn, a := A, b := b, ha := hA, hb := hb }
    have h0P : ∃ y, P.sol y := by
      obtain ⟨x0, hx0b, hx0s⟩ := h0
      exact ⟨x0, hx0b, hx0s⟩
    constructor
    · intro hx
      have hxP : P.sol x := ⟨hx.1, hx.2⟩
      have hmem : x ∈ ⋃ l ∈ {l : Audit.A5277.Vec P | P.minSol l},
          ⋃ u ∈ {u : Audit.A5277.Vec P | P.maxSol u}, Set.Icc l u := by
        rw [← h P h0P]
        exact hxP
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_ofPred_eq, exists_prop] at hmem
      obtain ⟨l, hl, u, hu, hlx, hxu⟩ := hmem
      refine ⟨l, u, hl.1.1, hl.1.2, ?_, hu.1.1, hu.1.2, ?_, fun j => ⟨hlx j, hxu j⟩⟩
      · intro y hyb hys
        exact hl.2 y hyb hys
      · intro y hyb hys
        exact hu.2 y hyb hys
    · rintro ⟨xMin, xMax, hbm, hsm, hmin, hbM, hsM, hmax, hle⟩
      have hmem : x ∈ ⋃ l ∈ {l : Audit.A5277.Vec P | P.minSol l},
          ⋃ u ∈ {u : Audit.A5277.Vec P | P.maxSol u}, Set.Icc l u := by
        simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_ofPred_eq, exists_prop]
        refine ⟨xMin, ⟨⟨hbm, hsm⟩, ?_⟩, xMax, ⟨⟨hbM, hsM⟩, ?_⟩, ?_⟩
        · intro y hy hys
          exact hmin y hy hys
        · intro y hy hyge
          exact hmax y hy hyge
        · exact ⟨fun j => (hle j).1, fun j => (hle j).2⟩
      rw [← h P h0P] at hmem
      exact hmem
  · intro h P h0P
    apply Set.ext
    intro x
    constructor
    · intro hxP
      have hx := h P.m P.n P.hm P.hn P.a P.b P.ha P.hb h0P x
      obtain ⟨xMin, xMax, hbm, hsm, hmin, hbM, hsM, hmax, hle⟩ := hx.mp ⟨hxP.1, hxP.2⟩
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_ofPred_eq, exists_prop]
      refine ⟨xMin, ⟨⟨hbm, hsm⟩, ?_⟩, xMax, ⟨⟨hbM, hsM⟩, ?_⟩, ?_⟩
      · intro y hy hys
        exact hmin y hy hys
      · intro y hy hyge
        exact hmax y hy hyge
      · exact ⟨fun j => (hle j).1, fun j => (hle j).2⟩
    · intro hmem
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_ofPred_eq, exists_prop] at hmem
      obtain ⟨xMin, hmin, xMax, hmax, hle⟩ := hmem
      have hx := h P.m P.n P.hm P.hn P.a P.b P.ha P.hb h0P x
      exact hx.mpr ⟨xMin, xMax, hmin.1.1, hmin.1.2, hmin.2, hmax.1.1, hmax.1.2, hmax.2, fun j => ⟨hle.1 j, hle.2 j⟩⟩

end Sub.S5920
