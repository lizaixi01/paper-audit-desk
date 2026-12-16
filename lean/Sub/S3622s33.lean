import Mathlib
import Audit.A3622
import Audit.A3622s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3622s33

theorem solution : Audit.A3622.claim_33 ↔ Audit.A3622s33.claim_1 := by
  unfold Audit.A3622.claim_33 Audit.A3622s33.claim_1
  constructor
  · intro h33 n G _ hn4 hirr hsub hsingle hmax
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    rcases hsingle with ⟨u, hudeg, hvdeg⟩
    have hsub1 : Audit.A3622s33.maxDeg n G - Audit.A3622s33.minDeg n G = 1 := hsub.1
    have hj1 : 1 ≤ Audit.A3622s33.maxDeg n G := by omega
    have hex : Audit.A3622.exceptional G u (Audit.A3622s33.maxDeg n G) (Audit.A3622s33.maxDeg n G - 1) := by
      refine ⟨?_, hvdeg⟩
      rw [hudeg]
      omega
    have hEq := h33 (Fin n) G (by simpa using hn4) u (Audit.A3622s33.maxDeg n G) hj1 hex
    simpa [Audit.A3622s33.factorStep] using hEq
  · intro h1 V _ _ _ G _ hn4 u j hj1 hex
    let n : ℕ := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let G' : SimpleGraph (Fin n) :=
      { Adj := fun x y => G.Adj (e.symm x) (e.symm y)
        symm := ⟨fun _ _ h => G.adj_symm h⟩
        loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
    have hdeg' : ∀ x : Fin n, G'.degree x = G.degree (e.symm x) := by
      intro x
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
      · intro y hy
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hy ⊢
        exact hy
      · intro y1 _ y2 _ h
        exact e.symm.injective h
      · intro z hz
        refine ⟨e z, ?_, e.symm_apply_apply z⟩
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hz ⊢
        simpa [G', e.symm_apply_apply] using hz
    have hu' : G'.degree (e u) = j - 1 := by
      rw [hdeg', e.symm_apply_apply]
      exact hex.1
    have hv' : ∀ y : Fin n, y ≠ e u → G'.degree y = j := by
      intro y hy
      rw [hdeg']
      apply hex.2
      intro h
      apply hy
      simpa using congrArg e h
    have hexists : ∃ y₀ : Fin n, y₀ ≠ e u := by
      by_contra hnone
      push Not at hnone
      have hcard : Fintype.card (Fin n) ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        rw [hnone a, hnone b]
      have : n ≤ 1 := by simpa using hcard
      omega
    rcases hexists with ⟨y₀, hy₀⟩
    have hmax : Audit.A3622s33.maxDeg n G' = j := by
      apply le_antisymm
      · apply Finset.sup_le
        intro v _
        by_cases hv : v = e u
        · rw [hv, hu']
          omega
        · rw [hv' v hv]
      · exact le_of_eq_of_le (hv' y₀ hy₀).symm (Finset.le_sup (f := fun v => G'.degree v) (Finset.mem_univ y₀))
    have hmin : Audit.A3622s33.minDeg n G' = j - 1 := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨e u, hu'⟩
      · apply le_csInf
        · exact ⟨j - 1, e u, hu'⟩
        · rintro d ⟨v, rfl⟩
          dsimp only
          by_cases hv : v = e u
          · rw [hv, hu']
          · rw [hv' v hv]
            omega
    have hirr : Audit.A3622s33.Irregular n G' := by
      refine ⟨e u, y₀, ?_⟩
      rw [hu', hv' y₀ hy₀]
      omega
    have hsub : Audit.A3622s33.Subregular n G' := by
      refine ⟨?_, e u, fun v w hv hw => ?_⟩
      · rw [hmax, hmin]
        omega
      · rw [hv' v hv, hv' w hw]
    have hsingle : Audit.A3622s33.SingleVertexOfMinDegree n G' := by
      refine ⟨e u, ?_, fun v hv => ?_⟩
      · rw [hu', hmin]
      · rw [hv' v hv, hmax]
    have hjle : j ≤ n - 2 := by
      have hv0 : e.symm y₀ ≠ u := by
        intro h
        apply hy₀
        simpa using congrArg e h
      have hdeg_le : G.degree (e.symm y₀) ≤ n - 1 := by
        have hsub_erase : G.neighborFinset (e.symm y₀) ⊆ Finset.univ.erase (e.symm y₀) := by
          intro z hz
          rw [Finset.mem_erase]
          rw [SimpleGraph.mem_neighborFinset] at hz
          exact ⟨hz.ne.symm, Finset.mem_univ z⟩
        have hcard := Finset.card_le_card hsub_erase
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
        exact hcard
      have hj_le1 : j ≤ n - 1 := by
        rw [← hex.2 (e.symm y₀) hv0]
        exact hdeg_le
      by_contra hj_not
      have hj_eq : j = n - 1 := by omega
      have h_all_adj : ∀ v : V, v ≠ u → G.Adj u v := by
        intro v hv
        have hv_deg : G.degree v = n - 1 := by rw [hex.2 v hv, hj_eq]
        have hsub_erase : G.neighborFinset v ⊆ Finset.univ.erase v := by
          intro z hz
          rw [Finset.mem_erase]
          rw [SimpleGraph.mem_neighborFinset] at hz
          exact ⟨hz.ne.symm, Finset.mem_univ z⟩
        have hcard_eq : (G.neighborFinset v).card = (Finset.univ.erase v).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv_deg
          rw [hv_deg, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        have heq_set : G.neighborFinset v = Finset.univ.erase v :=
          Finset.eq_of_subset_of_card_le hsub_erase (by omega)
        have hu_mem : u ∈ G.neighborFinset v := by
          rw [heq_set, Finset.mem_erase]
          exact ⟨hv.symm, Finset.mem_univ u⟩
        exact (SimpleGraph.mem_neighborFinset G v u).mp hu_mem |>.symm
      have hu_sub : Finset.univ.erase u ⊆ G.neighborFinset u := by
        intro v hv
        rw [Finset.mem_erase] at hv
        rw [SimpleGraph.mem_neighborFinset]
        exact h_all_adj v hv.1
      have hcard_u := Finset.card_le_card hu_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        SimpleGraph.card_neighborFinset_eq_degree, hex.1, hj_eq] at hcard_u
      omega
    have hmax_le : Audit.A3622s33.maxDeg n G' ≤ n - 2 := by
      rw [hmax]
      exact hjle
    have hEq := h1 n G' hn4 hirr hsub hsingle hmax_le
    rw [hmax] at hEq
    simpa [Audit.A3622s33.factorStep, n] using hEq

end Sub.S3622s33
