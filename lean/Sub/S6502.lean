import Audit.A4299
import Audit.A4299s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6502

open scoped Classical

private lemma turanGraph_eq (n r : ℕ) :
    Audit.A4299s1.turanGraph n r = SimpleGraph.turanGraph n r := by
  ext u v
  simp [Audit.A4299s1.turanGraph, SimpleGraph.turanGraph_adj]

private lemma cliqueCount_eq_kc {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) :
    Audit.A4299s1.cliqueCount G s = Audit.A4299.kc G s := by
  unfold Audit.A4299s1.cliqueCount Audit.A4299.kc
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
    Set.Pairwise, Finset.mem_coe, and_comm]

private lemma hasCliqueNumber_iff {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) :
    Audit.A4299s1.HasCliqueNumber G r ↔ G.cliqueNum = r := by
  constructor
  · rintro ⟨⟨S, hScard, hSclq⟩, hNo⟩
    have hclqS : G.IsClique (S : Set (Fin n)) := fun u hu v hv huv => hSclq u hu v hv huv
    have hle : r ≤ G.cliqueNum := by
      have h1 := hclqS.card_le_cliqueNum (t := S)
      omega
    have hge : G.cliqueNum ≤ r := by
      by_contra hgt
      have hsucc : r + 1 ≤ G.cliqueNum := by omega
      obtain ⟨T, hT⟩ := G.exists_isNClique_cliqueNum
      have hTcard : r + 1 ≤ T.card := by rw [hT.card_eq]; exact hsucc
      obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hTcard
      have hT'clq : ∀ u ∈ T', ∀ v ∈ T', u ≠ v → G.Adj u v :=
        fun u hu v hv huv => hT.isClique (hT'sub hu) (hT'sub hv) huv
      exact hNo T' hT'card hT'clq
    omega
  · intro hEq
    subst hEq
    constructor
    · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
      exact ⟨S, hS.card_eq, fun u hu v hv huv => hS.isClique hu hv huv⟩
    · intro S hScard hSclq
      have hclqS : G.IsClique (S : Set (Fin n)) := fun u hu v hv huv => hSclq u hu v hv huv
      have hle := hclqS.card_le_cliqueNum (t := S)
      omega

private lemma kc_iso {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {H₁ : SimpleGraph W₁} [DecidableRel H₁.Adj] {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (e : H₁ ≃g H₂) (s : ℕ) :
    Audit.A4299.kc H₁ s = Audit.A4299.kc H₂ s := by
  unfold Audit.A4299.kc
  refine Finset.card_bij (fun S _ => S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hS ⊢
    refine ⟨?_, by rw [Finset.card_map, hS.2]⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact e.map_rel_iff.mpr (hS.1 hu hv (fun huv => hxy (congrArg e huv)))
  · intro S₁ _ S₂ _ hEq
    ext x
    have hmem := Finset.ext_iff.mp hEq (e x)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hmem
    constructor
    · intro hx
      obtain ⟨y, hy, hyEq⟩ := hmem.mp ⟨x, hx, rfl⟩
      exact e.injective hyEq ▸ hy
    · intro hx
      obtain ⟨y, hy, hyEq⟩ := hmem.mpr ⟨x, hx, rfl⟩
      exact e.injective hyEq ▸ hy
  · intro T hT
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
      refine ⟨?_, by rw [Finset.card_map, hT.2]⟩
      intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      exact e.symm.map_rel_iff.mpr (hT.1 hx hy (fun hxy => huv (congrArg e.symm hxy)))
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hx
        exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩

private lemma cliqueNum_iso {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    H₁.cliqueNum = H₂.cliqueNum := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := H₁.exists_isNClique_cliqueNum
    have hclq : H₂.IsClique ((S.map e.toEquiv.toEmbedding : Finset W₂) : Set W₂) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact e.map_rel_iff.mpr (hS.isClique hu hv (fun huv => hxy (congrArg e huv)))
    have hle := hclq.card_le_cliqueNum (t := S.map e.toEquiv.toEmbedding)
    rw [Finset.card_map, hS.card_eq] at hle
    exact hle
  · obtain ⟨T, hT⟩ := H₂.exists_isNClique_cliqueNum
    have hclq : H₁.IsClique ((T.map e.symm.toEquiv.toEmbedding : Finset W₁) : Set W₁) := by
      intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      exact e.symm.map_rel_iff.mpr (hT.isClique hx hy (fun hxy => huv (congrArg e.symm hxy)))
    have hle := hclq.card_le_cliqueNum (t := T.map e.symm.toEquiv.toEmbedding)
    rw [Finset.card_map, hT.card_eq] at hle
    exact hle

private def turanGraph_card_iso (n r : ℕ) :
    SimpleGraph.turanGraph (Fintype.card (Fin n)) r ≃g SimpleGraph.turanGraph n r :=
  { toEquiv := (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
    map_rel_iff' := by
      intro a b
      simp [SimpleGraph.turanGraph_adj] }

theorem solution : Audit.A4299.claim_1 ↔ Audit.A4299s1.claim_1 := by
  constructor
  · intro h n r _ G hClq hNe s hs hsr
    have hClq' : G.cliqueNum = r := (hasCliqueNumber_iff G r).mp hClq
    have hNe' : ¬ Nonempty (G ≃g SimpleGraph.turanGraph (Fintype.card (Fin n)) r) := by
      rintro ⟨f⟩
      apply hNe
      rw [turanGraph_eq]
      exact ⟨f.trans (turanGraph_card_iso n r)⟩
    have hlt := h (Fin n) G r hClq' hNe' s hs hsr
    rw [kc_iso (turanGraph_card_iso n r) s] at hlt
    rw [cliqueCount_eq_kc, cliqueCount_eq_kc, turanGraph_eq]
    convert hlt using 1 <;> congr 1
  · intro h W _ _ H _ r hClq hNe s hs hsr
    let n : ℕ := Fintype.card W
    let e : W ≃ Fin n := Fintype.equivFin W
    let G : SimpleGraph (Fin n) := SimpleGraph.comap e.symm H
    have hIso : H ≃g G :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp [G] }
    have hClqG : Audit.A4299s1.HasCliqueNumber G r :=
      (hasCliqueNumber_iff G r).mpr ((cliqueNum_iso hIso).symm.trans hClq)
    have hNeG : ¬ Nonempty (G ≃g Audit.A4299s1.turanGraph n r) := by
      rintro ⟨f⟩
      apply hNe
      rw [turanGraph_eq] at f
      exact ⟨hIso.trans f⟩
    have hlt := h n r (by omega) G hClqG hNeG s hs hsr
    rw [cliqueCount_eq_kc, cliqueCount_eq_kc, turanGraph_eq] at hlt
    rw [kc_iso hIso s]
    convert hlt using 1 <;> congr 1

end Sub.S6502
