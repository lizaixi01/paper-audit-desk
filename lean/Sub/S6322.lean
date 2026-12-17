import Audit.A4031
import Audit.A4031s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6322

open scoped Classical

private lemma deg_univ_eq {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    Audit.A4031.deg G Finset.univ v = G.degree v := by
  unfold Audit.A4031.deg Audit.A4031.nb
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

private lemma indPoly_univ_eq {V : Type} [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    Audit.A4031.indPoly G Finset.univ lam = Audit.A4031s11.indepPoly G lam := by
  unfold Audit.A4031.indPoly Audit.A4031.part Audit.A4031s11.indepPoly
  rw [Finset.powerset_univ, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext I
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Audit.A4031.stableIn]
  · intro I _
    simp

private lemma indPoly_cliqueG_eq (n : ℕ) (lam : ℝ) :
    Audit.A4031.indPoly (Audit.A4031.cliqueG (n + 1)) Finset.univ lam =
      ((n : ℝ) + 1) * lam + 1 := by
  rw [indPoly_univ_eq]
  unfold Audit.A4031s11.indepPoly Audit.A4031.cliqueG
  trans (∑ I ∈ insert ∅ (Finset.univ.image (fun x : Fin (n + 1) => ({x} : Finset (Fin (n + 1))))),
      lam ^ I.card)
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
      SimpleGraph.top_adj, not_not]
    constructor
    · intro h
      by_cases hempty : I = ∅
      · exact Or.inl hempty
      · right
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        refine ⟨x, ?_⟩
        ext y
        simp only [Finset.mem_singleton]
        exact ⟨fun hy => hy ▸ hx, fun hy => h y hy x hx⟩
    · rintro (rfl | ⟨x, rfl⟩)
      · intro u hu
        exact False.elim (Finset.notMem_empty u hu)
      · intro u hu v hv
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
  · rw [Finset.sum_insert]
    · rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
      simp [add_comm]
    · simp

private lemma cliqueDecomp_iff_disjointUnion {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    Audit.A4031.cliqueDecomp G Finset.univ (fun _ => True) ↔
      Audit.A4031s11.IsDisjointUnionOfCliques G := by
  constructor
  · rintro ⟨P, hP_union, _, hP_cliques⟩ u v w huv hvw huw
    have hv_mem : v ∈ P.biUnion id := by
      rw [hP_union]
      exact Finset.mem_univ v
    obtain ⟨B, hBP, hvB⟩ := Finset.mem_biUnion.mp hv_mem
    have hB_closed := (hP_cliques B hBP).2.2
    have hBv : Audit.A4031.closedN G Finset.univ v = B := hB_closed v hvB
    have huB : u ∈ B := by
      rw [← hBv]
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.symm⟩)
    have hwB : w ∈ B := by
      rw [← hBv]
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩)
    have hw_closed : w ∈ Audit.A4031.closedN G Finset.univ u := by
      rw [hB_closed u huB]
      exact hwB
    rcases Finset.mem_insert.mp hw_closed with rfl | hnb
    · exact False.elim (huw rfl)
    · exact (Finset.mem_filter.mp hnb).2
  · intro htrans
    have hclosed_eq : ∀ u v : V, G.Adj u v →
        Audit.A4031.closedN G Finset.univ u = Audit.A4031.closedN G Finset.univ v := by
      intro u v huv
      ext x
      simp only [Audit.A4031.closedN, Audit.A4031.nb, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | hux)
        · exact Or.inr huv.symm
        · by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr (htrans v u x huv.symm hux (Ne.symm hxv))
      · rintro (rfl | hvx)
        · exact Or.inr huv
        · by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr (htrans u v x huv hvx (Ne.symm hxu))
    have hclosed_mem : ∀ u i : V, i ∈ Audit.A4031.closedN G Finset.univ u →
        Audit.A4031.closedN G Finset.univ i = Audit.A4031.closedN G Finset.univ u := by
      intro u i hi
      rcases Finset.mem_insert.mp hi with rfl | hnb
      · rfl
      · exact (hclosed_eq u i (Finset.mem_filter.mp hnb).2).symm
    refine ⟨Finset.univ.image (Audit.A4031.closedN G Finset.univ), ?_, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
      exact ⟨Audit.A4031.closedN G Finset.univ x, ⟨x, rfl⟩, Finset.mem_insert_self x _⟩
    · intro A hA B hB hAB
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
      obtain ⟨u, rfl⟩ := hA
      obtain ⟨v, rfl⟩ := hB
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact hAB ((hclosed_mem u x hxu).symm.trans (hclosed_mem v x hxv))
    · intro B hB
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hB
      obtain ⟨u, rfl⟩ := hB
      exact ⟨⟨u, Finset.mem_insert_self u _⟩, trivial, fun i hi => hclosed_mem u i hi⟩

theorem solution : Audit.A4031.claim_11 ↔ Audit.A4031s11.claim_1 := by
  constructor
  · intro h V _ G lam hlam
    let _ : DecidableEq V := Classical.decEq V
    obtain ⟨hle, hFeq, hiff⟩ := h V G lam hlam
    have hlow : (∏ i : V, (((Audit.A4031.deg G Finset.univ i : ℝ) + 1) * lam + 1) ^
        (1 / ((Audit.A4031.deg G Finset.univ i : ℝ) + 1))) = Audit.A4031s11.lowerBound G lam := by
      unfold Audit.A4031s11.lowerBound
      apply Finset.prod_congr rfl
      intro i _
      rw [deg_univ_eq]
    rw [hFeq, hlow, indPoly_univ_eq] at hle hiff
    exact ⟨hle, hiff.trans (cliqueDecomp_iff_disjointUnion G)⟩
  · intro h V _ _ G lam hlam
    obtain ⟨hle, hiff⟩ := h V G lam hlam
    have hFeq : (∏ i : V, Audit.A4031.indPoly (Audit.A4031.cliqueG (Audit.A4031.deg G Finset.univ i + 1))
        Finset.univ lam ^ (1 / ((Audit.A4031.deg G Finset.univ i : ℝ) + 1))) =
        ∏ i : V, (((Audit.A4031.deg G Finset.univ i : ℝ) + 1) * lam + 1) ^
          (1 / ((Audit.A4031.deg G Finset.univ i : ℝ) + 1)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [indPoly_cliqueG_eq]
    have hlow : (∏ i : V, (((Audit.A4031.deg G Finset.univ i : ℝ) + 1) * lam + 1) ^
        (1 / ((Audit.A4031.deg G Finset.univ i : ℝ) + 1))) = Audit.A4031s11.lowerBound G lam := by
      unfold Audit.A4031s11.lowerBound
      apply Finset.prod_congr rfl
      intro i _
      rw [deg_univ_eq]
    refine ⟨?_, hFeq, ?_⟩
    · rw [hFeq, hlow, indPoly_univ_eq]
      exact hle
    · rw [hFeq, hlow, indPoly_univ_eq]
      exact hiff.trans (cliqueDecomp_iff_disjointUnion G).symm

end Sub.S6322
