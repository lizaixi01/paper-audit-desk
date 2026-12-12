import Mathlib
import Audit.A1727
import Audit.A1727s1

set_option autoImplicit false

namespace Sub.S1727s1

theorem solution : Audit.A1727.claim_1 ↔ Audit.A1727s1.claim_1 := by
  unfold Audit.A1727.claim_1 Audit.A1727s1.claim_1
  constructor
  · intro h n G ω hω z hz
    classical
    unfold Audit.A1727s1.isCliqueNumber at hω
    unfold Audit.A1727s1.inSimplex at hz
    obtain ⟨⟨s, hscard, hsclique⟩, hsmax⟩ := hω
    have hsimple : Audit.A1727.simpleAdj (fun u v => decide (G.Adj u v)) := by
      unfold Audit.A1727.simpleAdj
      constructor
      · intro u
        have hirr : ¬ G.Adj u u := by simp
        simp [hirr]
      · intro u v
        by_cases huv : G.Adj u v
        · have hvu : G.Adj v u := by
            rw [SimpleGraph.adj_comm]
            exact huv
          simp [huv, hvu]
        · have hvu : ¬ G.Adj v u := by
            rw [SimpleGraph.adj_comm]
            exact huv
          simp [huv, hvu]
    have hclique : Audit.A1727.cliqueOrder (fun u v => decide (G.Adj u v)) ω := by
      unfold Audit.A1727.cliqueOrder Audit.A1727.cliqueVertices
      refine ⟨⟨s, ?_, hscard⟩, ?_⟩
      · intro u hu v hv huv
        simp [hsclique u hu v hv huv]
      · intro t ht
        exact hsmax t (fun u hu v hv huv => by simpa using ht u hu v hv huv)
    have hsimplex : Audit.A1727.simplex z := by
      unfold Audit.A1727.simplex
      exact ⟨hz.1, hz.2⟩
    have hres := h n (fun u v => decide (G.Adj u v)) ω z hsimple hclique hsimplex
    have hlag : Audit.A1727s1.lagrangian n G z = Audit.A1727.graphForm (fun u v => decide (G.Adj u v)) z := by
      unfold Audit.A1727s1.lagrangian Audit.A1727.graphForm
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : G.Adj i j <;> simp [hij]
    rw [hlag]
    refine hres.trans ?_
    unfold Audit.A1727.completeParts Audit.A1727s1.isCompleteMultipartiteOn Audit.A1727s1.supportOf
    constructor
    · rintro ⟨part, hsurj, hpart⟩
      refine ⟨part, hsurj, ?_⟩
      intro u v
      simpa using hpart u v
    · rintro ⟨f, hsurj, hf⟩
      refine ⟨f, hsurj, ?_⟩
      intro u v
      simpa using hf u v
  · intro h n adj size z hadj hclique hsimplex
    unfold Audit.A1727.simpleAdj at hadj
    obtain ⟨hadjloop, hadjsymm⟩ := hadj
    obtain ⟨G, hGAdj⟩ : ∃ G : SimpleGraph (Fin n), ∀ u v, G.Adj u v ↔ adj u v = true := by
      refine ⟨{ Adj := fun u v => adj u v = true, symm := ?_, loopless := ?_ }, fun u v => Iff.rfl⟩
      · first
        | constructor
          intro u v hh
          rw [hadjsymm v u]
          exact hh
        | intro u v hh
          rw [hadjsymm v u]
          exact hh
      · first
        | constructor
          intro u hh
          rw [hadjloop u] at hh
          simp at hh
        | intro u hh
          rw [hadjloop u] at hh
          simp at hh
    have hcliqueG : Audit.A1727s1.isCliqueNumber n G size := by
      unfold Audit.A1727s1.isCliqueNumber
      unfold Audit.A1727.cliqueOrder Audit.A1727.cliqueVertices at hclique
      obtain ⟨⟨s, hsclique, hscard⟩, hsmax⟩ := hclique
      refine ⟨⟨s, hscard, ?_⟩, ?_⟩
      · intro u hu v hv huv
        exact (hGAdj u v).mpr (hsclique u hu v hv huv)
      · intro t ht
        exact hsmax t (fun u hu v hv huv => (hGAdj u v).mp (ht u hu v hv huv))
    have hsimplexG : Audit.A1727s1.inSimplex n z := by
      unfold Audit.A1727s1.inSimplex
      unfold Audit.A1727.simplex at hsimplex
      exact ⟨hsimplex.1, hsimplex.2⟩
    have hres := h n G size hcliqueG z hsimplexG
    have hlag : Audit.A1727s1.lagrangian n G z = Audit.A1727.graphForm adj z := by
      unfold Audit.A1727s1.lagrangian Audit.A1727.graphForm
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : adj i j = true
      · have hGij : G.Adj i j := (hGAdj i j).mpr hij
        simp [hGij, hij]
      · have hGij : ¬ G.Adj i j := fun hg => hij ((hGAdj i j).mp hg)
        simp [hGij, hij]
    rw [← hlag]
    refine hres.trans ?_
    unfold Audit.A1727.completeParts Audit.A1727s1.isCompleteMultipartiteOn Audit.A1727s1.supportOf
    constructor
    · rintro ⟨f, hsurj, hf⟩
      refine ⟨f, hsurj, ?_⟩
      intro u v
      simpa [hGAdj] using hf u v
    · rintro ⟨part, hsurj, hpart⟩
      refine ⟨part, hsurj, ?_⟩
      intro u v
      simpa [hGAdj] using hpart u v

end Sub.S1727s1
