import Mathlib
import Audit.A1671
import Audit.A1671s9

set_option autoImplicit false

namespace Sub.S1671s9

theorem solution : Audit.A1671.claim_9 ↔ Audit.A1671s9.claim_1 := by
  classical
  obtain ⟨Gc, hAdj⟩ : ∃ G : SimpleGraph (Fin 3), ∀ u v : Fin 3,
      G.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    refine ⟨SimpleGraph.fromRel (fun u v : Fin 3 => u = 0 ∧ v = 1), ?_⟩
    intro u v
    simp only [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, hor | hor⟩
      · exact Or.inl ⟨hor.1, hor.2⟩
      · exact Or.inr ⟨hor.2, hor.1⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · refine ⟨?_, Or.inl ⟨ha, hb⟩⟩
        intro huv
        rw [ha, hb] at huv
        exact absurd huv (by decide)
      · refine ⟨?_, Or.inr ⟨hb, ha⟩⟩
        intro huv
        rw [ha, hb] at huv
        exact absurd huv (by decide)
  have hneighA : Gc.neighborFinset 0 = {1} := by
    ext w
    fin_cases w <;> simp [SimpleGraph.mem_neighborFinset, hAdj]
  have hneighB : Gc.neighborFinset 1 = {0} := by
    ext w
    fin_cases w <;> simp [SimpleGraph.mem_neighborFinset, hAdj]
  have hneighC : Gc.neighborFinset 2 = ∅ := by
    ext w
    fin_cases w <;> simp [SimpleGraph.mem_neighborFinset, hAdj]
  have hdA : Gc.degree 0 = 1 := by
    show (Gc.neighborFinset 0).card = 1
    rw [hneighA]
    simp
  have hdB : Gc.degree 1 = 1 := by
    show (Gc.neighborFinset 1).card = 1
    rw [hneighB]
    simp
  have hdC : Gc.degree 2 = 0 := by
    show (Gc.neighborFinset 2).card = 0
    rw [hneighC]
    simp
  have hmax : Gc.maxDegree = 1 := by
    apply le_antisymm
    · first
      | (unfold SimpleGraph.maxDegree; apply Finset.sup_le; intro v _; fin_cases v <;> simp [hdA, hdB, hdC])
      | (simp only [SimpleGraph.maxDegree]; apply Finset.sup_le; intro v _; fin_cases v <;> simp [hdA, hdB, hdC])
      | (unfold SimpleGraph.maxDegree; apply Finset.sup'_le; intro v _; fin_cases v <;> simp [hdA, hdB, hdC])
      | (apply SimpleGraph.maxDegree_le_of_forall_degree_le; intro v; fin_cases v <;> simp [hdA, hdB, hdC])
      | (apply SimpleGraph.maxDegree_le; intro v _; fin_cases v <;> simp [hdA, hdB, hdC])
      | simp [SimpleGraph.maxDegree, hdA, hdB, hdC]
    · first
      | (unfold SimpleGraph.maxDegree; rw [← hdA]; apply Finset.le_sup; exact Finset.mem_univ 0)
      | (simp only [SimpleGraph.maxDegree]; rw [← hdA]; apply Finset.le_sup; exact Finset.mem_univ 0)
      | (unfold SimpleGraph.maxDegree; rw [← hdA]; apply Finset.le_sup'; exact Finset.mem_univ 0)
      | (rw [← hdA]; exact SimpleGraph.le_maxDegree Gc 0)
      | (rw [← hdA]; exact SimpleGraph.le_maxDegree 0)
      | (rw [← hdA]; exact SimpleGraph.degree_le_maxDegree Gc 0)
      | (rw [← hdA]; exact SimpleGraph.degree_le_maxDegree 0)
      | simp [SimpleGraph.maxDegree, hdA]
  have haFalse : ¬ Audit.A1671.claim_9 := by
    intro hclaim
    have hMat : Audit.A1671.matAdj Gc =
        Matrix.of ![![(0 : ℝ), 1, 0], ![1, 0, 0], ![0, 0, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Audit.A1671.matAdj, SimpleGraph.adjMatrix, Matrix.of_apply, hAdj]
    have hchar : (Audit.A1671.matAdj Gc).charpoly =
        Polynomial.X ^ 3 - Polynomial.X := by
      rw [hMat]
      simp [Matrix.charpoly, Matrix.charmatrix, Matrix.of_apply,
        Matrix.det_fin_three] <;> ring
    have hmap : (Audit.A1671.matAdj Gc).charpoly.map (algebraMap ℝ ℂ) =
        Polynomial.X ^ 3 - Polynomial.X := by
      rw [hchar]
      simp
    have hmemA : (1 : ℝ) ∈ {r : ℝ | ∃ mu : ℂ,
        ((Audit.A1671.matAdj Gc).charpoly.map (algebraMap ℝ ℂ)).IsRoot mu ∧
          r = ‖mu‖} := by
      refine ⟨1, ?_, ?_⟩
      · rw [hmap]
        simp [Polynomial.IsRoot]
      · simp
    have hupper : ∀ r ∈ {r : ℝ | ∃ mu : ℂ,
        ((Audit.A1671.matAdj Gc).charpoly.map (algebraMap ℝ ℂ)).IsRoot mu ∧
          r = ‖mu‖}, r ≤ 1 := by
      intro r hr
      rcases hr with ⟨mu, hmu, rfl⟩
      rw [hmap] at hmu
      have hmueq : mu ^ 3 - mu = 0 := by
        simpa [Polynomial.IsRoot] using hmu
      have hfact : mu * (mu - 1) * (mu + 1) = 0 := by
        linear_combination hmueq
      have hcases : mu = 0 ∨ mu = 1 ∨ mu = -1 := by
        rcases mul_eq_zero.mp hfact with hprod | hplus
        · rcases mul_eq_zero.mp hprod with hzero | hminus
          · exact Or.inl hzero
          · exact Or.inr (Or.inl (sub_eq_zero.mp hminus))
        · exact Or.inr (Or.inr (by linear_combination hplus))
      rcases hcases with rfl | rfl | rfl <;> simp
    have hspec : Audit.A1671.spectralRadius (Audit.A1671.matAdj Gc) = 1 := by
      unfold Audit.A1671.spectralRadius
      apply le_antisymm
      · apply csSup_le
        · exact ⟨1, hmemA⟩
        · exact hupper
      · apply le_csSup
        · refine ⟨1, ?_⟩
          intro r hr
          exact hupper r hr
        · exact hmemA
    have hAeq : Audit.A1671.matAα Gc 0 = Audit.A1671.matAdj Gc := by
      simp [Audit.A1671.matAα]
    have hspecA : Audit.A1671.spectralRadius (Audit.A1671.matAα Gc 0) = 1 := by
      rw [hAeq]
      exact hspec
    have hspecEq : Audit.A1671.spectralRadius (Audit.A1671.matAα Gc 0) =
        (Gc.maxDegree : ℝ) := by
      simp [hspecA, hmax]
    have hmain := hclaim 3 Gc 0 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, himp⟩ := hmain
    rcases himp hspecEq with halt | hreg
    · norm_num at halt
    · have hh := hreg 2
      change Gc.degree 2 = Gc.maxDegree at hh
      rw [hdC, hmax] at hh
      exact Nat.zero_ne_one hh
  have hbFalse : ¬ Audit.A1671s9.claim_1 := by
    intro hclaim
    have hdegPaper : ∀ v : Fin 3,
        Audit.A1671s9.paperVertexDegree Gc v = Gc.degree v := by
      intro v
      simp [Audit.A1671s9.paperVertexDegree]
    have hmaxPaper : Audit.A1671s9.paperMaxDegree Gc = 1 := by
      show Finset.univ.sup
          (fun v : Fin 3 => Audit.A1671s9.paperVertexDegree Gc v) = 1
      apply le_antisymm
      · apply Finset.sup_le
        intro v _
        rw [hdegPaper v]
        fin_cases v <;> simp [hdA, hdB, hdC]
      · have hle : Audit.A1671s9.paperVertexDegree Gc 0 ≤
            Finset.univ.sup
              (fun v : Fin 3 => Audit.A1671s9.paperVertexDegree Gc v) :=
          Finset.le_sup (Finset.mem_univ (0 : Fin 3))
        rwa [hdegPaper 0, hdA] at hle
    have hPaperAdj : ∀ i j : Fin 3, Audit.A1671s9.paperAdjMatrix Gc i j =
        if Gc.Adj i j then (1 : ℝ) else 0 := by
      intro i j
      by_cases h : Gc.Adj i j <;>
        simp [Audit.A1671s9.paperAdjMatrix, h]
    have hvecne : (![1, 1, 0] : Fin 3 → ℝ) ≠ 0 := by
      intro hh
      have hc := congrFun hh 0
      simp at hc
    have heig : Matrix.mulVec (Audit.A1671s9.paperAdjMatrix Gc) ![1, 1, 0] =
        (1 : ℝ) • ![1, 1, 0] := by
      funext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hPaperAdj, hAdj]
    have hmemPaper : (1 : ℝ) ∈ {r : ℝ | ∃ t : ℝ, ∃ w : Fin 3 → ℝ,
        w ≠ 0 ∧ Matrix.mulVec (Audit.A1671s9.paperAdjMatrix Gc) w = t • w ∧
          r = |t|} :=
      ⟨1, ![1, 1, 0], hvecne, heig, by simp⟩
    have hupperPaper : ∀ r ∈ {r : ℝ | ∃ t : ℝ, ∃ w : Fin 3 → ℝ,
        w ≠ 0 ∧ Matrix.mulVec (Audit.A1671s9.paperAdjMatrix Gc) w = t • w ∧
          r = |t|}, r ≤ 1 := by
      intro r hr
      rcases hr with ⟨t, w, hwne, heigw, rfl⟩
      have eA : w 1 = t * w 0 := by
        have hh := congrFun heigw 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hPaperAdj,
          hAdj] using hh
      have eB : w 0 = t * w 1 := by
        have hh := congrFun heigw 1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hPaperAdj,
          hAdj] using hh
      have eC : (0 : ℝ) = t * w 2 := by
        have hh := congrFun heigw 2
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hPaperAdj,
          hAdj] using hh
      by_cases hwzero : w 0 = 0
      · have hwone : w 1 = 0 := by
          rw [eA, hwzero]
          simp
        have hwtwo : w 2 ≠ 0 := by
          intro htwo
          apply hwne
          funext i
          fin_cases i <;> simp [hwzero, hwone, htwo]
        have htzero : t = 0 := by
          rcases mul_eq_zero.mp eC.symm with ht | hcase
          · exact ht
          · exact absurd hcase hwtwo
        simp [htzero]
      · have hsq : t * (t * w 0) = w 0 := by
          rw [← eA, eB]
        have hfact : (t ^ 2 - 1) * w 0 = 0 := by
          linear_combination hsq
        have htquad : t ^ 2 = 1 := by
          rcases mul_eq_zero.mp hfact with hcase | hcase
          · exact sub_eq_zero.mp hcase
          · exact absurd hcase hwzero
        have hfactor : (t - 1) * (t + 1) = 0 := by
          linear_combination htquad
        rcases mul_eq_zero.mp hfactor with hcase | hcase
        · have htone : t = 1 := sub_eq_zero.mp hcase
          simp [htone]
        · have htneg : t = -1 := by linear_combination hcase
          simp [htneg]
    have hspecPaper : Audit.A1671s9.paperSpectralRadius
        (Audit.A1671s9.paperAdjMatrix Gc) = 1 := by
      unfold Audit.A1671s9.paperSpectralRadius
      apply le_antisymm
      · apply csSup_le
        · exact ⟨1, hmemPaper⟩
        · exact hupperPaper
      · apply le_csSup
        · refine ⟨1, ?_⟩
          intro r hr
          exact hupperPaper r hr
        · exact hmemPaper
    have hAlphaEq : Audit.A1671s9.paperAlphaMatrix Gc 0 =
        Audit.A1671s9.paperAdjMatrix Gc := by
      simp [Audit.A1671s9.paperAlphaMatrix]
    have hspecAlpha : Audit.A1671s9.paperSpectralRadius
        (Audit.A1671s9.paperAlphaMatrix Gc 0) = 1 := by
      rw [hAlphaEq]
      exact hspecPaper
    have hspecEq : Audit.A1671s9.paperSpectralRadius
        (Audit.A1671s9.paperAlphaMatrix Gc 0) =
        (Audit.A1671s9.paperMaxDegree Gc : ℝ) := by
      simp [hspecAlpha, hmaxPaper]
    have hmain := hclaim (Fin 3) Gc 0 (by norm_num) (by norm_num)
    obtain ⟨-, -, himp⟩ := hmain
    rcases himp hspecEq with halt | hreg
    · norm_num at halt
    · have hh := hreg 0 2
      change Audit.A1671s9.paperVertexDegree Gc 0 =
        Audit.A1671s9.paperVertexDegree Gc 2 at hh
      rw [hdegPaper 0, hdegPaper 2, hdA, hdC] at hh
      exact Nat.one_ne_zero hh
  exact ⟨fun h => absurd h haFalse, fun h => absurd h hbFalse⟩

end Sub.S1671s9
