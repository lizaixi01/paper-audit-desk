import Mathlib
import Audit.A2192
import Audit.A2192s6

set_option autoImplicit false

namespace Sub.S2192s6

theorem solution : Audit.A2192.claim_6 ↔ Audit.A2192s6.claim_1 := by
  have hnot : ¬ Audit.A2192s6.claim_1 := by
    letI : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj := fun _ _ => Classical.propDecidable _
    have hp : SimpleGraph.pathGraph 2 = (⊤ : SimpleGraph (Fin 2)) := by
      ext u v
      fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
    have ht : (⊤ : SimpleGraph (Fin 2)).IsTree := by
      rw [← hp]
      exact SimpleGraph.isTree_pathGraph.mpr (by norm_num)
    have hd : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
      intro v
      rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      fin_cases v
      · refine ⟨1, by simp, ?_⟩
        intro w hw
        fin_cases w <;> simp_all
      · refine ⟨0, by simp, ?_⟩
        intro w hw
        fin_cases w <;> simp_all
    have hdist0 : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).dist 0 v = 0 ↔ v = 0 := by
      intro v
      fin_cases v <;> simp [SimpleGraph.dist_top]
    have hdeg_uniform : ∀ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).dist 0 u = (⊤ : SimpleGraph (Fin 2)).dist 0 v → (⊤ : SimpleGraph (Fin 2)).degree u = (⊤ : SimpleGraph (Fin 2)).degree v := by
      intro u v _
      rw [hd u, hd v]
    have hexist : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → ∃ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).dist 0 v = 1 - j := by
      intro j hj1 hj2
      have hj : j = 1 := by omega
      subst hj
      exact ⟨0, by simp⟩
    have hnn : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → (1 : ℕ) = Fintype.card {v : Fin 2 // (⊤ : SimpleGraph (Fin 2)).dist 0 v = 1 - j} := by
      intro j hj1 hj2
      have hj : j = 1 := by omega
      subst hj
      symm
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, by simp⟩, ?_⟩
      intro b
      apply Subtype.ext
      have hb0 : (⊤ : SimpleGraph (Fin 2)).dist 0 b.val = 0 := by simpa using b.property
      have hb : b.val = 0 := (hdist0 b.val).mp hb0
      simp [hb]
    have hdd : ∀ (j : ℕ) (v : Fin 2), 1 ≤ j → j ≤ 1 → (⊤ : SimpleGraph (Fin 2)).dist 0 v = 1 - j → (1 : ℕ) = (⊤ : SimpleGraph (Fin 2)).degree v := by
      intro j v hj1 hj2 hv
      have hj : j = 1 := by omega
      subst hj
      have hv0 : v = 0 := (hdist0 v).mp (by simpa using hv)
      subst hv0
      exact (hd 0).symm
    have hmm_eq : ∀ j : ℕ, 1 ≤ j → j ≤ 1 - 1 → (fun _ : ℕ => 1) j = (fun _ : ℕ => 1) j / (fun _ : ℕ => 1) (j + 1) := by
      intro j hj1 hj2
      exfalso
      omega
    have hmm_pos : ∀ j : ℕ, 1 ≤ j → j ≤ 1 - 1 → 0 < (fun _ : ℕ => 1) j := by
      intro j hj1 hj2
      exfalso
      omega
    have hrel : ∀ j : ℕ, 1 ≤ j → j ≤ 1 - 2 → (fun _ : ℕ => 1) j = ((fun _ : ℕ => 1) (j + 1) - 1) * (fun _ : ℕ => 1) (j + 1) := by
      intro j hj1 hj2
      exfalso
      omega
    have htop2 : 2 ≤ 1 → (fun _ : ℕ => 1) (1 - 1) = (fun _ : ℕ => 1) 1 ∧ (fun _ : ℕ => 1) 1 = (fun _ : ℕ => 1) (1 - 1) := by
      intro h21
      exfalso
      omega
    have hmono : ∀ j : ℕ, 1 ≤ j → j < 1 → (fun _ : ℕ => 1) (j + 1) ≤ (fun _ : ℕ => 1) j := by
      intro j hj1 hj2
      exfalso
      omega
    have hddgt : ∀ s : ℕ, 2 ≤ s → s ≤ 1 - 1 → 1 < (fun _ : ℕ => 1) s := by
      intro s hs1 hs2
      exfalso
      omega
    have ht0 : Audit.A2192s6.tMatrix (0 : ℝ) (fun _ : ℕ => 1) 1 1 = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Audit.A2192s6.tMatrix]
    have htchar : (Audit.A2192s6.tMatrix (0 : ℝ) (fun _ : ℕ => 1) 1 1).charpoly = Polynomial.X := by
      rw [ht0, Matrix.charpoly_zero, Fintype.card_fin, pow_one]
    have htcount : Multiset.count (0 : ℝ) (Audit.A2192s6.specMultiset (Audit.A2192s6.tMatrix (0 : ℝ) (fun _ : ℕ => 1) 1 1)) = 1 := by
      simp only [Audit.A2192s6.specMultiset, htchar, Polynomial.count_roots]
      exact Audit.A2192.rm_X
    have hcountle : ∀ (j : ℕ) (μ : ℝ), 1 ≤ j → j ≤ 1 → Multiset.count μ (Audit.A2192s6.specMultiset (Audit.A2192s6.tMatrix (0 : ℝ) (fun _ : ℕ => 1) 1 j)) ≤ 1 := by
      intro j μ hj1 hj2
      have hj : j = 1 := by omega
      subst hj
      have hle1 : Multiset.count μ (Audit.A2192s6.specMultiset (Audit.A2192s6.tMatrix (0 : ℝ) (fun _ : ℕ => 1) 1 1)) ≤ Multiset.card (Polynomial.X : Polynomial ℝ).roots := by
        simp only [Audit.A2192s6.specMultiset, htchar]
        exact Multiset.count_le_card μ _
      have hle2 : Multiset.card (Polynomial.X : Polynomial ℝ).roots ≤ 1 := by
        have hcard := Polynomial.card_roots' (Polynomial.X : Polynomial ℝ)
        simpa using hcard
      exact le_trans hle1 hle2
    have hAchar : (Audit.A2192s6.alphaMatrix (0 : ℝ) (⊤ : SimpleGraph (Fin 2))).charpoly = Polynomial.X ^ 2 - 1 := by
      simp only [Audit.A2192s6.alphaMatrix, zero_smul, sub_zero, one_smul, add_zero, zero_add]
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, Matrix.charmatrix_apply, Matrix.diagonal_apply]
      norm_num
      ring
    have hcountA : Multiset.count (0 : ℝ) (Audit.A2192s6.specMultiset (Audit.A2192s6.alphaMatrix (0 : ℝ) (⊤ : SimpleGraph (Fin 2)))) = 0 := by
      simp only [Audit.A2192s6.specMultiset, hAchar, Polynomial.count_roots]
      exact Audit.A2192.rm_X2_sub_one
    have hsum : (∑ j ∈ Finset.Icc 1 1, Audit.A2192s6.multCoeff (fun _ : ℕ => 1) 1 j * Multiset.count (0 : ℝ) (Audit.A2192s6.specMultiset (Audit.A2192s6.tMatrix (0 : ℝ) (fun _ : ℕ => 1) 1 j))) = 1 := by
      simp [htcount, Audit.A2192s6.multCoeff]
    intro hclaim
    obtain ⟨hall, hcount, hlarge⟩ := hclaim (Fin 2) (⊤ : SimpleGraph (Fin 2)) 0 1 (fun _ : ℕ => 1) (fun _ : ℕ => 1) (fun _ : ℕ => 1) (0 : ℝ)
      (by norm_num) (by norm_num) (by norm_num) ht hdeg_uniform hexist hnn hdd rfl rfl hmm_eq hmm_pos hrel htop2 hmono hddgt hcountle
    have hc := hcount 0
    rw [hcountA, hsum] at hc
    norm_num at hc
  exact ⟨fun h => (Audit.A2192.refute_claim_6 h).elim, fun h => (hnot h).elim⟩

end Sub.S2192s6
