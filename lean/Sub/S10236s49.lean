import Mathlib
import Audit.A10236
import Audit.A10236s49

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s49

open Audit.A10236 Audit.A10236s49

theorem solution : Audit.A10236.claim_49 ↔ Audit.A10236s49.claim_1 := by
  constructor
  · intro h
    rcases h with ⟨h72, hLD, hNB, hNS, _⟩
    refine ⟨rfl, h72, rfl, rfl, h72, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h72,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change benchLD.2.2 = 16
      rw [hLD]
    · change benchLD.1 = 0
      rw [hLD]
    · change benchLD.2.1 = 1
      rw [hLD]
    · change benchNB.2.2 = 16
      rw [hNB]
    · change benchNB.1 = 4
      rw [hNB]
    · change benchNB.2.1 = 1
      rw [hNB]
    · change benchNS.2.2 = 21
      rw [hNS]
    · change benchNS.1 = 1
      rw [hNS]
    · change benchNS.2.1 = 2
      rw [hNS]
  · intro h
    rcases h with ⟨hgene, hsample, hall, haml, hallaml, htrain, htrainall,
      htrainaml, htrainsum, htest, htestall, htestaml, htestsum, htotal,
      hldgene, hldtrain, hldtest, hnbgene, hnbtrain, hnbtest,
      hnsgene, hnstrain, hnstest⟩
    have h72 : (38 + 34 : ℕ) = 72 := by
      rw [← htrain, ← htest, ← hsample]
      exact htotal
    have hLD : benchLD = (0,1,16) := by
      change (sis_scad_ld_training_error_count, sis_scad_ld_test_error_count,
        sis_scad_ld_gene_count) = (0,1,16)
      rw [hldtrain, hldtest, hldgene]
    have hNB : benchNB = (4,1,16) := by
      change (sis_scad_nb_training_error_count, sis_scad_nb_test_error_count,
        sis_scad_nb_gene_count) = (4,1,16)
      rw [hnbtrain, hnbtest, hnbgene]
    have hNS : benchNS = (1,2,21) := by
      change (nearest_shrunken_centroids_training_error_count,
        nearest_shrunken_centroids_test_error_count,
        nearest_shrunken_centroids_gene_count) = (1,2,21)
      rw [hnstrain, hnstest, hnsgene]
    refine ⟨h72, hLD, hNB, hNS, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | htail
    · rw [hLD, hNS]
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    · rcases List.mem_cons.mp htail with rfl | hnil
      · rw [hNB, hNS]
        refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      · cases hnil

end Sub.S10236s49
