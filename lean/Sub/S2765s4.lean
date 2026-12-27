import Mathlib
import Audit.A2765
import Audit.A2765s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2765s4

open Audit.A2765 Audit.A2765s4 SimpleGraph Matrix
open scoped Classical

theorem spectrum_match {n : ℕ} (G : SimpleGraph (Fin n)) :
    claimEigenvalueSet G = Set.range (G.isHermitian_adjMatrix ℝ).eigenvalues := by
  rw [← (G.isHermitian_adjMatrix ℝ).spectrum_real_eq_range_eigenvalues,
      ← Matrix.spectrum_toLin']
  ext x
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨v,hv,h⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    funext i
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply,
      claimAdjMatrix, Pi.smul_apply, smul_eq_mul] using h i
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    refine ⟨v,hv.2,fun i => ?_⟩
    have he := congrFun (Module.End.mem_eigenspace_iff.mp hv.1) i
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply,
      claimAdjMatrix, Pi.smul_apply, smul_eq_mul] using he

theorem radius_match {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    claimSpectralRadius G = adjMaxEig hn G := by
  have hm : IsGreatest (claimEigenvalueSet G) (adjMaxEig hn G) := by
    rw [spectrum_match]
    refine ⟨?_,?_⟩
    · unfold adjMaxEig hermMaxEig
      let f := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
      obtain ⟨i,hi⟩ := f.surjective ⟨0,by simp [hn]⟩
      exact ⟨i,congrArg (G.isHermitian_adjMatrix ℝ).eigenvalues₀ hi⟩
    · rintro _ ⟨i,rfl⟩
      exact herm_eigenvalues_le_max hn _ i
  unfold claimSpectralRadius
  rw [dif_pos ⟨_,hm.1⟩]
  exact hm.csSup_eq

theorem indep_match {n : ℕ} (G : SimpleGraph (Fin n)) :
    claimIndependenceNumber G = G.indepNum := by
  unfold claimIndependenceNumber
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr ?_
    intro S hS
    have hI : G.IsIndepSet S := by
      intro u hu v hv _
      exact (Finset.mem_filter.mp hS).2 u hu v hv
    exact hI.card_le_indepNum
  · obtain ⟨S,hS⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨hI,hc⟩ := (G.isNIndepSet_iff _ _).mp hS
    rw [← hc]
    apply Finset.le_sup (f:=fun S : Finset (Fin n) => S.card)
    refine Finset.mem_filter.mpr ⟨by simp,?_⟩
    intro u hu v hv ha
    exact hI hu hv ha.ne ha

theorem ceil_match (n a : ℕ) :
    Nat.ceil ((n : ℝ) / (a : ℝ)) = (n + a - 1) / a := by
  rcases a.eq_zero_or_pos with rfl|ha
  · simp
  rw [← Nat.ceilDiv_eq_add_pred_div]
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ (by positivity : (0:ℝ) < (a:ℝ)), mul_comm]
    exact_mod_cast (ceilDiv_le_iff_le_mul ha).mp (le_refl (n ⌈/⌉ a))
  · rw [ceilDiv_le_iff_le_mul ha]
    have h := Nat.le_ceil ((n:ℝ) / (a:ℝ))
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (a:ℝ)), mul_comm] at h
    exact_mod_cast h

theorem solution : Audit.A2765.claim_4 ↔ Audit.A2765s4.claim_1 := by
  constructor
  · rintro h n _ G rfl
    rcases n.eq_zero_or_pos with rfl|hn
    · have hn : ¬ ∃ x : ℝ, x ∈ claimEigenvalueSet G := by simp [spectrum_match]
      have hdiv (a : ℕ) : (0 + a - 1) / a = 0 := by
        rcases a.eq_zero_or_pos with rfl|ha
        · simp
        · exact Nat.div_eq_of_lt (by omega)
      rw [hdiv]
      simp [claimSpectralRadius,hn]
    rw [radius_match hn,indep_match,← ceil_match]
    exact h n hn G
  · intro h n hn G
    rw [ceil_match, ← indep_match, ← radius_match hn]
    exact h n _ G rfl

end Sub.S2765s4
