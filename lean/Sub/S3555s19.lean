import Mathlib
import Audit.A3555
import Audit.A3555s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3555s19

open MeasureTheory Audit.A3555 Audit.A3555s19
open scoped Classical

private theorem sameAtoms {V : Type} [MeasurableSpace V] (μ : Measure V) :
    NoAtoms μ ↔ IsNonAtomicMeasure μ := by
  rw [noAtoms_iff_forall_exists]
  constructor
  · intro h s hs hp
    obtain ⟨t,sub,meas,ht⟩ := h s hs hp
    exact ⟨t,meas,sub,ht⟩
  · intro h s hs hp
    obtain ⟨t,meas,sub,ht⟩ := h s hs hp
    exact ⟨t,sub,meas,ht⟩

private theorem sameDensity {V : Type} [MeasurableSpace V] (μ : Measure V)
    (h : ℕ) (E : Set (Finset V)) (F : Set (Set V))
    (he : ∀ e : Finset V, e ∈ E ↔ (e : Set V) ∈ F) :
    {v : Fin h → V | Finset.univ.image v ∈ E} = edgeTupleSet h F ∧
    hypergraphDensity μ h E = Audit.A3555s19.edgeDensity μ h F ∧
    ∀ X : Fin h → Set V, Audit.A3555.edgeDensity μ E X = restrictedEdgeDensity μ h F X := by
  have tuple (v : Fin h → V) : Finset.univ.image v ∈ E ↔ Set.range v ∈ F := by
    rw [he, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have all : {v : Fin h → V | Finset.univ.image v ∈ E} =
      edgeTupleSet h F := Set.ext tuple
  refine ⟨all,?_,?_⟩
  · unfold hypergraphDensity hypergraphMeas
    rw [all]
    rfl
  · intro X
    have rest : {v : Fin h → V | (∀ i, v i ∈ X i) ∧ Finset.univ.image v ∈ E} =
        vertexTupleSet h F X := Set.ext fun v => and_congr_right fun _ => tuple v
    unfold Audit.A3555.edgeDensity nuMeas
    rw [rest]
    rfl

private theorem sameRegular {V : Type} [MeasurableSpace V] (μ : Measure V)
    (h : ℕ) (E : Set (Finset V)) (F : Set (Set V))
    (hd : ∀ Y : Fin h → Set V, Audit.A3555.edgeDensity μ E Y = restrictedEdgeDensity μ h F Y)
    (γ δ : ℝ) (X : Fin h → Set V) :
    Audit.A3555.IsSuperregular μ E X γ δ ↔ Audit.A3555s19.IsSuperregular μ h F γ δ X := by
  constructor
  · intro hx Y hy sub mass
    rw [← hd]
    exact hx Y hy sub mass
  · intro hx Y hy sub mass
    rw [hd]
    exact hx Y hy sub mass

theorem solution : Audit.A3555.claim_19 ↔ Audit.A3555s19.claim_1 := by
  constructor
  · intro main γ δ gp dp h hp
    obtain ⟨α,pos,bound⟩ := main γ δ gp dp h hp
    refine ⟨α,pos,?_⟩
    intro V _ F μ uniform finite atom measurable high
    have : IsFiniteMeasure μ := ⟨finite⟩
    have : NoAtoms μ := (sameAtoms μ).mpr atom
    have mass : 0 < (μ Set.univ).toReal := by
      by_contra! small
      have zero := le_antisymm small ENNReal.toReal_nonneg
      simp only [Audit.A3555s19.edgeDensity,measureValue,zero,zero_pow hp.ne',div_zero] at high
      linarith
    let E : Set (Finset V) := {e | (e : Set V) ∈ F}
    have cards : ∀ e ∈ E, e.card = h := by
      intro e he
      exact (Set.ncard_coe_finset e).symm.trans (uniform e he).2
    obtain ⟨eq,d,r⟩ := sameDensity μ h E F (fun _ => Iff.rfl)
    obtain ⟨X,meas,disj,reg,large⟩ := bound V μ mass E cards (eq.symm ▸ measurable) (d.symm ▸ high)
    exact ⟨X,meas,fun i j hij => disj hij,(sameRegular μ h E F r γ δ X).mp reg,large⟩
  · intro main γ δ gp dp h hp
    obtain ⟨α,pos,bound⟩ := main γ δ gp dp h hp
    refine ⟨α,pos,?_⟩
    intro V _ μ _ _ _ E uniform measurable high
    let F : Set (Set V) := {s | ∃ e ∈ E, (e : Set V) = s}
    have cards : IsUniformHypergraph h F := by
      rintro _ ⟨e,he,rfl⟩
      exact ⟨e.finite_toSet,(Set.ncard_coe_finset e).trans (uniform e he)⟩
    have agree : ∀ e : Finset V, e ∈ E ↔ (e : Set V) ∈ F := by
      intro e
      refine ⟨fun he => ⟨e,he,rfl⟩,?_⟩
      rintro ⟨a,ha,eq⟩
      exact Finset.coe_injective eq ▸ ha
    obtain ⟨eq,d,r⟩ := sameDensity μ h E F agree
    obtain ⟨X,meas,disj,reg,large⟩ := bound V F μ cards (measure_lt_top _ _)
      ((sameAtoms μ).mp inferInstance) (eq ▸ measurable) (d ▸ high)
    exact ⟨X,meas,fun {i j} hij => disj i j hij,(sameRegular μ h E F r γ δ X).mpr reg,large⟩

end Sub.S3555s19
