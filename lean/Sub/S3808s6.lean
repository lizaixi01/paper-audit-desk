import Mathlib
import Audit.A3808
import Audit.A3808s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3808s6

open Finset Matrix

private theorem laplacian_agrees {n : ℕ} (G : Audit.A3808.GrGraph n) :
    Audit.A3808.grLaplacian G = Audit.A3808s6.laplacian G.weight := by
  ext i j
  unfold Audit.A3808.grLaplacian Audit.A3808s6.laplacian
  rw [Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl, G.zeroLoop, sub_zero]
  · rw [if_neg h, if_neg h, zero_sub]

private theorem resistance_agrees {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) :
    Audit.A3808.grResistance P u v =
      Audit.A3808s6.vertexDifference u v ⬝ᵥ P.mulVec (Audit.A3808s6.vertexDifference u v) := by
  unfold Audit.A3808.grResistance Audit.A3808.grQuadratic
    Audit.A3808.grVertexDifference Audit.A3808s6.vertexDifference Matrix.mulVec dotProduct
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

open scoped Classical

private theorem approximation_agrees {n : ℕ} (G : Audit.A3808.GrGraph n)
    (P : Audit.A3808.GrMatrix n) (Z : Audit.A3808.GrEdge n → ℝ) (α : ℝ) :
    Audit.A3808.grApproxResistance G P Z α ↔ Audit.A3808s6.approximation G.weight P Z α := by
  unfold Audit.A3808.grApproxResistance Audit.A3808s6.approximation Audit.A3808.grTrueWeight
    Audit.A3808s6.resistance
  change (_ ∧ _) ↔ (_ ∧ _)
  have h (e : Audit.A3808.GrEdge n) := resistance_agrees P e.1 e.2
  have sum_eq : (∑ e ∈ Audit.A3808.grEdges G, G.weight e.1 e.2 * Audit.A3808.grResistance P e.1 e.2) =
      ∑ e ∈ Audit.A3808.grEdges G, G.weight e.1 e.2 *
        (Audit.A3808s6.vertexDifference e.1 e.2 ⬝ᵥ P.mulVec
          (Audit.A3808s6.vertexDifference e.1 e.2)) :=
    Finset.sum_congr rfl fun e _ => congrArg (G.weight e.1 e.2 * ·) (h e)
  rw [sum_eq]
  exact and_congr (forall_congr' fun e => by rw [h e] <;> rfl) Iff.rfl

private theorem sampled_agrees {n q : ℕ} (G : Audit.A3808.GrGraph n) (Z : Audit.A3808.GrEdge n → ℝ)
    (s : Fin q → Audit.A3808.GrActualEdge G) (e : Audit.A3808.GrEdge n) :
    Audit.A3808.grReweight G (Audit.A3808.grDensity G Z) s e =
      Audit.A3808s6.sampledWeight (W := G.weight) (Audit.A3808s6.samplingLaw G.weight Z) s e := by
  unfold Audit.A3808.grReweight Audit.A3808s6.sampledWeight
  change (∑ i, if (s i).val = e then G.weight e.1 e.2 / ((q : ℝ) * Audit.A3808.grDensity G Z e)
    else 0) = ((Finset.univ.filter (fun i => (s i).val = e)).card : ℝ) *
      G.weight e.1 e.2 / ((q : ℝ) * Audit.A3808.grDensity G Z e)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

private theorem mass_agrees {n q : ℕ} (G : Audit.A3808.GrGraph n)
    (Z : Audit.A3808.GrEdge n → ℝ) (δ : ℝ) :
    Audit.A3808.grSamplingProbability G (q := q) (Audit.A3808.grDensity G Z)
      (fun s => Audit.A3808.grInverseSpectral G (Audit.A3808.grReweight G (Audit.A3808.grDensity G Z) s) δ) =
        Audit.A3808s6.successMass (q := q) G.weight Z δ := by
  unfold Audit.A3808.grSamplingProbability Audit.A3808s6.successMass
  refine Finset.sum_congr rfl fun s _ => ?_
  let old := Audit.A3808.grInverseSpectral G (Audit.A3808.grReweight G (Audit.A3808.grDensity G Z) s) δ
  let new := Audit.A3808s6.printedGuarantee (W := G.weight) (Audit.A3808s6.samplingLaw G.weight Z) s δ
  let w := ∏ i, Audit.A3808.grDensity G Z (s i).val
  change (if old then w else 0) = (if new then w else 0)
  have h : old ↔ new := by
    unfold old new Audit.A3808.grInverseSpectral Audit.A3808s6.printedGuarantee
      Audit.A3808.grEdgeEnergy Audit.A3808s6.energy Audit.A3808.grTrueWeight
    have hw := funext fun e => sampled_agrees G Z s e
    rw [hw]
    rfl
  by_cases ho : old
  · rw [if_pos ho, if_pos (h.mp ho)]
  · rw [if_neg ho, if_neg (mt h.mpr ho)]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3808.claim_6 ↔ Audit.A3808s6.claim_1 := by
  unfold Audit.A3808.claim_6 Audit.A3808.grPrintedCorollarySix Audit.A3808s6.claim_1
  dsimp only
  constructor
  · rintro ⟨C,hC,N,first⟩
    refine ⟨C,N,hC,?_⟩
    intro n hn W hpos hsym hloop hnonneg hc P h₁ h₂ h₃ h₄ ε α hlo hhi ha Z hz q hq hqeq
    let G : Audit.A3808.GrGraph n := ⟨W,hsym,hloop,hnonneg⟩
    have hP : Audit.A3808.grMoorePenrose (Audit.A3808.grLaplacian G) P := by
      unfold Audit.A3808.grMoorePenrose
      rw [laplacian_agrees]
      exact ⟨h₁,h₂,h₃,h₄⟩
    rw [← mass_agrees (q := q) G Z]
    exact first n G P Z ε α q hn ⟨hpos,hc⟩ hP hq hlo hhi ha hqeq
      ((approximation_agrees G P Z α).mpr hz)
  · rintro ⟨C,N,hC,second⟩
    refine ⟨C,hC,N,?_⟩
    intro n G P Z ε α q hn ⟨hpos,hc⟩ hP hq hlo hhi ha hqeq hz
    unfold Audit.A3808.grMoorePenrose at hP
    rw [laplacian_agrees] at hP
    rw [mass_agrees]
    exact second n hn G.weight hpos G.symmetric G.zeroLoop G.nonnegative hc
      P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 ε α hlo hhi ha Z ((approximation_agrees G P Z α).mp hz) q hq hqeq

end Sub.S3808s6
