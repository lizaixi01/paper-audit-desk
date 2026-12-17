import Mathlib
import Audit.A3808
import Audit.A3808s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3808s10

open Finset Matrix

private theorem laplacian_agrees {n : ℕ} (G : Audit.A3808.GrGraph n) :
    Audit.A3808.grLaplacian G = Audit.A3808s10.laplacian G.weight := by
  ext i j
  unfold Audit.A3808.grLaplacian Audit.A3808s10.laplacian
  rw [Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl, G.zeroLoop, sub_zero]
  · rw [if_neg h, if_neg h, zero_sub]

private theorem resistance_agrees {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) :
    Audit.A3808.grResistance P u v =
      Audit.A3808s10.incidentDifference u v ⬝ᵥ P.mulVec (Audit.A3808s10.incidentDifference u v) := by
  unfold Audit.A3808.grResistance Audit.A3808.grQuadratic
    Audit.A3808.grVertexDifference Audit.A3808s10.incidentDifference Matrix.mulVec dotProduct
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3808.claim_10 ↔ Audit.A3808s10.claim_1 := by
  unfold Audit.A3808.claim_10 Audit.A3808.grPrintedResistanceLower Audit.A3808s10.claim_1
  dsimp only
  constructor
  · intro first n W hn hsym hdiag hpos hpath w hw ⟨⟨⟨i,j⟩,he⟩,hupper⟩ P h1 h2 h3 h4 u v
    let G : Audit.A3808.GrGraph n := ⟨W,hsym,hdiag,hpos⟩
    have hp : Audit.A3808.grMoorePenrose (Audit.A3808.grLaplacian G) P := by
      unfold Audit.A3808.grMoorePenrose
      rw [laplacian_agrees]
      exact ⟨h1,h2,h3,h4⟩
    have hmax : Audit.A3808.grMaxConductance G w :=
      ⟨hw,fun a b => hupper ⟨(a,b),rfl⟩,i,j,he⟩
    exact (first n G P w ⟨hn,hpath⟩ hmax hp u v).trans_eq (resistance_agrees P u v)
  · intro second n G P w ⟨hn,hpath⟩ ⟨hw,hupper,i,j,he⟩ hp u v
    unfold Audit.A3808.grMoorePenrose at hp
    rw [laplacian_agrees] at hp
    have hmax : IsGreatest (Set.range (fun e : Fin n × Fin n => G.weight e.1 e.2)) w := by
      refine ⟨⟨(i,j),he⟩,?_⟩
      rintro _ ⟨⟨a,b⟩,rfl⟩
      exact hupper a b
    rw [resistance_agrees]
    exact second n G.weight hn G.symmetric G.zeroLoop G.nonnegative hpath w hw hmax
      P hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 u v

end Sub.S3808s10
