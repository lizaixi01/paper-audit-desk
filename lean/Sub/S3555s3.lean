import Mathlib
import Audit.A3555
import Audit.A3555s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3555s3

open Audit.A3555s3 Finset
open scoped Classical

private noncomputable def L := LinearEquiv.finTwoArrow ℝ ℝ

private theorem tr (P : Finset (Fin 2 → ℝ)) (q : Fin 2 → ℝ) :
    borosFurediTriangleCount (P.map L.toEquiv.toEmbedding) (L q) =
      ((P.powersetCard 3).filter (fun T : Finset (Fin 2 → ℝ) => q ∈ convexHull ℝ (T : Set (Fin 2 → ℝ)))).card := by
  unfold borosFurediTriangleCount
  simp only [bind_pure_comp,Finset.fmap_def]
  rw [filter_image]
  erw [card_image_of_injective _ (show Function.Injective (fun x : Finset (ℝ × ℝ) => (x : Set (ℝ × ℝ))) from Finset.coe_injective)]
  rw [powersetCard_map,filter_map,card_map]
  apply congrArg Finset.card
  refine filter_congr ?_
  intro T _
  change L q ∈ convexHull ℝ (↑(T.map L.toEquiv.toEmbedding) : Set (ℝ × ℝ)) ↔ _
  rw [coe_map]
  change L.toLinearMap q ∈ convexHull ℝ (L.toLinearMap '' (T : Set (Fin 2 → ℝ))) ↔ _
  rw [← LinearMap.image_convexHull]
  constructor
  · rintro ⟨p,hp,h⟩
    exact (L.injective h) ▸ hp
  · exact fun h => ⟨q,h,rfl⟩

theorem solution : Audit.A3555.claim_3 ↔ Audit.A3555s3.claim_1 := by
  constructor
  · intro H ε hε
    obtain ⟨N,h⟩ := H ε hε
    refine ⟨N,?_⟩
    rintro n hn P rfl
    let U := P.map L.symm.toEquiv.toEmbedding
    have c : U.card = P.card := card_map _
    have back : U.map L.toEquiv.toEmbedding = P := by
      ext x
      simp only [U,mem_map,LinearEquiv.coe_toEquiv,Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        simpa only [LinearEquiv.apply_symm_apply] using hy
      · intro hx
        exact ⟨_,⟨_,hx,rfl⟩,L.apply_symm_apply _⟩
    obtain ⟨q,hq⟩ := h U (by rwa [c])
    refine ⟨L q,?_⟩
    rw [← tr,c,back] at hq
    exact hq
  · intro H ε hε
    obtain ⟨N,h⟩ := H ε hε
    refine ⟨N,?_⟩
    intro P hn
    obtain ⟨q,hq⟩ := h P.card hn (P.map L.toEquiv.toEmbedding) (card_map _)
    refine ⟨L.symm q,?_⟩
    rw [← tr,L.apply_symm_apply]
    exact hq

end Sub.S3555s3
