import Mathlib
import Audit.A3491
import Audit.A3491s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s15

open Finset
open scoped Classical
open Audit.A3491 Audit.A3491s15

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private noncomputable def chars (A : Type) [AddCommGroup A] [Fintype A] :
    DualGroup A ≃+ AddChar A ℂ :=
  let e : DualGroup A ≃+ AddChar A Circle :=
    { toEquiv := Additive.toMul
      map_add' := fun x y => AddChar.mul_eq_add (Additive.toMul x) (Additive.toMul y) }
  e.trans AddChar.circleEquivComplex

private theorem charPowers (γ : AddChar G ℂ) (n : ℤ) : γ ^ n = n • γ := by
  rfl

private theorem sameSpectrum (A : Finset G) (η : ℝ) :
    spectrumSet A η = (↑((DeltaEtaSet G η A).map (chars G).toEquiv.toEmbedding) :
      Set (AddChar G ℂ)) := by
  ext γ
  obtain ⟨x,rfl⟩ := (chars G).surjective γ
  have hmem (X : Finset (DualGroup G)) :
      chars G x ∈ X.map (chars G).toEquiv.toEmbedding ↔ x ∈ X := mem_map' _
  have hi : l1Norm G (indFun A) = (A.card : ℝ) := by
    simp only [l1Norm, indFun, apply_ite norm, norm_one, norm_zero, sum_ite_mem, univ_inter]
    simp
  have hf : fourierTransform G (indFun A) x = fourierIndicator A (chars G x) := by
    simp only [fourierTransform, fourierIndicator, indFun, ite_mul, one_mul, zero_mul]
    rfl
  simp only [spectrumSet, Set.mem_setOf_eq, Finset.mem_coe, hmem, DeltaEtaSet,
    Finset.mem_filter, mem_univ, true_and]
  change _ ↔ η * l1Norm G (indFun A) ≤ ‖fourierTransform G (indFun A) x‖
  rw [hi,hf]

private theorem sameSpan (L : Finset (DualGroup G)) (x : DualGroup G) :
    x ∈ spanSigned L ↔
    ∃ c : AddChar G ℂ → ℤ, (∀ a ∈ L.map (chars G).toEquiv.toEmbedding,
      c a = -1 ∨ c a = 0 ∨ c a = 1) ∧
      chars G x = ∏ a ∈ L.map (chars G).toEquiv.toEmbedding, a ^ c a := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨fun a => f ((chars G).symm a), ?_, ?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
      change f ((chars G).symm (chars G b)) = -1 ∨
        f ((chars G).symm (chars G b)) = 0 ∨ f ((chars G).symm (chars G b)) = 1
      rw [AddEquiv.symm_apply_apply]
      exact hf b hb
    · rw [Finset.prod_map, AddChar.prod_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change chars G (f a • a) = chars G a ^ f ((chars G).symm (chars G a))
      rw [charPowers, AddEquiv.symm_apply_apply, map_zsmul]
  · rintro ⟨c,hc,hx⟩
    refine ⟨fun a => c (chars G a), fun a ha => hc (chars G a)
      (mem_map.mpr ⟨a,ha,rfl⟩), (chars G).injective ?_⟩
    rw [hx, Finset.prod_map, AddChar.prod_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [charPowers, map_zsmul]
    rfl

private theorem sameCover (Δ : Finset (DualGroup G)) (r : ℝ) :
    IsCovered r Δ ↔
      ∃ d : ℕ, isCovered (G := G) (↑(Δ.map (chars G).toEquiv.toEmbedding)) d ∧ (d : ℝ) ≤ r := by
  constructor
  · rintro ⟨L,hL,hx⟩
    refine ⟨L.card, ⟨L.map (chars G).toEquiv.toEmbedding, by simp, ?_⟩, hL⟩
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact (sameSpan L y).mp (hx y hy)
  · rintro ⟨d,⟨K,hK,hx⟩,hd⟩
    obtain ⟨L,rfl⟩ := (chars G).toEquiv.finsetCongr.surjective K
    rw [Equiv.finsetCongr_apply, card_map] at hK
    refine ⟨L, le_trans (by exact_mod_cast hK : (L.card : ℝ) ≤ d) hd, ?_⟩
    intro x h
    exact (sameSpan L x).mpr (hx (chars G x) (mem_map.mpr ⟨x,h,rfl⟩))

private theorem sameSize (Δ : Finset (DualGroup G)) :
    (↑(Δ.map (chars G).toEquiv.toEmbedding) : Set (AddChar G ℂ)).ncard = Δ.card := by
  rw [Set.ncard_coe_finset, card_map]

private theorem forward (h : Audit.A3491.claim_15) : Audit.A3491s15.claim_1 := by
  obtain ⟨c,C,hc,hC,h⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  intro A _ _ _ S η hη hu hS
  obtain ⟨Δ,hΔ,hw,hcov⟩ := h A S η hS hη hu
  obtain ⟨d,hcov,hd⟩ := (sameCover Δ _).mp hcov
  refine ⟨↑(Δ.map (chars A).toEquiv.toEmbedding), d, ?_, ?_, hcov, hd⟩
  · rwa [sameSpectrum, Finset.coe_subset, map_subset_map]
  · rw [sameSpectrum, sameSize, sameSize]
    exact hw

private theorem backward (h : Audit.A3491s15.claim_1) : Audit.A3491.claim_15 := by
  obtain ⟨c,C,hc,hC,h⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  intro A _ _ S η hS hη hu
  obtain ⟨D,d,hD,hw,hcov,hd⟩ := h A S η hη hu hS
  obtain ⟨Δ,hΔ⟩ := (chars A).toEquiv.finsetCongr.surjective D.toFinset
  have hΔ' : (↑(Δ.map (chars A).toEquiv.toEmbedding) : Set (AddChar A ℂ)) = D := by
    rw [← Equiv.finsetCongr_apply, hΔ, Set.coe_toFinset]
  rw [← hΔ',sameSpectrum, Finset.coe_subset, map_subset_map] at hD
  rw [← hΔ',sameSpectrum,sameSize,sameSize] at hw
  refine ⟨Δ,hD,hw,(sameCover Δ _).mpr ⟨d,?_,hd⟩⟩
  rwa [hΔ']

theorem solution : Audit.A3491.claim_15 ↔ Audit.A3491s15.claim_1 := ⟨forward,backward⟩

end Sub.S3491s15
