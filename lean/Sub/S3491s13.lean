import Mathlib
import Audit.A3491
import Audit.A3491s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s13

open Finset
open scoped Classical
open Audit.A3491
open Audit.A3491s13

private def toDual {G : Type} [AddCommGroup G] :
    AddChar G Circle ≃+ DualGroup G where
  toEquiv := Additive.ofMul
  map_add' x y := congrArg Additive.ofMul (AddChar.mul_eq_add x y).symm

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
variable {G : Type} [AddCommGroup G] [Fintype G]

private theorem mappedMem (e : H ≃+ DualGroup G) (X : Finset H) (x : H) :
    e x ∈ X.map e.toEquiv.toEmbedding ↔ x ∈ X :=
  Finset.mem_map' e.toEquiv.toEmbedding

private noncomputable def pushWeight (e : H ≃+ DualGroup G) (w : H → ℝ)
    (x : DualGroup G) : ℝ := w (e.symm x)

private theorem pushEval (e : H ≃+ DualGroup G) (w : H → ℝ) (x : H) :
    pushWeight e w (e x) = w x := by simp [pushWeight]

private theorem sameL1 (e : H ≃+ DualGroup G) (w : H → ℝ) :
    l1NormDual G (pushWeight e w) = Audit.A3491s13.l1Norm w := by
  letI := dualFintype G
  unfold l1NormDual Audit.A3491s13.l1Norm
  symm
  simpa only [show (⇑e.toEquiv) = ⇑e from rfl, pushEval] using e.toEquiv.sum_comp (fun x => |pushWeight e w x|)

private theorem sameL2 (e : H ≃+ DualGroup G) (w : H → ℝ) :
    l2NormDual G (pushWeight e w) = l2Norm w := by
  letI := dualFintype G
  unfold l2NormDual l2Norm
  apply congrArg Real.sqrt
  symm
  simpa only [show (⇑e.toEquiv) = ⇑e from rfl, pushEval, sq_abs] using
    e.toEquiv.sum_comp (fun x => (pushWeight e w x)^2)

private theorem sameSym (e : H ≃+ DualGroup G) (Γ : Finset H) :
    IsSymmetric (Γ.map e.toEquiv.toEmbedding) ↔ symmetricSet Γ := by
  unfold IsSymmetric symmetricSet
  rw [e.surjective.forall]
  simp only [← map_neg, mappedMem]

private theorem sameSpan (e : H ≃+ DualGroup G) (L : Finset H) (x : H) :
    e x ∈ spanSigned (L.map e.toEquiv.toEmbedding) ↔ inSpan L x := by
  constructor
  · rintro ⟨c,hc,hx⟩
    refine ⟨fun y => if y ∈ L then c (e y) else 0, ?_, ?_⟩
    · intro y
      by_cases hy : y ∈ L
      · simpa only [if_pos hy] using hc (e y) ((mappedMem e L y).mpr hy)
      · simp [hy]
    · apply e.injective
      rw [hx, Finset.sum_map, map_sum]
      apply Finset.sum_congr rfl
      intro y hy
      change c (e y) • e y = e ((if y ∈ L then c (e y) else 0) • y)
      rw [if_pos hy, map_zsmul]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun z => c (e.symm z), fun _ _ => hc _, ?_⟩
    rw [map_sum, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro y _
    change e (c y • y) = c (e.symm (e y)) • e y
    rw [map_zsmul, e.symm_apply_apply]

private theorem sameCover (e : H ≃+ DualGroup G) (Γ Δ : Finset H) (d : ℕ) :
    IsCoveredBy (2 * (d : ℝ)) (Γ.map e.toEquiv.toEmbedding) (Δ.map e.toEquiv.toEmbedding)
      ↔ coveredByGamma Γ Δ (2*d) := by
  unfold IsCoveredBy coveredByGamma
  rw [e.toEquiv.finsetCongr.surjective.exists]
  simp only [e.surjective.forall, e.surjective.exists, Equiv.finsetCongr_apply,
    card_map, mappedMem, sameSpan, ← map_sub, ← map_add, e.injective.eq_iff]
  refine exists_congr fun L => and_congr ?_ Iff.rfl
  norm_cast

private theorem sameE (e : H ≃+ DualGroup G) (Γ : Finset H) (w : H → ℝ) (m : ℕ) :
    E2m G m (pushWeight e w) (Γ.map e.toEquiv.toEmbedding) =
      additiveEnergy w Γ m := by
  letI := dualFintype G
  let u := Equiv.arrowCongr (Equiv.refl (Fin m)) e.toEquiv
  have hu (x : Fin m → H) (i : Fin m) : u x i = e (x i) := rfl
  unfold E2m additiveEnergy
  rw [Fintype.sum_prod_type]
  symm
  refine Fintype.sum_equiv u _ _ fun x => Fintype.sum_equiv u _ _ fun y => ?_
  simp only [hu, pushEval, ← map_sum, ← map_sub, mappedMem, gammaIndicator]
  split <;> simp

private theorem sameHeavy (e : H ≃+ DualGroup G) (Γ : Finset H) (w : H → ℝ)
    (d : ℕ) (r : ℝ) :
    (∃ Δ : Finset (DualGroup G), (∑ x ∈ Δ, pushWeight e w x) ≥ r ∧
      IsCoveredBy (2 * (d : ℝ)) (Γ.map e.toEquiv.toEmbedding) Δ) ↔
    (∃ Δ : Finset H, r ≤ ∑ x ∈ Δ, w x ∧ coveredByGamma Γ Δ (2*d)) := by
  rw [e.toEquiv.finsetCongr.surjective.exists]
  simp only [Equiv.finsetCongr_apply, Finset.sum_map, sameCover,
    show (⇑e.toEquiv.toEmbedding) = ⇑e from rfl, pushEval, ge_iff_le]

private theorem scaleBound (m d : ℕ) : (m : ℝ) ≤ (d : ℝ) / 4 ↔ 4*m ≤ d := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), mul_comm]
  norm_cast

private theorem forward (h : Audit.A3491.claim_13) : Audit.A3491s13.claim_1 := by
  intro A _ _ _ Γ w m d n hs hw hm hn hnd hmd hl
  let B := AddChar A ℂ
  letI : Fintype B := Fintype.ofFinite B
  let e : A ≃+ DualGroup B :=
    AddChar.doubleDualEquiv.trans (AddChar.circleEquivComplex.symm.trans toDual)
  have hnw : ∀ x, 0 ≤ pushWeight e w x := fun x => hw (e.symm x)
  have hb := h B _ _ ((sameSym e Γ).mpr hs) hnw m d n hm hn hnd ((scaleBound m d).mp hmd)
  rw [sameL1, sameL2, sameHeavy, sameE] at hb
  exact hb hl

private theorem backward (h : Audit.A3491s13.claim_1) : Audit.A3491.claim_13 := by
  intro B _ _ Γ w hs hw m d n hm hn hnd hmd hl
  letI := dualFintype B
  let e := AddEquiv.refl (DualGroup B)
  have he : Γ.map e.toEquiv.toEmbedding = Γ := by
    change Γ.map (Function.Embedding.refl _) = Γ
    simp
  have hew : pushWeight e w = w := rfl
  have hb := h (DualGroup B) Γ w m d n hs hw hm hn hnd ((scaleBound m d).mpr hmd)
  rw [← sameL1 e, ← sameL2 e, ← sameHeavy e, ← sameE e, he, hew] at hb
  exact hb hl

theorem solution : Audit.A3491.claim_13 ↔ Audit.A3491s13.claim_1 := ⟨forward, backward⟩

end Sub.S3491s13
