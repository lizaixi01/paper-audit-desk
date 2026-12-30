import Mathlib
import Audit.A3491
import Audit.A3491s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s1

open Finset
open scoped Classical
open Audit.A3491
universe u

private def toDual {G : Type} [AddCommGroup G] :
    AddChar G Circle ≃+ DualGroup G where
  toEquiv := Additive.ofMul
  map_add' x y := congrArg Additive.ofMul (AddChar.mul_eq_add x y).symm

private noncomputable def dualModel (H : Type u) [AddCommGroup H] [Fintype H] :
    H ≃+ DualGroup (AddChar (Shrink.{0} H) ℂ) :=
  ((Shrink.addEquiv.{0} (α := H)).symm.trans AddChar.doubleDualEquiv).trans
    (AddChar.circleEquivComplex.symm.trans toDual)

variable {H : Type u} [AddCommGroup H] [DecidableEq H]
variable {G : Type} [AddCommGroup G]

private theorem mappedSum (e : H ≃+ DualGroup G) (X : Finset H) :
    ∑ x ∈ X.map e.toEquiv.toEmbedding, x = e (∑ x ∈ X, x) := by
  rw [Finset.sum_map, map_sum]
  rfl

private theorem mappedMem (e : H ≃+ DualGroup G) (X : Finset H) (x : H) :
    e x ∈ X.map e.toEquiv.toEmbedding ↔ x ∈ X :=
  Finset.mem_map' e.toEquiv.toEmbedding

private theorem translateMem (e : H ≃+ DualGroup G) (Γ : Finset H) (x a : H) :
    e x ∈ (Γ.map e.toEquiv.toEmbedding).image (· + e a) ↔
      ∃ y ∈ Γ, x = y + a := by
  constructor
  · intro h
    obtain ⟨z, hz, hz'⟩ := mem_image.mp h
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    exact ⟨y, hy, e.injective (by rw [map_add]; exact hz'.symm)⟩
  · rintro ⟨y, hy, rfl⟩
    exact mem_image.mpr ⟨e y, (mappedMem e Γ y).mpr hy, (map_add e y a).symm⟩

private theorem sameDissoc (e : H ≃+ DualGroup G) (Γ Δ : Finset H) :
    IsGammaDissociated (Γ.map e.toEquiv.toEmbedding) (Δ.map e.toEquiv.toEmbedding) ↔
      Audit.A3491s1.IsGammaDissociated Γ Δ := by
  unfold IsGammaDissociated Audit.A3491s1.IsGammaDissociated
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [e.surjective.forall]
  refine forall_congr' fun a => ?_
  refine (congrArg (fun c : ℕ => c ≤ 2 ^ k) ?_).to_iff
  symm
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.prodCongr e.toEquiv.finsetCongr e.toEquiv.finsetCongr) ?_
  rintro ⟨X,Y⟩
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.finsetCongr_apply, mem_filter, mem_product,
    mem_powerset, map_subset_map, disjoint_map, ← map_union, card_map, mappedSum,
    ← map_sub, translateMem, and_assoc]

private theorem sameDim (e : H ≃+ DualGroup G) (Γ S : Finset H) (d : ℕ) :
    HasGammaDim (Γ.map e.toEquiv.toEmbedding) (S.map e.toEquiv.toEmbedding) d ↔
      Audit.A3491s1.HasGammaDimension Γ S d := by
  unfold HasGammaDim Audit.A3491s1.HasGammaDimension
  rw [e.toEquiv.finsetCongr.surjective.exists, e.toEquiv.finsetCongr.surjective.forall]
  simp only [Equiv.finsetCongr_apply, map_subset_map, sameDissoc, card_map]

variable [Fintype G] [Fintype H]

private theorem sameEnergy (e : H ≃+ DualGroup G) (Γ S : Finset H) (i j : ℕ)
    (h : ¬ (i = 0 ∧ j = 0)) :
    ESharp G i j (fun x => if x ∈ S.map e.toEquiv.toEmbedding then (1 : ℝ) else 0)
      (Γ.map e.toEquiv.toEmbedding) = Audit.A3491s1.Esharp Γ S i j := by
  letI : Fintype (DualGroup G) := dualFintype G
  have hu : (univ : Finset (DualGroup G)) = univ.map e.toEquiv.toEmbedding := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    simp only [mappedMem, mem_univ]
  unfold ESharp Audit.A3491s1.Esharp
  simp only [if_neg h, hu, powersetCard_map, Finset.sum_map]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, disjoint_map, mappedSum,
    ← map_sub, mappedMem, ← map_union, Finset.prod_map, Finset.mem_map' e.toEquiv.toEmbedding]
  by_cases hd : Disjoint X Y
  · by_cases hx : (∑ x ∈ X, x) - (∑ x ∈ Y, x) ∈ Γ <;> simp only [hd, hx,
      true_and, if_true, if_false, mul_zero, mul_one]
  · simp only [hd, false_and, if_false]

private theorem energyBound (e : H ≃+ DualGroup G) (Γ S : Finset H) (i j r : ℕ) :
    ESharp G i j (fun x => if x ∈ S.map e.toEquiv.toEmbedding then (1 : ℝ) else 0)
      (Γ.map e.toEquiv.toEmbedding) ≤ (4 : ℝ) ^ r ↔
    Audit.A3491s1.Esharp Γ S i j ≤ (4 : ℝ) ^ r := by
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := h
    have hr : (1 : ℝ) ≤ 4 ^ r := one_le_pow₀ (by norm_num)
    by_cases hz : (0 : H) ∈ Γ <;> simp [ESharp, Audit.A3491s1.Esharp, hz, hr] <;> positivity
  · rw [sameEnergy e Γ S i j h]

private theorem forward (h : Audit.A3491.claim_1) : Audit.A3491s1.claim_1.{u} := by
  intro A _ _ _ Γ S k hd m i j hi hj
  let B := AddChar (Shrink.{0} A) ℂ
  letI : Fintype B := Fintype.ofFinite B
  let e : A ≃+ DualGroup B := dualModel A
  have h' := (sameDim e Γ S _).mpr hd
  have hc : S.card - k + min k S.card = (S.map e.toEquiv.toEmbedding).card := by
    rw [card_map]
    omega
  refine le_trans ((energyBound e Γ S i j _).mp (h B _ _ _ _ m i j h' hc hi hj)) ?_
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (min_le_left _ _) _)

private theorem backward (h : Audit.A3491s1.claim_1.{u}) : Audit.A3491.claim_1 := by
  intro B _ _ Γ S d k m i j hd hc hi hj
  letI : Fintype (DualGroup B) := dualFintype B
  let e : ULift.{u} (DualGroup B) ≃+ DualGroup B := AddEquiv.ulift
  obtain ⟨Γ',rfl⟩ := e.toEquiv.finsetCongr.surjective Γ
  obtain ⟨S',rfl⟩ := e.toEquiv.finsetCongr.surjective S
  simp only [Equiv.finsetCongr_apply, card_map] at hd hc ⊢
  apply (energyBound e Γ' S' i j _).mpr
  have hk : S'.card - k = d := by omega
  apply h Γ' S' k _ m i j hi hj
  rw [hk]
  exact (sameDim e Γ' S' d).mp hd

theorem solution : Audit.A3491.claim_1 ↔ Audit.A3491s1.claim_1 :=
  ⟨forward, backward⟩

end Sub.S3491s1
