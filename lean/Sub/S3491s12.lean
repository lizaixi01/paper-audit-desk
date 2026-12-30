import Mathlib
import Audit.A3491
import Audit.A3491s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s12

open Finset
open scoped Classical
open Audit.A3491
open Audit.A3491s12 hiding dualFintype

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

private theorem sameL2 (e : H ≃+ DualGroup G) (w : H → ℝ) :
    l2NormDual G (pushWeight e w) = l2norm H w := by
  letI := dualFintype G
  unfold l2NormDual l2norm
  apply congrArg Real.sqrt
  symm
  simpa only [show (⇑e.toEquiv) = ⇑e from rfl, pushEval] using
    e.toEquiv.sum_comp (fun x => (pushWeight e w x)^2)

private theorem sameE (e : H ≃+ DualGroup G) (Γ : Finset H) (w : H → ℝ) (m : ℕ) :
    E2m G m (pushWeight e w) (Γ.map e.toEquiv.toEmbedding) =
      energy H m w Γ := by
  letI := dualFintype G
  let u := Equiv.arrowCongr (Equiv.refl (Fin m)) e.toEquiv
  have hu (x : Fin m → H) (i : Fin m) : u x i = e (x i) := rfl
  unfold E2m energy
  rw [Fintype.sum_prod_type]
  symm
  refine Fintype.sum_equiv u _ _ fun x => Fintype.sum_equiv u _ _ fun y => ?_
  simp only [hu, pushEval, ← map_sum, ← map_sub, mappedMem, charFun]
  split <;> simp

private noncomputable def complexModel (A : Type) [AddCommGroup A] [Fintype A] :
    letI : AddCommGroup (dualGroup A) := dualAddCommGroup A
    dualGroup A ≃+ DualGroup A := by
  letI : AddCommGroup (dualGroup A) := dualAddCommGroup A
  let u : dualGroup A ≃+ AddChar A ℂ :=
    { toEquiv := Additive.toMul
      map_add' := fun x y => AddChar.mul_eq_add (Additive.toMul x) (Additive.toMul y) }
  exact u.trans (AddChar.circleEquivComplex.symm.trans toDual)

private theorem restrictSum (Γ : Finset H) (w : H → ℝ) (i j : ℕ) :
    restrictedEnergy H i j w Γ =
      ∑ X ∈ (univ : Finset H).powersetCard i,
        ∑ Y ∈ (univ : Finset H).powersetCard j,
          if Disjoint X Y ∧ (∑ x ∈ X, x) - (∑ y ∈ Y, y) ∈ Γ then
            ∏ z ∈ X ∪ Y, w z else 0 := by
  unfold restrictedEnergy
  rw [Fintype.sum_prod_type]
  simp only [powersetCard_eq_filter, powerset_univ, sum_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hx : X.card = i
  · simp only [hx, if_true, true_and]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hy : Y.card = j <;> by_cases hd : Disjoint X Y <;>
      by_cases hm : (∑ x ∈ X, x) - (∑ y ∈ Y, y) ∈ Γ <;> simp [hy,hd,hm,charFun]
  · simp [hx]

private theorem mappedSum (e : H ≃+ DualGroup G) (X : Finset H) :
    ∑ x ∈ X.map e.toEquiv.toEmbedding, x = e (∑ x ∈ X, x) := by
  rw [Finset.sum_map, map_sum]
  rfl

private theorem sameSharp (e : H ≃+ DualGroup G) (Γ : Finset H) (w : H → ℝ)
    (i j : ℕ) (h : ¬ (i = 0 ∧ j = 0)) :
    ESharp G i j (pushWeight e w) (Γ.map e.toEquiv.toEmbedding) =
      restrictedEnergy H i j w Γ := by
  letI : Fintype (DualGroup G) := dualFintype G
  have hu : (univ : Finset (DualGroup G)) = univ.map e.toEquiv.toEmbedding := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    simp only [mappedMem, mem_univ]
  rw [restrictSum]
  unfold ESharp
  simp only [if_neg h, hu, powersetCard_map, Finset.sum_map]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, disjoint_map, mappedSum,
    ← map_sub, mappedMem, ← map_union, Finset.prod_map,
    show (⇑e.toEquiv.toEmbedding) = ⇑e from rfl, pushEval]

private theorem sameTranslate (e : H ≃+ DualGroup G) (Γ : Finset H) (a : H) :
    (Γ.map e.toEquiv.toEmbedding).image (· + e a) =
      (translateSet H Γ a).map e.toEquiv.toEmbedding := by
  simp only [translateSet, Finset.map_eq_image, image_image, Function.comp_def,
    show (⇑e.toEquiv.toEmbedding) = ⇑e from rfl, map_add]

private theorem sameSup (e : H ≃+ DualGroup G) (Γ : Finset H) (w : H → ℝ)
    (i j : ℕ) (hΓ : Γ.Nonempty) :
    (⨆ z : DualGroup G, ESharp G i j (pushWeight e w)
      ((Γ.map e.toEquiv.toEmbedding).image (· + z))) =
    ⨆ a : H, restrictedEnergy H i j w (translateSet H Γ a) := by
  rw [← e.surjective.iSup_comp]
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := h
    obtain ⟨x,hx⟩ := hΓ
    have h0 : (0 : H) ∈ translateSet H Γ (-x) :=
      Finset.mem_image.mpr ⟨x,hx, add_neg_cancel x⟩
    simp only [ESharp, and_self, if_true, ciSup_const]
    apply le_antisymm
    · apply le_ciSup_of_le (Finite.bddAbove_range _) (-x)
      simp [restrictSum,h0]
    · apply ciSup_le
      intro a
      by_cases ha : (0 : H) ∈ translateSet H Γ a <;> simp [restrictSum, ha]
  · apply iSup_congr
    intro a
    rw [sameTranslate, sameSharp e _ w i j h]

private def originalBound (Γ : Finset (DualGroup G)) (ω : DualGroup G → ℝ) (m : ℕ) : Prop :=
  E2m G m ω Γ ≤
    (2 : ℝ) ^ (4 * m) * ((Nat.factorial m : ℝ) ^ 2) * (l2NormDual G ω) ^ (2 * m) *
      ∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
        ((l2NormDual G ω) ^ (-((t₁ + t₂ : ℕ) : ℤ)) /
          Real.sqrt ((Nat.factorial (m - t₁) : ℝ) * (Nat.factorial (m - t₂) : ℝ))) *
          (⨆ lam : DualGroup G, ESharp G t₁ t₂ ω (Γ.image (· + lam)))

private def secondBound (Γ : Finset H) (ω : H → ℝ) (m : ℕ) : Prop :=
  energy H m ω Γ ≤
    (2 : ℝ) ^ (4 * m) * ((m.factorial : ℝ)) ^ 2 * (l2norm H ω) ^ (2 * m) *
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        (l2norm H ω) ^ (-((i : ℝ) + (j : ℝ))) /
          Real.sqrt (((m - i).factorial : ℝ) * ((m - j).factorial : ℝ)) *
          ⨆ a : H, restrictedEnergy H i j ω (translateSet H Γ a)

private theorem powers (x : ℝ) (i j : ℕ) :
    x ^ (-((i + j : ℕ) : ℤ)) = x ^ (-((i : ℝ) + (j : ℝ))) := by
  rw [← Real.rpow_intCast]
  push_cast
  rfl

private theorem sameBound (e : H ≃+ DualGroup G) (Γ : Finset H) (w : H → ℝ)
    (m : ℕ) (hΓ : Γ.Nonempty) :
    originalBound (Γ.map e.toEquiv.toEmbedding) (pushWeight e w) m ↔ secondBound Γ w m := by
  unfold originalBound secondBound
  simp only [sameE, sameL2, powers, fun i j => sameSup e Γ w i j hΓ]

private theorem trivialEmpty (w : H → ℝ) (m : ℕ) :
    secondBound ∅ w m := by
  simp [secondBound, energy, charFun, translateSet, restrictedEnergy]

private theorem trivialZero (Γ : Finset H) (m : ℕ) (hm : 2 ≤ m) :
    secondBound Γ (fun _ => 0) m := by
  have h : 0 < m := by omega
  haveI : NeZero m := ⟨h.ne'⟩
  simp [secondBound, energy, l2norm, h.ne']

private theorem originalEmpty (w : DualGroup G → ℝ) (m : ℕ) :
    originalBound ∅ w m := by
  letI := dualFintype G
  have hw : 0 ≤ l2NormDual G w := Real.sqrt_nonneg _
  simp only [originalBound, E2m, notMem_empty, if_false, sum_const_zero]
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
  refine mul_nonneg (by positivity) ?_
  apply le_ciSup_of_le (Finite.bddAbove_range _) 0
  simp [ESharp]
  split <;> simp

private theorem forward (h : Audit.A3491.claim_12) : Audit.A3491s12.claim_1 := by
  intro B _ _
  letI : Fintype (dualGroup B) := Audit.A3491s12.dualFintype B
  letI : AddCommGroup (dualGroup B) := dualAddCommGroup B
  letI : DecidableEq (dualGroup B) := Classical.typeDecidableEq _
  intro Γ w hw m hm
  change secondBound Γ w m
  rcases Γ.eq_empty_or_nonempty with rfl | hΓ
  · exact trivialEmpty w m
  by_cases hw' : ∃ x, w x ≠ 0
  · let e : dualGroup B ≃+ DualGroup B := complexModel B
    apply (sameBound e Γ w m hΓ).mp
    obtain ⟨x,hx⟩ := hw'
    exact h B _ (pushWeight e w) (fun y => hw (e.symm y)) ⟨e x, by rwa [pushEval]⟩ m hm
  · push Not at hw'
    rw [show w = (fun _ => 0) from funext hw']
    exact trivialZero Γ m hm

private theorem backward (h : Audit.A3491s12.claim_1) : Audit.A3491.claim_12 := by
  intro B _ _ Γ w hw _ m hm
  letI : Fintype (dualGroup B) := Audit.A3491s12.dualFintype B
  letI : AddCommGroup (dualGroup B) := dualAddCommGroup B
  letI : DecidableEq (dualGroup B) := Classical.typeDecidableEq _
  let e : dualGroup B ≃+ DualGroup B := complexModel B
  obtain ⟨Δ,rfl⟩ := e.toEquiv.finsetCongr.surjective Γ
  change originalBound (Δ.map e.toEquiv.toEmbedding) w m
  rcases Δ.eq_empty_or_nonempty with rfl | hΔ
  · rw [Finset.map_empty]
    exact originalEmpty w m
  let v : dualGroup B → ℝ := fun x => w (e x)
  have hv : pushWeight e v = w := by
    funext x
    simp [pushWeight, v]
  rw [← hv]
  exact (sameBound e Δ v m hΔ).mpr (h B Δ v (fun x => hw (e x)) m hm)

theorem solution : Audit.A3491.claim_12 ↔ Audit.A3491s12.claim_1 := ⟨forward,backward⟩

end Sub.S3491s12
