import Mathlib
import Audit.A3491
import Audit.A3491s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s10

open Finset
open scoped Classical
open Audit.A3491 Audit.A3491s10

variable {G : Type} [AddCommGroup G] [Fintype G]

private noncomputable def chars (A : Type) [AddCommGroup A] [Fintype A] :
    DualGroup A ≃ AddChar A ℂ := Additive.toMul.trans AddChar.circleEquivComplex.toEquiv

private theorem sameFT (f : G → ℂ) (γ : DualGroup G) :
    FT f (chars G γ) = fourierTransform G f γ := by
  rfl

private theorem sameConv (f g : G → ℂ) :
    conv f g = convFun G f g := by
  ext x
  unfold conv convFun
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ ?_
  intro y
  change f y * g (x - y) = f (x - (x - y)) * g (x - y)
  rw [sub_sub_cancel]

private theorem sameInd (B : Finset G) : charC (B : Set G) = indFun B := by
  funext x
  by_cases hx : x ∈ B <;> simp [charC, indFun, hx]

private theorem sameSum (Γ : Finset (DualGroup G)) (f : G → ℂ) :
    (∑ γ : AddChar G ℂ, charR (↑(Γ.map (chars G).toEmbedding)) γ * ‖FT f γ‖^2) =
    ∑ γ ∈ Γ, ‖fourierTransform G f γ‖^2 := by
  simp only [charR, Set.indicator, Finset.mem_coe, ite_mul, one_mul, zero_mul,
    sum_ite_mem, univ_inter, Finset.sum_map]
  rfl

private theorem sameLarge (Γ : Finset (DualGroup G)) (f : G → ℂ) (r : ℝ) :
    (∀ γ ∈ (↑(Γ.map (chars G).toEmbedding) : Set (AddChar G ℂ)), ‖FT f γ‖ ≥ r) ↔
      (∀ γ ∈ Γ, ‖fourierTransform G f γ‖ ≥ r) := by
  rw [(chars G).surjective.forall]
  simp only [Finset.mem_coe, sameFT,
    show ∀ x, chars G x ∈ Γ.map (chars G).toEmbedding ↔ x ∈ Γ from fun _ => mem_map' _]

private theorem sameBoundary (B C : Finset G) :
    ({z : G | ∃ a ∈ (C : Set G), ∃ b ∈ (C : Set G), ∃ c ∈ (B : Set G), a + b + c = z} \
      (B : Set G)).ncard = (sumset2 (sumset2 C C) B \ B).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp only [Set.mem_sdiff, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_sdiff,
    sumset2, mem_image₂]
  apply and_congr_left'
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,rfl⟩
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
    exact ⟨a,ha,b,hb,c,hc,rfl⟩

private noncomputable def extR (B : Finset G) (f : B → ℝ) (x : G) : ℝ :=
  if hx : x ∈ B then f ⟨x,hx⟩ else 0

private theorem extC (B : Finset G) (f : B → ℝ) :
    (fun x : G => (extR B f x : ℂ)) = extendZero B (fun x => (f x : ℂ)) := by
  funext x
  by_cases hx : x ∈ B <;> simp [extR, extendZero, hx]

private theorem sameSym (B : Finset G) : Symm (B : Set G) ↔ IsSymmetric B := Iff.rfl
private theorem sameTop (f : G → ℂ) : linfn f = linfNorm G f := rfl
private theorem sameOne (f : G → ℂ) : l1n f = l1Norm G f := rfl

private def original (B B' : Finset G) (Γ : Finset (DualGroup G)) (f : B → ℝ) (ν : ℝ) : Prop :=
    let fExt : G → ℂ := extendZero B (fun x => (f x : ℂ))
    let α : ℝ := l1Norm G fExt / (B.card : ℝ)
    let fBal : G → ℂ := fun x => fExt x - (α : ℂ) * indFun B x
    (∑ γ ∈ Γ, ‖fourierTransform G fBal γ‖ ^ 2) ≥ ν * α * l1Norm G fExt * (Fintype.card G : ℝ) →
    IsSymmetric B' →
    (∀ γ ∈ Γ, ‖fourierTransform G (indFun B') γ‖ ≥ (2 : ℝ)⁻¹ * (B.card : ℝ)) →
    ((sumset2 (sumset2 B' B') B \ B).card : ℝ) ≤ (2 : ℝ) ^ (-(4 : ℤ)) * ν * α * (B.card : ℝ) →
    linfNorm G (convFun G fExt (indFun B')) ≥ (1 + (2 : ℝ) ^ (-(3 : ℤ)) * ν) * α * (B'.card : ℝ)

private def second (B B' : Set G) (f : G → ℝ) (Γ : Set (AddChar G ℂ)) (ν : ℝ) : Prop :=
  let fC : G → ℂ := fun x => (f x : ℂ)
  let α : ℝ := l1n fC / ((Set.ncard B : ℕ) : ℝ)
  let bf : G → ℂ := fun x => fC x - α * charC B x
  let N : ℝ := ((Fintype.card G : ℕ) : ℝ)
  let SB : Set G := {z : G | ∃ a ∈ B', ∃ b ∈ B', ∃ c ∈ B, a + b + c = z}
  ∑ γ, charR Γ γ * ‖FT bf γ‖ ^ 2 ≥ ν * α * l1n fC * N →
  Symm B' →
  (∀ γ ∈ Γ, ‖FT (charC B') γ‖ ≥ (1 / 2 : ℝ) * ((Set.ncard B : ℕ) : ℝ)) →
  (((Set.ncard (SB \ B) : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ν * α * ((Set.ncard B : ℕ) : ℝ)) →
  linfn (conv fC (charC B')) ≥ (1 + (1 / 8 : ℝ) * ν) * α * ((Set.ncard B' : ℕ) : ℝ)

private theorem bridge (B C : Finset G) (Γ : Finset (DualGroup G)) (f : B → ℝ) (ν : ℝ) :
    second (B : Set G) (C : Set G) (extR B f) (↑(Γ.map (chars G).toEmbedding)) ν ↔
      original B C Γ f ν := by
  have h1 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have h2 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-(4 : ℤ)) := by norm_num
  have h3 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℤ)) := by norm_num
  have he (x : G) : (extR B f x : ℂ) = extendZero B (fun y => (f y : ℂ)) x :=
    congrFun (extC B f) x
  unfold second original
  simp only [extC, sameOne, sameInd, sameBoundary, Set.ncard_coe_finset,
    sameTop, sameConv, sameSym, sameLarge, sameSum, h1, h2, h3, he]

private theorem forward (h : Audit.A3491.claim_10) : Audit.A3491s10.claim_1 := by
  intro A _ _ B C f Γ ν hs hf
  change second B C f Γ ν
  rcases B.eq_empty_or_nonempty with rfl | hb
  · have h0 : f = fun _ => 0 := funext fun x => hs x (by simp)
    rw [h0]
    simp [second, conv, sameTop, linfNorm, l1n]
  let g : B.toFinset → ℝ := fun x => f x
  have he : extR B.toFinset g = f := by
    funext x
    by_cases hx : x ∈ B
    · simp [extR, g, hx]
    · simp [extR, hx, hs x hx]
  obtain ⟨Δ, hΔ⟩ := (chars A).finsetCongr.surjective Γ.toFinset
  rw [Equiv.finsetCongr_apply] at hΔ
  have hb' : B.toFinset.Nonempty := by simpa
  have r := (bridge B.toFinset C.toFinset Δ g ν).mpr
    (h A _ _ Δ hb' g (fun x => hf x) ν)
  rw [he, hΔ] at r
  simpa only [Set.coe_toFinset] using r

private theorem backward (h : Audit.A3491s10.claim_1) : Audit.A3491.claim_10 := by
  intro A _ _ B C Γ _ f hf ν
  apply (bridge B C Γ f ν).mp
  apply h
  · intro x hx
    exact dif_neg hx
  · intro x
    by_cases hx : x ∈ B
    · simpa only [extR, dif_pos hx] using hf ⟨x,hx⟩
    · simp [extR,hx]

theorem solution : Audit.A3491.claim_10 ↔ Audit.A3491s10.claim_1 := ⟨forward, backward⟩

end Sub.S3491s10
