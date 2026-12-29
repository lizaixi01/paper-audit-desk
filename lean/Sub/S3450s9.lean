import Mathlib
import Audit.A3450
import Audit.A3450s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s9

open Audit.A3450 Audit.A3450s9 Finset
open scoped Pointwise
variable {X : Type} {Ψ : Set (X → ℝ)} {d : ℕ}

-- Add one evaluation point at which every generator vanishes.
private noncomputable def pad : (X → ℝ) →ₗ[ℝ] (Option X → ℝ) where
  toFun f := fun x => Option.elim x 0 f
  map_add' := by intro f g; ext x; cases x <;> simp
  map_smul' := by intro r f; ext x; cases x <;> simp

private noncomputable def center : (Option X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f := fun x => f (some x) - f none
  map_add' := by intro f g; ext x; simp; ring
  map_smul' := by intro r f; ext x; simp [mul_sub]

private theorem zeroHull (h : Ψ.Nonempty) (d : ℕ) :
    (0 : X → ℝ) ∈ convexHull ℝ (prodSet X Ψ (d+1)) := by
  obtain ⟨f,hf⟩ := h
  have a : f ∈ prodSet X Ψ (d+1) :=
    ⟨1,le_rfl,by omega,fun _ => f,fun _ => hf, Or.inl (by funext x; simp)⟩
  have b : -f ∈ prodSet X Ψ (d+1) :=
    ⟨1,le_rfl,by omega,fun _ => f,fun _ => hf, Or.inr (by funext x; simp)⟩
  simpa only [midpoint_self_neg] using
    (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ a) (subset_convexHull ℝ _ b)

private theorem projection (h : Ψ.Nonempty) (d : ℕ) :
    convexHull ℝ (signedProducts (pad '' Ψ) d) ⊆
      center ⁻¹' (convexHull ℝ (prodSet X Ψ (d+1))) := by
  apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage center)
  rintro g ⟨s,j,hj,φ,hφ,rfl⟩
  rw [Set.mem_preimage]
  by_cases hz : j = 0
  · subst j
    cases s <;> simpa [center,Pi.zero_def] using zeroHull h d
  choose u hu hv using hφ
  have hz' : 0 < j := Nat.pos_of_ne_zero hz
  have he : (∏ i, φ i none) = 0 := prod_eq_zero (mem_univ (⟨0,hz'⟩ : Fin j))
    (by rw [← hv]; rfl)
  apply subset_convexHull
  refine ⟨j,hz',by omega,u,hu,?_⟩
  cases s
  · right
    funext x
    simp [center,he]
    exact Finset.prod_congr rfl (fun i _ => by rw [← hv]; rfl)
  · left
    funext x
    simp [center,he]
    exact Finset.prod_congr rfl (fun i _ => by rw [← hv]; rfl)

private theorem includeProd : prodSet X Ψ d ⊆ signedProducts Ψ d := by
  rintro f ⟨j,_,hj,φ,hφ,ha|ha⟩
  · refine ⟨true,j,hj,φ,hφ,?_⟩
    simpa using ha
  · refine ⟨false,j,hj,φ,hφ,?_⟩
    simpa [ha,funext_iff] using ha

theorem solution : Audit.A3450.claim_9 ↔ Audit.A3450s9.claim_1 := by
  constructor
  · intro h ε hε
    obtain ⟨d,M,hM⟩ := h (ε/2) (half_pos hε)
    refine ⟨d+1,M,?_⟩
    intro X _ Ψ hΨ ψ hψ
    have ne : Ψ.Nonempty := (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨ψ,hψ⟩
    have b : ∀ f ∈ pad '' Ψ, ∀ x, -2 ≤ f x ∧ f x ≤ 2 := by
      rintro _ ⟨u,hu,rfl⟩ x
      cases x with
      | none => norm_num [pad]
      | some x => exact hΨ u hu x
    have hpad : pad ψ ∈ convexHull ℝ (pad '' Ψ) := by
      rw [← LinearMap.image_convexHull]
      exact ⟨ψ,hψ,rfl⟩
    obtain ⟨w,hw,herr⟩ := hM (Option X) _ b _ hpad
    obtain ⟨y,hy,hw'⟩ := Set.mem_smul_set.mp hw
    refine ⟨center w,⟨center y,projection ne d hy,?_⟩,?_⟩
    · rw [← hw', map_smul]
    · apply (pi_norm_lt_iff hε).mpr
      intro x
      have a := (Finset.sup'_lt_iff _).mp herr (some x) (mem_univ _)
      have b' := (Finset.sup'_lt_iff _).mp herr none (mem_univ _)
      simp [pad,center,fnPosPart,Real.norm_eq_abs] at a b' ⊢
      obtain ⟨al,ar⟩ := abs_lt.mp a
      obtain ⟨bl,br⟩ := abs_lt.mp b'
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro h ε hε
    obtain ⟨d,M,hM⟩ := h ε hε
    refine ⟨d,M,?_⟩
    intro X _ _ Ψ hΨ ψ hψ
    obtain ⟨w,⟨y,hy,hw⟩,herr⟩ := hM X Ψ hΨ ψ hψ
    refine ⟨w, Set.mem_smul_set.mpr ⟨y,convexHull_mono includeProd hy,hw.symm⟩,?_⟩
    apply (Finset.sup'_lt_iff _).mpr
    intro x _
    simpa [Real.norm_eq_abs,fnPosPart] using (pi_norm_lt_iff hε).mp herr x

end Sub.S3450s9
