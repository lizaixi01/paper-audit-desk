import Audit.A4234
import Audit.A4234s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6369

private lemma isSymMin_iff_isLeast {G : Type} [Group G] (A : Set G) (ψ : G → ℝ) (η : ℝ) :
    Audit.A4234s39.IsSymMin A ψ η ↔ IsLeast (ψ '' (A ∪ (fun g => g⁻¹) '' A)) η := by
  have hmem : ∀ g : G, g ∈ A ∪ (fun g => g⁻¹) '' A ↔ g ∈ A ∨ g⁻¹ ∈ A := by
    intro g
    simp only [Set.mem_union, Set.mem_image]
    refine or_congr_right ?_
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hg
      exact ⟨g⁻¹, hg, inv_inv g⟩
  constructor
  · rintro ⟨hlo, ⟨g, hg, rfl⟩⟩
    refine ⟨⟨g, (hmem g).mpr hg, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hlo x ((hmem x).mp hx)
  · rintro ⟨⟨g, hg, rfl⟩, hlo⟩
    refine ⟨fun x hx => hlo ⟨x, (hmem x).mpr hx, rfl⟩, ⟨g, (hmem g).mp hg, rfl⟩⟩

private lemma secondEigenvalueLe_iff {G : Type} [Group G] [Fintype G] (ψ : G → ℝ) (B : ℝ) :
    Audit.A4234s39.SecondEigenvalueLe ψ B ↔ Audit.A4234.helfSpectralUpper ψ B := by
  constructor
  · intro h μ v hv hsum hmul
    exact h μ v hv hsum (funext fun x => by
      simpa [Audit.A4234s39.transitionMatrix, Audit.A4234.helfTransition,
        Matrix.mulVec, dotProduct] using hmul x)
  · intro h μ v hv hsum hmul
    exact h μ v hv hsum (fun x => by
      simpa [Audit.A4234s39.transitionMatrix, Audit.A4234.helfTransition,
        Matrix.mulVec, dotProduct] using congrFun hmul x)

theorem solution : Audit.A4234.claim_39 ↔ Audit.A4234s39.claim_1 := by
  constructor
  · rintro ⟨C, c, hC, h⟩
    refine ⟨c, C, hC, fun p _ hp A hA ψ ⟨hnn, hsum, hsym, hsupp⟩ η hη => ?_⟩
    have hpos : ∀ g ∈ A, 0 < ψ g := fun g hg => lt_of_le_of_ne (hnn g) (Ne.symm (hsupp g hg))
    have hres := h p hp A hA ψ hnn (by convert hsum) (fun g => (hsym g).symm) hpos η
      ((isSymMin_iff_isLeast A ψ η).mp hη)
    exact (secondEigenvalueLe_iff ψ _).mpr (by convert hres)
  · rintro ⟨c, C, hC, h⟩
    refine ⟨C, c, hC, fun p hp => ?_⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    intro A hA ψ hnn hsum hsym hpos η hη
    have hres := h p hp A hA ψ
      ⟨hnn, by convert hsum, fun g => (hsym g).symm, fun g hg => ne_of_gt (hpos g hg)⟩ η
      ((isSymMin_iff_isLeast A ψ η).mpr hη)
    exact (secondEigenvalueLe_iff ψ _).mp (by convert hres)

end Sub.S6369
