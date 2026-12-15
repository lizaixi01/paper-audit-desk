import Mathlib
import Audit.A2878
import Audit.A2878s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2878s7

theorem solution : Audit.A2878.claim_7 ↔ Audit.A2878s7.claim_1 := by
  have hleft : ∀ {α : Type} (F : SimpleGraph α) (s : ℕ),
      Nonempty (F →g SimpleGraph.completeGraph (Fin s)) ↔
      ∃ φ : α → Fin s, ∀ u v, F.Adj u v →
        (⊤ : SimpleGraph (Fin s)).Adj (φ u) (φ v) := by
    intro α F s
    constructor
    · rintro ⟨f⟩
      refine ⟨f, ?_⟩
      intro u v huv
      have hf := f.map_rel' huv
      exact hf
    · rintro ⟨φ, hφ⟩
      refine ⟨⟨φ, ?_⟩⟩
      intro u v huv
      have hφ' := hφ u v huv
      exact hφ'
  have hchrom : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (s : ℕ),
      H.Colorable s ↔ s ≥ H.chromaticNumber := by
    intro W _ H s
    first
      | exact SimpleGraph.colorable_iff_le_chromaticNumber
      | exact SimpleGraph.colorable_iff_chromaticNumber_le
      | exact SimpleGraph.colorable_iff_ge_chromaticNumber
      | exact SimpleGraph.chromaticNumber_le_iff_colorable.symm
      | exact SimpleGraph.le_chromaticNumber_iff_colorable.symm
      | exact SimpleGraph.chromaticNumber_le_iff.symm
  constructor
  · intro h α β _ _ F H s
    haveI : DecidableEq α := Classical.decEq α
    haveI : DecidableEq β := Classical.decEq β
    have hh := h (V := α) (W := β) F H s
    exact (hleft F s).symm.trans (hh.trans (hchrom H s))
  · intro h α β _ _ _ _ F H s
    have hh := h α β F H s
    exact (hleft F s).trans (hh.trans (hchrom H s).symm)

end Sub.S2878s7
