import Audit.A2738
import Audit.A2738s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4875

theorem hom_nonempty_iff_exists {α : Type} (F : SimpleGraph α) (s : ℕ) :
    Nonempty (F →g SimpleGraph.completeGraph (Fin s)) ↔
      ∃ φ : α → Fin s, ∀ u v, F.Adj u v → (⊤ : SimpleGraph (Fin s)).Adj (φ u) (φ v) := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨φ, fun u v h => φ.map_rel h⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨⟨φ, fun {u v} h => hφ u v h⟩⟩

theorem colorable_iff_ge_chromaticNumber {V : Type} (H : SimpleGraph V) (s : ℕ) :
    H.Colorable s ↔ s ≥ H.chromaticNumber :=
  SimpleGraph.chromaticNumber_le_iff_colorable.symm

theorem solution : Audit.A2738.claim_7 ↔ Audit.A2738s7.claim_1 := by
  constructor
  · intro h α β _ _ F H s
    classical
    rw [← hom_nonempty_iff_exists]
    rw [← colorable_iff_ge_chromaticNumber]
    exact h F H s
  · intro h V W _ _ _ _ F H s
    rw [hom_nonempty_iff_exists]
    rw [colorable_iff_ge_chromaticNumber]
    exact h V W F H s

end Sub.S4875
