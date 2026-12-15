import Mathlib
import Audit.A1994
import Audit.A1994s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1994s1

theorem solution : Audit.A1994.claim_1 ↔ Audit.A1994s1.claim_1 := by
  have hgX : ∀ x y : ℚ,
      (Audit.A1994s1.groupDoublePoint 0 x y).1 =
        Audit.A1994.tangentX x y := by
    intro x y
    dsimp only [Audit.A1994s1.groupDoublePoint, Audit.A1994s1.groupDoubleSlope,
      Audit.A1994.tangentX, Audit.A1994.slope]
    ring
  have hgY : ∀ x y : ℚ,
      (Audit.A1994s1.groupDoublePoint 0 x y).2 =
        Audit.A1994.tangentY x y := by
    intro x y
    dsimp only [Audit.A1994s1.groupDoublePoint, Audit.A1994s1.groupDoubleSlope,
      Audit.A1994.tangentY, Audit.A1994.tangentX, Audit.A1994.slope]
    ring
  have hb1 : ∀ (c : ℤ) (x y : ℚ),
      (Audit.A1994s1.bachetDoublePoint c x y).1 =
        Audit.A1994.printedX x y c := by
    intro c x y
    rfl
  have hb2 : ∀ (c : ℤ) (x y : ℚ),
      (Audit.A1994s1.bachetDoublePoint c x y).2 =
        Audit.A1994.printedY x y c := by
    intro c x y
    rfl
  constructor
  · intro h c x y hcurve hne
    have hA := h c x y hne hcurve
    have hA1 : Audit.A1994.printedX x y c =
        Audit.A1994.tangentX x y :=
      congrArg Prod.fst hA
    have hA2 : Audit.A1994.printedY x y c =
        Audit.A1994.tangentY x y :=
      congrArg Prod.snd hA
    refine ⟨?_, ?_, ?_⟩
    · simp only [Audit.A1994s1.onShortWeierstrassCurve]
      linear_combination hcurve
    · refine Prod.ext ?_ ?_
      · rw [hgX x y, hb1 c x y]
        exact hA1.symm
      · rw [hgY x y, hb2 c x y]
        exact hA2.symm
    · have hy2 : y ^ 2 = x ^ 3 + (c : ℚ) := by
        linear_combination hcurve
      have h6 : y ^ 6 = (x ^ 3 + (c : ℚ)) ^ 3 := by
        rw [← hy2]
        ring
      have hnum :
          (-x ^ 6 - 20 * (c : ℚ) * x ^ 3 + 8 * (c : ℚ) ^ 2) ^ 2 =
            (x ^ 4 - 8 * (c : ℚ) * x) ^ 3 + 64 * (c : ℚ) * y ^ 6 := by
        rw [h6]
        ring
      simp only [Audit.A1994s1.onShortWeierstrassCurve,
        Audit.A1994s1.bachetDoublePoint, zero_mul, add_zero]
      rw [div_pow, div_pow]
      have e1 : (8 * y ^ 3 : ℚ) ^ 2 = 64 * y ^ 6 := by ring
      have e2 : (4 * y ^ 2 : ℚ) ^ 3 = 64 * y ^ 6 := by ring
      rw [e1, e2, hnum]
      field_simp [hne] <;> ring
  · intro h c x y hne hcurve
    have hs := h c x y hcurve hne
    obtain ⟨-, hgroup, -⟩ := hs
    have hgroup1 :
        (Audit.A1994s1.groupDoublePoint 0 x y).1 =
          (Audit.A1994s1.bachetDoublePoint c x y).1 :=
      congrArg Prod.fst hgroup
    have hgroup2 :
        (Audit.A1994s1.groupDoublePoint 0 x y).2 =
          (Audit.A1994s1.bachetDoublePoint c x y).2 :=
      congrArg Prod.snd hgroup
    have e1 : Audit.A1994.printedX x y c = Audit.A1994.tangentX x y :=
      (hb1 c x y).symm.trans (hgroup1.symm.trans (hgX x y))
    have e2 : Audit.A1994.printedY x y c = Audit.A1994.tangentY x y :=
      (hb2 c x y).symm.trans (hgroup2.symm.trans (hgY x y))
    exact Prod.ext e1 e2

end Sub.S1994s1
