import Audit.A4251
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7457

theorem solution : Audit.A4251.claim_2 := by
  intro P p1 p2 p3 p4 _ _ _ _ hnorm hne
  let a : ℂ := (p4 - p3) / (p2 - p1)
  let b : ℂ := p3 - a * p1
  have hden : p2 - p1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have ha : ‖a‖ = 1 := by
    dsimp only [a]
    rw [norm_div, ← hnorm, div_self (norm_ne_zero_iff.mpr hden)]
  let g : Audit.A4251.Mot := ⟨fun z => a * z + b, ⟨a, b, ha, fun z => rfl⟩⟩
  have hg1 : g.1 p1 = p3 := by
    dsimp only [g, b]
    ring
  have hg2 : g.1 p2 = p4 := by
    dsimp only [g, a, b]
    field_simp
    ring
  refine ⟨g, ⟨hg1, hg2⟩, ?_⟩
  intro h hh
  apply Subtype.ext
  funext z
  rcases h.2 with ⟨c, d, hc, hf⟩
  have h1 := hf p1
  have h2 := hf p2
  rw [hh.1] at h1
  rw [hh.2] at h2
  have hca : c = a := by
    apply mul_right_cancel₀ hden
    calc
      c * (p2 - p1) = (c * p2 + d) - (c * p1 + d) := by ring
      _ = (p4 - p3) := by rw [← h2, ← h1]
      _ = a * (p2 - p1) := by dsimp only [a]; field_simp
  have hdb : d = b := by
    rw [hca] at h1
    dsimp only [b]
    calc
      d = (a * p1 + d) - a * p1 := by ring
      _ = p3 - a * p1 := by rw [h1]
      _ = b := rfl
  calc
    h.1 z = c * z + d := hf z
    _ = a * z + b := by rw [hca, hdb]
    _ = g.1 z := rfl

end Sub.S7457
