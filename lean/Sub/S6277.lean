import Mathlib
import Audit.A4252

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6277

open Audit.A4252

theorem prove_claim_2 : Audit.A4252.claim_2 := by
  unfold claim_2
  intro P p1 p2 p3 p4 _ _ _ _ hnorm hne
  have h21 : p2 - p1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnorm21 : ‖p2 - p1‖ ≠ 0 := norm_ne_zero_iff.mpr h21
  let a : ℂ := (p4 - p3) / (p2 - p1)
  let b : ℂ := p3 - a * p1
  have ha : ‖a‖ = 1 := by
    dsimp [a]
    rw [norm_div, ← hnorm, div_self hnorm21]
  let g : Mot := ⟨fun z => a * z + b, ⟨a, b, ha, fun _ => rfl⟩⟩
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · dsimp [g, b]
    ring
  · dsimp [g, b]
    have hmul : a * (p2 - p1) = p4 - p3 := by
      dsimp [a]
      exact div_mul_cancel₀ (p4 - p3) h21
    calc
      a * p2 + (p3 - a * p1) = a * (p2 - p1) + p3 := by ring
      _ = (p4 - p3) + p3 := by rw [hmul]
      _ = p4 := by ring
  · intro g' ⟨hg1, hg2⟩
    rcases g' with ⟨f', a', b', ha', hf'⟩
    have hp1 : a' * p1 + b' = p3 := by simpa [hf'] using hg1
    have hp2 : a' * p2 + b' = p4 := by simpa [hf'] using hg2
    have hsub : a' * (p2 - p1) = p4 - p3 := by
      calc
        a' * (p2 - p1) = (a' * p2 + b') - (a' * p1 + b') := by ring
        _ = p4 - p3 := by rw [hp2, hp1]
    have ha_eq : a' = a := by
      dsimp [a]
      exact (eq_div_iff h21).mpr hsub
    have hb_eq : b' = b := by
      dsimp [b]
      rw [← ha_eq, ← hp1]
      ring
    apply Subtype.ext
    funext z
    dsimp [g]
    rw [hf' z, ha_eq, hb_eq]

end Sub.S6277
