import Mathlib
import Audit.A2824
import Audit.A2824s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2824s3

theorem solution : Audit.A2824.claim_3 ↔ Audit.A2824s3.claim_1 := by
  have key : ∀ (X : Type) [MetricSpace X],
      Audit.A2824.IsAbsOneLipRetract X ↔ Audit.A2824s3.IsALR X := by
    intro X instX
    constructor
    · intro hAbs Y instY i hi
      obtain ⟨r, hrLip, hrSpec⟩ := hAbs Y i hi
      have hinvLip : LipschitzWith 1 (fun a : Set.range i => Classical.choose a.2) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a b
        have h1 : i (Classical.choose a.2) = a.1 := Classical.choose_spec a.2
        have h2 : i (Classical.choose b.2) = b.1 := Classical.choose_spec b.2
        have hd : dist (Classical.choose a.2) (Classical.choose b.2) = dist a b := by
          rw [← hi.dist_eq, h1, h2]
          rfl
        rw [NNReal.coe_one, one_mul, hd]
      have hrLip2 : LipschitzWith 1 ((fun a : Set.range i => Classical.choose a.2) ∘ r) := by
        have hcomp := hinvLip.comp hrLip
        simpa using hcomp
      refine ⟨(fun a : Set.range i => Classical.choose a.2) ∘ r, hrLip2, ?_⟩
      intro x
      simp only [Function.comp_apply]
      apply hi.injective
      rw [Classical.choose_spec (r (i x)).2, hrSpec x]
    · intro hALR Y instY i hi
      obtain ⟨r, hrLip, hrSpec⟩ := hALR Y i hi
      have hrLip2 : LipschitzWith 1 (fun y : Y => (⟨i (r y), ⟨r y, rfl⟩⟩ : Set.range i)) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a b
        rw [NNReal.coe_one, one_mul]
        have h1 : dist (⟨i (r a), ⟨r a, rfl⟩⟩ : Set.range i) (⟨i (r b), ⟨r b, rfl⟩⟩ : Set.range i) = dist (r a) (r b) := hi.dist_eq (r a) (r b)
        rw [h1]
        have h2 := hrLip.dist_le_mul a b
        simpa using h2
      refine ⟨fun y : Y => (⟨i (r y), ⟨r y, rfl⟩⟩ : Set.range i), hrLip2, ?_⟩
      intro x
      show i (r (i x)) = i x
      rw [hrSpec x]
  constructor
  · intro h X instX
    constructor
    · intro hInj
      have hAbs : Audit.A2824.IsAbsOneLipRetract X := (h X).mp hInj
      exact (key X).mp hAbs
    · intro hALR
      have hAbs : Audit.A2824.IsAbsOneLipRetract X := (key X).mpr hALR
      exact (h X).mpr hAbs
  · intro h X instX
    constructor
    · intro hInj
      have hALR : Audit.A2824s3.IsALR X := (h X).mp hInj
      exact (key X).mpr hALR
    · intro hAbs
      have hALR : Audit.A2824s3.IsALR X := (key X).mp hAbs
      exact (h X).mpr hALR

end Sub.S2824s3
