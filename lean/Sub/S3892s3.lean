import Mathlib
import Audit.A3892
import Audit.A3892s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3892s3

open Audit.A3892 Audit.A3892s3 Set

private theorem cut (u : ℝ → ℝ) (b : ℝ) :
    supNonneg u ≤ (b : EReal) ↔ ∀ t, 0 ≤ t → u t ≤ b := by
  unfold supNonneg
  constructor
  · intro h t ht
    exact EReal.coe_le_coe_iff.mp ((le_iSup (fun t : {t : ℝ // 0 ≤ t} => (u t : EReal)) ⟨t,ht⟩).trans h)
  · intro h
    exact iSup_le fun t => EReal.coe_le_coe (h t t.property)

private theorem realCut (u : ℝ → ℝ) (hu : BddAbove (u '' Ici 0)) (b : ℝ) :
    sSup (u '' Ici 0) ≤ b ↔ ∀ t, 0 ≤ t → u t ≤ b := by
  constructor
  · intro h t ht
    exact (le_csSup hu (mem_image_of_mem u (show t ∈ Ici (0:ℝ) from ht))).trans h
  · intro h
    apply csSup_le (nonempty_Ici.image u)
    rintro _ ⟨t,ht,rfl⟩
    exact h t ht

private theorem sandwich (f : ℝ → ℝ) (hf : Monotone f) : RightLimitOnNonnegative f (rightLim f) := by
  refine ⟨hf.monotoneOn _, ?_⟩
  intro t _
  have lo : f t ∈ lowerBounds (f '' Ioi t) := by
    rintro _ ⟨s,hs,rfl⟩
    exact hf (le_of_lt hs)
  exact ⟨le_csInf (nonempty_Ioi.image f) lo, fun e he =>
    csInf_le ⟨f t,lo⟩ (mem_image_of_mem f (show t + e ∈ Ioi t from lt_add_of_pos_right t he))⟩

private theorem liftBound (h : Audit.A3892.claim_3)
    (f g : ℝ → ℝ) (R : ℝ) (p : RightLimitOnNonnegative f g) (hr : 0 < R)
    (b : ℝ) (hb : ∀ t, 0 ≤ t → f t - R*t ≤ b) :
    ∀ t, 0 ≤ t → g t - R*t ≤ b := by
  let F := fun x => f (max 0 x)
  have m : Monotone F := fun x y xy => p.1 (le_max_left 0 x) (le_max_left 0 y) (max_le_max_left _ xy)
  have upper : supNonneg (fun x => F x - R*x) ≤ (b : EReal) := by
    apply (cut _ _).2
    intro t ht
    simpa only [F,max_eq_right ht] using hb t ht
  rw [← h F m R hr] at upper
  intro t ht
  have small : g t ≤ rightLim F t := by
    apply le_csInf (nonempty_Ioi.image F)
    rintro _ ⟨u,hu,rfl⟩
    have lt : t < u := hu
    have aux := (p.2 t ht).2 (u-t) (sub_pos.mpr lt)
    simpa only [F,max_eq_right (ht.trans lt.le),add_sub_cancel] using aux
  exact (sub_le_sub small (le_refl (R*t))).trans ((cut _ b).1 upper t ht)

theorem solution : Audit.A3892.claim_3 ↔ Audit.A3892s3.claim_1 := by
  constructor
  · intro h f g R p hr
    let u : ℝ → ℝ := fun t => f t - R*t
    let v : ℝ → ℝ := fun t => g t - R*t
    change sSup (v '' Ici 0) = sSup (u '' Ici 0)
    have low : ∀ t, 0 ≤ t → u t ≤ v t := fun t ht =>
      sub_le_sub (p.2 t ht).1 le_rfl
    by_cases hu : BddAbove (u '' Ici 0)
    · have bound := liftBound h f g R p hr _ ((realCut _ hu _).1 le_rfl)
      have hv : BddAbove (v '' Ici 0) := by
        refine ⟨sSup (u '' Ici 0), ?_⟩
        rintro _ ⟨t,ht,rfl⟩
        exact bound t ht
      exact le_antisymm ((realCut v hv _).2 bound) ((realCut u hu _).2
        fun t ht => (low t ht).trans ((realCut v hv _).1 le_rfl t ht))
    · have hv : ¬BddAbove (v '' Ici 0) := by
        rintro ⟨b,hb⟩
        apply hu
        refine ⟨b,?_⟩
        rintro _ ⟨t,ht,rfl⟩
        exact (low t ht).trans (hb (mem_image_of_mem v ht))
      rw [Real.sSup_of_not_bddAbove hu,Real.sSup_of_not_bddAbove hv]
  · intro h f hf R hr
    let u := fun t => f t - R*t
    let v := fun t => rightLim f t - R*t
    have p := sandwich f hf
    change supNonneg v = supNonneg u
    apply le_antisymm
    · by_contra! bad
      obtain ⟨b,hb,lt⟩ := EReal.lt_iff_exists_real_btwn.mp bad
      have bound := (cut u b).1 hb.le
      have ub : BddAbove (u '' Ici 0) := by
        refine ⟨b,?_⟩
        rintro _ ⟨t,ht,rfl⟩
        exact bound t ht
      have vb : BddAbove (v '' Ici 0) := by
        refine ⟨b + R,?_⟩
        rintro _ ⟨t,ht,rfl⟩
        have r : rightLim f t ≤ f (t+1) := (p.2 t ht).2 1 zero_lt_one
        have a := bound (t+1) (add_nonneg ht zero_le_one)
        dsimp only [u] at a
        dsimp only [v]
        linarith
      apply lt.not_ge
      apply (cut v b).2
      apply (realCut v vb b).1
      exact (h f (rightLim f) R p hr).le.trans ((realCut u ub b).2 bound)
    · apply iSup_mono
      intro t
      exact EReal.coe_le_coe (sub_le_sub (p.2 t t.property).1 le_rfl)

end Sub.S3892s3
