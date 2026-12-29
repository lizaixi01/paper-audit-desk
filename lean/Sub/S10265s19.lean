import Mathlib
import Audit.A10265
import Audit.A10265s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s19

open Audit.A10265

theorem toFull (a da : ℝ → ℝ)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt a (da t) (Set.Ici 0) t) :
    ∃ A : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t → A t = a t ∧ HasDerivAt A (da t) t := by
  let A := fun u : ℝ => if 0 ≤ u then a u else a 0 + u * da 0
  have ha : ∀ u, 0 ≤ u → A u = a u := fun u hu => ite_eq_left hu
  refine ⟨A, fun t ht => ⟨ha t ht, ?_⟩⟩
  have r : HasDerivWithinAt A (da t) (Set.Ici 0) t :=
    (hd t ht).congr ha (ha t ht)
  rcases ht.eq_or_lt with he|hl
  · subst t
    have p : HasDerivAt (fun u : ℝ => a 0 + u * da 0) (da 0) 0 := by
      simpa only [id_eq, one_mul] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (da 0)).const_add (a 0))
    have f : ∀ u : ℝ, u ≤ 0 → A u = a 0 + u * da 0 := by
      intro u hu
      rcases hu.eq_or_lt with h|h
      · subst u
        simp [A]
      · exact ite_eq_right (not_le.mpr h)
    have l : HasDerivWithinAt A (da 0) (Set.Iic 0) 0 :=
      p.hasDerivWithinAt.congr f (f 0 le_rfl)
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using l.union r
  · exact r.hasDerivAt (Ici_mem_nhds hl)

theorem rightFromFull (h : Audit.A10265.claim_19) : Audit.A10265s19.claim_1 := by
  intro τ s a b hτ _ ca cb eq ea eb t ht
  obtain ⟨A, hA⟩ := toFull a (derivWithin a (Set.Ici 0))
    (fun x hx => (ca x hx).hasDerivWithinAt)
  obtain ⟨B, hB⟩ := toFull b (derivWithin b (Set.Ici 0))
    (fun x hx => (cb x hx).hasDerivWithinAt)
  have tr : trajectory τ s A B := by
    intro x hx
    refine ⟨_, _, (hA x hx).2, (hB x hx).2, ?_⟩
    rw [(hA x hx).1, (hB x hx).1]
    exact ⟨ea x hx, eb x hx⟩
  have e : A t = B t := by rw [(hA t ht).1, (hB t ht).1, eq t ht]
  have hl := h τ s A B hτ tr t ht e
  have same : ∀ x ∈ Set.Ici 0, a x * b x = A x * B x := by
    intro x hx
    rw [(hA x hx).1, (hB x hx).1]
  have hp : HasDerivWithinAt (fun x => a x * b x)
      (2 * (A t * B t) * (s - A t * B t) / τ) (Set.Ici 0) t :=
    hl.hasDerivWithinAt.congr same (same t ht)
  rw [hp.derivWithin (uniqueDiffOn_Ici 0 t ht), (hA t ht).1, (hB t ht).1]
  field_simp

theorem symm_all {τ s : ℝ} {a b : ℝ → ℝ}
    (hτ : 0 < τ) (hd : trajectory τ s a b)
    {t : ℝ} (ht : 0 ≤ t) (he : a t = b t) : ∀ x : ℝ, 0 ≤ x → a x = b x := by
  let r := fun x : ℝ => (s - a x * b x) / τ
  have ca : ContinuousOn a (Set.Ici 0) := by
    intro u hu
    obtain ⟨_,_,ha,_,_⟩ := hd u hu
    exact ha.continuousAt.continuousWithinAt
  have cb : ContinuousOn b (Set.Ici 0) := by
    intro u hu
    obtain ⟨_,_,_,hb,_⟩ := hd u hu
    exact hb.continuousAt.continuousWithinAt
  have cr : ContinuousOn r (Set.Ici 0) := (continuousOn_const.sub (ca.mul cb)).div_const _
  let R := fun x : ℝ => r (max 0 x)
  have hR : Continuous R :=
    cr.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  let F := fun x : ℝ => ∫ u in (0 : ℝ)..x, R u
  let z := fun x : ℝ => (a x - b x) * Real.exp (F x)
  have hz : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt z 0 x := by
    intro x hx
    obtain ⟨da, db, ha, hb, ea, eb⟩ := hd x hx
    have hF : HasDerivAt F (R x) x :=
      intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable _ _)
        hR.stronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt
    apply ((ha.sub hb).mul hF.exp).congr_deriv
    rw [show R x = (s - a x * b x) / τ by simp [R, r, max_eq_right (show 0 ≤ x from hx)]]
    have d : da - db = -((a x - b x) * (s - a x * b x)) / τ := by
      apply (eq_div_iff hτ.ne').2
      linear_combination ea - eb
    rw [d, Pi.sub_apply]
    ring
  have hz' : DifferentiableOn ℝ z (Set.Ici 0) :=
    fun x hx => (hz x hx).differentiableAt.differentiableWithinAt
  have hf : ∀ x ∈ Set.Ici (0 : ℝ), fderivWithin ℝ z (Set.Ici 0) x = 0 := by
    intro x hx
    rw [(hz x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 x hx)]
    simp
  intro x hx
  have hzero : (a x - b x) * Real.exp (F x) = 0 := by
    change z x = 0
    rw [(convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hz' hf hx ht]
    simp [z,he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (Real.exp_ne_zero _))

theorem solution : Audit.A10265.claim_19 ↔ Audit.A10265s19.claim_1 := by
  refine ⟨rightFromFull, ?_⟩
  intro h τ s a b hτ tr t ht eq
  obtain ⟨da, db, ha, hb, ea, eb⟩ := tr t ht
  apply (ha.mul hb).congr_deriv
  apply (eq_div_iff hτ.ne').2
  by_cases hs : 0 ≤ s
  · have da' : DifferentiableOn ℝ a (Set.Ici 0) := by
      intro u hu
      obtain ⟨_, _, h₁, _, _⟩ := tr u hu
      exact h₁.differentiableAt.differentiableWithinAt
    have db' : DifferentiableOn ℝ b (Set.Ici 0) := by
      intro u hu
      obtain ⟨_, _, _, h₂, _⟩ := tr u hu
      exact h₂.differentiableAt.differentiableWithinAt
    have u : ∀ x : ℝ, 0 ≤ x → τ * derivWithin a (Set.Ici 0) x = b x * (s - a x * b x) := by
      intro x hx
      obtain ⟨_, _, h₁, _, e₁, _⟩ := tr x hx
      rw [h₁.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx), e₁]
    have v : ∀ x : ℝ, 0 ≤ x → τ * derivWithin b (Set.Ici 0) x = a x * (s - a x * b x) := by
      intro x hx
      obtain ⟨_, _, _, h₂, _, e₂⟩ := tr x hx
      rw [h₂.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx), e₂]
    have d : HasDerivWithinAt (fun x => a x * b x) (da * b t + a t * db) (Set.Ici 0) t :=
      (ha.mul hb).hasDerivWithinAt
    have r := h τ s a b hτ hs da' db' (symm_all hτ tr ht eq) u v t ht
    rw [d.derivWithin (uniqueDiffOn_Ici 0 t ht)] at r
    rw [mul_comm _ τ]
    exact r
  · rw [eq] at ea eb ⊢
    linear_combination b t * ea + b t * eb

end Sub.S10265s19
