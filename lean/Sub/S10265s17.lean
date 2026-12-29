import Mathlib
import Audit.A10265
import Audit.A10265s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s17

open Audit.A10265 Audit.A10265s17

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

theorem energy_eq (τ s a b : ℝ) : energy τ s a b = pairE τ s a b := by
  unfold energy pairE
  ring

theorem fromFull (h : Audit.A10265.claim_17) : Audit.A10265s17.claim_1 := by
  constructor
  · intro τ s hτ _ l hl a b
    rw [energy_eq, energy_eq]
    exact (h τ s hτ).1 a b l hl
  intro τ s hτ _ a b da db hd
  obtain ⟨A, hA⟩ := toFull a da (fun t ht => (hd t ht).1)
  obtain ⟨B, hB⟩ := toFull b db (fun t ht => (hd t ht).2.1)
  have dyn : trajectory τ s A B := by
    intro t ht
    refine ⟨da t, db t, (hA t ht).2, (hB t ht).2, ?_⟩
    rw [(hA t ht).1, (hB t ht).1]
    exact (hd t ht).2.2
  have con : ∀ t, 0 ≤ t → mode_difference (a t) (b t) = mode_difference (a 0) (b 0) := by
    intro t ht
    have e := (h τ s hτ).2 A B dyn t ht
    rw [(hA t ht).1, (hB t ht).1, (hA 0 le_rfl).1, (hB 0 le_rfl).1] at e
    exact e
  constructor
  · intro t ht
    exact (hasDerivWithinAt_const t (Set.Ici 0) (mode_difference (a 0) (b 0))).congr
      con (con t ht)
  · intro u v hu hv
    exact (con u hu).trans (con v hv).symm

theorem conserved_full (h : conserved_difference_along_dynamics)
    {τ s : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s) (a b : ℝ → ℝ) (hd : trajectory τ s a b)
    (t : ℝ) (ht : 0 ≤ t) : a t ^ 2 - b t ^ 2 = a 0 ^ 2 - b 0 ^ 2 := by
  apply (h τ s hτ hs a b (deriv a) (deriv b) ?_).2 t 0 ht le_rfl
  intro u hu
  obtain ⟨da,db,ha,hb,e⟩ := hd u hu
  rw [ha.deriv,hb.deriv]
  exact ⟨ha.hasDerivWithinAt,hb.hasDerivWithinAt,e⟩

theorem solution : Audit.A10265.claim_17 ↔ Audit.A10265s17.claim_1 := by
  refine ⟨fromFull, ?_⟩
  rintro ⟨hscale,hd⟩ τ s hτ
  have base : ∀ r : ℝ, 0 ≤ r → ∀ a b l : ℝ, l ≠ 0 →
      pairE τ r (l * a) (b / l) = pairE τ r a b := by
    intro r hr a b l hl
    rw [← energy_eq, ← energy_eq]
    exact hscale τ r hτ hr l hl a b
  rcases le_total 0 s with hs|hs
  · exact ⟨base s hs, fun a b => conserved_full hd hτ hs a b⟩
  have hn := neg_nonneg.mpr hs
  constructor
  · intro a b l hl
    have symm : ∀ x y : ℝ, pairE τ (-s) x (-y) = pairE τ s x y := by
      intro x y
      unfold pairE
      ring
    have e := base (-s) hn a (-b) l hl
    rw [neg_div, symm, symm] at e
    exact e
  · intro a b hab t ht
    have flip : trajectory τ (-s) a (-b) := by
      intro u hu
      obtain ⟨da, db, ha, hb, ea, eb⟩ := hab u hu
      refine ⟨da, -db, ha, hb.neg, ?_, ?_⟩
      · rw [ea, Pi.neg_apply]
        ring
      · rw [mul_neg, eb, Pi.neg_apply]
        ring
    simpa only [Pi.neg_apply, neg_sq] using conserved_full hd hτ hn a (-b) flip t ht

end Sub.S10265s17
