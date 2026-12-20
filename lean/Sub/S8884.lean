import Audit.A5435
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8884

open Audit.A5435

abbrev V29 := Fin 3 → ℝ

noncomputable def ax29 (i : Fin 3) : Submodule ℝ V29 := Submodule.span ℝ {Pi.single i (1 : ℝ)}

noncomputable def line29 {m : ℕ} (t : Fin 3 × Fin m × Fin m) :
    AffineSubspace ℝ V29 :=
  AffineSubspace.mk' (fun j : Fin 3 =>
    if j = t.1 + 1 then (t.2.1.val : ℝ) else (t.2.2.val : ℝ)) (ax29 t.1)

noncomputable def lines29 (m : ℕ) : Finset (AffineSubspace ℝ V29) := by
  classical
  exact (Finset.univ : Finset (Fin 3 × Fin m × Fin m)).image line29

theorem cardLines29 (m : ℕ) : (lines29 m).card ≤ 3 * m ^ 2 := by
  classical
  unfold lines29
  refine Finset.card_image_le.trans ?_
  simp [pow_two]

theorem dirLines29 {m : ℕ} {l : AffineSubspace ℝ V29} (hl : l ∈ lines29 m) :
    ∃ i, l.direction = ax29 i := by
  classical
  unfold lines29 at hl
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hl
  exact ⟨t.1, AffineSubspace.direction_mk' _ _⟩

theorem through29 (m : ℕ) (p : Fin 3 → Fin m) (i : Fin 3) :
    ∃ l ∈ lines29 m, (fun j => ((p j).val : ℝ)) ∈ l ∧ l.direction = ax29 i := by
  classical
  let t : Fin 3 × Fin m × Fin m := (i, p (i+1), p (i+2))
  refine ⟨line29 t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ?_,
    AffineSubspace.direction_mk' _ _⟩
  let b : V29 := fun j => if j = i + 1 then ((p (i+1)).val : ℝ) else ((p (i+2)).val : ℝ)
  apply AffineSubspace.mem_mk'.mpr
  change ((fun j => ((p j).val : ℝ)) - b : V29) ∈ ax29 i
  apply Submodule.mem_span_singleton.mpr
  refine ⟨((p i).val : ℝ) - b i, ?_⟩
  funext j
  by_cases h : j = i
  · subst j
    simp
  · have hj : j = i + 1 ∨ j = i + 2 :=
      (by decide : ∀ x y : Fin 3, y ≠ x → y = x + 1 ∨ y = x + 2) i j h
    rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, Pi.sub_apply]
    apply Eq.symm
    apply sub_eq_zero.mpr
    by_cases he : j = i + 1
    · simp [b, he]
    · simp only [b, ite_eq_right he]
      rw [hj.resolve_left he]

theorem dim29 (i : Fin 3) : Module.finrank ℝ (ax29 i) = 1 := by
  apply finrank_span_singleton
  intro h
  have h' := congrFun h i
  simp at h'

theorem joint29 (L : Finset (AffineSubspace ℝ V29)) (x : V29)
    (h : ∀ i : Fin 3, ∃ l ∈ L, x ∈ l ∧ l.direction = ax29 i) : x ∈ jointsSet 3 L := by
  classical
  choose f hf hx hd using h
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have e : ax29 i = ax29 j := by rw [← hd i, ← hd j, hij]
    have mem : Pi.single i (1 : ℝ) ∈ ax29 j := e ▸ (show Pi.single i (1 : ℝ) ∈ ax29 i from
      Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
    have bad := congrFun hc i
    simp [Pi.single_eq_of_ne hne] at bad
  let T := Finset.univ.image f
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    exact hf i
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  · intro l hl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    exact hx i
  · let U := T.sup (fun l => l.direction)
    have ht : U = ⊤ := by
      apply top_unique
      intro y _
      have decomp : y = ∑ i : Fin 3, y i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [decomp]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      have sub : ax29 i ≤ U := by
        rw [← hd i]
        exact Finset.le_sup (f := fun l : AffineSubspace ℝ V29 => l.direction)
          (Finset.mem_image_of_mem f (Finset.mem_univ i))
      exact sub (Submodule.subset_span (Set.mem_singleton _))
    change Module.finrank ℝ U = 3
    rw [ht, finrank_top]
    simp

theorem finite29 (L : Finset (AffineSubspace ℝ V29)) (h : ∀ l ∈ L, IsLineN 3 l) :
    (jointsSet 3 L).Finite := by
  classical
  let pts := fun T : Finset (AffineSubspace ℝ V29) =>
    {x : V29 | (∀ l ∈ T, x ∈ l) ∧
      Module.finrank ℝ (T.sup (α := Submodule ℝ V29) (fun l => l.direction)) = 3}
  have tiny (T : Finset (AffineSubspace ℝ V29)) (ht : T ∈ L.powerset) :
      (pts T).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra hxy
    let D : Submodule ℝ V29 := Submodule.span ℝ {x - y}
    have d : Module.finrank ℝ D = 1 := finrank_span_singleton (sub_ne_zero.mpr hxy)
    have bound : T.sup (α := Submodule ℝ V29) (fun l => l.direction) ≤ D := by
      apply Finset.sup_le
      intro l hl
      have incl : D ≤ l.direction :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (AffineSubspace.vsub_mem_direction (hx.1 l hl) (hy.1 l hl)))
      exact (Submodule.eq_of_le_of_finrank_eq incl
        (d.trans (h l (Finset.mem_powerset.mp ht hl)).symm)).ge
    have impossible := Submodule.finrank_mono bound
    rw [hx.2, d] at impossible
    exact absurd impossible (by decide)
  refine (L.powerset.finite_toSet.biUnion (t := pts) tiny).subset ?_
  rintro x ⟨T, ht, _, hx, full⟩
  exact Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powerset.mpr ht, hx, full⟩

theorem growth29 (C : ℝ) (hc : 0 < C) :
    ∃ m : ℕ, C * (3 * (m : ℝ)^2) ^ (((3 : ℝ)+1)/3) < (m : ℝ)^3 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (81 * C^3)
  have hp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  refine ⟨m, ?_⟩
  by_contra! bad
  have h := pow_le_pow_left₀ (by positivity) bad 3
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 3 * (m : ℝ)^2),
    show ((3 : ℝ) + 1) / 3 * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h
  have h' := mul_lt_mul_of_pos_right hm (by positivity : 0 < (m : ℝ)^8)
  linarith only [h,h']

theorem lower29 (m : ℕ) (L : Finset (AffineSubspace ℝ V29)) (fin : (jointsSet 3 L).Finite)
    (h : ∀ p : Fin 3 → Fin m, (fun j => ((p j).val : ℝ)) ∈ jointsSet 3 L) :
    m ^ 3 ≤ (jointsSet 3 L).ncard := by
  let f : (Fin 3 → Fin m) → V29 := fun p j => ((p j).val : ℝ)
  have inj : Function.Injective f := by
    intro p q he
    funext j
    apply Fin.ext
    have hj : ((p j).val : ℝ) = ((q j).val : ℝ) := congrFun he j
    exact_mod_cast hj
  have sub : Set.range f ⊆ jointsSet 3 L := by
    rintro _ ⟨p,rfl⟩
    exact h p
  have hcard := Set.ncard_le_ncard sub fin
  rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card] at hcard
  simpa [Fintype.card_fun] using hcard

theorem solution : ¬ Audit.A5435.claim_1 := by
  intro h
  obtain ⟨C, hc, bound⟩ := h 3 le_rfl
  obtain ⟨m, hm⟩ := growth29 C hc
  have lines : ∀ l ∈ lines29 m, IsLineN 3 l := by
    intro l hl
    obtain ⟨i, hi⟩ := dirLines29 hl
    unfold IsLineN
    rw [hi]
    exact dim29 i
  have lower := lower29 m (lines29 m) (finite29 _ lines)
    (fun p => joint29 _ _ (through29 m p))
  apply (not_le_of_gt hm)
  calc
    (m : ℝ)^3 ≤ ((jointsSet 3 (lines29 m)).ncard : ℝ) := by exact_mod_cast lower
    _ ≤ _ := bound (lines29 m) lines
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact_mod_cast cardLines29 m

end Sub.S8884
