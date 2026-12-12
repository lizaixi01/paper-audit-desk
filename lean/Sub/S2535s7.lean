import Mathlib
import Audit.A2535
import Audit.A2535s7

set_option autoImplicit false

namespace Sub.S2535s7

open Audit.A2535s7

theorem solution : Audit.A2535.claim_7 ↔ Audit.A2535s7.claim_1 := by
  have aux_rem : ∀ (A : Finset (ℕ × ℕ × ℕ)) (y : ℕ), occCount A y = 1 → ∃ u, removable A u := by
    intro A y hy
    have hpos : 0 < (A.filter (fun u => containsVar u y)).card := by
      have hcard : occCount A y = (A.filter (fun u => containsVar u y)).card := rfl
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    obtain ⟨huA, hcontains⟩ := Finset.mem_filter.mp hu
    refine ⟨u, huA, ?_⟩
    rcases hcontains with e | e | e
    · exact Or.inl ⟨Or.inl rfl, (by rw [← e]; exact hy)⟩
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), (by rw [← e]; exact hy)⟩)
    · exact Or.inr (Or.inr ⟨Or.inr (Or.inr rfl), (by rw [← e]; exact hy)⟩)
  have occ_part : ∀ (S : Finset (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ), t ∈ S → occCount S t.1 = 1 →
      occCount (S.erase t) t.2.1 + 1 = occCount S t.2.1 ∧
      occCount (S.erase t) t.2.2 + 1 = occCount S t.2.2 ∧
      ((occCount (S.erase t) t.2.1 = 1 ∨ occCount (S.erase t) t.2.2 = 1) →
        ∃ u, removable (S.erase t) u) := by
    intro S t htS _
    have count_drop : ∀ y : ℕ, containsVar t y →
        occCount (S.erase t) y + 1 = occCount S y := by
      intro y hy
      have hmem : t ∈ S.filter (fun u => containsVar u y) :=
        Finset.mem_filter.mpr ⟨htS, hy⟩
      have hcardpos : 0 < (S.filter (fun u => containsVar u y)).card :=
        Finset.card_pos.mpr ⟨t, hmem⟩
      have herase_eq : (S.erase t).filter (fun u => containsVar u y) =
          (S.filter (fun u => containsVar u y)).erase t := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      unfold occCount
      rw [herase_eq, Finset.card_erase_of_mem hmem]
      omega
    refine ⟨count_drop t.2.1 (Or.inr (Or.inl rfl)),
      count_drop t.2.2 (Or.inr (Or.inr rfl)), ?_⟩
    rintro (h | h)
    · exact aux_rem (S.erase t) t.2.1 h
    · exact aux_rem (S.erase t) t.2.2 h
  have pyth_dist : ∀ (n : ℕ) (t : ℕ × ℕ × ℕ), t ∈ pythConstraints n →
      t.1 ≠ t.2.1 ∨ t.2.1 ≠ t.2.2 := by
    intro n t ht
    unfold pythConstraints at ht
    have hmem := (Finset.mem_filter.mp ht).1
    have heq := (Finset.mem_filter.mp ht).2
    change t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2 at heq
    have ha : 1 ≤ t.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1).1
    refine Or.inr ?_
    intro e
    rw [e] at heq
    have hpos : 0 < t.1 ^ 2 := pow_pos (by omega) 2
    omega
  have subset_step : ∀ {X Y : Finset (ℕ × ℕ × ℕ)}, BCE_Step X Y → ∀ t ∈ Y, t ∈ X := by
    intro X Y h t ht
    obtain ⟨u, _, rfl⟩ := h
    exact (Finset.mem_erase.mp ht).2
  have subset_reach : ∀ {A B : Finset (ℕ × ℕ × ℕ)},
      Relation.ReflTransGen BCE_Step A B → ∀ t ∈ B, t ∈ A := by
    intro A B h
    induction h with
    | refl => intro t ht; exact ht
    | tail hab hstep ih => intro t ht; exact ih t (subset_step hstep t ht)
  have step_ext : ∀ {S S' : Finset (ℕ × ℕ × ℕ)} {σ : ℕ → Bool},
      BCE_Step S S' → (∀ t ∈ S, t.1 ≠ t.2.1 ∨ t.2.1 ≠ t.2.2) →
      satisfiesFormula σ S' →
      ∃ τ, satisfiesFormula τ S ∧ ∀ x, varOccursIn S' x → τ x = σ x := by
    intro S S' σ hstep hdist hσ
    obtain ⟨t, hrem, rfl⟩ := hstep
    obtain ⟨htS, hocc⟩ := hrem
    obtain ⟨i, hi⟩ : ∃ i, occursOnlyInThis S t i := by
      rcases hocc with h | h | h
      · exact ⟨t.1, h⟩
      · exact ⟨t.2.1, h⟩
      · exact ⟨t.2.2, h⟩
    obtain ⟨hi_contains, hi_count⟩ := hi
    have hcard : (S.filter (fun u => containsVar u i)).card = 1 := hi_count
    have hfilter_eq : S.filter (fun u => containsVar u i) = {t} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have htmem : t ∈ S.filter (fun u => containsVar u i) :=
        Finset.mem_filter.mpr ⟨htS, hi_contains⟩
      rw [ha] at htmem
      have hat : t = a := Finset.mem_singleton.mp htmem
      rw [ha, ← hat]
    have hi_only : ∀ u ∈ S, containsVar u i → u = t := by
      intro u huS hu_contains
      have humem : u ∈ S.filter (fun u => containsVar u i) :=
        Finset.mem_filter.mpr ⟨huS, hu_contains⟩
      rw [hfilter_eq] at humem
      exact Finset.mem_singleton.mp humem
    have hd := hdist t htS
    have hexj : ∃ j, containsVar t j ∧ j ≠ i := by
      by_cases h1 : t.1 = i
      · by_cases h2 : t.2.1 = i
        · refine ⟨t.2.2, Or.inr (Or.inr rfl), ?_⟩
          intro u
          rcases hd with w | w
          · exact w (h1.trans h2.symm)
          · exact w (h2.trans u.symm)
        · exact ⟨t.2.1, Or.inr (Or.inl rfl), h2⟩
      · exact ⟨t.1, Or.inl rfl, h1⟩
    obtain ⟨j, hj_contains, hj_ne⟩ := hexj
    refine ⟨fun x => if x = i then !(σ j) else σ x, ?_, ?_⟩
    · intro u huS
      by_cases hu_eq : u = t
      · rw [hu_eq]
        intro hall
        obtain ⟨h1, h2⟩ := hall
        have eq_all : ∀ k, containsVar t k →
            (fun x => if x = i then !(σ j) else σ x) k =
            (fun x => if x = i then !(σ j) else σ x) t.2.2 := by
          intro k hk
          rcases hk with e | e | e
          · rw [e]; exact h2
          · rw [e]; exact h1.symm.trans h2
          · rw [e]
        have hij : (fun x => if x = i then !(σ j) else σ x) i =
            (fun x => if x = i then !(σ j) else σ x) j :=
          (eq_all i hi_contains).trans (eq_all j hj_contains).symm
        have hi1 : (fun x => if x = i then !(σ j) else σ x) i = !(σ j) := if_pos rfl
        have hj1 : (fun x => if x = i then !(σ j) else σ x) j = σ j := if_neg hj_ne
        rw [hi1, hj1] at hij
        cases hσj : σ j <;> simp [hσj] at hij
      · have hu_erase : u ∈ S.erase t := Finset.mem_erase.mpr ⟨hu_eq, huS⟩
        have hσu := hσ u hu_erase
        have ne1 : u.1 ≠ i := by
          intro e
          exact hu_eq (hi_only u huS (Or.inl e.symm))
        have ne2 : u.2.1 ≠ i := by
          intro e
          exact hu_eq (hi_only u huS (Or.inr (Or.inl e.symm)))
        have ne3 : u.2.2 ≠ i := by
          intro e
          exact hu_eq (hi_only u huS (Or.inr (Or.inr e.symm)))
        have e1 : (fun x => if x = i then !(σ j) else σ x) u.1 = σ u.1 := if_neg ne1
        have e2 : (fun x => if x = i then !(σ j) else σ x) u.2.1 = σ u.2.1 := if_neg ne2
        have e3 : (fun x => if x = i then !(σ j) else σ x) u.2.2 = σ u.2.2 := if_neg ne3
        intro hall
        obtain ⟨h1, h2⟩ := hall
        exact hσu ⟨by rw [← e1, ← e2]; exact h1, by rw [← e1, ← e3]; exact h2⟩
    · intro x hx
      obtain ⟨u, hu, hux⟩ := hx
      have hxi : x ≠ i := by
        intro e
        have hcontains_i : containsVar u i := e ▸ hux
        have huS : u ∈ S := (Finset.mem_erase.mp hu).2
        have hut : u = t := hi_only u huS hcontains_i
        exact (Finset.mem_erase.mp hu).1 hut
      exact if_neg hxi
  have ext_gen : ∀ {A B : Finset (ℕ × ℕ × ℕ)},
      Relation.ReflTransGen BCE_Step A B →
      (∀ t ∈ A, t.1 ≠ t.2.1 ∨ t.2.1 ≠ t.2.2) →
      ∀ σ, satisfiesFormula σ B →
      ∃ τ, satisfiesFormula τ A ∧ ∀ x, varOccursIn B x → τ x = σ x := by
    intro A B h
    induction h with
    | refl =>
      intro _ σ hσ
      exact ⟨σ, hσ, fun x _ => rfl⟩
    | tail hab hstep ih =>
      intro hdist σ hσ
      obtain ⟨τm, hτm, hagm⟩ :=
        step_ext hstep (fun t ht => hdist t (subset_reach hab t ht)) hσ
      obtain ⟨τ, hτ, hag⟩ := ih hdist τm hτm
      refine ⟨τ, hτ, ?_⟩
      intro x hx
      obtain ⟨u, hu, hux⟩ := hx
      exact (hag x ⟨u, subset_step hstep u hu, hux⟩).trans (hagm x ⟨u, hu, hux⟩)
  have exists_fix_aux : ∀ k : ℕ, ∀ S : Finset (ℕ × ℕ × ℕ), S.card ≤ k →
      ∃ S', BCE_ToFixpoint S S' := by
    intro k
    induction k with
    | zero =>
      intro S hcard
      have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨S, Relation.ReflTransGen.refl, ?_⟩
      intro t ht
      rw [hS] at ht
      simp at ht
    | succ k ihk =>
      intro S hcard
      by_cases hrem : ∃ t, removable S t
      · obtain ⟨t, htrem⟩ := hrem
        have herase_card : (S.erase t).card ≤ k := by
          rw [Finset.card_erase_of_mem htrem.1]
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨t, htrem.1⟩
          omega
        obtain ⟨S', hfix⟩ := ihk (S.erase t) herase_card
        refine ⟨S', ?_, hfix.2⟩
        exact (Relation.ReflTransGen.single ⟨t, htrem, rfl⟩).trans hfix.1
      · refine ⟨S, Relation.ReflTransGen.refl, ?_⟩
        intro t ht hocc
        exact hrem ⟨t, ht, hocc⟩
  have exists_fix : ∀ S : Finset (ℕ × ℕ × ℕ), ∃ S', BCE_ToFixpoint S S' :=
    fun S => exists_fix_aux S.card S le_rfl
  have hS7 : claim_1 := by
    intro n _
    refine ⟨?_, ?_⟩
    · obtain ⟨S', hfix⟩ := exists_fix (pythConstraints n)
      refine ⟨S', hfix, ?_⟩
      intro σ hσ
      exact ext_gen hfix.1 (pyth_dist n) σ hσ
    · exact occ_part
  constructor
  · intro _
    exact hS7
  · intro _
    exact Audit.A2535.prove_claim_7

end Sub.S2535s7
