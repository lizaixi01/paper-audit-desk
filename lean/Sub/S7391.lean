import Mathlib
import Audit.A6104

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7391

variable {α : Type} [DecidableEq α]

def p10edgeGraph (F : Finset (Sym2 α)) : SimpleGraph α :=
  SimpleGraph.fromRel (fun x y => s(x, y) ∈ F)

lemma p10_edgeGraph_adj {F : Finset (Sym2 α)} {a b : α} :
    (p10edgeGraph F).Adj a b ↔ a ≠ b ∧ s(a, b) ∈ F := by
  rw [p10edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, by rw [← Sym2.eq_swap]; exact h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

lemma p10_edgeGraph_mono {F1 F2 : Finset (Sym2 α)} (h : F1 ⊆ F2) : p10edgeGraph F1 ≤ p10edgeGraph F2 := by
  intro a b hab
  rw [p10_edgeGraph_adj] at hab ⊢
  exact ⟨hab.1, h hab.2⟩

lemma p10_reachable_mono {F1 F2 : Finset (Sym2 α)} (h : F1 ⊆ F2) {a b : α}
    (hr : (p10edgeGraph F1).Reachable a b) : (p10edgeGraph F2).Reachable a b :=
  SimpleGraph.Reachable.mono (p10_edgeGraph_mono h) hr

lemma p10_reachable_of_mem {F : Finset (Sym2 α)} {a b : α} (h : s(a, b) ∈ F) :
    (p10edgeGraph F).Reachable a b := by
  rcases eq_or_ne a b with rfl | hne
  · exact SimpleGraph.Reachable.refl a
  · exact SimpleGraph.Adj.reachable (p10_edgeGraph_adj.mpr ⟨hne, h⟩)

lemma p10_conn_iff {S : Finset (Sym2 α)} {f : Sym2 α} {x y : α} (hf : s(x, y) = f) :
    (∃ a b : α, s(a, b) = f ∧ (p10edgeGraph S).Reachable a b) ↔ (p10edgeGraph S).Reachable x y := by
  constructor
  · rintro ⟨a, b, hab, hr⟩
    have h2 : s(a, b) = s(x, y) := by rw [hab, hf]
    rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hr
    · exact hr.symm
  · intro hr
    exact ⟨x, y, hf, hr⟩

lemma p10_reachable_of_forall {H S : Finset (Sym2 α)}
    (h : ∀ f ∈ H, ∃ x y : α, s(x, y) = f ∧ (p10edgeGraph S).Reachable x y)
    {a b : α} (hr : (p10edgeGraph H).Reachable a b) : (p10edgeGraph S).Reachable a b := by
  have hr' : Relation.ReflTransGen (p10edgeGraph H).Adj a b :=
    (SimpleGraph.reachable_iff_reflTransGen a b).mp hr
  have hstep : ∀ x y : α, (p10edgeGraph H).Adj x y → (p10edgeGraph S).Reachable x y := by
    intro x y hxy
    have hxy' := p10_edgeGraph_adj.mp hxy
    exact (p10_conn_iff (rfl : s(x, y) = s(x, y))).mp (h _ hxy'.2)
  have h2 : ∀ {a b : α}, Relation.ReflTransGen (p10edgeGraph H).Adj a b → (p10edgeGraph S).Reachable a b := by
    intro a b h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl a
    | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)
  exact h2 hr'

lemma p10_reflTransGen_insert {F : Finset (Sym2 α)} {e : Sym2 α} {x y : α}
    (h : Relation.ReflTransGen (fun a b => s(a, b) ∈ insert e F) x y) :
    Relation.ReflTransGen (fun a b => s(a, b) ∈ F) x y ∨
    ∃ u v : α, e = s(u, v) ∧
      ((Relation.ReflTransGen (fun a b => s(a, b) ∈ F) x u ∧
        Relation.ReflTransGen (fun a b => s(a, b) ∈ F) v y) ∨
       (Relation.ReflTransGen (fun a b => s(a, b) ∈ F) x v ∧
        Relation.ReflTransGen (fun a b => s(a, b) ∈ F) u y)) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail hxz hzw ih =>
    rename_i z w
    rcases ih with ih | ⟨u, v, huv, hcase | hcase⟩
    · rcases Finset.mem_insert.mp hzw with he | hF
      · exact Or.inr ⟨z, w, he.symm, Or.inl ⟨ih, Relation.ReflTransGen.refl⟩⟩
      · exact Or.inl (ih.trans (Relation.ReflTransGen.single hF))
    · rcases hcase with ⟨hxu, hvz⟩
      rcases Finset.mem_insert.mp hzw with he | hF
      · have h2 : s(z, w) = s(u, v) := by rw [he, huv]
        rcases Sym2.eq_iff.mp h2 with ⟨hzu, hwv⟩ | ⟨hzv, hwu⟩
        · have hxu' : Relation.ReflTransGen (fun a b => s(a, b) ∈ F) x z := hzu.symm ▸ hxu
          exact Or.inr ⟨z, w, he.symm, Or.inl ⟨hxu', Relation.ReflTransGen.refl⟩⟩
        · exact Or.inl (by rw [hwu]; exact hxu)
      · exact Or.inr ⟨u, v, huv, Or.inl ⟨hxu, hvz.trans (Relation.ReflTransGen.single hF)⟩⟩
    · rcases hcase with ⟨hxv, huz⟩
      rcases Finset.mem_insert.mp hzw with he | hF
      · have h2 : s(z, w) = s(u, v) := by rw [he, huv]
        rcases Sym2.eq_iff.mp h2 with ⟨hzu, hwv⟩ | ⟨hzv, hwu⟩
        · exact Or.inl (by rw [hwv]; exact hxv)
        · have hxv' : Relation.ReflTransGen (fun a b => s(a, b) ∈ F) x z := hzv.symm ▸ hxv
          exact Or.inr ⟨z, w, he.symm, Or.inl ⟨hxv', Relation.ReflTransGen.refl⟩⟩
      · exact Or.inr ⟨u, v, huv, Or.inr ⟨hxv, huz.trans (Relation.ReflTransGen.single hF)⟩⟩
lemma p10_reachable_iff_reflTransGen {T : Finset (Sym2 α)} {a b : α} :
    (p10edgeGraph T).Reachable a b ↔ Relation.ReflTransGen (fun x y => s(x, y) ∈ T) a b := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail h1 h2 ih =>
      rename_i z w
      exact ih.tail (p10_edgeGraph_adj.mp h2).2
  · intro h
    have h2 : ∀ {a b : α}, Relation.ReflTransGen (fun x y => s(x, y) ∈ T) a b → (p10edgeGraph T).Reachable a b := by
      intro a b h
      induction h with
      | refl => exact SimpleGraph.Reachable.refl a
      | tail _ hbc ih => exact ih.trans (p10_reachable_of_mem hbc)
    exact h2 h

lemma p10_adj_of_mem {G : SimpleGraph α} {E : Finset (Sym2 α)}
    (hE : ∀ e : Sym2 α, e ∈ E ↔ ∃ a b : α, G.Adj a b ∧ e = s(a, b))
    {x y : α} (h : s(x, y) ∈ E) : G.Adj x y := by
  obtain ⟨a, b, hab, hf⟩ := (hE _).mp h
  have h2 : s(x, y) = s(a, b) := hf
  rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hab.symm

theorem prove_claim_10 : Audit.A6104.claim_10 := by
  intro α _ _ G E hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab hnot
    exact fun _ => hnot ((hE _).mpr ⟨a, b, hab, rfl⟩)
  · intro a b hab _ hr
    have hbot : p10edgeGraph (∅ : Finset (Sym2 α)) = ⊥ := by
      apply SimpleGraph.ext
      funext a b
      rw [p10_edgeGraph_adj, SimpleGraph.bot_adj]
      simp
    have hr' : (⊥ : SimpleGraph α).Reachable a b := hbot ▸ hr
    exact hab.ne (SimpleGraph.reachable_bot.mp hr')
  · intro F1 F2 h1 h2 hf1 hf2 a b hab hnot hr
    rw [Finset.mem_inter] at hnot
    rcases not_and_or.mp hnot with h | h
    · exact hf1 a b hab h (p10_reachable_mono Finset.inter_subset_left hr)
    · exact hf2 a b hab h (p10_reachable_mono Finset.inter_subset_right hr)
  · intro F hFE hFflat e heE heF
    classical
    set S : Finset (Sym2 α) := insert e F with hS
    set H : Finset (Sym2 α) :=
      E.filter (fun f => ∃ x y : α, s(x, y) = f ∧ (p10edgeGraph S).Reachable x y) with hH
    have hSE : S ⊆ E := by
      intro g hg
      rw [hS, Finset.mem_insert] at hg
      rcases hg with rfl | hg
      · exact heE
      · exact hFE hg
    have hHE : H ⊆ E := by
      intro g hg
      rw [hH] at hg
      exact (Finset.mem_filter.mp hg).1
    have hconv : ∀ g ∈ H, ∃ x y : α, s(x, y) = g ∧ (p10edgeGraph S).Reachable x y := by
      intro g hg
      rw [hH] at hg
      exact (Finset.mem_filter.mp hg).2
    have hFH : F ⊆ H := by
      intro g hg
      rw [hH, Finset.mem_filter]
      refine ⟨hFE hg, ?_⟩
      obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective g
      have hxy' : s(x, y) = g := hxy
      exact ⟨x, y, hxy', p10_reachable_of_mem (by rw [hxy', hS]; exact Finset.mem_insert_of_mem hg)⟩
    have heH : e ∈ H := by
      rw [hH, Finset.mem_filter]
      refine ⟨heE, ?_⟩
      obtain ⟨a, b, hab, hf⟩ := (hE e).mp heE
      exact ⟨a, b, hf.symm, p10_reachable_of_mem (by
        rw [hS]
        exact Finset.mem_insert.mpr (Or.inl hf.symm))⟩
    have hHflat : Audit.A6104.IsGraphicFlat G H := by
      intro a b hab hnot hr
      have hrS : (p10edgeGraph S).Reachable a b := p10_reachable_of_forall hconv hr
      have h1 : s(a, b) ∈ E := (hE _).mpr ⟨a, b, hab, rfl⟩
      exact hnot (by
        rw [hH, Finset.mem_filter]
        exact ⟨h1, a, b, rfl, hrS⟩)
    have hmin : ∀ H' : Finset (Sym2 α), H' ⊆ E → Audit.A6104.IsGraphicFlat G H' → F ⊂ H' → H' ⊆ H → H' = H := by
      intro H' hH'E hH'flat hFH' hH'H
      by_cases heH' : e ∈ H'
      · have hSH' : S ⊆ H' := by
          intro g hg
          rw [hS, Finset.mem_insert] at hg
          rcases hg with rfl | hg
          · exact heH'
          · exact hFH'.1 hg
        have hHH' : H ⊆ H' := by
          intro g hg
          have hgE : g ∈ E := hHE hg
          obtain ⟨x, y, hxy, hr⟩ := hconv g hg
          have hr2 : (p10edgeGraph H').Reachable x y := p10_reachable_mono hSH' hr
          by_contra hnot
          have hadj : G.Adj x y := p10_adj_of_mem hE (hxy.symm ▸ hgE)
          exact hH'flat x y hadj (hxy.symm ▸ hnot) hr2
        exact Finset.Subset.antisymm hH'H hHH'
      · exfalso
        have hne : H' ≠ F := by
          intro hEq
          exact (Finset.ssubset_iff_subset_ne.mp hFH').2 hEq.symm
        obtain ⟨g, hgH', hgF⟩ : ∃ g, g ∈ H' ∧ g ∉ F := by
          obtain ⟨g, hg1, hg2⟩ := Finset.exists_of_ssubset hFH'
          exact ⟨g, hg1, hg2⟩
        have hgH : g ∈ H := hH'H hgH'
        have hgE : g ∈ E := hHE hgH
        obtain ⟨x, y, hxy, hr⟩ := hconv g hgH
        have hpath : Relation.ReflTransGen (fun a b => s(a, b) ∈ insert e F) x y :=
          (p10_reachable_iff_reflTransGen.mp hr)
        have hxyH' : (p10edgeGraph H').Reachable x y := p10_reachable_of_mem (hxy.symm ▸ hgH')
        rcases p10_reflTransGen_insert hpath with hxyF | ⟨u, v, huv, hcase⟩
        · have hadj : G.Adj x y := p10_adj_of_mem hE (hxy.symm ▸ hgE)
          have hxyF' : s(x, y) ∈ F := by
            by_contra hnot
            exact hFflat x y hadj hnot (p10_reachable_iff_reflTransGen.mpr hxyF)
          exact hgF (hxy ▸ hxyF')
        · rcases hcase with ⟨hxu, hvy⟩ | ⟨hxv, huy⟩
          · have h1 : (p10edgeGraph H').Reachable u x := (p10_reachable_mono hFH'.1 (p10_reachable_iff_reflTransGen.mpr hxu)).symm
            have h2 : (p10edgeGraph H').Reachable y v := (p10_reachable_mono hFH'.1 (p10_reachable_iff_reflTransGen.mpr hvy)).symm
            have huvR : (p10edgeGraph H').Reachable u v := (h1.trans hxyH').trans h2
            have hadj : G.Adj u v := p10_adj_of_mem hE (huv.symm ▸ heE)
            exact heH' (by
              by_contra hnot
              exact hH'flat u v hadj (huv.symm ▸ hnot) huvR)
          · have h1 : (p10edgeGraph H').Reachable v x := (p10_reachable_mono hFH'.1 (p10_reachable_iff_reflTransGen.mpr hxv)).symm
            have h2 : (p10edgeGraph H').Reachable y u := (p10_reachable_mono hFH'.1 (p10_reachable_iff_reflTransGen.mpr huy)).symm
            have huvR : (p10edgeGraph H').Reachable v u := (h1.trans hxyH').trans h2
            have hadj : G.Adj v u := p10_adj_of_mem hE (by rw [Sym2.eq_swap, ← huv]; exact heE)
            exact heH' (by
              by_contra hnot
              exact hH'flat v u hadj (by rw [Sym2.eq_swap, ← huv]; exact hnot) huvR)
    have hFne : F ≠ H := by
      intro hEq
      exact heF (hEq.symm ▸ heH)
    have hFssub : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hFH, hFne⟩
    refine ⟨H, ⟨hHE, hHflat, hFssub, heH, hmin⟩, ?_⟩
    intro H2 hH2
    obtain ⟨hH2E, hH2flat, hFH2, heH2, hH2min⟩ := hH2
    have hHH2 : H ⊆ H2 := by
      intro g hg
      have hgE : g ∈ E := hHE hg
      obtain ⟨x, y, hxy, hr⟩ := hconv g hg
      have hSH2 : S ⊆ H2 := by
        intro g' hg'
        rw [hS, Finset.mem_insert] at hg'
        rcases hg' with rfl | hg'
        · exact heH2
        · exact hFH2.1 hg'
      have hr2 : (p10edgeGraph H2).Reachable x y := p10_reachable_mono hSH2 hr
      by_contra hnot
      have hadj : G.Adj x y := p10_adj_of_mem hE (hxy.symm ▸ hgE)
      exact hH2flat x y hadj (hxy.symm ▸ hnot) hr2
    exact (hH2min H hHE hHflat hFssub hHH2).symm

end Sub.S7391
