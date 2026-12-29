import Mathlib
import Audit.A3054
import Audit.A3054s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3054s3

open Audit.A3054 Audit.A3054s3 SimpleGraph
open scoped Classical
variable {A B C D : Type}

theorem subAdj {H : SimpleGraph A} {J : SimpleGraph B} (v : A)
    (i j : {a : A // a ≠ v} ⊕ B) :
    (graphSubst H J v).Adj i j ↔ SubstituteAdj H J v i j := by
  cases i <;> cases j <;> simp only [graphSubst,SubstituteAdj]
  exact H.adj_comm _ _

theorem obtainIso {H : SimpleGraph A} {J : SimpleGraph B} {K : SimpleGraph C} (v : A) :
    Nonempty (K ≃g graphSubst H J v) ↔ ObtainedBySubstitution H J v K := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toEquiv,fun x y => e.map_adj_iff.symm.trans (subAdj _ _ _)⟩
  · rintro ⟨f,hf⟩
    exact ⟨⟨f,fun {x y} => (subAdj _ _ _).trans (hf x y).symm⟩⟩

theorem freeIff (G : SimpleGraph A) (H : SimpleGraph B) :
    IsInducedFree G H ↔ (∀ f : B → A, Function.Injective f →
      ¬ (∀ u v, G.Adj (f u) (f v) ↔ H.Adj u v)) := by
  constructor
  · exact fun h f hf hj => h ⟨⟨f,hf⟩,hj⟩
  · rintro h ⟨f,hf⟩; exact h f f.injective hf

theorem outcome (G : SimpleGraph A) [Fintype A] [DecidableEq A] (r : ℝ) :
    (r ≤ (Audit.A3054.cliqueNum G : ℝ) ∨ r ≤ (stabNum G : ℝ)) ↔
    (∃ s : Finset A, r ≤ (s.card:ℝ) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y) ∨
    (∃ s : Finset A, r ≤ (s.card:ℝ) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y) := by
  constructor
  · rintro (hc|hs)
    · obtain ⟨s,hs,he⟩ := exists_clique_card_eq G
      exact Or.inl ⟨s,by rwa [he],fun x hx y hy hxy => hs hx hy hxy⟩
    · obtain ⟨s,hc,he⟩ := exists_clique_card_eq Gᶜ
      exact Or.inr ⟨s,by rw [he]; exact hs,fun x hx y hy hxy => (hc hx hy hxy).2⟩
  · rintro (⟨s,hr,hs⟩|⟨s,hr,hs⟩)
    · have hc : G.IsClique (s : Set A) := fun x hx y hy hxy => hs x hx y hy hxy
      exact Or.inl (hr.trans (by exact_mod_cast Audit.A3054.card_le_cliqueNum hc))
    · have hc : Gᶜ.IsClique (s : Set A) := fun x hx y hy hxy => ⟨hxy,hs x hx y hy hxy⟩
      exact Or.inr (hr.trans (Nat.cast_le.mpr (Audit.A3054.card_le_cliqueNum hc)))

theorem finiteEH {m : ℕ} (H : SimpleGraph (Fin m)) : HasEHGraph H ↔ EHProperty H := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    refine ⟨δ,hδ,?_⟩
    intro W _ G hf
    let e := (Fintype.equivFin W).symm
    let F := G.comap e
    have hfree : IsInducedFree F H := by
      rintro ⟨f,hf'⟩
      exact hf (e ∘ f) (e.injective.comp f.injective) hf'
    have c : F ≃g G := Iso.comap e G
    have s : Fᶜ ≃g Gᶜ := ⟨c.toEquiv,by
      intro i j
      change (c i ≠ c j ∧ ¬G.Adj (c i) (c j)) ↔ (i ≠ j ∧ ¬F.Adj i j)
      rw [c.map_adj_iff, c.injective.ne_iff]⟩
    have ht := h _ F hfree
    rw [stabNum,cliqueNum_iso c,cliqueNum_iso s] at ht
    exact (outcome G _).mp ht
  · rintro ⟨δ,hδ,h⟩
    refine ⟨δ,hδ,?_⟩
    intro n G hf
    have hh := (outcome G _).mpr (h _ G ((freeIff _ _).mp hf))
    rwa [Fintype.card_fin] at hh

theorem moveEH {F : SimpleGraph A} {G : SimpleGraph B} (e : F ≃g G)
    (h : EHProperty F) : EHProperty G := by
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ,hδ,?_⟩
  intro W _ S hf
  apply h W S
  intro f hi he
  apply hf (f ∘ e.symm) (hi.comp e.symm.injective)
  intro x y
  exact (he _ _).trans e.symm.map_adj_iff

noncomputable def relabelSubstitution {F : SimpleGraph A} {G : SimpleGraph B}
    {H : SimpleGraph C} {K : SimpleGraph D} (e : F ≃g H) (g : G ≃g K) (v : A) :
    graphSubst F G v ≃g graphSubst H K (e v) where
  toEquiv := Equiv.sumCongr
    (e.toEquiv.subtypeEquiv (p := fun i => i ≠ v) (q := fun i => i ≠ e v)
      (fun _ => e.injective.ne_iff.symm)) g.toEquiv
  map_rel_iff' := by
    intro x y
    cases x <;> cases y
    · exact e.map_adj_iff
    · exact e.map_adj_iff
    · exact e.map_adj_iff
    · exact g.map_adj_iff

theorem solution : Audit.A3054.claim_3 ↔ Audit.A3054s3.claim_1 := by
  constructor
  · intro h V W X _ _ _ A B ha hb hea heb v G hs
    let a := (Iso.comap (Fintype.equivFin V).symm A).symm
    let b := (Iso.comap (Fintype.equivFin W).symm B).symm
    let g := Iso.comap (Fintype.equivFin X).symm G
    obtain ⟨r⟩ := (obtainIso v).mpr hs
    have m := (finiteEH _).mpr (moveEH a hea)
    have n := (finiteEH _).mpr (moveEH b heb)
    have s := g.trans (r.trans (relabelSubstitution a b v))
    have ht := h _ _ _ _ _ _ m n ⟨ha,hb,a v,⟨s⟩⟩
    exact moveEH g ((finiteEH _).mp ht)
  · intro h m n p A B G he hf hs
    obtain ⟨ha,hb,v,hg⟩ := hs
    apply (finiteEH _).mpr
    exact h _ _ _ A B (by simpa using ha) (by simpa using hb) ((finiteEH _).mp he)
      ((finiteEH _).mp hf) v G ((obtainIso _).mp hg)

end Sub.S3054s3
