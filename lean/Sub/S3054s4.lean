import Mathlib
import Audit.A3054
import Audit.A3054s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3054s4

open Audit.A3054 Audit.A3054s4 SimpleGraph
open scoped Classical
variable {A B C D : Type}

theorem cliqueEquals [Fintype A] [DecidableEq A] (G : SimpleGraph A) :
    Audit.A3054.cliqueNum G = G.cliqueNum := by
  apply le_antisymm
  · obtain ⟨s,hs,hc⟩ := exists_clique_card_eq G
    rw [← hc]; exact hs.card_le_cliqueNum
  · obtain ⟨s,hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G)
    rw [← hs.card_eq]
    exact Audit.A3054.card_le_cliqueNum hs.isClique

theorem tightColor [Fintype A] [DecidableEq A] (G : SimpleGraph A) :
    chromNum G = Audit.A3054.cliqueNum G ↔ G.chromaticNumber = G.cliqueNum := by
  constructor
  · intro hc
    apply le_antisymm _ SimpleGraph.cliqueNum_le_chromaticNumber
    rw [chromaticNumber_le_iff_colorable,← cliqueEquals G,← hc]
    obtain ⟨f,hf⟩ := chromNum_spec G
    exact ⟨Coloring.mk f (fun {_ _} h => hf _ _ h)⟩
  · intro h
    apply le_antisymm _ (cliqueNum_le_chromNum G)
    rw [cliqueEquals]
    obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp h.le
    exact chromNum_le_of_coloring ⟨c,fun _ _ hab => c.valid hab⟩

theorem perfectSame [Fintype A] [DecidableEq A] (G : SimpleGraph A) :
    Audit.A3054.IsPerfect G ↔ graphPerfect G :=
  forall_congr' (fun _ => tightColor _)

theorem narrowSame [Fintype A] [DecidableEq A] (G : SimpleGraph A) (α : ℝ) :
    IsNarrow G α ↔ graphNarrow G α := by
  simp only [IsNarrow,IsGoodFunc,graphNarrow,graphGood,perfectSame]
  rfl

def omitVertex (v : A) : ({x : A // x ≠ v} ⊕ B) ≃ {x : A ⊕ B // x ≠ Sum.inl v} where
  toFun x := match x with
    | Sum.inl a => ⟨Sum.inl a.val, fun h => a.property (Sum.inl.inj h)⟩
    | Sum.inr b => ⟨Sum.inr b, by simp⟩
  invFun y := match y with
    | ⟨Sum.inl a,ha⟩ => Sum.inl ⟨a,fun h => ha (congrArg Sum.inl h)⟩
    | ⟨Sum.inr b,_⟩ => Sum.inr b
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨a|b,_⟩ <;> rfl

def replacement (H : SimpleGraph A) (J : SimpleGraph B) (v : A)
    (x y : {z : A ⊕ B // z ≠ Sum.inl v}) : Prop :=
  match x.val, y.val with
  | Sum.inl a, Sum.inl b => H.Adj a b
  | Sum.inr a, Sum.inr b => J.Adj a b
  | Sum.inl a, Sum.inr _ => H.Adj a v
  | Sum.inr _, Sum.inl b => H.Adj v b

theorem swapDomain (H : SimpleGraph A) (J : SimpleGraph B) (v : A)
    (x y : {i : A // i ≠ v} ⊕ B) :
    replacement H J v (omitVertex v x) (omitVertex v y) ↔ (graphSubst H J v).Adj x y := by
  cases x <;> cases y <;> rfl

theorem swapIso {H : SimpleGraph A} {J : SimpleGraph B} {K : SimpleGraph C} :
    (∃ v, Nonempty (K ≃g graphSubst H J v)) ↔ obtainedBySubstitution H J K := by
  constructor
  · rintro ⟨v,⟨r⟩⟩
    let e := r.toEquiv.trans (omitVertex v)
    have h (x y : C) : K.Adj x y ↔ replacement H J v (e x) (e y) :=
      r.map_adj_iff.symm.trans (swapDomain H J v _ _).symm
    refine ⟨v,e,h,?_,?_,?_⟩
    · intro a b
      rw [h,e.apply_symm_apply,e.apply_symm_apply]; rfl
    · intro a b ha hb
      rw [h,e.apply_symm_apply,e.apply_symm_apply]; rfl
    · intro a ha b
      rw [h,e.apply_symm_apply,e.apply_symm_apply]; rfl
  · rintro ⟨v,e,h,_⟩
    let r := e.trans (omitVertex v).symm
    refine ⟨v,⟨⟨r,?_⟩⟩⟩
    intro x y
    rw [← swapDomain H J v]
    change replacement H J v (omitVertex v ((omitVertex v).symm (e x)))
      (omitVertex v ((omitVertex v).symm (e y))) ↔ _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact (h x y).symm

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


theorem solution : Audit.A3054.claim_4 ↔ Audit.A3054s4.claim_1 := by
  constructor
  · intro h V W X _ _ _ A B G α hα ha hb hea heb hs
    let a := (Iso.comap (Fintype.equivFin V).symm A).symm
    let b := (Iso.comap (Fintype.equivFin W).symm B).symm
    let g := Iso.comap (Fintype.equivFin X).symm G
    obtain ⟨v,⟨r⟩⟩ := swapIso.mpr hs
    have m := isNarrow_iso a ((narrowSame A α).mpr hea)
    have n := isNarrow_iso b ((narrowSame B α).mpr heb)
    have s := g.trans (r.trans (relabelSubstitution a b v))
    have ht := h _ _ _ _ _ _ α hα m n ⟨ha,hb,a v,⟨s⟩⟩
    exact (narrowSame G α).mp (isNarrow_iso g ht)
  · intro h m n p A B G α hα he hf hs
    obtain ⟨ha,hb,hg⟩ := hs
    apply (narrowSame _ _).mpr
    exact h _ _ _ A B G α hα (by simpa using ha) (by simpa using hb) ((narrowSame _ _).mp he)
      ((narrowSame _ _).mp hf) (swapIso.mp hg)

end Sub.S3054s4
