import Mathlib
import Audit.A3613
import Audit.A3613s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s1

open Audit.A3613 Finset
open scoped Classical

private noncomputable def view {V : Type} [Fintype V] : (V → Bool) ≃ Finset V where
  toFun f := univ.filter fun i => f i = true
  invFun s i := decide (i ∈ s)
  left_inv := by
    intro f
    funext i
    simp
  right_inv := by
    intro s
    ext i
    simp

private theorem reading {V : Type} [Fintype V] (f : V → Bool) (i : V) :
    i ∈ view f ↔ f i = true := by
  simp [view]

private theorem weight {V : Type} [Fintype V] (f : V → Bool) :
    (view f).card = wtN f := by
  change (univ.filter fun i => f i = true).card = _
  rw [card_filter,wtN]
  apply sum_congr rfl
  intro v _
  cases f v <;> simp

private theorem separate {V : Type} [Fintype V] (G : SimpleGraph V) (f g : V → Bool) :
    Apart G f g ↔ ∀ a ∈ view f, ∀ b ∈ view g, ¬ G.Adj a b := by
  constructor
  · intro h a ha b hb edge
    exact h a b edge ((reading _ _).mp ha) ((reading _ _).mp hb)
  · intro h a b edge u v
    exact h a ((reading _ _).mpr u) b ((reading _ _).mpr v) edge

private theorem color {V : Type} [Fintype V] (G : SimpleGraph V) (p : (V → Bool) × (V → Bool)) :
    BipOn G (joinSet p) ↔
      (G.induce ((view p.1 : Set V) ∪ (view p.2 : Set V))).IsBipartite := by
  let U : Set V := (view p.1 : Set V) ∪ (view p.2 : Set V)
  let e : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide)
  have mem (i : V) : i ∈ U ↔ joinSet p i = true := by
    simp [U,reading,joinSet]
  constructor
  · rintro ⟨c,valid⟩
    refine ⟨SimpleGraph.Coloring.mk (fun a : U => e (c a.val)) ?_⟩
    intro a b adj eq
    exact valid _ _ adj ((mem _).mp a.property) ((mem _).mp b.property) (e.injective eq)
  · rintro ⟨c⟩
    let f := fun i : V => if h : i ∈ U then e.symm (c ⟨i,h⟩) else false
    refine ⟨f,?_⟩
    intro a b adj ha hb eq
    have ma := (mem a).mpr ha
    have mb := (mem b).mpr hb
    have diff : c ⟨a,ma⟩ ≠ c ⟨b,mb⟩ := c.valid adj
    simp only [f,dif_pos ma,dif_pos mb] at eq
    exact diff (e.symm.injective eq)

open Audit.A3613s1

private theorem translate {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (∃ e : {p // PairI G p} ≃ {p // PairJ G p}, ∀ p, size2 (e p).val = size2 p.val) ↔
    ∃ f : Finset V × Finset V → Finset V × Finset V,
      Set.BijOn f (Set.prod (indepSets V G) (indepSets V G)) (pairsJ V G) ∧
      ∀ p ∈ Set.prod (indepSets V G) (indepSets V G), pairSize V (f p) = pairSize V p := by
  let p : ((V → Bool) × (V → Bool)) ≃ (Finset V × Finset V) := view.prodCongr view
  let I := Set.prod (indepSets V G) (indepSets V G)
  let J := pairsJ V G
  have left (a) : PairI G a ↔ p a ∈ I :=
    and_congr (separate G a.1 a.1) (separate G a.2 a.2)
  have right (a) : PairJ G a ↔ p a ∈ J := by
    change (Apart G a.1 a.2 ∧ _) ↔ (indepFrom V G (view a.1) (view a.2) ∧
      (G.induce (↑(view a.1 ∪ view a.2) : Set V)).IsBipartite)
    rw [coe_union]
    exact and_congr (separate G _ _) (color G a)
  let e : {a // PairI G a} ≃ I := p.subtypeEquiv left
  let t : {a // PairJ G a} ≃ J := p.subtypeEquiv right
  have size (a) : pairSize V (p a) = size2 a := by
    change (view a.1).card + (view a.2).card = _
    rw [weight,weight]
    rfl
  have ls (a) : pairSize V (e a).val = size2 a.val := size _
  have rs (a) : pairSize V (t a).val = size2 a.val := size _
  constructor
  · rintro ⟨f,h⟩
    let q := (e.symm.trans f).trans t
    let g := fun x => if m : x ∈ I then (q ⟨x,m⟩).val else x
    have step (x : I) : g x.val = (q x).val := by simp only [g,dif_pos x.property]
    refine ⟨g,⟨?_,?_,?_⟩,?_⟩
    · intro x hx
      rw [step ⟨x,hx⟩]
      exact (q ⟨x,hx⟩).property
    · intro x hx y hy eq
      rw [step ⟨x,hx⟩,step ⟨y,hy⟩] at eq
      exact congrArg Subtype.val (q.injective (Subtype.ext eq))
    · intro y hy
      let a := q.symm ⟨y,hy⟩
      exact ⟨a.val,a.property,(step a).trans (congrArg Subtype.val (q.apply_symm_apply ⟨y,hy⟩))⟩
    · intro x hx
      let a : I := ⟨x,hx⟩
      rw [step a]
      exact (rs (f (e.symm a))).trans ((h _).trans ((ls _).symm.trans
        (congrArg (fun r : I => pairSize V r.val) (e.apply_symm_apply a))))
  · rintro ⟨g,b,h⟩
    let q : I ≃ J := Set.BijOn.equiv g b
    let f := (e.trans q).trans t.symm
    refine ⟨f,?_⟩
    intro a
    rw [← rs,← ls a]
    change pairSize V (t (t.symm (q (e a)))).val = _
    rw [t.apply_symm_apply]
    exact h _ (e a).property

theorem solution : Audit.A3613.claim_1 ↔ Audit.A3613s1.claim_1 := by
  constructor
  · intro h V _ _ G
    exact (translate G).mp (h V G)
  · intro h V _ G
    exact (translate G).mpr (h V G)

end Sub.S3613s1
