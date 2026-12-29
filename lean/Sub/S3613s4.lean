import Mathlib
import Audit.A3613
import Audit.A3613s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s4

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

open Audit.A3613s4

private theorem belongs {V : Type} [Fintype V] (G : SimpleGraph V) (a : V → Bool) :
    view a ∈ indepSets G ↔ Stable G a := by
  unfold indepSets Stable
  rw [mem_filter,and_iff_right (mem_powerset.mpr (subset_univ _)),separate]
  exact ⟨fun s i hi j hj uv => s hi hj uv.ne uv,fun s _ hi _ hj _ => s _ hi _ hj⟩

private theorem eachSum {V : Type} [Fintype V] (G : SimpleGraph V) (z : ℝ) :
    poly G z = indepPoly z G := by
  unfold poly indepPoly
  rw [← sum_filter]
  apply sum_bij (fun f _ => view f)
  · exact fun f h => (belongs G f).mpr (mem_filter.mp h).2
  · exact fun _ _ _ _ eq => view.injective eq
  · intro x h
    obtain ⟨f,rfl⟩ := view.surjective x
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,(belongs G f).mp h⟩,rfl⟩
  · intro f _
    rw [weight]

private theorem sums {V : Type} [Fintype V] (Q : ((V → Bool) × (V → Bool)) → Prop)
    (z : ℝ) (t : Finset (Finset V × Finset V))
    (h : ∀ p, (view p.1,view p.2) ∈ t ↔ Q p) :
    psum Q z = ∑ p ∈ t, z ^ (p.1.card+p.2.card) := by
  let e : ((V → Bool) × (V → Bool)) ≃ (Finset V × Finset V) := view.prodCongr view
  unfold psum
  rw [← sum_filter]
  refine sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
  · exact fun f hf => (h f).mpr (mem_filter.mp hf).2
  · exact fun _ _ _ _ eq => e.injective eq
  · intro x hx
    obtain ⟨a,rfl⟩ := e.surjective x
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,(h a).mp hx⟩,rfl⟩
  · intro p _
    change z ^ size2 p = z ^ ((view p.1).card + (view p.2).card)
    rw [weight,weight]
    rfl

private theorem sumI {V : Type} [Fintype V] (G : SimpleGraph V) (z : ℝ) :
    psum (PairI G) z =
      ∑ p ∈ (indepSets G ×ˢ indepSets G), z ^ (p.1.card+p.2.card) := by
  apply sums
  intro p
  rw [mem_product,belongs,belongs]
  rfl

private theorem sumJ {V : Type} [Fintype V] (G : SimpleGraph V) (z : ℝ) :
    psum (PairJ G) z =
      ∑ p ∈ jPairs G, z ^ (p.1.card+p.2.card) := by
  apply sums
  intro p
  unfold jPairs
  rw [mem_filter,mem_product,and_iff_right
    (And.intro (mem_powerset.mpr (subset_univ _)) (mem_powerset.mpr (subset_univ _)))]
  exact and_congr (separate G _ _).symm (color G p).symm

private theorem sumA {V : Type} [Fintype V] (G : SimpleGraph V) (z : ℝ) :
    psum (fun p => Apart G p.1 p.2) z =
      ∑ p ∈ ((univ : Finset V).powerset ×ˢ (univ : Finset V).powerset).filter
        (fun p => indepFrom G p.1 p.2), z ^ (p.1.card+p.2.card) := by
  apply sums
  intro p
  rw [mem_filter,mem_product,and_iff_right
    (And.intro (mem_powerset.mpr (subset_univ _)) (mem_powerset.mpr (subset_univ _)))]
  exact (separate G _ _).symm

private theorem copyCover {V : Type} (G : SimpleGraph V) : cover G = G.bipartiteDoubleCover := by
  ext a b
  cases a <;> cases b <;> simp [cover,crossG,SimpleGraph.bipartiteDoubleCover,SimpleGraph.adj_comm]

theorem solution : Audit.A3613.claim_4 ↔ Audit.A3613s4.claim_1 := by
  constructor
  · intro h V _ G z hz
    have v := h V G z hz
    rw [sumA,sumJ,sumI,copyCover,eachSum,eachSum] at v
    exact ⟨rfl,v.1,v.2.1,v.2.2.1,v.2.2.2.1⟩
  · intro h V _ G z hz
    obtain ⟨_,a,b,c,d⟩ := h V G z hz
    rw [sumA,sumJ,sumI,copyCover,eachSum,eachSum]
    exact ⟨a,b,c,d,le_trans (d.symm.trans c.symm).le (le_trans b a.symm.le)⟩

end Sub.S3613s4
