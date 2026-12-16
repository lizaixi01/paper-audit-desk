import Audit.A4368
import Audit.A4368s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5506

open Audit.A4368 Audit.A4368s9 Finset
open scoped Classical

variable {V α β : Type}

theorem neg_card {γ : Type} (B : Finset γ) (p : γ → Bool) :
    (B.filter fun v => p v = false).card = B.card - (B.filter fun v => p v).card := by
  have h := card_filter_add_card_filter_not (s := B) (fun v => p v = true)
  simp only [Bool.not_eq_true] at h
  omega

noncomputable def splitEdge (g : Bigraph V) (u v : V) : Bool :=
  decide (g.side u = false ∧ g.side v = true ∧ g.adj u v)

theorem splitFalse (g : Bigraph V) (B : Finset V) (u : V) (hu : g.side u = false) :
    anti g B u = (shore g B true).filter (fun v => splitEdge g u v = false) := by
  ext v
  cases hv : g.side v <;> simp [shore,anti,splitEdge,hu,hv]

theorem splitTrue (g : Bigraph V) (B : Finset V) (v : V) (hv : g.side v = true) :
    anti g B v = (shore g B false).filter (fun u => splitEdge g u v = false) := by
  ext u
  have he : g.adj u v ↔ g.adj v u := ⟨g.symm u v,g.symm v u⟩
  cases hu : g.side u <;> simp [shore,anti,splitEdge,hu,hv,he]

theorem splitBip (g : Bigraph V) (s : ℕ) (B : Finset V) :
    IsBiplex (splitEdge g) s (shore g B false) (shore g B true) ↔ Bip g s B := by
  constructor
  · intro h v hv
    cases he : g.side v with
    | false =>
      rw [splitFalse g B v he,neg_card]
      exact h.1 v (mem_filter.mpr ⟨hv,he⟩)
    | true =>
      rw [splitTrue g B v he,neg_card]
      exact h.2 v (mem_filter.mpr ⟨hv,he⟩)
  · intro h
    constructor
    · intro u hu
      obtain ⟨hm,hs⟩ := mem_filter.mp hu
      have ht := h u hm
      rw [splitFalse g B u hs,neg_card] at ht
      exact ht
    · intro v hv
      obtain ⟨hm,hs⟩ := mem_filter.mp hv
      have ht := h v hm
      rw [splitTrue g B v hs,neg_card] at ht
      exact ht

theorem shoreSub (g : Bigraph V) {A B : Finset V} (h : A ⊆ B) (k : Bool) :
    shore g A k ⊆ shore g B k := filter_subset_filter _ h

def glueAdj (e : α → β → Bool) : α ⊕ β → α ⊕ β → Prop
  | .inl x, .inr y => e x y = true
  | .inr y, .inl x => e x y = true
  | _, _ => False

def glue (e : α → β → Bool) : Bigraph (α ⊕ β) where
  side := Sum.elim (fun _ => false) (fun _ => true)
  adj := glueAdj e
  symm := by intro x y; cases x <;> cases y <;> simp [glueAdj]
  cross := by intro x y; cases x <;> cases y <;> simp [glueAdj]

theorem glueBip (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β) :
    Bip (glue e) s (X.disjSum Y) ↔ IsBiplex e s X Y := by
  have l (x : α) : (anti (glue e) (X.disjSum Y) (.inl x)).card =
      Y.card - (Y.filter fun y => e x y).card := by
    have f : anti (glue e) (X.disjSum Y) (.inl x) =
        (∅ : Finset α).disjSum (Y.filter fun y => e x y = false) := by
      ext v
      cases v <;> simp [anti,glue,glueAdj]
    rw [f,card_disjSum,card_empty,zero_add,neg_card]
  have r (y : β) : (anti (glue e) (X.disjSum Y) (.inr y)).card =
      X.card - (X.filter fun x => e x y).card := by
    have f : anti (glue e) (X.disjSum Y) (.inr y) =
        (X.filter fun x => e x y = false).disjSum (∅ : Finset β) := by
      ext v
      cases v <;> simp [anti,glue,glueAdj]
    rw [f,card_disjSum,card_empty,add_zero,neg_card]
  constructor
  · intro h
    exact ⟨fun x hx => (l x) ▸ h (.inl x) (inl_mem_disjSum.mpr hx),
      fun y hy => (r y) ▸ h (.inr y) (inr_mem_disjSum.mpr hy)⟩
  · intro h v hv
    cases v with
    | inl x => rw [l]; exact h.1 x (inl_mem_disjSum.mp hv)
    | inr y => rw [r]; exact h.2 y (inr_mem_disjSum.mp hv)

theorem shoreLeft (e : α → β → Bool) (X : Finset α) (Y : Finset β) :
    shore (glue e) (X.disjSum Y) false = X.map Function.Embedding.inl := by
  ext v
  rw [shore,mem_filter]
  cases v <;> simp [glue]

theorem shoreRight (e : α → β → Bool) (X : Finset α) (Y : Finset β) :
    shore (glue e) (X.disjSum Y) true = Y.map Function.Embedding.inr := by
  ext v
  rw [shore,mem_filter]
  cases v <;> simp [glue]

theorem splitNeighL [Fintype V] (g : Bigraph V) (u : V) (hu : g.side u = false) :
    univ.filter (fun v => splitEdge g u v) = neighG g u := by
  apply filter_congr
  intro v _
  simp only [splitEdge,decide_eq_true_eq,hu,true_and]
  exact ⟨And.right,fun h => ⟨by have h' := g.cross u v h; grind,h⟩⟩

theorem splitNeighR [Fintype V] (g : Bigraph V) (v : V) (hv : g.side v = true) :
    univ.filter (fun u => splitEdge g u v) = neighG g v := by
  apply filter_congr
  intro u _
  simp only [splitEdge,decide_eq_true_eq,hv,true_and]
  exact ⟨fun h => g.symm u v h.2,fun h => ⟨by have h' := g.cross v u h; grind,g.symm v u h⟩⟩

theorem glueNeighL [Fintype α] [Fintype β] (e : α → β → Bool) (x : α) :
    neighG (glue e) (.inl x) = (univ.filter fun y => e x y).map Function.Embedding.inr := by
  ext v
  rw [neighG,mem_filter]
  cases v <;> simp [glue,glueAdj]

theorem glueNeighR [Fintype α] [Fintype β] (e : α → β → Bool) (y : β) :
    neighG (glue e) (.inr y) = (univ.filter fun x => e x y).map Function.Embedding.inl := by
  ext v
  rw [neighG,mem_filter]
  cases v <;> simp [glue,glueAdj]

theorem oppCount [Fintype α] [Fintype β] (e : α → β → Bool) (X : Finset α) (Y : Finset β) (x : α ⊕ β) :
    (anti (glue e) (shore (glue e) (X.disjSum Y) true) x).card =
    (Y.filter fun w => Opp9 e x (.inr w) = true).card := by
  have h : anti (glue e) (shore (glue e) (X.disjSum Y) true) x =
      (Y.filter fun w => Opp9 e x (.inr w) = true).map Function.Embedding.inr := by
    ext v
    simp only [anti,mem_filter,shore]
    cases x <;> cases v <;> simp [glue,glueAdj,Opp9]
  rw [h,card_map]

theorem extra [Fintype V] (g : Bigraph V) (s : ℕ) (P B : Finset V) (x : V)
    (far : s < (anti g (shore g P true) x).card)
    (sub : P ⊆ B) (bp : Bip g s B) : x ∉ B := by
  intro hx
  have sm : anti g (shore g P true) x ⊆ anti g B x :=
    filter_subset_filter _ (Subset.trans (filter_subset _ _) sub)
  exact (not_lt_of_ge ((card_le_card sm).trans (bp x hx))) far

theorem solution : Audit.A4368.claim_9 ↔ Audit.A4368s9.claim_1 := by
  constructor
  · intro t V _ g s hs P C a b
    have useB (B : Finset V) (sub : P ⊆ B) (bp : Bip g s B) :=
      t V V (splitEdge g) s hs a b _ _ ∅ ∅ _ _ (shoreSub g sub false) (shoreSub g sub true)
        (by simp) (by simp) ((splitBip g _ _).mpr bp)
    constructor
    · intro u hu he
      have ee := splitNeighL g u (mem_filter.mp hu).2
      constructor
      · intro B sub bp le v hv
        rw [← ee] at he hv
        have h := (useB B sub bp).1 u hu (by omega)
        exact (mem_filter.mp (h.1 le v (mem_filter.mp hv).2)).1
      · intro _ x _ far B sub bp
        exact extra g s P B x far sub bp
    · intro v hv he
      have ee := splitNeighR g v (mem_filter.mp hv).2
      constructor
      · intro B sub bp le u hu
        rw [← ee] at he hu
        have h := (useB B sub bp).2 le v hv (by omega)
        exact (mem_filter.mp (h u (mem_filter.mp hu).2)).1
      · intro _ x _ far B sub bp
        exact extra g s P B x far sub bp
  · intro t α β _ _ _ _ e s hs a b X Y C D U W hx hy _ _ h
    have sub := disjSum_mono hx hy
    have bp := (glueBip e s U W).mpr h
    obtain ⟨l,r⟩ := t (glue e) s hs (X.disjSum Y) (C.disjSum D) a b
    constructor
    · intro u hu he
      have f := l (.inl u) (mem_filter.mpr ⟨inl_mem_disjSum.mpr hu,rfl⟩)
      rw [glueNeighL,card_map] at f
      obtain ⟨main,add⟩ := f (by omega)
      constructor
      · intro le v ev
        have bound := main _ sub bp (by rw [shoreRight,card_map]; exact le)
        exact inr_mem_disjSum.mp (bound (mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,ev⟩,rfl⟩))
      · intro allN x xc far
        cases x with
        | inl x =>
          have inc : (univ.filter fun y => e u y).map Function.Embedding.inr ⊆ X.disjSum Y := by
            intro w hw
            obtain ⟨y,hy',rfl⟩ := mem_map.mp hw
            exact inr_mem_disjSum.mpr (allN _ (mem_filter.mp hy').2)
          rw [← oppCount e X Y (.inl x)] at far
          have ex := add inc (.inl x) (mem_filter.mpr ⟨inl_mem_disjSum.mpr xc,rfl⟩) far _ sub bp
          exact fun m => ex (inl_mem_disjSum.mpr m)
        | inr x => simp [Opp9] at far
    · intro le v hv he u eu
      have f := r (.inr v) (mem_filter.mpr ⟨inr_mem_disjSum.mpr hv,rfl⟩)
      rw [glueNeighR,card_map] at f
      have bound := (f (by omega)).1 _ sub bp (by rw [shoreLeft,card_map]; exact le)
      exact inl_mem_disjSum.mp (bound (mem_map.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,eu⟩,rfl⟩))

end Sub.S5506
