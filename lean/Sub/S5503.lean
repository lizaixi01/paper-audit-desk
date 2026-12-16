import Audit.A4368
import Audit.A4368s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5503

open Audit.A4368 Audit.A4368s6 Finset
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

theorem solution : Audit.A4368.claim_6 ↔ Audit.A4368s6.claim_1 := by
  constructor
  · intro t V _ g s hs P C B u v d p b h
    have incl (k : Bool) : shore g B k ⊆ shore g P k ∪ shore g C k := by
      have r := shoreSub g b k
      rwa [shore,shore,filter_union] at r
    have sep (k : Bool) : shore g P k ∩ shore g C k = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_filter_filter d)
    have r := t V V (splitEdge g) s hs u v _ _ _ _ _ _ (shoreSub g p false)
      (shoreSub g p true) (incl false) (incl true) (sep false) (sep true)
      ((splitBip g s B).mpr h)
    exact ⟨fun he le x hx => (mem_filter.mp (r.1 le he x hx)).1,
      fun he le x hx => (mem_filter.mp (r.2 le he x hx)).1⟩
  · intro t α β _ _ _ _ e s hs u v X Y C D U W hx hy hu hw hc hd h
    let _ : DecidableEq (α ⊕ β) := Classical.typeDecidableEq _
    have sep : Disjoint (X.disjSum Y) (C.disjSum D) := by
      rw [← disjoint_iff_inter_eq_empty] at hc hd
      refine disjoint_left.mpr ?_
      rintro (x|y) a b
      · exact disjoint_left.mp hc (inl_mem_disjSum.mp a) (inl_mem_disjSum.mp b)
      · exact disjoint_left.mp hd (inr_mem_disjSum.mp a) (inr_mem_disjSum.mp b)
    have incl : U.disjSum W ⊆ X.disjSum Y ∪ C.disjSum D := by
      rintro (x|y) a
      · simpa using hu (inl_mem_disjSum.mp a)
      · simpa using hw (inr_mem_disjSum.mp a)
    have p := t (glue e) s hs _ _ _ u v sep (disjSum_mono hx hy) incl ((glueBip e s U W).mpr h)
    constructor
    · intro le he y hy'
      suffices Sum.inr y ∈ U.disjSum W from inr_mem_disjSum.mp this
      apply p.1 (by rw [shoreRight,shoreRight,card_map,card_map]; exact he)
        (by rw [shoreRight,card_map]; exact le)
      rw [shoreRight,shoreRight]
      simpa using hy'
    · intro le he x hx'
      suffices Sum.inl x ∈ U.disjSum W from inl_mem_disjSum.mp this
      apply p.2 (by rw [shoreLeft,shoreLeft,card_map,card_map]; exact he)
        (by rw [shoreLeft,card_map]; exact le)
      rw [shoreLeft,shoreLeft]
      simpa using hx'

end Sub.S5503
