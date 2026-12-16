import Audit.A4368
import Audit.A4368s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5505

open Audit.A4368 Audit.A4368s8 Finset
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

theorem twoL [Fintype V] (g : Bigraph V) (u v : V)
    (hu : g.side u = false) (hv : g.side v = false) :
    (univ.filter fun w => splitEdge g u w && splitEdge g v w) =
      neighG g u ∩ neighG g v := by
  ext w
  simp only [neighG,mem_inter,mem_filter,mem_univ,true_and,Bool.and_eq_true,
    splitEdge,decide_eq_true_eq,hu,hv,true_and]
  have er (x : V) (hx : g.side x = false) (h : g.adj x w) : g.side w = true := by
    have a := g.cross x w h
    grind
  exact ⟨fun h => ⟨h.1.2,h.2.2⟩,fun h => ⟨⟨er u hu h.1,h.1⟩,⟨er v hv h.2,h.2⟩⟩⟩

theorem twoGlueL [Fintype α] [Fintype β] (e : α → β → Bool) (u v : α) :
    letI : DecidableEq (α ⊕ β) := Classical.typeDecidableEq _
    neighG (glue e) (.inl u) ∩ neighG (glue e) (.inl v) =
      (univ.filter fun w => e u w && e v w).map Function.Embedding.inr := by
  ext w
  simp only [mem_inter,neighG,mem_filter,mem_univ,true_and]
  cases w <;> simp [glue,glueAdj]

theorem twoR [Fintype V] (g : Bigraph V) (u v : V)
    (hu : g.side u = true) (hv : g.side v = true) :
    (univ.filter fun w => splitEdge g w u && splitEdge g w v) =
      neighG g u ∩ neighG g v := by
  ext w
  simp only [neighG,mem_inter,mem_filter,mem_univ,true_and,Bool.and_eq_true,
    splitEdge,decide_eq_true_eq,hu,hv,true_and]
  have er (x : V) (hx : g.side x = true) (h : g.adj x w) : g.side w = false := by
    have a := g.cross x w h
    grind
  exact ⟨fun h => ⟨g.symm _ _ h.1.2,g.symm _ _ h.2.2⟩,fun h =>
    ⟨⟨er u hu h.1,g.symm _ _ h.1⟩,⟨er v hv h.2,g.symm _ _ h.2⟩⟩⟩

theorem twoGlueR [Fintype α] [Fintype β] (e : α → β → Bool) (u v : β) :
    letI : DecidableEq (α ⊕ β) := Classical.typeDecidableEq _
    neighG (glue e) (.inr u) ∩ neighG (glue e) (.inr v) =
      (univ.filter fun w => e w u && e w v).map Function.Embedding.inl := by
  ext w
  simp only [mem_inter,neighG,mem_filter,mem_univ,true_and]
  cases w <;> simp [glue,glueAdj]

theorem solution : Audit.A4368.claim_8 ↔ Audit.A4368s8.claim_1 := by
  constructor
  · intro t V _ g s hs a b u v B h
    obtain ⟨l,r⟩ := t V V (splitEdge g) s hs a b
    have bp := (splitBip g s B).mpr h
    constructor
    · rintro hu hv lt le ⟨mu,mv⟩
      apply l u v _ _ _ bp (mem_filter.mpr ⟨mu,hu⟩) (mem_filter.mpr ⟨mv,hv⟩) le
      rw [twoL g u v hu hv]
      omega
    · rintro hu hv lt le ⟨mu,mv⟩
      apply r u v _ _ _ bp (mem_filter.mpr ⟨mu,hu⟩) (mem_filter.mpr ⟨mv,hv⟩) le
      rw [twoR g u v hu hv]
      omega
  · intro t α β _ _ _ _ e s hs a b
    constructor
    · intro u v lt X Y h mu mv le
      have l := (t (glue e) s hs a b (.inl u) (.inl v) _ ((glueBip e s X Y).mpr h)).1 rfl rfl
      erw [twoGlueL e u v,card_map,shoreRight,card_map] at l
      exact l (by omega) le ⟨inl_mem_disjSum.mpr mu,inl_mem_disjSum.mpr mv⟩
    · intro u v lt X Y h mu mv le
      have r := (t (glue e) s hs a b (.inr u) (.inr v) _ ((glueBip e s X Y).mpr h)).2 rfl rfl
      erw [twoGlueR e u v,card_map,shoreLeft,card_map] at r
      exact r (by omega) le ⟨inr_mem_disjSum.mpr mu,inr_mem_disjSum.mpr mv⟩

end Sub.S5505
