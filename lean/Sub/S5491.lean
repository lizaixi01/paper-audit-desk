import Audit.A4368
import Audit.A4368s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5491

open Audit.A4368 Audit.A4368s4 Finset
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

theorem shoreCard (g : Bigraph V) (B : Finset V) :
    (shore g B false).card + (shore g B true).card = B.card := by
  have h := card_filter_add_card_filter_not (s := B) (fun v => g.side v = false)
  simp only [Bool.not_eq_false] at h
  exact h

theorem toNatBound (a b c : ℕ) :
    (a : ℤ) + 1 - b ≤ c ↔ a + 1 - b ≤ c := by omega

theorem solution : Audit.A4368.claim_4 ↔ Audit.A4368s4.claim_1 := by
  constructor
  · intro t V _ g s hs P B l m n hl h b hm hn lt
    rw [← shoreCard g B] at lt
    rw [← toNatBound,← toNatBound]
    exact t V V (splitEdge g) s hs l m n hl _ _ _ _ (shoreSub g h false) (shoreSub g h true)
      ((splitBip g s B).mpr b) hm hn lt
  · intro t α β _ _ _ _ e s hs l m n hl X Y U W hx hy b hm hn lt
    have h := t (glue e) s hs _ _ l m n hl (disjSum_mono hx hy) ((glueBip e s U W).mpr b)
    rw [shoreLeft,shoreRight,card_map,card_map,card_disjSum] at h
    rw [toNatBound,toNatBound]
    exact h hm hn lt

end Sub.S5491
