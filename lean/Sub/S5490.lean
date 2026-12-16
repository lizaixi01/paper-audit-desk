import Audit.A4368
import Audit.A4368s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5490

open Audit.A4368 Audit.A4368s3 Finset
open scoped Classical

variable {V α β : Type}

theorem neg_card {γ : Type} (B : Finset γ) (p : γ → Bool) :
    (B.filter fun v => p v = false).card = B.card - (B.filter fun v => p v).card := by
  have h := card_filter_add_card_filter_not (s := B) (fun v => p v = true)
  simp only [Bool.not_eq_true] at h
  omega

noncomputable def splitEdge (g : Bigraph V) (u v : V) : Bool :=
  decide (g.side u = true ∨ (g.side v = true ∧ g.adj u v))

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

noncomputable def sumBound [Fintype α] (e : α → β → Bool) (s : ℕ)
    (P C : Finset β) (F D : Finset α) : ℤ :=
  (P.card : ℤ) + (C.filter (fun y => ∀ x ∈ F, e x y = true)).card +
    ∑ x ∈ D, min ((s : ℤ) - (P.filter fun y => e x y = false).card)
      ((C.filter fun y => e x y = false).card : ℤ)

theorem transportSum [Fintype V] [Fintype α] (g : Bigraph V) (i : α ↪ V) (j : β ↪ V) (e : α → β → Bool)
    (s : ℕ) (P C : Finset β) (F D : Finset α) (sub : F ⊆ D)
    (sides : ∀ x ∈ D, ∀ y ∈ P ∪ C, g.side (i x) ≠ g.side (j y))
    (edges : ∀ x ∈ D, ∀ y ∈ P ∪ C, e x y = true ↔ g.adj (i x) (j y)) :
    rhsBound g s (P.map j) (C.map j) (F.map i) (D.map i) = sumBound e s P C F D := by
  have h1 : (C.map j).filter (fun v => ∀ u ∈ F.map i, g.adj u v) =
      (C.filter (fun y => ∀ x ∈ F, e x y = true)).map j := by
    rw [filter_map]
    congr 1
    apply filter_congr
    intro y hy
    constructor
    · intro p x hx
      exact (edges x (sub hx) y (mem_union_right _ hy)).mpr (p (i x) (mem_map.mpr ⟨x,hx,rfl⟩))
    · intro p u hu
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
      exact (edges x (sub hx) y (mem_union_right _ hy)).mp (p x hx)
  have h2 (x : α) (hx : x ∈ D) (B : Finset β) (hb : B ⊆ P ∪ C) :
      (anti g (B.map j) (i x)).card = (B.filter fun y => e x y = false).card := by
    unfold anti
    rw [filter_map,card_map]
    congr 1
    apply filter_congr
    intro y hy
    rw [Function.comp_apply,← edges x hx y (hb hy)]
    simp [sides x hx y (hb hy)]
  unfold rhsBound sumBound
  rw [h1,card_map,card_map,sum_map]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [h2 x hx P subset_union_left,h2 x hx C subset_union_right]

theorem splitSum [Fintype V] (g : Bigraph V) (e : V → V → Bool) (s : ℕ)
    (P C F D : Finset V) (sub : F ⊆ D)
    (sides : ∀ x ∈ D, ∀ y ∈ P ∪ C, g.side x ≠ g.side y)
    (edges : ∀ x ∈ D, ∀ y ∈ P ∪ C, e x y = true ↔ g.adj x y) :
    rhsBound g s P C F D = sumBound e s P C F D := by
  simpa using transportSum g (Function.Embedding.refl _) (Function.Embedding.refl _)
    e s P C F D sub sides edges

theorem matLeft [Fintype V] (g : Bigraph V) (s : ℕ) (P C : Finset V) :
    rhsBound g s (shore g P false) (shore g C false) (shore g P true) (shore g P true) =
      sumBound (fun y x => splitEdge g x y) s (shore g P false)
        (shore g C false) (shore g P true) (shore g P true) := by
  have hy (y : V) (h : y ∈ shore g P false ∪ shore g C false) : g.side y = false :=
    (mem_union.mp h).elim (fun z => (mem_filter.mp z).2) (fun z => (mem_filter.mp z).2)
  apply splitSum g _ _ _ _ _ _ Subset.rfl
  · intro x hx y h
    rw [(mem_filter.mp hx).2,hy y h]
    decide
  · intro x hx y h
    have he : g.adj y x ↔ g.adj x y := ⟨g.symm y x,g.symm x y⟩
    simp [splitEdge,(mem_filter.mp hx).2,hy y h,he]

theorem matRight [Fintype V] (g : Bigraph V) (s : ℕ) (P C : Finset V) :
    rhsBound g s (shore g P true) (shore g C true) (shore g P false) (shore g univ false) =
      sumBound (splitEdge g) s (shore g P true) (shore g C true) (shore g P false) univ := by
  have hy (y : V) (h : y ∈ shore g P true ∪ shore g C true) : g.side y = true :=
    (mem_union.mp h).elim (fun z => (mem_filter.mp z).2) (fun z => (mem_filter.mp z).2)
  have h0 : rhsBound g s (shore g P true) (shore g C true) (shore g P false) (shore g univ false) =
      sumBound (splitEdge g) s (shore g P true) (shore g C true) (shore g P false)
        (shore g univ false) := by
    apply splitSum g _ _ _ _ _ _ (shoreSub g (subset_univ _) false)
    · intro x hx y h
      rw [(mem_filter.mp hx).2,hy y h]
      decide
    · intro x hx y h
      simp [splitEdge,(mem_filter.mp hx).2,hy y h]
  rw [h0]
  unfold sumBound
  congr 1
  apply sum_subset (subset_univ _)
  intro x _ hx
  have ht : g.side x = true := by simpa [shore] using hx
  have he (B : Finset V) : (B.filter fun y => splitEdge g x y = false) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro y _
    simp [splitEdge,ht]
  rw [he,he]
  simp

theorem glueSumL [Fintype α] [Fintype β] (e : α → β → Bool)
    (s : ℕ) (P C : Finset α) (F : Finset β) :
    rhsBound (glue e) s (P.map Function.Embedding.inl)
      (C.map Function.Embedding.inl) (F.map Function.Embedding.inr) (F.map Function.Embedding.inr) =
      sumBound (fun y x => e x y) s P C F F :=
  transportSum (glue e) _ _ _ _ _ _ _ _ Subset.rfl (fun _ _ _ _ => Ne.symm Bool.false_ne_true) (fun _ _ _ _ => Iff.rfl)

theorem glueSumR [Fintype α] [Fintype β] (e : α → β → Bool)
    (s : ℕ) (P C : Finset β) (F : Finset α) :
    rhsBound (glue e) s (P.map Function.Embedding.inr)
      (C.map Function.Embedding.inr) (F.map Function.Embedding.inl)
        (univ.map Function.Embedding.inl) = sumBound e s P C F univ :=
  transportSum (glue e) _ _ _ _ _ _ _ _ (subset_univ _) (fun _ _ _ _ => Bool.false_ne_true)
    (fun _ _ _ _ => Iff.rfl)

theorem tight {γ : Type} [DecidableEq γ] (n : ℕ) (P B C : Finset γ)
    (p : P ⊆ B) (b : B ⊆ P ∪ C) (le : B.card ≤ n)
    (alt : P.card = n ∨ C = ∅) : B = P := by
  rcases alt with a|a
  · exact (eq_of_subset_of_card_le p (le.trans a.ge)).symm
  · rw [a,union_empty] at b
    exact Subset.antisymm b p

theorem solution : Audit.A4368.claim_3 ↔ Audit.A4368s3.claim_1 := by
  constructor
  · intro t V _ g s hs P C B d p b h
    have incl (k : Bool) : shore g B k ⊆ shore g P k ∪ shore g C k := by
      have r := shoreSub g b k
      rwa [shore,shore,filter_union] at r
    have sep (k : Bool) : shore g P k ∩ shore g C k = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_filter_filter d)
    have r := t V V (splitEdge g) s hs _ _ _ _ _ _ _ _ (shoreSub g p false)
      (shoreSub g p true) (incl false) (incl true) (sep false) (sep true)
      le_rfl le_rfl ((splitBip g s B).mpr h)
    constructor
    · intro he
      rw [matLeft]
      exact r.1 (.inl (congrArg card he.symm))
    · intro he
      rw [matRight]
      exact r.2 (.inl (congrArg card he.symm))
  · intro t α β _ _ _ _ e s hs u v X Y C D U W hx hy hu hw hc hd l r h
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
    have p := t (glue e) s hs _ _ _ sep (disjSum_mono hx hy) incl ((glueBip e s U W).mpr h)
    constructor
    · intro alt
      have z := tight v Y W D hy hw r alt
      have a := p.1 (by rw [shoreRight,shoreRight,z])
      rw [shoreLeft,card_map,shoreLeft,shoreLeft,shoreRight,glueSumL] at a
      unfold sumBound at a
      convert a using 1
      congr 5
    · intro alt
      have z := tight u X U C hx hu l alt
      have a := p.2 (by rw [shoreLeft,shoreLeft,z])
      have unit : shore (glue e) univ false = univ.map Function.Embedding.inl := by
        simpa using shoreLeft e univ univ
      rw [shoreRight,card_map,shoreRight,shoreRight,shoreLeft,unit,glueSumR] at a
      unfold sumBound at a
      convert a using 1
      congr 5

end Sub.S5490
