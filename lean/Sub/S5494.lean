import Audit.A4368
import Audit.A4368s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5494

open Audit.A4368 Audit.A4368s12 Finset
open scoped Classical

variable {V : Type}

def boolGraph (side : V → Bool) (adj : V → V → Bool)
    (hs : ∀ x y, adj x y = true → adj y x = true)
    (hc : ∀ x y, adj x y = true → side y ≠ side x) : Bigraph V where
  side := side
  adj x y := adj x y = true
  symm := hs
  cross x y h := (hc x y h).symm

noncomputable def flag (g : Bigraph V) (x y : V) := decide (g.adj x y)

theorem antiEq [DecidableEq V] (g : Bigraph V) (a : V → V → Bool)
    (ha : ∀ x y, a x y = true ↔ g.adj x y) (B : Finset V) (u : V) :
    AntiSet g.side a B u = anti g B u := by
  unfold AntiSet anti
  apply filter_congr
  intro v _
  rw [ne_comm,← ha]
  simp

theorem bipEq [DecidableEq V] (g : Bigraph V) (a : V → V → Bool)
    (ha : ∀ x y, a x y = true ↔ g.adj x y) (s : ℕ) (B : Finset V) :
    IsBipU g.side a s B ↔ Bip g s B := by
  unfold Bip IsBipU
  simp only [antiEq g a ha]

theorem flagOk (g : Bigraph V) (x y : V) : flag g x y = true ↔ g.adj x y :=
  by simp [flag]

theorem flagSymm (g : Bigraph V) (x y : V) (h : flag g x y = true) : flag g y x = true :=
  (flagOk g y x).mpr (g.symm x y ((flagOk g x y).mp h))

theorem flagCross (g : Bigraph V) (x y : V) (h : flag g x y = true) : g.side y ≠ g.side x :=
  (g.cross x y ((flagOk g x y).mp h)).symm

theorem blankNode [Fintype V] (g : Bigraph V) (s : ℕ) (hs : 0 < s) (C : Finset V) :
    Node g s ∅ C (univ \ C) := by
  refine ⟨by simp [Bip], by simp, by simp, disjoint_sdiff_self_right, ?_⟩
  intro v
  have ht : Bip g s (insert v ∅) := by
    intro u _
    exact (card_le_card (filter_subset _ (insert v ∅))).trans (by simpa using Nat.succ_le_of_lt hs)
  exact iff_of_true (by simp) ⟨notMem_empty _,ht⟩

def noEdges (f : V → Bool) : Bigraph V where
  side := f
  adj _ _ := False
  symm _ _ := id
  cross _ _ := False.elim

theorem maxShore (f : V → Bool) (L : Finset V) (k : Bool)
    (all : ∀ u, u ∈ L ↔ f u = k) (many : 1 < L.card) : MaxBip (noEdges f) 1 L := by
  constructor
  · intro x hx
    have eq : anti (noEdges f) L x = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro y hy h
      exact h.1 (((all x).mp hx).trans ((all y).mp hy).symm)
    rw [eq,card_empty]
    exact Nat.zero_le _
  · intro D h b
    obtain ⟨u,hu,out⟩ := exists_of_ssubset h
    have le : L ⊆ anti (noEdges f) D u := by
      intro x hx
      exact mem_filter.mpr ⟨h.1 hx, fun q => out ((all _).mpr (q.trans ((all x).mp hx))), id⟩
    exact many.not_ge ((card_le_card le).trans (b u hu))

noncomputable def tagMembers (B D : Finset V) : ↥D ↪ (↥B ⊕ ↥D) where
  toFun x := if h : x.val ∈ B then .inl ⟨x.val,h⟩ else .inr x
  inj' := by
    intro x y h
    have eq := congrArg (Sum.elim (fun z : ↥B => z.val) (fun z : ↥D => z.val)) h
    apply Subtype.ext
    dsimp only at eq
    split_ifs at eq <;> exact eq

theorem subsetSize (t : Audit.A4368s12.claim_1) (B D : Finset V) (inc : B ⊆ D) :
    B.card ≤ D.card := by
  by_cases big : 1 < B.card
  · have bigD : 1 < D.card := by
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
      exact one_lt_card.mpr ⟨x,inc hx,y,inc hy,ne⟩
    let _ : DecidableEq (↥B ⊕ ↥D) := Classical.typeDecidableEq _
    let f : ↥B ⊕ ↥D → Bool := Sum.elim (fun _ => false) (fun _ => true)
    let g := noEdges f
    let L : Finset (↥B ⊕ ↥D) := B.attach.map Function.Embedding.inl
    let R : Finset (↥B ⊕ ↥D) := D.attach.map Function.Embedding.inr
    let C := D.attach.map (tagMembers B D)
    have cL : L.card = B.card := by simp [L]
    have cR : R.card = D.card := by simp [R]
    have cC : C.card = D.card := by simp [C]
    have l : MaxBip g 1 L := by
      apply maxShore f L false _ (cL.symm ▸ big)
      rintro (x|y) <;> simp [L,f]
    have r : MaxBip g 1 R := by
      apply maxShore f R true _ (cR.symm ▸ bigD)
      rintro (x|y) <;> simp [R,f]
    have sub : L ⊆ C := by
      intro v hv
      obtain ⟨x,_,rfl⟩ := mem_map.mp hv
      refine mem_map.mpr ⟨⟨x.val,inc x.property⟩,mem_attach _ _,?_⟩
      change (if h : x.val ∈ B then Sum.inl (⟨x.val,h⟩ : ↥B) else
        Sum.inr (⟨x.val,inc x.property⟩ : ↥D)) = Sum.inl x
      rw [dite_eq_left x.property]
    have th := t g 1 (by decide) _ _ _ 1 {R} D.card (blankNode g 1 (by decide) C)
      (by decide) (card_singleton R) (by simp only [mem_singleton,forall_eq]; exact ⟨r,cR.ge⟩)
      ⟨R,mem_singleton_self _,cR⟩ (by rw [empty_union,cC]) L
      ⟨empty_subset _,by rw [empty_union]; exact sub⟩ l
    exact cL ▸ th
  · rcases B.eq_empty_or_nonempty with h|h
    · simp [h]
    · exact (le_of_not_gt big).trans (Nat.succ_le_of_lt (card_pos.mpr (h.mono inc)))

theorem solution : Audit.A4368.claim_12 ↔ Audit.A4368s12.claim_1 := by
  constructor
  · intro t V _ g s hs P C X k best kth hn hk size good last h B sub hb
    obtain ⟨A,ha,eq⟩ := last
    have res := t V g.side (flag g) (flagSymm g) (flagCross g) s k hs hk best P C X B
      size (fun T hT => (bipEq g _ (flagOk g) _ _).mpr (good T hT).1.1)
      (disjoint_iff_inter_eq_empty.mp hn.2.1) (disjoint_iff_inter_eq_empty.mp hn.2.2.1)
      (disjoint_iff_inter_eq_empty.mp hn.2.2.2.1) sub.1 sub.2
      ((bipEq g _ (flagOk g) _ _).mpr hb.1) (fun T hT => h.trans (good T hT).2)
    exact (res.2.2 A ha).trans eq.le
  · intro t V _ _ _ _ _ _ _ _ _ _ best P C X B size good _ _ _ _ inc _ h
    exact ⟨size,good,fun A ha => (subsetSize t B (P ∪ C) inc).trans (h A ha)⟩

end Sub.S5494
