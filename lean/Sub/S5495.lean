import Audit.A4368
import Audit.A4368s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5495

open Audit.A4368 Audit.A4368s13 Finset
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

theorem solution : Audit.A4368.claim_13 ↔ Audit.A4368s13.claim_1 := by
  constructor
  · intro t V _ g s hs P C X n u hu el B sub hb
    have ux : u ∉ P ∪ C :=
      fun h => (mem_union.mp h).elim (fun p => disjoint_left.mp n.2.2.1 p hu)
        (fun c => disjoint_left.mp n.2.2.2.1 c hu)
    have b : B ⊆ ∅ ∪ (P ∪ C) := by simpa using sub
    have h := (t V g.side (flag g) (flagSymm g) (flagCross g) s hs ∅ (P ∪ C) X B u
      (by simp) (by simp) (disjoint_iff_inter_eq_empty.mp
        (disjoint_union_left.mpr ⟨n.2.2.1,n.2.2.2.1⟩))
      (empty_subset _) b ((bipEq g _ (flagOk g) s B).mpr hb) hu).2
    rw [empty_union,antiEq g _ (flagOk g)] at h
    have hh := h el.1 (fun v hv hv' => (flagOk g u v).mpr
      (el.2 v hv (by rwa [antiEq g _ (flagOk g)] at hv')))
    have w := (bipEq g _ (flagOk g) s _).mp hh.1
    exact ⟨w,fun m => m.2 _ (ssubset_insert (fun hm => ux (sub hm))) w⟩
  · intro t V _ d side adj symm cross s hs P C X B u _ px cx _ sub hb hu
    have de : d = Classical.typeDecidableEq _ := Subsingleton.elim _ _
    subst d
    let g := boolGraph side adj symm cross
    have eq : ∀ x y, adj x y = true ↔ g.adj x y := fun _ _ => Iff.rfl
    have ux : u ∉ P ∪ C :=
      fun h => (mem_union.mp h).elim (fun p => disjoint_left.mp
        (disjoint_iff_inter_eq_empty.mpr px) p hu)
        (fun c => disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr cx) c hu)
    have ext := t g s hs _ _ _ (blankNode g s hs (P ∪ C)) u
      (mem_sdiff.mpr ⟨mem_univ _,ux⟩)
    rw [empty_union] at ext
    have bridge : (AntiSet side adj (P ∪ C) u).card ≤ s →
        (∀ v ∈ P ∪ C, s ≤ (AntiSet side adj (P ∪ C) v).card → adj u v = true) →
        IsBipU side adj s (insert u B) ∧ ¬ IsMaxPrintedU side adj s B := by
      intro a b
      have he : Eligible g s (P ∪ C) u :=
        ⟨by rw [← antiEq g adj eq]; exact a,fun v hv hv' =>
          b v hv (by rw [← antiEq g adj eq] at hv'; exact hv')⟩
      have w := (ext he B sub ((bipEq g _ eq s _).mp hb)).1
      have z := (bipEq g _ eq s _).mpr w
      exact ⟨z,fun q => q.2 _ (subset_insert _ _) z⟩
    exact ⟨fun a => bridge a.le,bridge⟩

end Sub.S5495
