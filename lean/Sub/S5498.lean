import Audit.A4368
import Audit.A4368s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5498

open Audit.A4368 Audit.A4368s18 Finset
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

theorem children (P C X B : Finset V) (p : V) (pb : P ⊆ B) (sub : B ⊆ P ∪ C)
    (dx : Disjoint B X)
    (partition : (insert p P ⊆ B ∨ p ∉ B) ∧ ¬(insert p P ⊆ B ∧ p ∉ B)) :
    ((Within (insert p P) (C.erase p) B ∧ Disjoint B X) ↔ p ∈ B) ∧
    ((Within P (C.erase p) B ∧ Disjoint B (insert p X)) ↔ p ∉ B) := by
  constructor
  · constructor
    · intro h
      exact h.1.1 (mem_insert_self _ _)
    · intro hp
      refine ⟨⟨partition.1.resolve_right (not_not.mpr hp),?_⟩,dx⟩
      intro v hv
      by_cases eq : v = p
      · subst v
        exact mem_union_left _ (mem_insert_self _ _)
      · exact (mem_union.mp (sub hv)).elim (fun q => mem_union_left _ (mem_insert_of_mem q))
          (fun q => mem_union_right _ (mem_erase.mpr ⟨eq,q⟩))
  · constructor
    · intro h hp
      exact disjoint_left.mp h.2 hp (mem_insert_self _ _)
    · intro hp
      have no : ¬insert p P ⊆ B := fun h => partition.2 ⟨h,hp⟩
      refine ⟨⟨pb,?_⟩,disjoint_left.mpr ?_⟩
      · intro v hv
        have ne : v ≠ p := fun e => hp (e ▸ hv)
        exact (mem_union.mp (sub hv)).elim (mem_union_left _)
          (fun q => mem_union_right _ (mem_erase.mpr ⟨ne,q⟩))
      · intro v hv ht
        rcases mem_insert.mp ht with eq|hvx
        · subst v
          exact no (insert_subset hv pb)
        exact disjoint_left.mp dx hv hvx

theorem solution : Audit.A4368.claim_18 ↔ Audit.A4368s18.claim_1 := by
  constructor
  · intro t V _ g s hs P C X n bad fine
    have fail : ∃ v ∈ P ∪ C, s < (anti g (P ∪ C) v).card := by
      unfold Bip at bad
      push Not at bad
      exact bad
    obtain ⟨v,hv,lt⟩ := fail
    have vc := (mem_union.mp hv).resolve_left (fun h => lt.not_ge (fine v h))
    obtain ⟨p,pc,mx⟩ := exists_max_image C (fun u => (anti g (P ∪ C) u).card) ⟨v,vc⟩
    have back (B : Finset V) (lo : P ⊆ B) (hi : B ⊆ P ∪ C) (hb : Bip g s B) :=
      t V g.side (flag g) (flagSymm g) (flagCross g) s hs P C X B p
        (disjoint_iff_inter_eq_empty.mp n.2.1) (disjoint_iff_inter_eq_empty.mp n.2.2.1)
        (disjoint_iff_inter_eq_empty.mp n.2.2.2.1) lo hi
        ((bipEq g _ (flagOk g) _ _).mpr hb) pc
        (by simp only [antiEq g _ (flagOk g)]; exact fine)
        (by simp only [antiEq g _ (flagOk g)]; exact mx)
        (by simp only [antiEq g _ (flagOk g)]; exact ⟨v,hv,lt⟩)
    refine ⟨p,pc,?_,fun B h b => children P C X B p h.1 h.2
      (Disjoint.mono_left h.2 (disjoint_union_left.mpr ⟨n.2.2.1,n.2.2.2.1⟩))
        (back B h.1 h.2 b).2⟩
    have all := (back P Subset.rfl subset_union_left n.1).1
    simp only [antiEq g _ (flagOk g)] at all
    exact all
  · intro t V _ d side adj symm cross s hs P C X B p _ _ _ lo _ _ _ fine mx fail
    have de : d = Classical.typeDecidableEq _ := Subsingleton.elim _ _
    subst d
    let g := boolGraph side adj symm cross
    have eq : ∀ x y, adj x y = true ↔ g.adj x y := fun _ _ => Iff.rfl
    have same (D : Finset V) (x : V) : AntiSet side adj D x = anti g D x := antiEq g adj eq D x
    change ∀ u ∈ P, (AntiSet side adj (P ∪ C) u).card ≤ s at fine
    change ∀ v ∈ C, (AntiSet side adj (P ∪ C) v).card ≤ (AntiSet side adj (P ∪ C) p).card at mx
    change ∃ v ∈ P ∪ C, s < (AntiSet side adj (P ∪ C) v).card at fail
    simp only [same] at fine mx fail
    have bad : ¬Bip g s (P ∪ C) := by
      obtain ⟨v,hv,lt⟩ := fail
      exact fun b => lt.not_ge (b v hv)
    have z := t g s hs _ _ _ (blankNode g s hs (P ∪ C))
    rw [empty_union] at z
    obtain ⟨u,hu,high,_⟩ := z bad (by simp)
    have uc : u ∈ C := by
      obtain ⟨v,hv,lt⟩ := fail
      exact (mem_union.mp hu).resolve_left
        (fun a => lt.not_ge ((high v hv).trans (fine u a)))
    refine ⟨?_,?_,?_⟩
    · intro v hv
      change (AntiSet side adj (P ∪ C) v).card ≤ (AntiSet side adj (P ∪ C) p).card
      rw [same,same]
      exact (high v hv).trans (mx u uc)
    · exact (em (p ∈ B)).imp_left (fun hp => insert_subset hp lo)
    · exact fun h => h.2 (h.1 (mem_insert_self _ _))

end Sub.S5498
