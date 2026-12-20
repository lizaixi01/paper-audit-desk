import Mathlib
import Audit.A7033
import Audit.A7033s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7033s2

open Audit.A7033 Audit.A7033s2
open SimpleGraph

set_option maxHeartbeats 100000 in
theorem rainbow_tree_bridge (n l : ℕ) (G : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Fin l) (S : Finset (Fin n)) :
    rxSTree G c S ↔ ∃ U : G.Subgraph, (S : Set (Fin n)) ⊆ U.verts ∧
      U.coe.IsTree ∧ Set.InjOn c U.edgeSet := by
  classical
  constructor
  · rintro ⟨W,T,hSW,hTG,hTree,hColor⟩
    let U : G.Subgraph :=
      { verts := W
        Adj := fun a b => ∃ ha : a ∈ (W : Set (Fin n)), ∃ hb : b ∈ (W : Set (Fin n)),
          T.Adj ⟨a,ha⟩ ⟨b,hb⟩
        adj_sub := by rintro a b ⟨ha,hb,hadj⟩; exact hTG hadj
        edge_vert := by rintro a b ⟨ha,hb,hadj⟩; exact ha
        symm := ⟨by rintro a b ⟨ha,hb,hadj⟩; exact ⟨hb,ha,hadj.symm⟩⟩ }
    have he : U.coe = T := by
      ext a b
      change (∃ ha : a.val ∈ (W : Set (Fin n)), ∃ hb : b.val ∈ (W : Set (Fin n)),
        T.Adj ⟨a.val,ha⟩ ⟨b.val,hb⟩) ↔ T.Adj a b
      constructor
      · rintro ⟨ha,hb,h⟩; exact h
      · intro h; exact ⟨a.property,b.property,h⟩
    refine ⟨U,hSW,he.symm ▸ hTree,?_⟩
    have he' : U.edgeSet = Sym2.map (Subtype.val : ↥(W : Set (Fin n)) → Fin n) '' T.edgeSet := by
      rw [← U.image_coe_edgeSet_coe,he]
    rw [he']
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hab
    exact congrArg (Sym2.map Subtype.val) (hColor ha hb hab)
  · rintro ⟨U,hSU,hTree,hColor⟩
    let W := U.verts.toFinset
    let e : ↥(W : Set (Fin n)) ≃ U.verts :=
      { toFun := fun x => ⟨x.val,by simpa only [W,Finset.mem_coe,Set.mem_toFinset] using x.property⟩
        invFun := fun x => ⟨x.val,by simpa only [W,Finset.mem_coe,Set.mem_toFinset] using x.property⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    let T := U.coe.comap e
    have hmap : ∀ x : Sym2 ↥(W : Set (Fin n)), x ∈ T.edgeSet →
        Sym2.map Subtype.val x ∈ U.edgeSet := by
      intro x
      induction x using Sym2.ind with
      | h a b =>
        intro hab
        change U.Adj a.val b.val
        exact hab
    refine ⟨W,T,?_,?_,(SimpleGraph.Iso.comap e U.coe).isTree_iff.mpr hTree,?_⟩
    · intro x hx
      exact Set.mem_toFinset.mpr (hSU hx)
    · intro a b hab
      exact U.adj_sub hab
    · intro a ha b hb hab
      exact Sym2.map.injective Subtype.val_injective (hColor (hmap a ha) (hmap b hb) hab)

set_option maxHeartbeats 100000 in
theorem rainbow_index_bridge (n l : ℕ) (G : SimpleGraph (Fin n)) :
    rxIndexLe G 3 l ↔ hasRainbowTripleTrees n l G := by
  unfold rxIndexLe hasRainbowTripleTrees
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,fun S hs => (rainbow_tree_bridge n l G c S).mp (h S hs)⟩
  · rintro ⟨c,h⟩
    exact ⟨c,fun S hs => (rainbow_tree_bridge n l G c S).mpr (h S hs)⟩

set_option maxHeartbeats 100000 in
theorem rainbow_min_bridge (n l B : ℕ) :
    tMin n 3 l ≤ (B : ℕ∞) ↔ rainbowSizeAtMost n l B := by
  classical
  unfold rainbowSizeAtMost
  constructor
  · intro h
    by_contra hn
    have hlow : ((B+1 : ℕ) : ℕ∞) ≤ tMin n 3 l := by
      unfold tMin
      refine le_iInf fun G => le_iInf fun hc => le_iInf fun hr => ?_
      have hcard : B < G.edgeFinset.card := by
        apply lt_of_not_ge
        intro hb
        exact hn ⟨G,inferInstance,hc,hb,(rainbow_index_bridge n l G).mp hr⟩
      exact_mod_cast Nat.succ_le_of_lt hcard
    have := le_trans hlow h
    exact (Nat.not_succ_le_self B) (by exact_mod_cast this)
  · rintro ⟨G,inst,hc,hb,hr⟩
    have hi : inst = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
    subst inst
    unfold tMin
    refine iInf_le_of_le G (iInf_le_of_le hc (iInf_le_of_le ((rainbow_index_bridge n l G).mpr hr) ?_))
    exact_mod_cast hb

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7033.claim_2 ↔ Audit.A7033s2.claim_1 := by
  unfold Audit.A7033.claim_2 Audit.A7033s2.claim_1
  simp only [rainbow_min_bridge]

end Sub.S7033s2
