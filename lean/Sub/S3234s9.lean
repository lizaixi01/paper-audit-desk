import Mathlib
import Audit.A3234
import Audit.A3234s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3234s9

open Audit.A3234 Finset
open scoped Classical

private def sides (d : ℕ) : (Fin d ⊕ Fin d) ≃ Bool × Fin d where
  toFun := Sum.elim (fun x => (false,x)) (fun x => (true,x))
  invFun := fun p => if p.1 then .inr p.2 else .inl p.2
  left_inv := by rintro (x|x) <;> rfl
  right_inv := by rintro ⟨_|_,x⟩ <;> rfl

private def vertex (d n : ℕ) : (Fin (n / (2*d)) × (Fin d ⊕ Fin d)) ≃
    (Fin (n / (2*d)) × Bool × Fin d) :=
  Equiv.prodCongr (Equiv.refl _) (sides d)

private def pairMap {V W : Type} (e : V ≃ W) : Sym2 V ≃ Sym2 W where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv := by
    intro w
    refine Sym2.inductionOn w ?_
    intro x y
    simp
  right_inv := by
    intro w
    refine Sym2.inductionOn w ?_
    intro x y
    simp

private theorem cardSum {V W : Type} (e : V ≃ W)
    (s : Finset (Finset V)) (t : Finset (Finset W))
    (h : ∀ i, i ∈ s ↔ e.finsetCongr i ∈ t) (k : ℕ) (r : ℝ) :
    (s.filter fun i => i.card = k).card = (t.filter fun i => i.card = k).card ∧
      (∑ i ∈ s, r ^ i.card) = ∑ i ∈ t, r ^ i.card := by
  constructor
  · apply card_equiv e.finsetCongr
    intro i
    rw [mem_filter,mem_filter,h i,Equiv.finsetCongr_apply,card_map]
  · apply sum_equiv e.finsetCongr h
    intro i _
    rw [Equiv.finsetCongr_apply,card_map]

private theorem ind {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) (e : V ≃ W)
    (h : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) (S : Finset V) :
    S ∈ indepSets G ↔ e.finsetCongr S ∈ Audit.A3234s9.indepSets H := by
  simp only [indepSets,IsIndep,Audit.A3234s9.indepSets,mem_filter,mem_univ,mem_powerset,
    subset_univ,true_and,Equiv.finsetCongr_apply,forall_mem_map,Equiv.coe_toEmbedding,h]

private theorem mat {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) (e : V ≃ W)
    (h : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) (S : Finset (Sym2 V)) :
    S ∈ matchings G ↔ (pairMap e).finsetCongr S ∈ Audit.A3234s9.matchings H := by
  have edge (z : Sym2 V) : z ∈ G.edgeFinset ↔ (pairMap e) z ∈ H.edgeSet := by
    rw [SimpleGraph.mem_edgeFinset]
    refine Sym2.inductionOn z ?_
    intro x y
    exact h x y
  have point (x : V) (z : Sym2 V) : e x ∈ (pairMap e) z ↔ x ∈ z := by
    change e x ∈ Sym2.map e z ↔ _
    simp [Sym2.mem_map]
  simp only [matchings,Audit.A3234s9.matchings,IsMatching,mem_filter,mem_powerset,
    Equiv.finsetCongr_apply,Finset.subset_iff,forall_mem_map,Equiv.coe_toEmbedding,
    mem_univ,true_and,edge]
  constructor
  · rintro ⟨a,_,m⟩
    refine ⟨a,?_⟩
    intro i hi j hj ne v hv hw
    obtain ⟨x,rfl⟩ := e.surjective v
    exact ne (congrArg (pairMap e) (m i hi j hj x ((point x i).mp hv) ((point x j).mp hw)))
  · rintro ⟨a,m⟩
    refine ⟨a,a,?_⟩
    intro i hi j hj x hx hy
    by_contra ne
    exact m i hi j hj (fun he => ne ((pairMap e).injective he)) (e x)
      ((point x i).mpr hx) ((point x j).mpr hy)

theorem solution : Audit.A3234.claim_9 ↔ Audit.A3234s9.claim_1 := by
  have liftAll (d n k : ℕ) :
      (∀ r : ℝ, indepCount (disjointKdd d (n/(2*d))) k = Audit.A3234s9.indepCount (Audit.A3234s9.graphH d n) k ∧
          indepPoly (disjointKdd d (n/(2*d))) r = Audit.A3234s9.indepPoly (Audit.A3234s9.graphH d n) r) ∧
      (∀ r : ℝ, matchCount (disjointKdd d (n/(2*d))) k = Audit.A3234s9.matchingCount (Audit.A3234s9.graphH d n) k ∧
          matchPoly (disjointKdd d (n/(2*d))) r = Audit.A3234s9.matchingPoly (Audit.A3234s9.graphH d n) r) := by
    let G := disjointKdd d (n/(2*d))
    let H := Audit.A3234s9.graphH d n
    have adj : ∀ i j, G.Adj i j ↔ H.Adj (vertex d n i) (vertex d n j) := by
      rintro ⟨p,x|x⟩ ⟨q,y|y⟩ <;> simp [G,H,disjointKdd,Audit.A3234s9.graphH,vertex,sides,completeBipartiteGraph]
    exact ⟨fun r => cardSum (vertex d n) _ _ (ind G H _ adj) k r,
      fun r => cardSum (pairMap (vertex d n)) _ _ (mat G H _ adj) k r⟩
  constructor
  · intro h d n k hd hdv hk hkn
    obtain ⟨⟨a,ha,pa⟩,⟨b,hb,pb⟩⟩ := h d n hd (by omega) hdv k hk hkn
    obtain ⟨x,y⟩ := liftAll d n k
    rw [(x a).1,(x a).2] at pa
    rw [(y b).1,(y b).2] at pb
    exact ⟨⟨a,ha,pa⟩,⟨b,hb,pb⟩⟩
  · intro h d n hd _ hdv k hk hkn
    obtain ⟨⟨a,ha,pa⟩,⟨b,hb,pb⟩⟩ := h d n k hd hdv hk hkn
    obtain ⟨x,y⟩ := liftAll d n k
    rw [← (x a).1,← (x a).2] at pa
    rw [← (y b).1,← (y b).2] at pb
    exact ⟨⟨a,ha,pa⟩,⟨b,hb,pb⟩⟩

end Sub.S3234s9
