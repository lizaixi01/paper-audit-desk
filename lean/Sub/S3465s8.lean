import Mathlib
import Audit.A3465
import Audit.A3465s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s8

open Audit.A3465 Audit.A3465s8

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem count_eq (X Y : Finset V) : edgeCount G X Y = pairEdges G X Y := by
  unfold edgeCount pairEdges
  apply congrArg Finset.card
  ext p
  simp

theorem density_eq (X Y : Finset V) : edgeDensity G X Y = pairDensity G X Y := by
  unfold edgeDensity pairDensity
  rw [count_eq]

theorem degree_eq (u : V) (Y : Finset V) : degreeTo G u Y = degIn G u Y := by
  unfold degreeTo degIn
  apply congrArg Finset.card
  ext y
  simp

theorem reg_eq (ε : ℝ) (U W : Finset V) :
    IsEpsilonRegular G ε U W ↔ isEpsRegular G ε U W := by
  simp only [IsEpsilonRegular, isEpsRegular, density_eq]
  constructor
  · rintro ⟨he, hu, hw, h⟩
    exact ⟨he, hu, hw, fun X hx Y hy => h X Y hx hy⟩
  · rintro ⟨he, hu, hw, h⟩
    exact ⟨he, hu, hw, fun X Y hx hy => h X hx Y hy⟩

theorem pair_count (W : Type) (G : SimpleGraph W) (B : Finset W) :
    pairEdges G B B = 2 * Audit.A3465.inducedEdgeCount G B := by
  classical
  unfold pairEdges Audit.A3465.inducedEdgeCount
  rw [SimpleGraph.two_mul_card_edgeFinset]
  symm
  refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.property,y.property⟩,
      (Finset.mem_filter.mp h).2⟩
  · intro a _ b _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy,hg⟩ := Finset.mem_filter.mp h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,rfl⟩

theorem induced_eq (B : Finset V) :
    Audit.A3465s8.inducedEdgeCount G B = Audit.A3465.inducedEdgeCount G B := by
  classical
  unfold Audit.A3465s8.inducedEdgeCount
  rw [count_eq, pair_count]
  omega

theorem solution : Audit.A3465.claim_8 ↔ Audit.A3465s8.claim_1 := by
  classical
  constructor
  · intro h V f d G a A B C ε β n
    simp only [reg_eq, density_eq, degree_eq, induced_eq, ← Finset.disjoint_iff_inter_eq_empty]
    intro hab hbc d1 d2 he h1 h2 h3 ha hc hd
    obtain ⟨x,hx,y,hy,hxy,p,q⟩ := h V G A B C ε β n hab d1 hbc d2 he h1 h2 h3 ha hc hd
    exact ⟨x,y,hx,hy,hxy,p,q⟩
  · intro h V f d G A B C ε β n hab d1 hbc d2 he h1 h2 h3 ha hc hd
    have t := h G A B C ε β n
    simp only [reg_eq, density_eq, degree_eq, induced_eq, ← Finset.disjoint_iff_inter_eq_empty] at t
    obtain ⟨x,y,hx,hy,hxy,p,q⟩ := t hab hbc d1 d2 he h1 h2 h3 ha hc hd
    exact ⟨x,hx,y,hy,hxy,p,q⟩

end Sub.S3465s8
