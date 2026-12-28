import Mathlib
import Audit.A3805
import Audit.A3805s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3805s36

open Audit.A3805 Audit.A3805s36 Finset

private def copies (V : Type) : V ⊕ V ≃ V × Bool where
  toFun := Sum.elim (fun v => (v, false)) (fun v => (v, true))
  invFun := fun (v,b) => if b then .inr v else .inl v
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨v,b⟩; cases b <;> rfl

private theorem copiesAdj {V : Type} (G : SimpleGraph V) (a b : V ⊕ V) :
    (cover G).Adj a b ↔ (bipartiteDoubleCover G).Adj (copies V a) (copies V b) := by
  cases a <;> cases b <;> simp [cover, crossG, bipartiteDoubleCover, copies, SimpleGraph.adj_comm]

private theorem stable_map {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (e : V ≃ W)
    (h : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) (S : Finset V) :
    stableIn G S ↔ isIndependentSet H (e.finsetCongr S) := by
  change stableIn G S ↔ isIndependentSet H (S.map e.toEmbedding)
  constructor
  · intro hS x hx y hy _ hxy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact hS a ha b hb ((h a b).mpr hxy)
  · intro hS a ha b hb hab
    exact hS (e a) (mem_map.mpr ⟨a,ha,rfl⟩) (e b) (mem_map.mpr ⟨b,hb,rfl⟩)
      (e.injective.ne hab.ne) ((h a b).mp hab)

private theorem count_map {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : V ≃ W)
    (h : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) :
    indep G univ = independentSetCount H := by
  classical
  unfold indep independentSetCount
  rw [card_filter, powerset_univ]
  apply Fintype.sum_equiv e.finsetCongr
  intro S
  exact if_congr (stable_map G H e h S) rfl rfl

private theorem poly_map {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : V ≃ W)
    (h : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) (t : ℝ) :
    indPoly G univ t = independentSetPoly H t := by
  classical
  unfold indPoly part independentSetPoly
  rw [powerset_univ]
  apply Fintype.sum_equiv e.finsetCongr
  intro S
  refine if_congr (stable_map G H e h S) ?_ rfl
  change (∏ _i ∈ S, t) = t ^ (S.map e.toEmbedding).card
  rw [prod_const, card_map]

theorem solution : Audit.A3805.claim_36 ↔ Audit.A3805s36.claim_1 := by
  constructor
  · intro h
    constructor
    · intro V _ _ G
      rw [← count_map G G (Equiv.refl V) (fun _ _ => Iff.rfl),
          ← count_map _ _ _ (copiesAdj G)]
      exact (h V G).1
    · intro V _ _ G t ht
      rw [← poly_map G G (Equiv.refl V) (fun _ _ => Iff.rfl),
          ← poly_map _ _ _ (copiesAdj G)]
      exact (h V G).2 t ht
  · intro h V _ _ G
    constructor
    · rw [count_map G G (Equiv.refl V) (fun _ _ => Iff.rfl),
          count_map _ _ _ (copiesAdj G)]
      exact h.1 V G
    · intro t ht
      rw [poly_map G G (Equiv.refl V) (fun _ _ => Iff.rfl),
          poly_map _ _ _ (copiesAdj G)]
      exact h.2 V G t ht

end Sub.S3805s36
