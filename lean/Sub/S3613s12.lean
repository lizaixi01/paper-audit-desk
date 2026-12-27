import Mathlib
import Audit.A3613
import Audit.A3613s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s12

open Audit.A3613 Audit.A3613s12
open scoped Classical

variable {V : Type} [Fintype V]

noncomputable def selectVertices (W : Type) [Fintype W] : (W → Bool) ≃ Finset W where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun S i := decide (i ∈ S)
  left_inv x := by
    funext i
    simp
  right_inv S := by
    ext i
    simp

theorem selected (x : V → Bool) (i : V) : i ∈ selectVertices V x ↔ x i = true := by
  simp [selectVertices]

theorem selectedCard (x : V → Bool) : (selectVertices V x).card = wtN x := by
  change (Finset.univ.filter (fun i => x i = true)).card = _
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> rfl

theorem pol_eq (G : SimpleGraph V) (z : ℝ) : poly G z = partition G z := by
  unfold poly partition
  rw [Finset.sum_filter]
  apply Fintype.sum_equiv (selectVertices V)
  intro x
  have hs : Stable G x ↔ isIndependent G (selectVertices V x) := by
    simp only [Stable, Apart, isIndependent, selected]
    exact ⟨fun h u hu v hv ha => h u v ha hu hv, fun h u v ha hu hv => h u hu v hv ha⟩
  simp only [selectedCard, hs]

theorem deg_equiv (G : SimpleGraph V) (v : V) : deg G v = G.degree v := by
  have he : G.neighborFinset v = Finset.univ.filter (fun w => G.Adj v w) := by
    ext w
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, Finset.card_filter]
  rfl

theorem regular_same (G : SimpleGraph V) (d : ℕ) : Reg G d ↔ G.IsRegularOfDegree d := by
  simp only [Reg,SimpleGraph.IsRegularOfDegree,deg_equiv]

theorem comp_eq (d : ℕ) : completeB d = balancedComplete d := by
  ext x y
  cases x <;> cases y <;> simp [completeB, crossG, balancedComplete, completeBipartiteGraph, Sum.isLeft, Sum.isRight]

theorem deg_transfer {W : Type} [Fintype W] (G : SimpleGraph V) (e : V ≃ W) (v : V) :
    deg (G.comap e.symm) (e v) = deg G v := by
  unfold deg
  symm
  apply Fintype.sum_equiv e
  intro u
  simp only [SimpleGraph.comap_adj,e.symm_apply_apply]

theorem poly_transfer {W : Type} [Fintype W] (G : SimpleGraph V) (e : V ≃ W) (z : ℝ) :
    poly (G.comap e.symm) z = poly G z := by
  unfold poly
  symm
  let f := Equiv.arrowCongr e (Equiv.refl Bool)
  apply Fintype.sum_equiv f
  intro x
  have hx (w : W) : (f x) w = x (e.symm w) := rfl
  have hs : Stable (G.comap e.symm) (f x) ↔ Stable G x := by
    unfold Stable Apart
    simp only [SimpleGraph.comap_adj,hx]
    constructor
    · intro h i j
      simpa only [e.symm_apply_apply] using h (e i) (e j)
    · intro h i j
      exact h _ _
  have hn : wtN (f x) = wtN x := by
    unfold wtN
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  simp only [hs,hn]

theorem solution : Audit.A3613.claim_12 ↔ Audit.A3613s12.claim_1 := by
  constructor
  · intro h n d G hd hr z hz
    have a := h (Fin n) G d hd ((regular_same G d).mpr hr) z hz
    simpa only [Fintype.card_fin,comp_eq,pol_eq] using a
  · intro h U f G d hd hr z hz
    let e := Fintype.equivFin U
    have reg : Reg (G.comap e.symm) d := by
      intro v
      obtain ⟨w,rfl⟩ := e.surjective v
      rw [deg_transfer]
      exact hr w
    have a := h (Fintype.card U) d (G.comap e.symm) hd ((regular_same _ _).mp reg) z hz
    simpa only [← pol_eq, poly_transfer, comp_eq] using a

end Sub.S3613s12
