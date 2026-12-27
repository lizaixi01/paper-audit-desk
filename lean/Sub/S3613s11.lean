import Mathlib
import Audit.A3613
import Audit.A3613s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s11

open Audit.A3613 Audit.A3613s11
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
  apply Fintype.sum_equiv (selectVertices V)
  intro x
  have hs : Stable G x ↔ independent G (selectVertices V x) := by
    simp only [Stable, Apart, independent, selected]
    exact ⟨fun h u hu v hv ha => h u v ha hu hv, fun h u v ha hu hv => h u hu v hv ha⟩
  simp only [selectedCard, hs]

theorem reg_eq (G : SimpleGraph V) (d : ℕ) : Reg G d ↔ regular G d := by
  simp only [regular, Finset.card_filter, Reg, deg]

theorem reg_cover (G : SimpleGraph V) (d : ℕ) (h : Reg G d) : regular (doubleCover G) d := by
  apply (reg_eq _ d).mp
  intro v
  unfold deg
  rw [Fintype.sum_sum_type]
  cases v with
  | inl u =>
    simp [doubleCover]
    exact h u
  | inr u =>
    simp [doubleCover]
    have hg (v : V) : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
    simp only [hg]
    exact h u

theorem cover_eq (G : SimpleGraph V) : cover G = doubleCover G := by
  ext x y
  cases x <;> cases y <;> rfl

theorem comp_eq (d : ℕ) : completeB d = completeBipartite d := by
  ext x y
  cases x <;> cases y <;> rfl

theorem solution : Audit.A3613.claim_11 ↔ Audit.A3613s11.claim_1 := by
  constructor
  · intro h U f G d hd hr z hz
    have hg := (reg_eq G d).mpr hr
    exact ⟨reg_cover G d hg, by
      simpa only [pol_eq,cover_eq,comp_eq] using h U G d hd hg z hz⟩
  · intro h U f G d hd hr z hz
    simp only [pol_eq,cover_eq,comp_eq]
    exact (h U G d hd ((reg_eq G d).mp hr) z hz).2

end Sub.S3613s11
