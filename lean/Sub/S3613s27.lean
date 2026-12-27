import Mathlib
import Audit.A3613
import Audit.A3613s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s27

open Audit.A3613 Audit.A3613s27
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


theorem d_eq (G : SimpleGraph V) (v : V) : degOf G v = deg G v := by
  unfold degOf
  rw [Fintype.card_subtype,Finset.card_filter]
  rfl

theorem n_eq [dd : DecidableEq V] (G : SimpleGraph V) : nIS G = iNum G := by
  have hd : dd = (fun a b : V => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst dd
  unfold nIS iNum
  let f := selectVertices V
  have cond (x : V → Bool) : Stable G x ↔
      (∀ u ∈ f x, ∀ v ∈ f x, u ≠ v → ¬G.Adj u v) := by
    simp only [Stable,Apart,f,selected]
    exact ⟨fun h u hu v hv _ ha => h u v ha hu hv,
      fun h u v ha hu hv => h u hu v hv ha.ne ha⟩
  refine Finset.card_bij (fun x _ => f x) ?_ (fun _ _ _ _ he => f.injective he) ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cond x).mp (Finset.mem_filter.mp hx).2⟩
  · intro S hs
    obtain ⟨x,rfl⟩ := f.surjective S
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cond x).mpr (Finset.mem_filter.mp hs).2⟩,rfl⟩

theorem edge_eq (G : SimpleGraph V) : edgeProduct G = edgeProd G := by
  let e := Fintype.equivFin V
  let P : V × V → Prop := fun p => G.Adj p.2 p.1 ∧ e p.2 < e p.1
  let F : V × V → ℝ := fun p => edgeVal (deg G p.2) (deg G p.1)
  have he : edgeProduct G = ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter P, F p := by
    rw [Finset.prod_filter, Finset.prod_product]
    rfl
  rw [he]
  unfold edgeProd
  refine Finset.prod_bij (fun p _ => s(p.2,p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2.1)
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    have h₁ : e b < e a := (Finset.mem_filter.mp hab).2.2
    have h₂ : e d < e c := (Finset.mem_filter.mp hcd).2.2
    change s(b,a) = s(d,c) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact False.elim ((not_lt_of_ge h₁.le) h₂)
  · intro q
    induction q using Sym2.inductionOn with
    | _ a b =>
      intro h
      have hab := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp h)
      rcases lt_or_gt_of_ne (e.injective.ne hab.ne) with hl|hl
      · exact ⟨(b,a),Finset.mem_filter.mpr ⟨by simp, hab,hl⟩,rfl⟩
      · exact ⟨(a,b),Finset.mem_filter.mpr ⟨by simp, hab.symm,hl⟩,Sym2.eq_swap⟩
  · intro p _
    change F p = ((2:ℝ)^degOf G p.2 + 2^degOf G p.1 - 1) ^
      ((1:ℝ)/((degOf G p.2:ℝ) * (degOf G p.1:ℝ)))
    simp only [d_eq]
    rfl

theorem solution : Audit.A3613.claim_27 ↔ Audit.A3613s27.claim_1 := by
  constructor
  · intro h U f d G hpos hle
    simp only [d_eq] at hpos hle
    rw [← n_eq,← edge_eq]
    exact h U G (fun i => Nat.pos_of_ne_zero (hpos i)) hle
  · intro h U f G hpos hle
    rw [n_eq,edge_eq]
    apply h U G
    · intro i
      rw [d_eq]
      exact (hpos i).ne'
    · simpa only [d_eq] using hle

end Sub.S3613s27
