import Audit.A3728
import Audit.A3728s31
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10787

open Audit.A3728 Audit.A3728s31 Finset
open scoped InnerProductSpace
private theorem fdgrad {d : ℕ} (F : ClientVector d → ℝ) (x : ClientVector d) :
    fderiv ℝ F x = InnerProductSpace.toDual ℝ _ (gradient F x) :=
  ((InnerProductSpace.toDual ℝ _).apply_symm_apply _).symm

private theorem mixSmooth {d N : ℕ} {L : ℝ}
    (p : Fin N → ℝ) (F : Fin N → ClientVector d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (hs : ∀ i, SmoothWithConst (F i) L) :
    SmoothWithConst (globalObjective p F) L := by
  have hL : 0 ≤ L := by
    by_contra! hn
    have : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => False.elim ((not_lt.mpr (hs i).1) hn)
    linarith
  have hd (x : ClientVector d) : HasFDerivAt (globalObjective p F)
      (∑ i, p i • fderiv ℝ (F i) x) x := by
    have he : globalObjective p F = ∑ i, p i • F i := by
      funext z
      simp [globalObjective, Finset.sum_apply]
    rw [he]
    exact HasFDerivAt.sum (fun i _ => ((hs i).2.1 x).hasFDerivAt.const_smul _)
  refine ⟨hL, fun x => (hd x).differentiableAt,fun x y => ?_⟩
  rw [(hd x).fderiv,(hd y).fderiv,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, p i * (L * ‖x-y‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left ((hs i).2.2 x y) (hp i)
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

private theorem segDist {d : ℕ} {x y z : ClientVector d} (w : ClientVector d)
    (hz : z ∈ closedSegment y x) : ‖z-w‖ ≤ max ‖x-w‖ ‖y-w‖ := by
  obtain ⟨t,h0,h1,rfl⟩ := hz
  let M := max ‖x-w‖ ‖y-w‖
  rw [show (1-t) • y+t • x-w = (1-t) • (y-w)+t • (x-w) by module]
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg (sub_nonneg.mpr h1)]
  calc
    _ ≤ (1-t)*M+t*M := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr h1))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)
    _ = M := by ring

private theorem chooseLeast {d : ℕ} {F : ClientVector d → ℝ} {x y : ClientVector d}
    {C : ℝ} (hc : IsLocalLipschitzConstant F y x C) :
    ∃ c, IsLeastLocalLipschitzConstant F y x c ∧ c ≤ C := by
  let T := {D | IsLocalLipschitzConstant F y x D}
  have ne : T.Nonempty := ⟨C,hc⟩
  have lb : BddBelow T := ⟨0, fun _ h => h.1⟩
  have least : ∀ D, IsLocalLipschitzConstant F y x D → sInf T ≤ D :=
    fun _ h => csInf_le lb h
  refine ⟨sInf T,⟨⟨le_csInf ne (fun _ h => h.1),?_⟩,least⟩,least C hc⟩
  intro a b ha hb
  by_cases e : a = b
  · simp [e]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  exact (div_le_iff₀ hn).mp (le_csInf ne fun _ h => (div_le_iff₀ hn).mpr (h.2 a b ha hb))

private theorem toLocal (h : Audit.A3728.claim_31) : Audit.A3728s31.claim_1 := by
  intro d N K p F L μ γ w S u _ _ hp ht hs _ _
  let f := globalObjective p F
  let x := weightedAggregate p u
  let y := aggregate K S u
  have sm : SmoothWithConst f L := mixSmooth p F hp ht hs
  have fg : fedGradient f (gradient f) := fun z => (sm.2.1 z).hasGradientAt.hasFDerivAt
  have hg : fedGradSmooth (gradient f) L := by
    refine ⟨sm.1,fun a b => ?_⟩
    have z := sm.2.2 b a
    rw [fdgrad,fdgrad,← map_sub,LinearIsometryEquiv.norm_map] at z
    exact z
  let C := gradNorm f w + L*max ‖x-w‖ ‖y-w‖
  have gn : gradNorm f w = ‖gradient f w‖ := by
    unfold gradNorm
    rw [fdgrad,LinearIsometryEquiv.norm_map]
  have bound (a b : ClientVector d) (ha : a ∈ closedSegment y x) (hb : b ∈ closedSegment y x) :
      f a-f b ≤ C*‖a-b‖ := by
    obtain ⟨c,_,hc,_,hf⟩ := h d f (gradient f) L w b a fg hg
    have cC : c ≤ C := by
      unfold C
      rw [gn]
      exact hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (max_le (segDist w hb) (segDist w ha)) sm.1))
    linarith [mul_le_mul_of_nonneg_right cC (norm_nonneg (a-b))]
  have cc : IsLocalLipschitzConstant f y x C := by
    constructor
    · unfold C
      rw [gn]
      exact add_nonneg (norm_nonneg _) (mul_nonneg sm.1 (le_max_of_le_left (norm_nonneg _)))
    intro a b ha hb
    have q := bound b a hb ha
    rw [norm_sub_rev b a] at q
    exact abs_le.mpr ⟨by linarith,bound _ _ ha hb⟩
  obtain ⟨c,hc,le⟩ := chooseLeast cc
  refine ⟨c,hc,?_,le,?_⟩
  · have q := hc.1.2 y x ⟨0, le_rfl,zero_le_one,by simp⟩ ⟨1,zero_le_one,le_rfl,by simp⟩
    change f y ≤ f x + c*‖y-x‖
    linarith [le_abs_self (f y-f x)]
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))) sm.1)

private theorem restore (h : Audit.A3728s31.claim_1) : Audit.A3728.claim_31 := by
  intro d f g L w x y fg hg
  have fd (t : ClientVector d) :
      fderiv ℝ f t = InnerProductSpace.toDual ℝ _ (g t) := (fg t).fderiv
  have sm : SmoothWithConst f L := by
    refine ⟨hg.1,fun t => (fg t).differentiableAt,fun a b => ?_⟩
    rw [fd,fd,← map_sub,LinearIsometryEquiv.norm_map]
    exact hg.2 b a
  let r := (2:ℝ) • x-w
  let D := fderiv ℝ f r
  let A := fun t => f t-D t
  let B := fun t => f t+D t
  have da (t : ClientVector d) : HasFDerivAt A (fderiv ℝ f t-D) t :=
    ((sm.2.1 t).hasFDerivAt.sub D.hasFDerivAt)
  have db (t : ClientVector d) : HasFDerivAt B (fderiv ℝ f t+D) t :=
    ((sm.2.1 t).hasFDerivAt.add D.hasFDerivAt)
  have ha : SmoothWithConst A L := by
    refine ⟨hg.1,fun t => (da t).differentiableAt,fun a b => ?_⟩
    rw [(da a).fderiv,(da b).fderiv,sub_sub_sub_cancel_right]
    exact sm.2.2 a b
  have hb : SmoothWithConst B L := by
    refine ⟨hg.1,fun t => (db t).differentiableAt,fun a b => ?_⟩
    rw [(db a).fderiv,(db b).fderiv,add_sub_add_right_eq_sub]
    exact sm.2.2 a b
  let p : Fin 3 → ℝ := ![1/2,1/2,0]
  let F : Fin 3 → ClientVector d → ℝ := ![A,B,fun _ => 0]
  let u : Fin 3 → ClientVector d := ![r,w,y]
  have hp : ∀ k, 0 ≤ p k := by intro k; fin_cases k <;> norm_num [p]
  have ht : ∑ k, p k = 1 := by norm_num [p,Fin.sum_univ_succ]
  have hs : ∀ k, SmoothWithConst (F k) L := by
    intro k
    fin_cases k
    · exact ha
    · exact hb
    · change SmoothWithConst (fun _ : ClientVector d => (0:ℝ)) L
      refine ⟨hg.1,differentiable_const _,fun a b => ?_⟩
      simp only [fderiv_const_apply,sub_self,norm_zero]
      exact mul_nonneg hg.1 (norm_nonneg _)
  have hi (k) : InexactSolution (F k) 0 1 w (u k) := by
    simp only [InexactSolution,proxObjective,zero_div,zero_mul,add_zero,one_mul]
    fin_cases k
    · change ‖fderiv ℝ A r‖ ≤ ‖fderiv ℝ A w‖
      rw [(da r).fderiv,show fderiv ℝ f r-D = 0 by exact sub_self _,norm_zero]
      exact norm_nonneg _
    · exact le_rfl
    · change ‖fderiv ℝ (fun _ : ClientVector d => (0:ℝ)) y‖ ≤
        ‖fderiv ℝ (fun _ : ClientVector d => (0:ℝ)) w‖
      simp
  have ez : globalObjective p F = f := by
    funext t
    simp [globalObjective,p,F,A,B,Fin.sum_univ_succ]
    ring
  have ex : weightedAggregate p u = x := by
    simp [weightedAggregate,p,u,r,Fin.sum_univ_succ]
    module
  have ey : aggregate 1 {2} u = y := by simp [aggregate,u]
  have gn : gradNorm f w = ‖g w‖ := by
    unfold gradNorm
    rw [fd,LinearIsometryEquiv.norm_map]
  have z := h d 3 1 p F L 0 1 w {2} u Nat.one_pos (Finset.card_singleton _) hp ht hs
    ⟨zero_le_one,le_rfl⟩ hi
  dsimp only at z
  rw [ez,ex,ey,gn] at z
  obtain ⟨c,hc,h1,h2,h3⟩ := z
  exact ⟨c,hc.1.1,h2,h3,h1⟩

theorem solution : Audit.A3728.claim_31 ↔ Audit.A3728s31.claim_1 :=
  ⟨toLocal,restore⟩

end Sub.S10787
