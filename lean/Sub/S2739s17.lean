import Mathlib
import Audit.A2739
import Audit.A2739s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s17

open Audit.A2739 Audit.A2739s17
open scoped RealInnerProductSpace
universe u v

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev lifted : RCLike (ULift.{u} ℝ) := by
  classical
  letI : NormedField (ULift.{u} ℝ) :=
    { dist_eq := fun x y => NormedField.dist_eq x.down y.down
      norm_mul := fun x y => norm_mul x.down y.down }
  letI : DenselyNormedField (ULift.{u} ℝ) :=
    { lt_norm_lt := by
        intro x y hx h
        obtain ⟨a,ha⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) x y hx h
        exact ⟨ULift.up a,ha⟩ }
  letI : StarRing (ULift.{u} ℝ) := {
    star := fun z => ULift.up (star z.down)
    star_involutive := fun x => congrArg ULift.up (star_star x.down)
    star_mul := fun x y => congrArg ULift.up (star_mul x.down y.down)
    star_add := fun x y => congrArg ULift.up (star_add x.down y.down) }
  let r : ULift.{u} ℝ →+ ℝ := ⟨⟨fun x => RCLike.re x.down,rfl⟩,fun x y => rfl⟩
  let i : ULift.{u} ℝ →+ ℝ := ⟨⟨fun x => RCLike.im x.down,rfl⟩,fun x y => map_add RCLike.im x.down y.down⟩
  exact {
    re := r
    im := i
    I := ULift.up (RCLike.I : ℝ)
    I_re_ax := rfl
    I_mul_I_ax := Or.inl rfl
    re_add_im_ax := fun x => congrArg ULift.up (RCLike.re_add_im x.down)
    ofReal_re_ax := fun _ => rfl
    ofReal_im_ax := fun _ => rfl
    mul_re_ax := fun x y => RCLike.mul_re_ax x.down y.down
    mul_im_ax := fun x y => RCLike.mul_im_ax x.down y.down
    conj_re_ax := fun _ => rfl
    conj_im_ax := fun x => RCLike.conj_im_ax x.down
    conj_I_ax := by rfl
    norm_sq_eq_def_ax := fun z => RCLike.norm_sq_eq_def_ax z.down
    mul_im_I_ax := fun z => RCLike.mul_im_I_ax z.down
    le_iff_re_im := by intro x y;exact RCLike.le_iff_re_im (z := x.down) (w := y.down) }


private noncomputable abbrev upPlane :
    letI : RCLike (ULift.{u} ℝ) := lifted
    InnerProductSpace (ULift.{u} ℝ) (ULift.{v} Plane) := by
  letI : RCLike (ULift.{u} ℝ) := lifted
  letI : Module (ULift.{u} ℝ) (ULift.{v} Plane) :=
    Module.compHom (ULift.{v} Plane) (ULift.ringEquiv : ULift.{u} ℝ ≃+* ℝ).toRingHom
  letI : NormedSpace (ULift.{u} ℝ) (ULift.{v} Plane) := {
    toModule := inferInstance
    norm_smul_le := fun a x => le_of_eq (norm_smul a.down x.down) }
  exact {
    toNormedSpace := inferInstance
    inner := fun x y => ULift.up (inner ℝ x.down y.down)
    norm_sq_eq_re_inner := fun x => (real_inner_self_eq_norm_sq x.down).symm
    conj_inner_symm := fun x y => congrArg ULift.up (inner_conj_symm (𝕜:=ℝ) x.down y.down)
    add_left := fun x y z => congrArg ULift.up (inner_add_left (𝕜:=ℝ) x.down y.down z.down)
    smul_left := fun x y r => congrArg ULift.up (inner_smul_left (𝕜:=ℝ) x.down y.down r.down) }

private def PlaneLaw (C : ℝ) : Prop :=
  ∀ (x y : Plane) (a A : ℝ), 0 ≤ inner ℝ (A • y - x) (x - a • y) →
    ‖x‖^2 * ‖y‖^2 - ‖inner ℝ x y‖^2 ≤ C * ‖A-a‖^2 * ‖y‖^4

private def Sharp : Prop := ∀ C : ℝ, 0 < C → PlaneLaw C → 1 ≤ C * 4

private noncomputable def e := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1
private noncomputable def f := EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1
private theorem en : ‖e‖ = 1 := by simp [e]
private theorem fn : ‖f‖ = 1 := by simp [f]
private theorem ort : inner ℝ f e = 0 := by
  simp [f,e,PiLp.inner_apply,Fin.sum_univ_two]

private theorem sharpA (h : Audit.A2739.claim_17) : Sharp := by
  intro C hc w
  have law (a A : ℝ) (x y : Plane) (q : 0 ≤ RCLike.re (auditInner ℝ (A • y - x) (x - a • y))) :
      auditGap ℝ x y ≤ C * ‖A-a‖^2 * ‖y‖^4 := by
    unfold auditInner at q
    rw [real_inner_comm] at q
    unfold auditGap auditInner
    rw [real_inner_comm]
    exact w x y a A q
  have hfe : auditInner ℝ f e = 0 := (real_inner_comm _ _).trans ort
  have k := h ℝ Plane C hc law (-1) 1 (by norm_num) e f en fn hfe
  norm_num [hfe,fn,Real.norm_eq_abs] at k
  linarith

private theorem sharpB (h : Audit.A2739s17.claim_1.{u,v}) : Sharp := by
  letI : RCLike (ULift.{u} ℝ) := lifted
  letI : InnerProductSpace (ULift.{u} ℝ) (ULift.{v} Plane) := upPlane
  intro C hc w
  have law (x y : ULift.{v} Plane) (a A : ULift.{u} ℝ)
      (q : 0 ≤ RCLike.re (inner (ULift.{u} ℝ) (A • y - x) (x - a • y))) :
      ‖x‖^2 * ‖y‖^2 - ‖inner (ULift.{u} ℝ) x y‖^2 ≤ C * ‖A-a‖^2 * ‖y‖^4 :=
    w x.down y.down a.down A.down q
  let x : ULift.{v} Plane := ULift.up e
  let y : ULift.{v} Plane := ULift.up f
  have k := h (-1 : ULift.{u} ℝ) 1 C hc law x y en
    (by intro he;have := congrArg ULift.down he;exact (show (-1:ℝ) ≠ 1 by norm_num) this) fn (congrArg ULift.up ort)
  let t : Plane := (((1:ℝ) + -1)/2) • e + (((1:ℝ) - -1)/2) • f
  change ‖t‖^2 - ‖inner ℝ t e‖^2 ≤ C * ‖(1:ℝ) - -1‖^2 at k
  norm_num [t,ort,fn,Real.norm_eq_abs] at k
  linarith

private def Law (K : Type*) [RCLike K] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace K E] (C : ℝ) : Prop :=
  ∀ (x y : E) (a A : K), 0 ≤ RCLike.re (inner K (A • y - x) (x - a • y)) →
    ‖x‖^2 * ‖y‖^2 - ‖inner K x y‖^2 ≤ C * ‖A-a‖^2 * ‖y‖^4

private theorem slice {K : Type*} [RCLike K] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace K E] {C : ℝ} (w : Law K E C) (y m : E) (hy : ‖y‖ = 1)
    (hm : ‖m‖ = 1) (ho : inner K m y = 0) : PlaneLaw C := by
  let F (x : Plane) : E := (x 0 : K) • y + (x 1 : K) • m
  have hy' : inner K y y = 1 := by rw [inner_self_eq_norm_sq_to_K,hy];simp
  have hm' : inner K m m = 1 := by rw [inner_self_eq_norm_sq_to_K,hm];simp
  have ho' := (inner_eq_zero_symm (𝕜:=K)).mp ho
  have dot (x z : Plane) : inner K (F x) (F z) = (inner ℝ x z : K) := by
    simp [F,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,ho,ho',hy,hm,hy',hm',
      PiLp.inner_apply,Fin.sum_univ_two,RCLike.conj_ofReal]
    <;> ring
  have isom (x : Plane) : ‖F x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜:=K),dot,RCLike.ofReal_re,real_inner_self_eq_norm_sq]
  have sub (x z : Plane) : F (x - z) = F x - F z := by
    simp [F,sub_smul]
    abel
  have sc (a : ℝ) (x : Plane) : F (a • x) = (a:K) • F x := by
    simp [F,smul_add,smul_smul]
  intro x z a A h
  have he : 0 ≤ RCLike.re (inner K ((A:K) • F z - F x) (F x - (a:K) • F z)) := by
    rw [← sc,← sc,← sub,← sub,dot,RCLike.ofReal_re]
    exact h
  have g := w _ _ _ _ he
  rw [isom,isom,dot,← RCLike.ofReal_sub,RCLike.norm_ofReal,RCLike.norm_ofReal] at g
  simpa only [Real.norm_eq_abs] using g

private theorem recover (sharp : Sharp) {K : Type*} [RCLike K] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace K E] {C : ℝ} (hc : 0 < C)
    (w : Law K E C) (y m : E) (hy : ‖y‖ = 1) (hm : ‖m‖ = 1)
    (ho : inner K m y = 0) (a A : K) :
    let x := ((A + a)/2) • y + ((A - a)/2) • m
    ‖x‖^2 - ‖inner K x y‖^2 ≤ C * ‖A-a‖^2 := by
  have h := sharp C hc (slice w y m hy hm ho)
  have ho' := (inner_eq_zero_symm (𝕜:=K)).mp ho
  have hy' : inner K y y = 1 := by rw [inner_self_eq_norm_sq_to_K,hy];simp
  dsimp only
  rw [norm_add_sq (𝕜:=K)]
  simp only [inner_add_left,inner_smul_left,inner_smul_right,ho,ho',hy',norm_smul,hy,hm,map_zero,
    mul_zero,zero_mul,add_zero,mul_one,RCLike.norm_conj]
  rw [add_sub_cancel_left,norm_div,RCLike.norm_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖A - a‖)]

theorem solution : Audit.A2739.claim_17 ↔ Audit.A2739s17.claim_1.{u,v} := by
  constructor
  · intro h K _ E _ _ a A C hc w y m hy _ hm ho
    exact recover (sharpA h) (K:=K) hc w y m hy hm ho a A
  · intro h K _ E _ _ C hc w a A _ y m hy hm ho
    have law : Law K E C := by
      intro x z c d hr
      have h' : 0 ≤ RCLike.re (auditInner K (d • z - x) (x - c • z)) := by
        unfold auditInner
        rw [inner_re_symm (𝕜:=K)]
        exact hr
      have g := w c d x z h'
      unfold auditGap auditInner at g
      rw [norm_inner_symm (𝕜:=K) z] at g
      exact g
    dsimp only [auditInner]
    rw [norm_inner_symm (𝕜:=K) y]
    exact recover (sharpB h) hc law y m hy hm ((inner_eq_zero_symm (𝕜:=K)).mpr ho) a A

end Sub.S2739s17
