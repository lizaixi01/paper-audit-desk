import Mathlib
import Audit.A10265
import Audit.A10265s47

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s47

open Audit.A10265 Audit.A10265s47 Set Filter Topology

theorem extend_forward (f v : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f (v t) t) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ g 0 = f 0 ∧
      ∀ t, 0 ≤ t → g t = f t ∧ HasDerivAt g (v t) t := by
  let l := fun t : ℝ => f 0 + t * v 0
  let g := fun t : ℝ => if 0 ≤ t then f t else l t
  have hl (t : ℝ) : HasDerivAt l (v 0) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (v 0)).const_add (f 0)
  have ge (t : ℝ) (ht : 0 ≤ t) : g t = f t := if_pos ht
  have start : HasDerivAt g (v 0) 0 := by
    have right : HasDerivWithinAt g (v 0) (Ici 0) 0 :=
      (hf 0 le_rfl).hasDerivWithinAt.congr (fun t ht => ge t ht) (ge 0 le_rfl)
    have left : HasDerivWithinAt g (v 0) (Iic 0) 0 := by
      refine (hl 0).hasDerivWithinAt.congr ?_ (by simp [g,l])
      intro t ht
      rcases (show t ≤ 0 from ht).eq_or_lt with h|h
      · subst t;simp [g,l]
      · exact if_neg (not_le.mpr h)
    have r := left.union right
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at r
    exact r
  have forward (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g (v t) t := by
    rcases ht.eq_or_lt with h|h
    · subst t;exact start
    · exact (hf t ht).congr_of_eventuallyEq ((lt_mem_nhds h).mono fun x hx => ge x (le_of_lt hx))
  refine ⟨g,?_,ge 0 le_rfl,fun t ht => ⟨ge t ht,forward t ht⟩⟩
  intro t
  rcases le_or_gt 0 t with ht|ht
  · exact (forward t ht).differentiableAt
  · have e : g =ᶠ[𝓝 t] l := (gt_mem_nhds ht).mono fun x hx => if_neg (not_le.mpr hx)
    exact ((hl t).congr_of_eventuallyEq e).differentiableAt

theorem coordinate_rules {c z a b : ℝ} (hc : 0 < c) (he : chart c z a b) :
    a+b = Real.sqrt c * Real.exp (z/2) ∧ 2*(a*b) = c * Real.sinh z := by
  have h := Real.sinh_two_mul (z/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold bigCoord smallCoord <;> constructor
  · rw [← mul_add,Real.cosh_add_sinh]
  · rw [h]
    linear_combination 2 * Real.sinh (z/2) * Real.cosh (z/2) * (Real.sq_sqrt hc.le)
  · rw [add_comm,← mul_add,Real.cosh_add_sinh]
  · rw [h]
    linear_combination 2 * Real.sinh (z/2) * Real.cosh (z/2) * (Real.sq_sqrt hc.le)

theorem angular_identity {τ s c : ℝ} {a b θ : ℝ → ℝ}
    (hc : 0 < c) (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (hz : Differentiable ℝ θ)
    (flow : paperScalarModeDynamics τ s a b) (co : paperHyperbolicCoordinate c a b θ)
    (t : ℝ) (ht : 0 ≤ t) :
    τ * deriv θ t = 2*s - c * Real.sinh (θ t) := by
  have ch (u : ℝ) (hu : 0 ≤ u) : chart c (θ u) (a u) (b u) := by
    rcases co u hu with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h.2,h.1⟩
  have pair (u : ℝ) (hu : 0 ≤ u) := coordinate_rules hc (ch u hu)
  obtain ⟨sum,prod⟩ := pair t ht
  have d := (((hz t).hasDerivAt.div_const 2).exp).const_mul (Real.sqrt c)
  have e : HasDerivWithinAt (fun x => a x + b x)
      (Real.sqrt c * (Real.exp (θ t / 2) * (deriv θ t / 2))) (Ici t) t :=
    d.hasDerivWithinAt.congr (fun x hx => (pair x (ht.trans hx)).1) sum
  have eq := (uniqueDiffOn_Ici t t self_mem_Ici).eq_deriv _
    ((ha t).hasDerivAt.add (hb t).hasDerivAt).hasDerivWithinAt e
  have hp : 0 < a t + b t := sum.symm ▸ mul_pos (Real.sqrt_pos.mpr hc) (Real.exp_pos _)
  rw [← mul_assoc,← sum] at eq
  obtain ⟨fa,fb⟩ := flow t ht
  rw [← prod]
  apply mul_left_cancel₀ hp.ne'
  linear_combination -2 * τ * eq + 2 * fa + 2 * fb

theorem factorization {τ s c A B x K E : ℝ} (hB : A*B = 1)
    (hs : c*(A-B) = 4*s) (hK : 2*τ*K = c*(A+B))
    (u v du dv : ℝ)
    (hu : u = A * (x+B) * E + B * (x-A))
    (hv : v = (x+B) * E - (x-A))
    (hu' : du = A * (x+B) * (E*K))
    (hv' : dv = (x+B) * (E*K)) :
    2 * τ * (du*v-u*dv) = 4*s*u*v - c*(u^2-v^2) := by
  have h₁ : du = A * dv := by rw [hu',hv'];ring
  have h₂ : 2*τ*dv = c*(u+B*v) := by
    rw [hv',hu,hv]
    linear_combination (x+B)*E*hK
  calc
    _ = (A*v-u)*(2*τ*dv) := by rw [h₁];ring
    _ = (A*v-u)*(c*(u+B*v)) := by rw [h₂]
    _ = _ := by linear_combination u*v*hs + c*v^2*hB

theorem build_angle {τ s c : ℝ} (ht : 0 < τ) (hs : 0 < s) (hc : 0 < c) (z : ℝ) :
    ∃ θ : ℝ → ℝ, Differentiable ℝ θ ∧ θ 0 = z ∧
      ∀ t : ℝ, 0 ≤ t → τ * deriv θ t = 2*s - c * Real.sinh (θ t) := by
  let p := 2*s/c
  let r := Real.sqrt (p^2+1)
  let A := r+p
  let B := r-p
  have hp : 0 < p := by unfold p;positivity
  have hr : r^2=p^2+1 := Real.sq_sqrt (by positivity)
  have ha : 0 < A := by unfold A r;positivity
  have hB : A*B = 1 := by unfold A B;nlinarith
  have hb : 0 < B := pos_of_mul_pos_right (by rw [hB];norm_num : 0 < A * B) ha.le
  have hs' : c*(A-B) = 4*s := by unfold A B p;field_simp;ring
  let K := c*(A+B)/(2*τ)
  have hK : 2*τ*K = c*(A+B) := by unfold K;field_simp
  have pk : 0 < K := by unfold K;positivity
  let x := Real.exp z
  have hx : 0 < x := Real.exp_pos z
  let E := fun t : ℝ => Real.exp (t*K)
  let U := fun t : ℝ => A * (x+B) * E t + B * (x-A)
  let V := fun t : ℝ => (x+B) * E t - (x-A)
  let f := fun t => Real.log (U t / V t)
  let w := fun t => (2*s - c * Real.sinh (f t))/τ
  have f0 : f 0 = z := by
    have u : U 0 = x * (A+B) := by simp [U,E];ring
    have v : V 0 = A+B := by simp [V,E];ring
    change Real.log (U 0/V 0) = z
    rw [u,v,mul_div_cancel_right₀ _ (show A+B ≠ 0 by positivity)]
    exact Real.log_exp z
  have fw (t : ℝ) (hn : 0 ≤ t) : HasDerivAt f (w t) t := by
    have he : 1 ≤ E t := Real.one_le_exp_iff.mpr (mul_nonneg hn pk.le)
    have hu : 0 < U t := by
      have a : A*(x+B) ≤ A*(x+B)*E t := le_mul_of_one_le_right (by positivity) he
      unfold U
      nlinarith [mul_pos hx (add_pos ha hb)]
    have hv : 0 < V t := by
      have b : x+B ≤ (x+B)*E t := le_mul_of_one_le_right (by positivity) he
      unfold V
      linarith
    have dE : HasDerivAt E (E t * K) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const K).exp
    let du := A * (x+B) * (E t*K)
    let dv := (x+B) * (E t*K)
    have dU : HasDerivAt U du t := (dE.const_mul (A*(x+B))).add_const (B*(x-A))
    have dV : HasDerivAt V dv t := (dE.const_mul (x+B)).sub_const (x-A)
    have step := ((dU.div dV hv.ne').log (div_pos hu hv).ne')
    have iden := factorization (x:=x) (E:=E t) hB hs' hK (U t) (V t) du dv rfl rfl rfl rfl
    convert step using 1
    change (2*s-c*Real.sinh (Real.log (U t/V t)))/τ =
      ((du*V t-U t*dv)/V t^2)/(U t/V t)
    rw [Real.sinh_log (div_pos hu hv), inv_div]
    field_simp
    linarith [iden]
  obtain ⟨g,dg,hg,ode⟩ := extend_forward f w fw
  refine ⟨g,dg,hg.trans f0,?_⟩
  intro t hn
  obtain ⟨eq,d⟩ := ode t hn
  rw [d.deriv,eq]
  exact mul_div_cancel₀ _ ht.ne'

theorem lift_to_modes {τ s c : ℝ} (ht : 0 < τ) (hs : 0 < s) (hc : 0 < c)
    (z : ℝ) (q : Audit.A10265s47.claim_1) :
    2*s - c * Real.sinh z = s - c * Real.sinh z := by
  obtain ⟨θ,dθ,h0,ode⟩ := build_angle ht hs hc z
  let A := fun t => bigCoord c (θ t)
  let B := fun t => smallCoord c (θ t)
  have da (t : ℝ) : HasDerivAt A (B t * (deriv θ t/2)) t := by
    unfold B smallCoord
    rw [mul_assoc]
    exact
      (((dθ t).hasDerivAt.div_const 2).cosh.const_mul (Real.sqrt c))
  have db (t : ℝ) : HasDerivAt B (A t * (deriv θ t/2)) t := by
    unfold A bigCoord
    rw [mul_assoc]
    exact
      (((dθ t).hasDerivAt.div_const 2).sinh.const_mul (Real.sqrt c))
  have flow : paperScalarModeDynamics τ s A B := by
    intro t hn
    have prod := (coordinate_rules hc (show chart c (θ t) (A t) (B t) from Or.inl ⟨rfl,rfl⟩)).2
    have e := ode t hn
    rw [← prod] at e
    rw [(da t).deriv,(db t).deriv]
    constructor
    · linear_combination (B t / 2)*e
    · linear_combination (A t / 2)*e
  have res := q (1/τ) s c A B θ (one_div_pos.mpr ht) hs.le hc
    (fun t => (da t).differentiableAt) (fun t => (db t).differentiableAt) dθ
  have ht' : paperTimeScale (1/τ) = τ := by simp [paperTimeScale]
  rw [ht'] at res
  have co : paperHyperbolicCoordinate c A B θ := fun _ _ => Or.inl ⟨rfl,rfl⟩
  have at_zero := res flow co 0 le_rfl
  rw [ode 0 le_rfl,h0] at at_zero
  exact at_zero

theorem solution : Audit.A10265.claim_47 ↔ Audit.A10265s47.claim_1 := by
  constructor
  · intro g rate s c a b θ hr hs hc da db dθ flow co t hn
    let τ := paperTimeScale rate
    have ht : 0 < τ := one_div_pos.mpr hr
    have h : τ * deriv θ t = 2*s - c * Real.sinh (θ t) :=
      angular_identity hc da db dθ flow co t hn
    rcases hs.eq_or_lt with he|hp
    · rw [h,← he, mul_zero]
    · have ch : chart c (θ t) (a t) (b t) := by
        rcases co t hn with v|v
        · exact Or.inl v
        · exact Or.inr ⟨v.2,v.1⟩
      have prod := (coordinate_rules hc ch).2
      have fl : flow2 τ s (a t) (b t) (b t * deriv θ t/2) (a t * deriv θ t/2) := by
        rw [← prod] at h
        constructor
        · linear_combination (b t/2)*h
        · linear_combination (a t/2)*h
      exact g _ _ _ _ _ _ _ _ _ ht hp hc ch fl rfl rfl
  · intro g τ s c z a b da db w ht hs hc ch flow ea eb
    obtain ⟨p,q⟩ := coordinate_rules hc ch
    have pos : 0 < a+b := p.symm ▸ mul_pos (Real.sqrt_pos.mpr hc) (Real.exp_pos _)
    have wlaw : τ*w = 2*s - c * Real.sinh z := by
      obtain ⟨ha,hb⟩ := flow
      rw [ea] at ha
      rw [eb] at hb
      rw [← q]
      apply mul_left_cancel₀ pos.ne'
      linear_combination 2 * ha + 2 * hb
    exact wlaw.trans (lift_to_modes ht hs hc z g)

end Sub.S10265s47
