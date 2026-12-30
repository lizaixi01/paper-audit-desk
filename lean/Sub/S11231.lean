import Audit.A11221
import Audit.A11221s1
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11231

open Audit.A11221 Audit.A11221s1
open ProbabilityTheory
open scoped unitInterval NNReal
open MeasureTheory Set Real Filter
variable {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable {ε d p q : ℝ} {k : ℕ}

theorem integ169 {f : Ω → ℝ} {M : ℝ} (mf : Measurable f) (pf : ∀ z, 0 ≤ f z)
    (bf : ∀ z, f z ≤ M) (P : Measure Ω) [IsProbabilityMeasure P] : Integrable f P := by
  exact (integrable_const M).mono' mf.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pf z)]
    exact bf z)

theorem expect169 {f : Ω → ℝ} (mf : Measurable f) (pf : ∀ z, 0 ≤ f z)
    (bf : ∀ z, f z ≤ 1) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ ∫ z, f z ∂P ∧ (∫ z, f z ∂P) ≤ 1 := by
  refine ⟨integral_nonneg pf,?_⟩
  simpa using integral_mono (integ169 mf pf bf P) (integrable_const (1:ℝ)) bf

theorem range169 (a : adaptiveView ε d k p q) :
    (0 ≤ p ∧ p ≤ 1) ∧ (0 ≤ q ∧ q ≤ 1) := by
  induction k generalizing p q with
  | zero =>
    rw [adaptiveView] at a
    obtain ⟨hp,hp',rfl⟩ := a
    exact ⟨⟨hp,hp'⟩,hp,hp'⟩
  | succ k ih =>
    rw [adaptiveView] at a
    obtain ⟨α,m,P,Q,f,g,hp,hq,_,mf,mg,c,rfl,rfl⟩ := a
    exact ⟨expect169 mf (fun z => (ih (c z)).1.1) (fun z => (ih (c z)).1.2) P,
      expect169 mg (fun z => (ih (c z)).2.1) (fun z => (ih (c z)).2.2) Q⟩

theorem layer169 (law : nextLaws ε d P Q)
    {M : ℝ} (hm : 0 ≤ M) {f : Ω → ℝ} (mf : Measurable f)
    (pf : ∀ z, 0 ≤ f z) (bf : ∀ z, f z ≤ M) :
    (∫ z, f z ∂P) ≤ exp ε * (∫ z, f z ∂Q) + M*d := by
  let V := (volume : Measure ℝ).restrict (Ioc 0 M)
  have : IsFiniteMeasure V := by unfold V; infer_instance
  have li (R : Measure Ω) [IsProbabilityMeasure R] :
      Integrable (fun t => R.real {z | t ≤ f z}) V := by
    have ma : Antitone (fun t : ℝ => R.real {z | t ≤ f z}) := fun _ _ h =>
      measureReal_mono (fun _ hx => le_trans h hx)
    refine (integrable_const (1:ℝ)).mono' ma.measurable.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have z := integral_mono (li P) (((li Q).const_mul (exp ε)).add (integrable_const d))
    (fun t => (law {z | t ≤ f z} (measurableSet_le measurable_const mf)).1)
  simp only [Pi.add_apply] at z
  rw [integral_add ((li Q).const_mul (exp ε)) (integrable_const d),integral_const_mul,integral_const] at z
  have me : V.real univ = M := by
    simp [V,measureReal_def,Real.volume_Ioc,hm]
  rw [me,smul_eq_mul] at z
  rw [(integ169 mf pf bf P).integral_eq_integral_Ioc_meas_le (ae_of_all _ pf) (ae_of_all _ bf),
      (integ169 mf pf bf Q).integral_eq_integral_Ioc_meas_le (ae_of_all _ pf) (ae_of_all _ bf)]
  exact z
theorem adj169 {α : Type} {m : ℕ} {a b : Fin m → α} (h : DPadj a b) : DPadj b a := by
  obtain ⟨i,hne,ht⟩ := h
  exact ⟨i,Ne.symm hne, fun j e => (ht j e).symm⟩

theorem sym169 (h : DPGame ε d k p q) : DPGame ε d k q p := by
  induction h with
  | terminal x hx => exact DPGame.terminal x hx
  | sample P u v hu hv _ ih => exact DPGame.sample P v u hv hu ih
  | query M hm a b h u v hu hv _ ih =>
    exact DPGame.query M hm b a (adj169 h) v u hv hu ih

theorem inject169 (h : adaptiveView ε d k p q) : DPGame ε d k p q := by
  induction k generalizing p q with
  | zero =>
    rw [adaptiveView] at h
    obtain ⟨hp,hp',rfl⟩ := h
    exact DPGame.terminal _ ⟨hp,hp'⟩
  | succ k ih =>
    rw [adaptiveView] at h
    obtain ⟨α,m,P,Q,f,g,ip,iq,law,mf,mg,c,rfl,rfl⟩ := h
    let M := fun a : Fin 1 → Bool => if a 0 then P else Q
    have hm : DPMechanism ε d M := by
      constructor
      · intro x
        unfold M
        split <;> assumption
      · intro x y ad s hs
        obtain ⟨i,hne,_⟩ := ad
        rw [Subsingleton.elim i 0] at hne
        cases hx : x 0 <;> cases hy : y 0 <;> simp [M,hx,hy] at hne ⊢
        · exact (law s hs).2
        · exact (law s hs).1
    exact DPGame.query M hm (fun _ => true) (fun _ => false)
      ⟨0,by decide,fun i hi => False.elim (hi (Subsingleton.elim _ _))⟩ f g mf mg
      (fun z => ih (c z))

theorem gbox169 (h : DPGame ε d k p q) : (0 ≤ p ∧ p ≤ 1) ∧ (0 ≤ q ∧ q ≤ 1) := by
  induction h with
  | terminal x hx => exact ⟨hx,hx⟩
  | sample P u v hu hv _ ih =>
    exact ⟨expect169 hu (fun z => (ih z).1.1) (fun z => (ih z).1.2) P,
      expect169 hv (fun z => (ih z).2.1) (fun z => (ih z).2.2) P⟩
  | query M hm a b h u v hu hv _ ih =>
    have pa := hm.1 a
    have pb := hm.1 b
    exact ⟨expect169 hu (fun z => (ih z).1.1) (fun z => (ih z).1.2) (M a),
      expect169 hv (fun z => (ih z).2.1) (fun z => (ih z).2.2) (M b)⟩

theorem select169 {a A B : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ B) (hb1 : B ≤ 1) (hab : B ≤ A) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ u - a*v = B ∧
      (u = 1 ∨ a*u - v = a*A) ∧ u-v ≤ (a*A+B)/(a+1) := by
  have hp : 0 < a := by linarith
  have ap : 0 < a+1 := by linarith
  rcases ha.eq_or_lt with h|h
  · subst a
    refine ⟨1,1-B,zero_le_one,le_rfl,by linarith,by ring,Or.inl rfl,?_⟩
    linarith
  let t := a*(A-B)/(a^2-1)
  have p : 0 < a^2-1 := by nlinarith
  have tq : (a^2-1)*t = a*(A-B) := by unfold t; field_simp
  have tp : 0 ≤ t := div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hab)) p.le
  have eq : a*(a*t+B) - t = a*A := by linarith only [tq]
  by_cases b : a*t+B ≤ 1
  · refine ⟨a*t+B,t,by positivity,b,?_,by ring,Or.inr eq,(le_div_iff₀ ap).mpr ?_⟩
    · exact tp
    · linarith only [eq]
  · let v := (1-B)/a
    have e : a*v = 1-B := by unfold v; field_simp
    have vu : 0 ≤ v := div_nonneg (sub_nonneg.mpr hb1) hp.le
    have vt : v ≤ t := (div_le_iff₀ hp).mpr (by linarith)
    refine ⟨1,v,zero_le_one,le_rfl,vu,by linarith,Or.inl rfl,(le_div_iff₀ ap).mpr ?_⟩
    linarith only [eq,e,congrArg (fun x : ℝ => x*a) e,
      mul_le_mul_of_nonneg_left vt p.le]

theorem lift169 {a b u v : ℝ} (ea : a = exp ε) (law : nextLaws ε d P Q)
    (_hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hb : 0 ≤ b)
    {f g : Ω → ℝ} (mf : Measurable f) (mg : Measurable g)
    (pf : ∀ z, 0 ≤ f z) (bf : ∀ z, f z ≤ 1) (pg : ∀ z, 0 ≤ g z) (bg : ∀ z, g z ≤ 1)
    (h1 : ∀ z, u = 1 ∨ a*(f z-u) ≤ b*g z-v)
    (h2 : ∀ z, a*(v-b*g z) ≤ u-f z) :
    (∫ z, f z ∂P) ≤ b * (∫ z, g z ∂Q) + (1-d)*(u-v) + d := by
  have ha : 0 ≤ a := ea.symm ▸ (exp_pos ε).le
  let l := fun z => max (f z-u) 0
  let r := fun z => max (v-b*g z) 0
  have ml : Measurable l := (mf.sub_const u).max measurable_const
  have mr : Measurable r := (measurable_const.sub (mg.const_mul b)).max measurable_const
  have pl : ∀ z, 0 ≤ l z := fun z => le_max_right _ _
  have pr : ∀ z, 0 ≤ r z := fun z => le_max_right _ _
  have bl : ∀ z, l z ≤ 1-u := fun z =>
    max_le (sub_le_sub_right (bf z) u) (sub_nonneg.mpr hu')
  have br : ∀ z, r z ≤ v := fun z =>
    max_le (sub_le_self v (mul_nonneg hb (pg z))) hv
  have lp := layer169 law (sub_nonneg.mpr hu') ml pl bl
  have rev : nextLaws ε d Q P := fun s hs => (law s hs).symm
  have rq := layer169 rev hv mr pr br
  rw [←ea] at lp rq
  have plower (z) : f z + a*r z ≤ u + l z := by
    by_cases h : 0 ≤ v-b*g z
    · have e : r z = v-b*g z := max_eq_left h
      rw [e]
      linarith only [h2 z,pl z]
    · have e : r z = 0 := max_eq_right (le_of_not_ge h)
      rw [e]
      linarith only [show f z-u ≤ l z from le_max_left _ _]
  have qlower (z) : a*l z + v ≤ b*g z + r z := by
    have c : v-b*g z ≤ r z := le_max_left _ _
    by_cases h : 0 ≤ f z-u
    · have e : l z = f z-u := max_eq_left h
      rw [e]
      rcases h1 z with e1|e1
      · linarith only [c,mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr ((bf z).trans_eq e1.symm))]
      · linarith only [e1,pr z]
    · have e : l z = 0 := max_eq_right (le_of_not_ge h)
      rw [e]
      linarith only [c]
  have ai := integ169 mf pf bf P
  have bi := integ169 mg pg bg Q
  have ilp := integ169 ml pl bl P
  have ilq := integ169 ml pl bl Q
  have irp := integ169 mr pr br P
  have irq := integ169 mr pr br Q
  have x := integral_mono (ai.add (irp.const_mul a)) ((integrable_const u).add ilp) plower
  have y := integral_mono ((ilq.const_mul a).add (integrable_const v)) ((bi.const_mul b).add irq) qlower
  simp only [Pi.add_apply] at x y
  rw [integral_add ai (irp.const_mul a),integral_add (integrable_const u) ilp,
    integral_const_mul,integral_const] at x
  rw [integral_add (ilq.const_mul a) (integrable_const v),integral_add (bi.const_mul b) irq,
    integral_const_mul,integral_const_mul, integral_const] at y
  simp only [probReal_univ, one_smul] at x y
  linarith only [x,y,lp,rq]

noncomputable def cost169 (ε d : ℝ) : ℕ → ℝ → ℝ
  | 0, b => max (1-exp b) 0
  | n+1, b => (1-d)*((exp ε * cost169 ε d n (b-ε) + cost169 ε d n (b+ε))/(exp ε+1)) + d

theorem costRange169 (hd : 0 ≤ d) (hd1 : d ≤ 1) (ε : ℝ) (k : ℕ) (b : ℝ) :
    0 ≤ cost169 ε d k b ∧ cost169 ε d k b ≤ 1 := by
  induction k generalizing b with
  | zero =>
    rw [cost169]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ (exp_pos _).le) zero_le_one⟩
  | succ k ih =>
    rw [cost169]
    have h := sub_nonneg.mpr hd1
    have g := exp_pos ε
    have c : 0 < exp ε + 1 := by positivity
    constructor
    · exact add_nonneg (mul_nonneg h (div_nonneg (add_nonneg (mul_nonneg g.le (ih _).1)
        (ih _).1) c.le)) hd
    · have e := div_le_iff₀ c |>.mpr
        (show exp ε * cost169 ε d k (b-ε) + cost169 ε d k (b+ε) ≤ 1*(exp ε+1) by
          linarith only [(ih (b+ε)).2,mul_le_mul_of_nonneg_left (ih (b-ε)).2 g.le])
      linarith only [mul_le_mul_of_nonneg_left e h]

theorem costMono169 (hd1 : d ≤ 1) (ε : ℝ) (k : ℕ) : Antitone (cost169 ε d k) := by
  induction k with
  | zero =>
    intro a b h
    rw [cost169,cost169]
    exact max_le_max (sub_le_sub_left (exp_le_exp.mpr h) _) le_rfl
  | succ k ih =>
    intro a b h
    rw [cost169,cost169]
    exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (ih (sub_le_sub_right h _)) (exp_pos _).le)
        (ih (add_le_add_left h ε))) (by positivity)) (sub_nonneg.mpr hd1)) le_rfl

theorem capRaw169 (hd : 0 ≤ d) (hd1 : d ≤ 1) (he : 0 ≤ ε)
    (t : DPGame ε d k p q) (b : ℝ) :
    p ≤ exp b * q + cost169 ε d k b := by
  induction t generalizing b with
  | terminal x hx =>
    rw [cost169]
    by_cases c : 1 ≤ exp b
    · linarith only [le_max_right (1-exp b) 0,mul_le_mul_of_nonneg_right c hx.1]
    · linarith only [le_max_left (1-exp b) 0,mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr (le_of_not_ge c))]
  | @sample n Ω m P ip u v hu hv nx ih =>
    have hi := integ169 hu (fun z => (gbox169 (nx z)).1.1) (fun z => (gbox169 (nx z)).1.2) P
    have hj := integ169 hv (fun z => (gbox169 (nx z)).2.1) (fun z => (gbox169 (nx z)).2.2) P
    have w := integral_mono hi ((hj.const_mul (exp b)).add (integrable_const (cost169 ε d n b)))
      (fun z => ih z b)
    simp only [Pi.add_apply] at w
    rw [integral_add (hj.const_mul (exp b)) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul] at w
    exact w
  | @query n m α Ω inst M hm x y adj f g mf mg nx ih =>
    have ip := hm.1 x
    have iq := hm.1 y
    have law : nextLaws ε d (M x) (M y) :=
      fun s hs => ⟨hm.2 x y adj s hs,hm.2 y x (adj169 adj) s hs⟩
    let a := exp ε
    let A := cost169 ε d n (b-ε)
    let B := cost169 ε d n (b+ε)
    have ha : 1 ≤ a := one_le_exp_iff.mpr he
    have hab : B ≤ A := costMono169 hd1 ε n (show b-ε ≤ b+ε by linarith)
    have hb : 0 ≤ B ∧ B ≤ 1 := costRange169 hd hd1 ε n _
    obtain ⟨u,v,pu,bu,pv,U,V,R⟩ := select169 ha hb.1 hb.2 hab
    have k1 (z : Ω) : u = 1 ∨ a*(f z-u) ≤ exp b * g z - v := by
      rcases V with r|r
      · exact Or.inl r
      right
      have sub := mul_le_mul_of_nonneg_left (ih z (b-ε)) (show 0 ≤ a from zero_le_one.trans ha)
      have s : a*exp (b-ε) = exp b := by unfold a; rw [←exp_add,add_sub_cancel]
      dsimp only [A] at r
      linarith only [r, sub,congrArg (fun x : ℝ => x*g z) s]
    have k2 (z : Ω) : a*(v-exp b * g z) ≤ u-f z := by
      have s : a * exp b = exp (b+ε) := by unfold a; rw [←exp_add,add_comm]
      dsimp only [B] at U
      linarith only [U,ih z (b+ε),congrArg (fun x : ℝ => x*g z) s]
    have w := lift169 rfl law pu bu pv (exp_pos b).le mf mg
      (fun z => (gbox169 (nx z)).1.1) (fun z => (gbox169 (nx z)).1.2)
      (fun z => (gbox169 (nx z)).2.1) (fun z => (gbox169 (nx z)).2.2) k1 k2
    rw [cost169]
    dsimp only [A,B,a] at R
    linarith only [w,mul_le_mul_of_nonneg_left R (sub_nonneg.mpr hd1)]

abbrev Leaf169 := Bool × Bool
noncomputable def draw169 (d r : unitInterval) (x y z : Leaf169) : Measure Leaf169 :=
  unitInterval.toNNReal d • Measure.dirac x +
    unitInterval.toNNReal (σ d) • bernoulliMeasure y z r

theorem measure169 (d r : unitInterval) (x y z : Leaf169) :
    IsProbabilityMeasure (draw169 d r x y z) := by
  unfold draw169
  infer_instance

theorem drawInt169 (d r : unitInterval) (x y z : Leaf169) (f : Leaf169 → ℝ) :
    (∫ t, f t ∂draw169 d r x y z) =
      d.val * f x + (1-d.val)*(r.val*f y+(1-r.val)*f z) := by
  rw [draw169,integral_add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)
    ((integrable_bernoulliMeasure _ _ _ _).smul_measure_nnreal),integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, integral_dirac,integral_bernoulliMeasure]
  simp [NNReal.smul_def,mul_add]

theorem drawLaw169 (d r : unitInterval) (x x' y z : Leaf169)
    (he : 0 ≤ ε) (hr : r.val = exp ε/(exp ε+1)) :
    DPEvents ε d.val (draw169 d r x y z) (draw169 d r x' z y) := by
  classical
  intro s hs
  let f := s.indicator (fun _ => (1:ℝ))
  have e (P : Measure Leaf169) : P.real s = ∫ t, f t ∂P := (integral_indicator_one hs).symm
  have bounds (w) : 0 ≤ f w ∧ f w ≤ 1 := by
    unfold f
    by_cases hx : w ∈ s <;> simp [hx]
  rw [e,e,drawInt169,drawInt169]
  have ha := one_le_exp_iff.mpr he
  have hd := d.property.1
  have h1 := sub_nonneg.mpr d.property.2
  have hr' : 1-r.val = 1/(exp ε+1) := by rw [hr]; field_simp; ring
  have hB : 1-r.val ≤ exp ε*r.val := by
    rw [hr',hr,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hA : r.val = exp ε*(1-r.val) := by rw [hr',hr,mul_one_div]
  have part : r.val*f y + (1-r.val)*f z ≤ exp ε*(r.val*f z + (1-r.val)*f y) := by
    linarith only [mul_le_mul_of_nonneg_right hB (bounds z).1,congrArg (fun u => u*f y) hA]
  linarith only [mul_le_mul_of_nonneg_left part h1,mul_le_mul_of_nonneg_left (bounds x).2 hd,
    mul_nonneg (exp_pos ε).le (mul_nonneg hd (bounds x').1)]


theorem constant169 (he : 0 ≤ ε) (hd : 0 ≤ d) (hp : 0 ≤ p ∧ p ≤ 1) (k : ℕ) :
    adaptiveView ε d k p p := by
  induction k with
  | zero => exact ⟨hp.1,hp.2,rfl⟩
  | succ k ih =>
    let P := Measure.dirac ()
    have law : DPEvents ε d P P := by
      intro s _
      have b := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr he)
        (measureReal_nonneg (μ := P) (s := s))
      linarith
    rw [adaptiveView]
    refine ⟨Unit,inferInstance,P,P,fun _ => p,fun _ => p,
      inferInstance,inferInstance,fun s h => ⟨law s h,law s h⟩,
      measurable_const,measurable_const,fun _ => ih,?_,?_⟩ <;> simp [P]

theorem sharp169 (hd : 0 ≤ d) (hd1 : d ≤ 1) (he : 0 ≤ ε)
    (k : ℕ) (b : ℝ) :
    ∃ p q : ℝ, adaptiveView ε d k p q ∧ p - exp b*q = cost169 ε d k b := by
  induction k generalizing b with
  | zero =>
    rw [cost169]
    rcases le_total 1 (exp b) with h|h
    · refine ⟨0,0,constant169 he hd ⟨le_rfl,zero_le_one⟩ 0,?_⟩
      rw [max_eq_right (sub_nonpos.mpr h)]
      ring
    · refine ⟨1,1,constant169 he hd ⟨zero_le_one,le_rfl⟩ 0,?_⟩
      rw [max_eq_left (sub_nonneg.mpr h)]
      ring
  | succ k ih =>
    obtain ⟨p,q,h,hb⟩ := ih (b-ε)
    obtain ⟨x,y,h',hb'⟩ := ih (b+ε)
    let D : unitInterval := ⟨d,hd,hd1⟩
    let r : unitInterval := ⟨exp ε/(exp ε+1), by
      constructor
      · exact div_nonneg (exp_pos _).le (by positivity)
      · exact (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    let P := draw169 D r (true,true) (false,true) (false,false)
    let Q := draw169 D r (true,false) (false,false) (false,true)
    let f := fun z : Leaf169 => if z.1 then (if z.2 then (1:ℝ) else 0) else
      (if z.2 then p else x)
    let g := fun z : Leaf169 => if z.1 then (if z.2 then (1:ℝ) else 0) else
      (if z.2 then q else y)
    have law : nextLaws ε d P Q := fun s hs =>
      ⟨drawLaw169 D r _ _ _ _ he rfl s hs,drawLaw169 D r _ _ _ _ he rfl s hs⟩
    refine ⟨∫ z, f z ∂P,∫ z, g z ∂Q,?_,?_⟩
    · rw [adaptiveView]
      refine ⟨Leaf169,inferInstance,P,Q,f,g,measure169 _ _ _ _ _,measure169 _ _ _ _ _,
        law,measurable_of_finite _,measurable_of_finite _,?_,rfl,rfl⟩
      rintro ⟨a,c⟩
      cases a <;> cases c
      · exact h'
      · exact h
      · exact constant169 he hd ⟨le_rfl,zero_le_one⟩ _
      · exact constant169 he hd ⟨zero_le_one,le_rfl⟩ _
    · unfold P Q
      rw [drawInt169,drawInt169,cost169,←hb,←hb',exp_sub,exp_add]
      dsimp [D,r,f,g]
      field_simp
      ring

theorem exactCap169 (hd : 0 ≤ d) (hd1 : d ≤ 1) (he : 0 ≤ ε) (k : ℕ) :
    cost169 ε d k (k*ε) ≤ k*d := by
  induction k with
  | zero =>
    rw [cost169]
    simp
  | succ k ih =>
    rw [cost169,Nat.cast_succ,show ((k:ℝ)+1)*ε-ε=k*ε by ring]
    have w := costMono169 hd1 ε k (show (k:ℝ)*ε ≤ (k+1:ℝ)*ε + ε by linarith)
    have a : (exp ε * cost169 ε d k (k*ε) + cost169 ε d k ((k+1:ℝ)*ε+ε)) /
        (exp ε+1) ≤ (k:ℝ)*d := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [w,ih,mul_le_mul_of_nonneg_left ih (exp_pos ε).le]
    have b := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hd1)
    linarith only [b,show 0 ≤ (k:ℝ)*d*d by positivity]

theorem empty169 (t : DPGame ε d k p q) (z : k = 0) : p = q := by
  induction t with
  | terminal _ _ => rfl
  | sample P u v hu hv _ ih =>
    have uv : u = v := funext fun x => ih x z
    rw [uv]
  | query => contradiction

theorem recover169 (h : Audit.A11221s1.claim_1)
    {δ : ℝ} (he : 0 ≤ ε) (ht : 0 ≤ δ) (hd : 0 ≤ d) (t : DPGame ε d k p q) :
    p ≤ exp (DPBudget k ε δ)*q + ((k:ℝ)*d + δ) := by
  by_cases zk : k = 0
  · rw [empty169 t zk,zk]
    have e : DPBudget 0 ε δ = 0 := by unfold DPBudget; split <;> simp
    rw [e]
    simpa using ht
  have easy (hz : 1 ≤ (k:ℝ)*d + δ) :
      p ≤ exp (DPBudget k ε δ)*q + ((k:ℝ)*d + δ) :=
    (gbox169 t).1.2.trans (hz.trans (le_add_of_nonneg_left
      (mul_nonneg (exp_pos _).le (gbox169 t).2.1)))
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zk
  by_cases hd1 : d ≤ 1
  · by_cases ht1 : δ ≤ 1
    · have i := capRaw169 hd hd1 he t (DPBudget k ε δ)
      rcases ht.eq_or_lt with eq|hp
      · subst δ
        simp only [DPBudget, ↓reduceIte, add_zero] at i ⊢
        exact i.trans (add_le_add le_rfl (exactCap169 hd hd1 he k))
      · have hr : 0 ≤ 2 * (k:ℝ) * log (1/δ) := mul_nonneg (by positivity)
          (log_nonneg ((le_div_iff₀ hp).mpr (by simpa using ht1)))
        obtain ⟨x,y,r,c⟩ := sharp169 hd hd1 he k (DPBudget k ε δ)
        have u : x ≤ exp (DPBudget k ε δ)*y + ((k:ℝ)*d + δ) := by
          have s := h ε δ d k he ht hd hp hr Unit (Measure.dirac ()) inferInstance
            (fun _ => x) (fun _ => y) measurable_const measurable_const (fun _ => r)
          simpa [DPBudget,hp.ne'] using s
        linarith only [i,u,c]
    · exact easy ((le_of_not_ge ht1).trans (le_add_of_nonneg_left (by positivity)))
  · have w := mul_le_mul_of_nonneg_right hk hd
    exact easy (by linarith)
  
theorem solution : Audit.A11221.claim_1 ↔ Audit.A11221s1.claim_1 := by
  constructor
  · intro h ε δ d k he ht hd hp _ R m ρ prob p q mp mq a
    have g := DPGame.sample ρ p q mp mq (fun z => inject169 (a z))
    have r := (h ε δ d he ht hd k _ _ g).1
    simpa [DPBudget,hp.ne'] using r
  · intro h ε δ d he ht hd k p q a
    exact ⟨recover169 h he ht hd a,recover169 h he ht hd (sym169 a)⟩

end Sub.S11231
