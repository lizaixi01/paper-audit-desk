import Mathlib
import Audit.A9083

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11080

open Audit.A9083 Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

noncomputable def kwG (R : ℝ) (b : Bool) : ℝ := if b then R^2 - 1 else -1

noncomputable def kwM (β R : ℝ) (w : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | t+1 => β * kwM β R w t + (1-β) * kwG R (w (t+1))

noncomputable def kwV (γ R : ℝ) (w : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | t+1 => γ * kwV γ R w t + (1-γ) * (kwG R (w (t+1)))^2

noncomputable def kwZ (ρ R : ℝ) (w : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | t+1 => ρ * kwZ ρ R w t + (if w (t+1) then R else 0)

noncomputable def kwX (β γ R : ℝ) (w : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | t+1 => max (-1) (min 1 (kwX β γ R w t -
    (1 / Real.sqrt ((t+1:ℕ):ℝ)) * kwM β R w (t+1) / Real.sqrt (kwV γ R w (t+1))))

def kwF : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-1:ℝ) 1}

noncomputable def kwLoss (R : ℝ) (b : Bool) (x : Fin 1 → ℝ) : ℝ := kwG R b * x 0

theorem kwSource {R : ℝ} (hR : 2 ≤ R) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Z : ℕ → Ω → Bool),
      IsProbabilityMeasure μ ∧ (∀ t, Measurable (Z t)) ∧
      iIndepFun Z μ ∧ (∀ t, IdentDistrib (Z t) (Z 1) μ μ) ∧
      (∀ t, Integrable (fun ω => if Z t ω then R else 0) μ) ∧
      (∀ t, (∫ ω, (if Z t ω then R else 0) ∂μ) = 2 / R) ∧
      (∫ ω, kwG R (Z 1 ω) ∂μ) = 1 := by
  have hr : 0 < R := by linarith
  let p : unitInterval := ⟨2/R^2, by
    refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < R^2)).mpr ?_⟩
    nlinarith⟩
  obtain ⟨Ω,mΩ,μ,Z,hm,hl,hi,hμ⟩ := exists_iid ℕ (bernoulliMeasure true false p)
  refine ⟨Ω,mΩ,μ,Z,hμ,hm,hi,fun t => (hl t).identDistrib (hl 1),?_,?_,?_⟩
  · intro t
    exact (hl t).integrable_comp
      (integrable_bernoulliMeasure true false p (fun y => if y then R else 0))
  · intro t
    have hf := integrable_bernoulliMeasure true false p (fun y => if y then R else 0)
    refine ((hl t).integral_comp hf.aestronglyMeasurable).trans ?_
    rw [integral_bernoulliMeasure]
    simp [p, smul_eq_mul]
    field_simp
  · have hf := integrable_bernoulliMeasure true false p (kwG R)
    refine ((hl 1).integral_comp hf.aestronglyMeasurable).trans ?_
    rw [integral_bernoulliMeasure]
    simp [kwG, p, smul_eq_mul]
    field_simp
    ring

theorem kwDZ {β γ ρ R : ℝ} (hβ : 0 ≤ β) (hb : β < 1)
    (hγ : 0 ≤ γ) (hg : γ < 1) (hρ : 0 ≤ ρ) (hρb : β ≤ ρ^2)
    (hρg : ρ^4 = γ) (hR : 2 ≤ R) (w : ℕ → Bool) (t : ℕ) :
    0 ≤ kwZ ρ R w t ∧ 0 ≤ kwV γ R w t ∧
    kwM β R w t ≤ (kwZ ρ R w t)^2 ∧ kwV γ R w t ≤ 1 + (kwZ ρ R w t)^4 ∧
    (0 < t → 0 < kwV γ R w t ∧ kwM β R w t ≤ -(1-β) + (kwZ ρ R w t)^2) := by
  induction t with
  | zero => simp [kwZ, kwM, kwV]
  | succ t ih =>
    obtain ⟨hz, hv, hm, hV, _⟩ := ih
    let y : ℝ := if w (t+1) then R else 0
    have hy : 0 ≤ y := by unfold y; split <;> linarith
    have hG : kwG R (w (t+1)) = y^2-1 := by unfold kwG y; split <;> ring
    have hG' : kwG R (w (t+1)) ≠ 0 := by
      unfold kwG
      split <;> nlinarith only [hR]
    have hG2 : (kwG R (w (t+1)))^2 ≤ 1 + y^4 := by
      rw [hG]
      nlinarith only [sq_nonneg y]
    have hM' : kwM β R w (t+1) ≤ -(1-β) + (kwZ ρ R w (t+1))^2 := by
      rw [kwM, kwZ, hG]
      refine le_trans ?_ (add_le_add le_rfl (pow_add_pow_le (mul_nonneg hρ hz) hy (by decide)))
      rw [mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left hm hβ,
        mul_le_mul_of_nonneg_right hρb (sq_nonneg (kwZ ρ R w t)), mul_nonneg hβ (sq_nonneg y)]
    have hV' : kwV γ R w (t+1) ≤ 1 + (kwZ ρ R w (t+1))^4 := by
      rw [kwV, kwZ]
      refine le_trans ?_ (add_le_add le_rfl (pow_add_pow_le (mul_nonneg hρ hz) hy (by decide)))
      rw [mul_pow, hρg]
      nlinarith only [mul_le_mul_of_nonneg_left hV hγ,
        mul_le_mul_of_nonneg_left hG2 (sub_nonneg.mpr hg.le), mul_nonneg hγ (show 0 ≤ y^4 by positivity)]
    have hp : 0 < kwV γ R w (t+1) := by
      rw [kwV]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hγ hv)
        (mul_pos (sub_pos.mpr hg) (sq_pos_of_ne_zero hG'))
    exact ⟨add_nonneg (mul_nonneg hρ hz) hy, hp.le, by linarith only [hM',hb],
      hV', fun _ => ⟨hp, hM'⟩⟩

theorem kwDQ {β γ : ℝ} (hβ : 0 ≤ β) (hb : β < 1)
    (hγ : 0 ≤ γ) (hg : γ < 1) (hbg : β < Real.sqrt γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, ∀ (w : ℕ → Bool) (t : ℕ),
      kwM β R w t ≤ B * Real.sqrt (kwV γ R w t) := by
  let q := β / Real.sqrt γ
  let D := 1 / Real.sqrt (1-γ)
  let B := D / (1-q)
  have hs := hβ.trans_lt hbg
  have hs' := Real.sqrt_pos.mpr (sub_pos.mpr hg)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one hs).mpr hbg
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 < B := div_pos hD (sub_pos.mpr hq')
  have he : q * B + D = B := by
    have he' : B * (1-q) = D := div_mul_cancel₀ _ (sub_pos.mpr hq').ne'
    linarith only [he']
  refine ⟨B, hB, ?_⟩
  intro R w t
  have hv (k : ℕ) : 0 ≤ kwV γ R w k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [kwV]
      exact add_nonneg (mul_nonneg hγ ih) (mul_nonneg (sub_nonneg.mpr hg.le) (sq_nonneg _))
  induction t with
  | zero => simp [kwM, kwV]
  | succ t ih =>
    have h1 : Real.sqrt γ * Real.sqrt (kwV γ R w t) ≤ Real.sqrt (kwV γ R w (t+1)) := by
      rw [← Real.sqrt_mul hγ, kwV]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hg.le) (sq_nonneg _)))
    have h2 : Real.sqrt (1-γ) * |kwG R (w (t+1))| ≤ Real.sqrt (kwV γ R w (t+1)) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sub_nonneg.mpr hg.le), kwV]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hγ (hv t)))
    have ha : β * kwM β R w t ≤ q * B * Real.sqrt (kwV γ R w (t+1)) := by
      refine (mul_le_mul_of_nonneg_left ih hβ).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (mul_nonneg hq hB.le))
      unfold q
      field_simp
    have hc : (1-β) * kwG R (w (t+1)) ≤ D * Real.sqrt (kwV γ R w (t+1)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hD.le)
      unfold D
      rw [← mul_assoc, one_div, inv_mul_cancel₀ hs'.ne', one_mul]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hb.le)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
    rw [kwM]
    exact (add_le_add ha hc).trans_eq (by rw [← add_mul, he])

theorem kwDClip {β B x m v z η : ℝ} (hβ : 0 ≤ β) (hb : β < 1) (hB : 0 < B)
    (hx : x ∈ Set.Icc (-1:ℝ) 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hz : 0 ≤ z) (hv : 0 < v) (hV : v ≤ 1+z^4)
    (hm : m ≤ -(1-β) + z^2) (hM : m ≤ B * Real.sqrt v) :
    let c := (1-β)/8
    let K := 2*(B+2)/(1-β)
    (1-η*c)*x + η*(c-K*z) ≤ max (-1) (min 1 (x-η*m/Real.sqrt v)) := by
  intro c K
  have hc : 0 < c := div_pos (sub_pos.mpr hb) (by norm_num)
  have hc' : c ≤ 1 := by unfold c; linarith
  have hK : 0 < K := div_pos (by positivity) (sub_pos.mpr hb)
  have hs := Real.sqrt_pos.mpr hv
  have hkz := mul_nonneg hK.le hz
  have hxx : c*(1-x) ≤ 2*c := by
    linarith only [mul_le_mul_of_nonneg_left hx.1 hc.le]
  have hdrift : c*(1-x) - K*z ≤ -(m / Real.sqrt v) := by
    rcases le_total z ((1-β)/2) with h | h
    · have hz' : z ≤ 1 := by linarith
      have hm' : m ≤ -(4*c) := by
        unfold c
        linarith only [h, hm, pow_le_of_le_one hz hz' (by decide : (2:ℕ) ≠ 0)]
      have hs' : Real.sqrt v ≤ 2 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, by linarith only [hV, pow_le_one₀ hz hz' (n:=4)]⟩
      have hm'' : m / Real.sqrt v ≤ -(2*c) := by
        rw [div_le_iff₀ hs]
        linarith only [hm', mul_le_mul_of_nonneg_left hs' hc.le]
      linarith only [hxx,hkz,hm'']
    · have hk : B+2 ≤ K*z := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hK.le)
        unfold K
        have := sub_pos.mpr hb
        field_simp
      linarith only [hxx, hc', hk, (div_le_iff₀ hs).mpr hM]
  apply le_max_of_le_right
  apply le_min
  · have hle : η*c ≤ 1 := (mul_le_of_le_one_left hc.le hη').trans hc'
    linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hle), mul_nonneg hη hkz]
  · rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hdrift hη]

theorem kwDrift {β γ : ℝ} (hβ : 0 ≤ β) (hb : β < 1) (hγ : 0 ≤ γ) (hg : γ < 1)
    (hbg : β < Real.sqrt γ) :
    ∃ c K ρ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < K ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ R : ℝ, 2 ≤ R → ∀ (w : ℕ → Bool) (t : ℕ),
    (1 - (1/Real.sqrt ((t+1:ℕ):ℝ))*c) * kwX β γ R w t +
      (1/Real.sqrt ((t+1:ℕ):ℝ)) * (c - K * kwZ ρ R w (t+1)) ≤ kwX β γ R w (t+1) := by
  obtain ⟨B,hB,hQ⟩ := kwDQ hβ hb hγ hg hbg
  let ρ := Real.sqrt (Real.sqrt γ)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ^2 = Real.sqrt γ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hρ4 : ρ^4 = γ := by rw [show 4 = 2*2 by rfl, pow_mul, hρ2, Real.sq_sqrt hγ]
  have hρb : β ≤ ρ^2 := hρ2.symm ▸ hbg.le
  have hρ' : ρ < 1 := by
    by_contra! h
    exact hg.not_ge (hρ4 ▸ one_le_pow₀ h)
  refine ⟨(1-β)/8, 2*(B+2)/(1-β), ρ, by linarith, by linarith,
    div_pos (by positivity) (sub_pos.mpr hb), hρ, hρ', ?_⟩
  intro R hR w t
  have hx : kwX β γ R w t ∈ Set.Icc (-1:ℝ) 1 := by
    cases t with
    | zero => simp [kwX]
    | succ t =>
      rw [kwX]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hη : 1 / Real.sqrt ((t+1:ℕ):ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos t)
  obtain ⟨hz, _, _, hV, hmv⟩ := kwDZ hβ hb hγ hg hρ hρb hρ4 hR w (t+1)
  obtain ⟨hv,hm⟩ := hmv (Nat.succ_pos t)
  rw [kwX]
  exact kwDClip hβ hb hB hx (by positivity) hη hz hv hV hm (hQ R w (t+1))

theorem kwModel {β γ R : ℝ} (_hβ : 0 ≤ β) (_hb : β < 1)
    (hγ : 0 ≤ γ) (hg : γ < 1) (hR : 2 ≤ R) :
    kwF.Nonempty ∧ IsClosed kwF ∧ Convex ℝ kwF ∧ HasBoundedInfDiam kwF 2 ∧
    (∀ b, ConvexOn ℝ kwF (kwLoss R b)) ∧
    (∀ b, ∀ y ∈ kwF, HasGradAt (kwLoss R b) (fun _ => kwG R b) y) ∧
    (∀ b, ∀ y ∈ kwF, ∀ _i : Fin 1, |kwG R b| ≤ R^2) ∧
    ∀ w : ℕ → Bool, IsAdamRun kwF (fun t _ _ => kwG R (w t)) 1 β γ 0
      (fun t _ => kwX β γ R w (t-1)) (fun t _ => kwG R (w t))
      (fun t _ => kwM β R w t) (fun t _ => kwV γ R w t) := by
  have hconv : Convex ℝ kwF := by
    intro x hx y hy a b ha hb hab
    exact (convex_Icc (𝕜:=ℝ) (-1:ℝ) 1) (show x 0 ∈ Set.Icc (-1:ℝ) 1 from hx)
      (show y 0 ∈ Set.Icc (-1:ℝ) 1 from hy) ha hb hab
  have hz : (fun _ : Fin 1 => (0:ℝ)) ∈ kwF := by norm_num [kwF]
  refine ⟨⟨_, hz⟩, isClosed_Icc.preimage (continuous_apply (0:Fin 1)), hconv,
    ⟨by norm_num, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy i
    rw [Fin.eq_zero i]
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · intro b
    refine ⟨hconv, ?_⟩
    intro x _ y _ a c _ _ _
    simp only [kwLoss, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_of_eq (by ring)
  · intro b y _
    have he : kwLoss R b = ⇑(gradCLM (fun _ : Fin 1 => kwG R b)) := by
      ext x
      simp [kwLoss, gradCLM]
    rw [he]
    exact ContinuousLinearMap.hasFDerivAt _
  · intro b _ _ _
    rw [abs_le]
    cases b <;> simp only [kwG, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> nlinarith
  intro w
  have hv (t : ℕ) : 0 < kwV γ R w (t+1) := by
    have hq (s : ℕ) : 0 ≤ kwV γ R w s := by
      induction s with
      | zero => simp [kwV]
      | succ s ih =>
        rw [kwV]
        exact add_nonneg (mul_nonneg hγ ih) (mul_nonneg (sub_nonneg.mpr hg.le) (sq_nonneg _))
    have hne : kwG R (w (t+1)) ≠ 0 := by
      unfold kwG
      split <;> nlinarith
    rw [kwV]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hγ (hq t))
      (mul_pos (sub_pos.mpr hg) (sq_pos_of_ne_zero hne))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.sub_self, kwX] using hz
  · ext i
    simp [kwM]
  · ext i
    simp [kwV]
  intro t
  refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩
  · simp only [kwM]
  · simp only [kwV]
  · simpa only [add_zero] using hv t
  simp only [Nat.add_sub_cancel, add_zero]
  let z := kwX β γ R w t - (1 / Real.sqrt ((t+1:ℕ):ℝ)) * kwM β R w (t+1) /
    Real.sqrt (kwV γ R w (t+1))
  have he : kwX β γ R w (t+1) = max (-1) (min 1 z) := by rw [kwX]
  constructor
  · change kwX β γ R w (t+1) ∈ Set.Icc (-1:ℝ) 1
    rw [he]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  intro x hx
  simp only [Fin.sum_univ_one, show t+2-1 = t+1 by omega, he]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  change (max (-1) (min 1 z) - z)^2 ≤ (x 0 - z)^2
  rcases le_total 1 z with h|h
  · rw [min_eq_left h, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    rw [← neg_sq (x 0 - z)]
    exact sq_le_sq' (by linarith [hx.2]) (by linarith [hx.2])
  rw [min_eq_right h]
  rcases le_total z (-1) with h'|h'
  · rw [max_eq_left h']
    exact sq_le_sq' (by linarith [hx.1]) (by linarith [hx.1])
  rw [max_eq_right h', sub_self, zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem kwIntegrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → Bool} (hz : ∀ t, Measurable (Z t)) (β γ R : ℝ) (t : ℕ) :
    Integrable (fun ω => kwX β γ R (fun i => Z i ω) t) μ := by
  have hm (j : ℕ) : Measurable (fun ω => kwM β R (fun i => Z i ω) j) ∧
      Measurable (fun ω => kwV γ R (fun i => Z i ω) j) ∧
      Measurable (fun ω => kwX β γ R (fun i => Z i ω) j) := by
    induction j with
    | zero => simp only [kwM,kwV,kwX]; exact ⟨measurable_const,measurable_const,measurable_const⟩
    | succ j ih =>
      obtain ⟨h1,h2,h3⟩ := ih
      have hg : Measurable (fun ω => kwG R (Z (j+1) ω)) :=
        Measurable.ite (measurableSet_eq_fun (hz _) measurable_const) measurable_const measurable_const
      simp only [kwX, kwM, kwV]
      refine ⟨?_,?_,?_⟩ <;> fun_prop
  apply Integrable.of_bound (hm t).2.2.aestronglyMeasurable 1
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  cases t with
  | zero => simp [kwX]
  | succ j =>
    rw [kwX,abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem kwMeanZ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → Bool} {R ρ K c : ℝ} (hK : 0 < K) (hc : 0 < c) (hp : 0 ≤ ρ)
    (hr : 2 / R ≤ (1-ρ)*(c/K))
    (hi : ∀ t, Integrable (fun ω => if Z t ω then R else 0) μ)
    (he : ∀ t, (∫ ω, (if Z t ω then R else 0) ∂μ) = 2 / R) (t : ℕ) :
    Integrable (fun ω => kwZ ρ R (fun i => Z i ω) t) μ ∧
    (∫ ω, kwZ ρ R (fun i => Z i ω) t ∂μ) ≤ c/K := by
  induction t with
  | zero =>
    simp only [kwZ,integral_zero]
    exact ⟨integrable_const _,by positivity⟩
  | succ t ih =>
    simp only [kwZ]
    refine ⟨(ih.1.const_mul ρ).add (hi _), ?_⟩
    rw [integral_add (ih.1.const_mul ρ) (hi _), integral_const_mul, he]
    linarith only [mul_le_mul_of_nonneg_left ih.2 hp, hr]

theorem kwMeanX {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → Bool} {β γ R ρ K c : ℝ} (hK : 0 < K) (hc : 0 < c) (hc' : c ≤ 1)
    (hp : 0 ≤ ρ) (hr : 2 / R ≤ (1-ρ)*(c/K)) (hz : ∀ t, Measurable (Z t))
    (hi : ∀ t, Integrable (fun ω => if Z t ω then R else 0) μ)
    (he : ∀ t, (∫ ω, (if Z t ω then R else 0) ∂μ) = 2 / R)
    (hd : ∀ (w : ℕ → Bool) (t : ℕ),
      (1 - (1/Real.sqrt ((t+1:ℕ):ℝ))*c) * kwX β γ R w t +
      (1/Real.sqrt ((t+1:ℕ):ℝ)) * (c - K * kwZ ρ R w (t+1)) ≤ kwX β γ R w (t+1))
    (t : ℕ) : 0 ≤ ∫ ω, kwX β γ R (fun i => Z i ω) t ∂μ := by
  induction t with
  | zero => simp [kwX]
  | succ t ih =>
    let a := 1 / Real.sqrt ((t+1:ℕ):ℝ)
    have ha : 0 ≤ a := by unfold a; positivity
    have ha' : a ≤ 1 := by
      apply div_le_one_of_le₀ _ (Real.sqrt_nonneg _)
      exact Real.one_le_sqrt.mpr (by norm_cast; omega)
    have h1 : 0 ≤ 1 - a*c := sub_nonneg.mpr ((mul_le_of_le_one_left hc.le ha').trans hc')
    obtain ⟨hzi,hzm⟩ := kwMeanZ hK hc hp hr hi he (t+1)
    have hx := kwIntegrable (μ := μ) hz β γ R
    have hleft := (hx t).const_mul (1-a*c)
    have hright := ((integrable_const (μ:=μ) c).sub (hzi.const_mul K)).const_mul a
    have hu := integral_mono (hleft.add hright) (hx (t+1))
      (fun ω => hd (fun i => Z i ω) t)
    refine le_trans ?_ hu
    simp only [Pi.add_apply, Pi.sub_apply] at hright ⊢
    rw [integral_add hleft hright, integral_const_mul, integral_const_mul,
      integral_sub (integrable_const c) (hzi.const_mul K), integral_const, probReal_univ,
      one_smul, integral_const_mul]
    exact add_nonneg (mul_nonneg h1 ih) (mul_nonneg ha
      (sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hK).mp hzm)))

theorem kwPast (β γ R : ℝ) (w w' : ℕ → Bool) (t : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ t → w i = w' i) :
    kwM β R w t = kwM β R w' t ∧ kwV γ R w t = kwV γ R w' t ∧
    kwX β γ R w t = kwX β γ R w' t := by
  induction t with
  | zero => simp [kwM,kwV,kwX]
  | succ t ih =>
    obtain ⟨hm,hv,hx⟩ := ih (fun i hi hi' => h i hi (by omega))
    simp only [kwX,kwM,kwV,hm,hv,hx,h (t+1) (by omega) le_rfl,and_self]

-- [REPAIR] L128,150 choose the input before observing losses. The frozen predicate alone does not enforce this. kwFull fixes x₁=0 on every path and proves x_{t+1} depends only on the first t draws.
-- [REPAIR] L208 and L559 use nonconvergence in expected objective value. A uniform gap of one on this bounded interval also rules out convergence in probability of the decision to the unique optimizer.
-- [REPAIR] L501-510 specialize to delta=1, C=R^2-1 and p=2/R^2. The theorem is existential. We keep the projection from L146-171 throughout, including at the endpoints, unlike the simplification at L559.
-- The extra scalar process kwZ controls both moments after rare positive gradients. This gives a drift inequality for the clipped step itself.
theorem kwFull :
  ∀ β₁ β₂ : ℝ, 0 ≤ β₁ → β₁ < 1 → 0 ≤ β₂ → β₂ < 1 → β₁ < Real.sqrt β₂ →
    ∃ (d : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf α : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (Z : ℕ → Ω → Bool) (loss : Bool → (Fin d → ℝ) → ℝ)
      (grad_loss : Bool → (Fin d → ℝ) → Fin d → ℝ)
      (x g m v : Ω → ℕ → Fin d → ℝ),
      (∀ ω, x ω 1 = 0) ∧
      (∀ t, ∀ ω ω', (∀ i, 1 ≤ i → i ≤ t → Z i ω = Z i ω') → x ω (t+1) = x ω' (t+1)) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ t : ℕ, 1 ≤ t → Measurable (Z t)) ∧
      ProbabilityTheory.iIndepFun Z μ ∧
      (∀ t : ℕ, 1 ≤ t → ProbabilityTheory.IdentDistrib (Z t) (Z 1) μ μ) ∧
      0 < d ∧ 0 < α ∧ F.Nonempty ∧ IsClosed F ∧ Convex ℝ F ∧
      HasBoundedInfDiam F D_inf ∧ 0 ≤ G_inf ∧
      (∀ b : Bool, ConvexOn ℝ F (loss b)) ∧
      (∀ b : Bool, ∀ y ∈ F, HasGradAt (loss b) (grad_loss b y) y) ∧
      (∀ b : Bool, ∀ y ∈ F, ∀ i : Fin d, |grad_loss b y i| ≤ G_inf) ∧
      (∀ ω : Ω, IsAdamRun F (fun t y => grad_loss (Z t ω) y) α β₁ β₂ 0
        (x ω) (g ω) (m ω) (v ω)) ∧
      let expObj : (Fin d → ℝ) → ℝ := fun y => ∫ ω, loss (Z 1 ω) y ∂μ
      (∀ t : ℕ, 1 ≤ t → MeasureTheory.Integrable (fun ω => expObj (x ω t)) μ) ∧
      ¬ Filter.Tendsto (fun t : ℕ => ∫ ω, expObj (x ω (t + 1)) ∂μ) Filter.atTop
          (nhds (sInf (expObj '' F))) := by
  intro β γ hβ hb hγ hg hbg
  obtain ⟨c,K,ρ,hc,hc',hK,hp,hp',hd⟩ := kwDrift hβ hb hγ hg hbg
  have hpos : 0 < (1-ρ)*(c/K) := mul_pos (by linarith) (by positivity)
  let R := max 2 (2/((1-ρ)*(c/K)))
  have hR : 2 ≤ R := le_max_left _ _
  have hr : 2/R ≤ (1-ρ)*(c/K) := by
    rw [div_le_iff₀ (by linarith : 0 < R), mul_comm]
    exact (div_le_iff₀ hpos).mp (le_max_right _ _)
  obtain ⟨Ω,ms,μ,Z,hμ,hz,hind,hid,hi,he,hg'⟩ := kwSource hR
  obtain ⟨hn,hcl,hco,hdi,hcn,hgrad,hbn,hrun⟩ := kwModel hβ hb hγ hg hR
  let path (ω : Ω) := fun t => Z t ω
  let x := fun (ω : Ω) (t : ℕ) (_ : Fin 1) => kwX β γ R (path ω) (t-1)
  refine ⟨1,kwF,2,R^2,1,Ω,ms,μ,Z,kwLoss R,(fun b _ _ => kwG R b),x,
    (fun ω t _ => kwG R (Z t ω)),(fun ω t _ => kwM β R (path ω) t),
    (fun ω t _ => kwV γ R (path ω) t),(fun ω => rfl),
    (fun t ω ω' h => funext fun _ => (kwPast β γ R (path ω) (path ω') t h).2.2),
    hμ,(fun t _ => hz t),hind,(fun t _ => hid t),
    by decide,by norm_num,hn,hcl,hco,hdi,by positivity,hcn,hgrad,hbn,(fun ω => hrun (path ω)),?_⟩
  have heq : (fun y => ∫ ω, kwLoss R (Z 1 ω) y ∂μ) = (fun y : Fin 1 → ℝ => y 0) := by
    funext y
    unfold kwLoss
    rw [integral_mul_const,hg',one_mul]
  intro obj
  have heq' : obj = (fun y : Fin 1 → ℝ => y 0) := heq
  rw [heq']
  refine ⟨fun t _ => kwIntegrable hz β γ R (t-1), ?_⟩
  have hl : IsLeast ((fun y : Fin 1 → ℝ => y 0) '' kwF) (-1:ℝ) := by
    refine ⟨⟨fun _ => -1,⟨le_rfl,by norm_num⟩,rfl⟩, ?_⟩
    rintro _ ⟨y, hy,rfl⟩
    exact hy.1
  rw [hl.csInf_eq]
  intro ht
  have hz' : (0:ℝ) ≤ -1 := ge_of_tendsto ht (Eventually.of_forall fun t =>
    kwMeanX hK hc hc' hp hr hz hi he (hd R hR) t)
  norm_num at hz'

theorem prove_claim_3 : claim_3 := by
  intro β γ hβ hb hγ hg hbg
  obtain ⟨d,F,D,G,α,Ω,ms,μ,Z,loss,grad,x,g,m,v,_,_,h⟩ := kwFull β γ hβ hb hγ hg hbg
  exact ⟨d,F,D,G,α,Ω,ms,μ,Z,loss,grad,x,g,m,v,h⟩

end Sub.S11080
