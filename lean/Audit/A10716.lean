import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10716

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

abbrev Vec58 (d : ℕ) := Fin d → ℝ

noncomputable def normOne58 {d : ℕ} (v : Vec58 d) : ℝ := ∑ i, |v i|

def smooth58 {d : ℕ} (f : Vec58 d → ℝ) (g : Vec58 d → Vec58 d) (L : Vec58 d) : Prop :=
  (∀ x, ∃ D : Vec58 d →L[ℝ] ℝ, HasFDerivAt f D x ∧ ∀ v, D v = ∑ i, g x i * v i) ∧
  (∀ i, 0 ≤ L i) ∧ ∀ x y,
    |f y - (f x + ∑ i, g x i * (y i - x i))| ≤
      (1 / 2 : ℝ) * ∑ i, L i * (y i - x i) ^ 2

-- P x is the entire vector law of a SINGLE reply at x.
-- [REPAIR] IMPLICIT_GUARD L730-738. MemLp 2 states the finite second moments implied by finite variance and unbiasedness, avoiding default integrals.
def oracle58 {d : ℕ} (P : Vec58 d → Measure (Vec58 d)) (g : Vec58 d → Vec58 d)
    (σ : Vec58 d) : Prop :=
  (∀ i, 0 ≤ σ i) ∧ ∀ x, IsProbabilityMeasure (P x) ∧ ∀ i,
    MemLp (fun z : Vec58 d => z i) 2 (P x) ∧
    (∫ z, z i ∂P x) = g x i ∧ (∫ z, (z i - g x i) ^ 2 ∂P x) ≤ σ i ^ 2

noncomputable abbrev law58 {Ω : Type} [MeasurableSpace Ω] (K : ℕ) (μ : Measure Ω) :=
  Measure.pi (fun _ : Fin K => μ)

noncomputable def batch58 {K d : ℕ} (b : Fin K → Vec58 d) (i : Fin d) : ℝ :=
  (K : ℝ)⁻¹ * ∑ j, b j i

-- [REPAIR] SAFE_GENERALIZATION L13-21, L1283-1287. The sign at zero is unspecified. Any fixed c in [-1,1] works by the same pointwise error bound, including both binary signs and 0.
noncomputable def code58 (y : ℝ) : Fin 3 :=
  if 0 < y then 1 else if y < 0 then 2 else 0

noncomputable def decode58 (c : ℝ) (t : Fin 3) : ℝ :=
  if t = 1 then 1 else if t = 2 then -1 else c

noncomputable def step58 {K d : ℕ} (δ c : ℝ) (x : Vec58 d)
    (b : Fin K → Vec58 d) : Vec58 d :=
  fun i => x i - δ * decode58 c (code58 (batch58 b i))

-- Literal iterated expectation. At every node integrate a fresh product
-- of K single-query laws at the current (history-dependent) point.
-- a is the sum already accrued, n is the number of remaining updates.
noncomputable def expected58 {d : ℕ} (K : ℕ) (δ c : ℝ)
    (P : Vec58 d → Measure (Vec58 d)) (g : Vec58 d → Vec58 d) :
    ℕ → Vec58 d → ℝ → ℝ
  | 0, _, a => a / (K : ℝ)
  | n + 1, x, a =>
    ∫ b, expected58 K δ c P g n (step58 δ c x b) (a + normOne58 (g x)) ∂law58 K (P x)



-- Nonnegativity of the variance of the absolute deviation gives Jensen's
-- inequality in the exact form needed here.
theorem absDev58 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) {m : ℝ}
    (hm : (∫ w, Y w ∂μ) = m) :
    Integrable (fun w => |Y w - m|) μ ∧
    (∫ w, |Y w - m| ∂μ) ^ 2 ≤ variance Y μ := by
  have h : MemLp (fun w => |Y w - m|) 2 μ := by
    have hd : MemLp (fun w => Y w - m) 2 μ := hY.sub (memLp_const m)
    simpa only [Real.norm_eq_abs] using hd.norm
  refine ⟨h.integrable one_le_two, ?_⟩
  have hv := variance_nonneg (fun w => |Y w - m|) μ
  rw [variance_eq_sub h] at hv
  rw [variance_eq_integral hY.aemeasurable, hm]
  change 0 ≤ (∫ w, |Y w - m| ^ 2 ∂μ) - (∫ w, |Y w - m| ∂μ) ^ 2 at hv
  simp only [sq_abs] at hv
  exact sub_nonneg.mp hv

-- Sum variances across independent vector draws, without any independence
-- assumption across coordinates of the same draw.
theorem batchDev58 {K d : ℕ} (hK : 0 < K) {μ : Measure (Vec58 d)}
    [IsProbabilityMeasure μ] (i : Fin d) {m s : ℝ} (hs : 0 ≤ s)
    (hy : MemLp (fun z : Vec58 d => z i) 2 μ)
    (hm : (∫ z, z i ∂μ) = m)
    (hv : (∫ z, (z i - m) ^ 2 ∂μ) ≤ s ^ 2) :
    Integrable (fun b => |batch58 b i - m|) (law58 K μ) ∧
    (∫ b, |batch58 b i - m| ∂law58 K μ) ≤ s / Real.sqrt K := by
  let Y := fun (j : Fin K) (b : Fin K → Vec58 d) => b j i
  have hY (j : Fin K) : MemLp (Y j) 2 (law58 K μ) :=
    hy.comp_measurePreserving (measurePreserving_eval (fun _ : Fin K => μ) j)
  have hM (j : Fin K) : (∫ b, Y j b ∂law58 K μ) = m :=
    (integral_comp_eval (μ := fun _ : Fin K => μ) (i := j)
      (f := fun z : Vec58 d => z i) hy.aestronglyMeasurable).trans hm
  have hk : 0 < (K : ℝ) := by positivity
  have hB : MemLp (fun b => batch58 b i) 2 (law58 K μ) :=
    (memLp_finsetSum Finset.univ (f := Y) (fun j _ => hY j)).const_mul (K : ℝ)⁻¹
  have hmean : (∫ b, batch58 b i ∂law58 K μ) = m := by
    unfold batch58
    rw [integral_const_mul, integral_finsetSum Finset.univ (f := Y)
      (fun j _ => (hY j).integrable one_le_two)]
    simp only [hM, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hk.ne' m
  obtain ⟨hi, hd⟩ := absDev58 hB hmean
  refine ⟨hi, le_of_sq_le_sq (hd.trans ?_) (by positivity)⟩
  have hsingle : variance (fun z : Vec58 d => z i) μ ≤ s ^ 2 := by
    rw [variance_eq_integral hy.aemeasurable, hm]
    exact hv
  have hsum : variance (fun b : Fin K → Vec58 d => ∑ j, b j i) (law58 K μ) =
      (K : ℝ) * variance (fun z : Vec58 d => z i) μ := by
    have h := variance_sum_pi (Ω := fun _ : Fin K => Vec58 d)
      (μ := fun _ => μ) (X := fun _ z => z i) (fun _ => hy)
    rw [show (∑ j, Y j) = (fun b : Fin K → Vec58 d => ∑ j, b j i) from
      funext (fun b => Finset.sum_apply b Finset.univ Y)] at h
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  unfold batch58
  rw [variance_const_mul, hsum, div_pow, Real.sq_sqrt hk.le]
  calc
    _ ≤ (K : ℝ)⁻¹ ^ 2 * (K * s ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsingle hk.le) (sq_nonneg _)
    _ = _ := by field_simp


-- A finite set of *sign patterns* suffices. The law of each vector can
-- have infinite support. Even an arbitrary continuation is integrable.
theorem contInt58 {K d : ℕ} {μ : Measure (Vec58 d)} [IsProbabilityMeasure μ]
    (δ c : ℝ) (x : Vec58 d) (F : Vec58 d → ℝ) :
    Integrable (fun b => F (step58 δ c x b)) (law58 K μ) := by
  let T : (Fin K → Vec58 d) → Fin d → Fin 3 := fun b i => code58 (batch58 b i)
  let V : (Fin d → Fin 3) → ℝ := fun t => F (fun i => x i - δ * decode58 c (t i))
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro i
    have h : Measurable (fun b : Fin K → Vec58 d => batch58 b i) := by
      unfold batch58
      fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const h) measurable_const
      (Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const)
  have hV : Measurable V := measurable_of_finite V
  refine Integrable.of_bound (hV.comp hT).aestronglyMeasurable
    (∑ t, ‖V t‖) (Filter.Eventually.of_forall (fun b => ?_))
  exact Finset.single_le_sum (f := fun t => ‖V t‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (T b))

theorem signEst58 {c : ℝ} (hc : |c| ≤ 1) (y z : ℝ) :
    |z| - 2 * |y - z| ≤ z * decode58 c (code58 y) ∧
      (decode58 c (code58 y)) ^ 2 ≤ 1 := by
  have hp : y * decode58 c (code58 y) = |y| ∧ |decode58 c (code58 y)| ≤ 1 := by
    rcases lt_trichotomy y 0 with h | h | h
    · simp [code58, decode58, h, not_lt.mpr h.le, abs_of_neg h]
    · subst y
      simp [code58, decode58, hc]
    · simp [code58, decode58, h, abs_of_pos h]
  refine ⟨?_, (sq_le_one_iff_abs_le_one _).mpr hp.2⟩
  have hb : (y - z) * decode58 c (code58 y) ≤ |y - z| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hp.2
  have ht : |z| ≤ |y| + |y - z| := by
    simpa only [← sub_eq_add_neg, sub_sub_cancel, abs_neg] using abs_add_le y (-(y - z))
  linarith only [ht, hb, hp.1]

noncomputable def err58 {K d : ℕ} (z : Vec58 d) (b : Fin K → Vec58 d) : ℝ :=
  ∑ i, |batch58 b i - z i|

theorem descent58 {K d : ℕ} {f : Vec58 d → ℝ} {g : Vec58 d → Vec58 d}
    {L : Vec58 d} (hf : smooth58 f g L) {δ c : ℝ} (hδ : 0 ≤ δ) (hc : |c| ≤ 1)
    (x : Vec58 d) (b : Fin K → Vec58 d) :
    f (step58 δ c x b) ≤
      f x - δ * normOne58 (g x) + δ ^ 2 / 2 * normOne58 L + 2 * δ * err58 (g x) b := by
  let y := step58 δ c x b
  let s := fun i => decode58 c (code58 (batch58 b i))
  have hy (i) : y i - x i = -(δ * s i) := by
    change x i - δ * s i - x i = -(δ * s i)
    ring
  have hs (i) := signEst58 hc (batch58 b i) (g x i)
  have hlin : ∑ i, g x i * (y i - x i) ≤
      -(δ * normOne58 (g x)) + 2 * δ * err58 (g x) b := by
    unfold normOne58 err58
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [hy]
    have h : |g x i| - 2 * |batch58 b i - g x i| ≤ g x i * s i := (hs i).1
    linarith only [mul_le_mul_of_nonneg_left h hδ]
  have hsq : ∑ i, L i * (y i - x i) ^ 2 ≤ δ ^ 2 * normOne58 L := by
    unfold normOne58
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hy, neg_sq, mul_pow, abs_of_nonneg (hf.2.1 i), mul_comm (δ ^ 2) (L i)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (hs i).2) (hf.2.1 i)
  change f y ≤ _
  linarith only [(abs_le.mp (hf.2.2 x y)).2, hlin, hsq]


theorem errMean58 {K d : ℕ} (hK : 0 < K)
    {P : Vec58 d → Measure (Vec58 d)} {g : Vec58 d → Vec58 d} {σ : Vec58 d}
    (hP : oracle58 P g σ) (x : Vec58 d) :
    Integrable (err58 (K := K) (g x)) (law58 K (P x)) ∧
    (∫ b, err58 (g x) b ∂law58 K (P x)) ≤ normOne58 σ / Real.sqrt K := by
  let hprob := (hP.2 x).1
  let E := fun (i : Fin d) (b : Fin K → Vec58 d) => |batch58 b i - g x i|
  have h (i : Fin d) := batchDev58 hK i (hP.1 i) ((hP.2 x).2 i).1
    ((hP.2 x).2 i).2.1 ((hP.2 x).2 i).2.2
  have hi : ∀ i ∈ Finset.univ, Integrable (E i) (law58 K (P x)) :=
    fun i _ => (h i).1
  refine ⟨integrable_finsetSum Finset.univ hi, ?_⟩
  unfold err58 normOne58
  rw [integral_finsetSum Finset.univ hi, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_of_nonneg (hP.1 i)]
  exact (h i).2

theorem integrateBound58 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F G : Ω → ℝ} (hF : Integrable F μ) (hG : Integrable G μ)
    {r A B t : ℝ} (hB : 0 ≤ B) (ht : (∫ w, G w ∂μ) ≤ t)
    (h : ∀ w, r * F w ≤ A + B * G w) :
    r * (∫ w, F w ∂μ) ≤ A + B * t := by
  calc
    _ = ∫ w, r * F w ∂μ := (integral_const_mul r F).symm
    _ ≤ ∫ w, A + B * G w ∂μ :=
      integral_mono (hF.const_mul r) ((integrable_const A).add (hG.const_mul B)) h
    _ = A + B * (∫ w, G w ∂μ) := by
      rw [integral_add (integrable_const A) (hG.const_mul B), integral_const_mul,
        integral_const, probReal_univ, one_smul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left ht hB) _

-- Cost accumulated before the first remaining step is a. At a leaf the
-- objective gap is nonnegative. At an internal node the current gradient
-- cancels against the descent term, leaving one step of curvature and noise.
theorem telescope58 {K d : ℕ} (hK : 0 < K)
    {f : Vec58 d → ℝ} {g : Vec58 d → Vec58 d} {L σ : Vec58 d} {m : ℝ}
    {P : Vec58 d → Measure (Vec58 d)} (hl : ∀ x, m ≤ f x)
    (hf : smooth58 f g L) (hP : oracle58 P g σ) {δ c : ℝ} (hδ : 0 ≤ δ) (hc : |c| ≤ 1)
    (n : ℕ) (x : Vec58 d) (a : ℝ) :
    δ * K * expected58 K δ c P g n x a ≤
      δ * a + f x - m +
        n * (δ ^ 2 / 2 * normOne58 L + 2 * δ * (normOne58 σ / Real.sqrt K)) := by
  induction n generalizing x a with
  | zero =>
    have hk : 0 < (K : ℝ) := by positivity
    rw [expected58, show δ * K * (a / K) = δ * a by field_simp, Nat.cast_zero, zero_mul]
    linarith only [hl x]
  | succ n ih =>
    let hprob := (hP.2 x).1
    let C := δ ^ 2 / 2 * normOne58 L + 2 * δ * (normOne58 σ / Real.sqrt K)
    let A := δ * a + f x - m + n * C + δ ^ 2 / 2 * normOne58 L
    let F := fun y => expected58 K δ c P g n y (a + normOne58 (g x))
    have hp (b : Fin K → Vec58 d) :
        δ * K * F (step58 δ c x b) ≤ A + 2 * δ * err58 (g x) b := by
      unfold A C F
      linarith only [ih (step58 δ c x b) (a + normOne58 (g x)), descent58 hf hδ hc x b]
    have he := errMean58 hK hP x
    rw [expected58]
    refine (integrateBound58 (contInt58 δ c x F) he.1 (by positivity) he.2 hp).trans ?_
    rw [Nat.cast_succ]
    unfold A C
    exact le_of_eq (by ring)

theorem positiveMean58 {d : ℕ} (K : ℕ) (δ c : ℝ)
    (P : Vec58 d → Measure (Vec58 d)) (g : Vec58 d → Vec58 d)
    (n : ℕ) (x : Vec58 d) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ expected58 K δ c P g n x a := by
  induction n generalizing x a with
  | zero =>
    rw [expected58]
    exact div_nonneg ha (Nat.cast_nonneg K)
  | succ n ih =>
    rw [expected58]
    exact integral_nonneg (fun b => ih _ _ (add_nonneg ha
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))))


theorem rate58 {k l S G M : ℝ} (hk : 0 < k) (hl : 0 < l) (hm : 0 ≤ M)
    (h : 1 / Real.sqrt (l * k) * k * M ≤ G +
      k * ((1 / Real.sqrt (l * k)) ^ 2 / 2 * l +
        2 * (1 / Real.sqrt (l * k)) * (S / Real.sqrt k))) :
    M ^ 2 ≤ 1 / Real.sqrt (k ^ 2) * (Real.sqrt l * (G + 1 / 2) + 2 * S) ^ 2 := by
  let u := Real.sqrt l
  let v := Real.sqrt k
  have hu : 0 < u := Real.sqrt_pos.mpr hl
  have hv : 0 < v := Real.sqrt_pos.mpr hk
  have hu2 : u ^ 2 = l := Real.sq_sqrt hl.le
  have hv2 : v ^ 2 = k := Real.sq_sqrt hk.le
  rw [Real.sqrt_mul hl.le] at h
  have hrate : v * M ≤ u * (G + 1 / 2) + 2 * S := by
    calc
      _ = u * (1 / (u * v) * k * M) := by rw [← hv2]; field_simp
      _ ≤ u * (G + k * ((1 / (u * v)) ^ 2 / 2 * l +
          2 * (1 / (u * v)) * (S / v))) := mul_le_mul_of_nonneg_left h hu.le
      _ = _ := by
        rw [← hu2, ← hv2]
        field_simp
        ring
  have hn := mul_nonneg hv.le hm
  have hsq := (sq_le_sq₀ hn (hn.trans hrate)).mpr hrate
  rw [mul_pow, hv2] at hsq
  rw [Real.sqrt_sq hk.le, one_div, ← div_eq_inv_mul]
  exact (le_div_iff₀' hk).mpr hsq

-- Theorem 1, non-convex convergence of signSGD.
-- [REPAIR] IMPLICIT_GUARD L1747-1755. K > 0 and ‖L‖₁ > 0 are required by the average and reciprocal step. K batches of K calls give exactly N = K².
def claim_1 : Prop :=
  ∀ (d K : ℕ) (f : Vec58 d → ℝ) (g : Vec58 d → Vec58 d)
    (P : Vec58 d → Measure (Vec58 d)) (L σ x₀ : Vec58 d) (m c : ℝ),
    (∀ x, m ≤ f x) → smooth58 f g L → oracle58 P g σ →
    0 < K → 0 < normOne58 L → |c| ≤ 1 →
    let δ := 1 / Real.sqrt (normOne58 L * K)
    let N := K ^ 2
    (expected58 K δ c P g K x₀ 0) ^ 2 ≤
      1 / Real.sqrt N * (Real.sqrt (normOne58 L) * (f x₀ - m + 1 / 2) +
        2 * normOne58 σ) ^ 2

theorem prove_claim_1 : claim_1 := by
  intro d K f g P L σ x₀ m c hl hf hP hK hL hc
  dsimp only
  rw [Nat.cast_pow]
  apply rate58 (by positivity) hL (positiveMean58 _ _ _ _ _ _ _ _ le_rfl)
  have h := telescope58 hK hl hf hP
    (δ := 1 / Real.sqrt (normOne58 L * K)) (by positivity) hc K x₀ 0
  simpa only [mul_zero, zero_add] using h

end Audit.A10716
