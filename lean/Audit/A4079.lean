import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4079

open scoped RealInnerProductSpace
open Finset

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open MeasureTheory
open scoped ENNReal

noncomputable def scFair : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

theorem scFairProb : IsProbabilityMeasure scFair := by
  constructor
  simp [scFair, ← one_add_one_eq_two]
  rw [← two_mul, one_add_one_eq_two, ENNReal.mul_inv_cancel (by norm_num) (by simp)]

theorem scFairMean (f : Bool → ℝ) :
    (∫ w, f w ∂scFair) = (f false + f true) / 2 := by
  unfold scFair
  rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp
  ring

abbrev scPast {Ω E : Type} [MeasurableSpace E] {τ : ℕ} (X : Fin τ → Ω → E)
    (i : Fin τ) : MeasurableSpace Ω :=
  ⨆ j : Fin τ, ⨆ (_ : j < i), MeasurableSpace.comap (X j) inferInstance

def scMeanAt {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (P : Measure Ω) (m : MeasurableSpace Ω) (X Y : Ω → E) : Prop :=
  Measurable[m] Y ∧ Integrable Y P ∧
    ∀ A : Set Ω, MeasurableSet[m] A → (∫ ω in A, X ω ∂P) = ∫ ω in A, Y ω ∂P

def claim_4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (τ : ℕ) (X : Fin τ → Ω → E) (σ : ℝ),
    0 ≤ σ → (∀ i, Measurable (X i) ∧ Integrable (X i) P ∧
                        Integrable (fun w => ‖X i w‖ ^ 2) P) →
    (∀ ξ : Fin τ → E, (∀ i, (∫ w, X i w ∂P) = ξ i ∧
      (∫ w, ‖X i w - ξ i‖ ^ 2 ∂P) ≤ σ ^ 2) →
      (∫ w, ‖∑ i, X i w‖ ^ 2 ∂P) ≤ ‖∑ i, ξ i‖ ^ 2 + (τ : ℝ) ^ 2 * σ ^ 2) ∧
    (∀ ξ : Fin τ → Ω → E, (∀ i, scMeanAt P (scPast X i) (X i) (ξ i) ∧
      Integrable (fun w => ‖X i w - ξ i w‖ ^ 2) P ∧
      (∫ w, ‖X i w - ξ i w‖ ^ 2 ∂P) ≤ σ ^ 2) →
      (∫ u, ‖∑ i, X i u‖ ^ 2 ∂P) ≤ 2 * (∫ w, ‖∑ i, ξ i w‖ ^ 2 ∂P) + 2 * τ * σ ^ 2)


theorem scCrossZero {Ω E : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A B : Ω → E} (hA : Measurable[m] A)
    (hB : Integrable B P) (hAB : Integrable (fun w => ⟪A w, B w⟫) P)
    (hZ : ∀ s, MeasurableSet[m] s → (∫ w in s, B w ∂P) = 0) :
    (∫ w, ⟪A w, B w⟫ ∂P) = 0 := by
  have hz : (fun _ : Ω => (0 : E)) =ᵐ[P] P[B | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hB
      (fun _ _ _ => (integrable_const _).restrict) ?_ stronglyMeasurable_const.aestronglyMeasurable
    intro s hs _
    simp [hZ s hs]
  let J : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hb := condExp_bilin_of_stronglyMeasurable_left J hA.stronglyMeasurable hAB hB
  change (∫ w, J (A w) (B w) ∂P) = 0
  rw [← integral_condExp hm, integral_congr_ae hb]
  have zero : (fun w => J (A w) (P[B | m] w)) =ᵐ[P] (fun _ => (0 : ℝ)) := by
    filter_upwards [hz] with w hw
    simp [← hw]
  rw [integral_congr_ae zero]
  simp

theorem scMD {Ω E : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {τ : ℕ} {X ξ : Fin τ → Ω → E} (hX : ∀ i, Measurable (X i) ∧ Integrable (X i) P)
    (hξ : ∀ i, scMeanAt P (scPast X i) (X i) (ξ i))
    (hD : ∀ i, MemLp (X i - ξ i) 2 P) :
    (∫ w, ‖∑ i, (X i w - ξ i w)‖ ^ 2 ∂P) = ∑ i, ∫ w, ‖X i w - ξ i w‖ ^ 2 ∂P := by
  let D := fun i => X i - ξ i
  have hab (i j : Fin τ) : Integrable (fun w => ⟪D i w, D j w⟫) P := by
    exact ((hD i).norm.integrable_mul (hD j).norm).mono'
      ((hD i).aestronglyMeasurable.inner (hD j).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => norm_inner_le_norm _ _)
  have hlt (i j : Fin τ) (h : i < j) : (∫ w, ⟪D i w, D j w⟫ ∂P) = 0 := by
    have hm : scPast X j ≤ mΩ :=
      iSup_le fun k => iSup_le fun _ => measurable_iff_comap_le.mp (hX k).1
    have hsub (k : Fin τ) (hk : k < j) :
        MeasurableSpace.comap (X k) inferInstance ≤ scPast X j :=
      le_iSup_of_le k (le_iSup_of_le hk le_rfl)
    have hs : scPast X i ≤ scPast X j :=
      iSup_le fun k => iSup_le fun hk => hsub k (lt_trans hk h)
    have hA : Measurable[scPast X j] (D i) :=
      (measurable_iff_comap_le.mpr (hsub i h)).sub ((hξ i).1.mono hs le_rfl)
    apply scCrossZero hm hA ((hD j).integrable (by norm_num)) (hab i j)
    intro s hs
    change (∫ w in s, X j w - ξ j w ∂P) = 0
    rw [integral_sub (hX j).2.restrict (hξ j).2.1.restrict, (hξ j).2.2 s hs, sub_self]
  have hoff (i j : Fin τ) (h : j ≠ i) : (∫ w, ⟪D i w, D j w⟫ ∂P) = 0 := by
    rcases lt_or_gt_of_ne h with hl | hl
    · simp_rw [real_inner_comm (D j _) (D i _)]
      exact hlt j i hl
    exact hlt i j hl
  change (∫ w, ‖∑ i, D i w‖ ^ 2 ∂P) = ∑ i, ∫ w, ‖D i w‖ ^ 2 ∂P
  simp only [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hab i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hab i j)]
  exact sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => hoff i j hj)

theorem prove_claim_4 : claim_4 := by
  intro Ω _ P _ E _ _ _ _ _ τ X σ _ hx
  have hX (i : Fin τ) : MemLp (X i) 2 P :=
    (memLp_two_iff_integrable_sq_norm (hx i).2.1.aestronglyMeasurable).2 (hx i).2.2
  have hsum : MemLp (fun w => ∑ i, X i w) 2 P := memLp_finsetSum _ (fun i _ => hX i)
  constructor
  · intro ξ hξ
    let D := fun (i : Fin τ) (w : Ω) => X i w - ξ i
    let a := ∑ i, ξ i
    let Z := fun w => ∑ i, D i w
    have hD (i : Fin τ) : MemLp (D i) 2 P := (hX i).sub (memLp_const _)
    have hz : MemLp Z 2 P := memLp_finsetSum _ (fun i _ => hD i)
    have izi : Integrable Z P := hz.integrable (by norm_num)
    have iz : (∫ w, Z w ∂P) = 0 := by
      unfold Z D
      rw [integral_finsetSum _ (fun i _ => (hD i).integrable (by norm_num))]
      apply sum_eq_zero
      intro i _
      rw [integral_sub (hx i).2.1 (integrable_const _), (hξ i).1]
      simp
    have hi : Integrable (fun w => ∑ i, ‖D i w‖ ^ 2) P :=
      integrable_finsetSum _ (fun i _ => (hD i).norm.integrable_sq)
    have hbound : (∫ w, ‖Z w‖ ^ 2 ∂P) ≤ (τ : ℝ) ^ 2 * σ ^ 2 := by
      apply (integral_mono hz.norm.integrable_sq (hi.const_mul (τ : ℝ)) ?_).trans
      · rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hD i).norm.integrable_sq)]
        apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => (hξ i).2))
          (Nat.cast_nonneg τ)).trans
        simp [pow_two, mul_assoc]
      · intro w
        apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ (fun i => D i w)) 2).trans
        simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖D i w‖))
    have he (w : Ω) : ‖∑ i, X i w‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a,Z w⟫ + ‖Z w‖ ^ 2 := by
      rw [← norm_add_sq_real]
      simp [Z,D,a,sum_sub_distrib]
    have hi' : Integrable (fun w => 2 * ⟪a,Z w⟫) P := (izi.const_inner a).const_mul _
    simp_rw [he]
    have i0 : Integrable (fun w => ‖a‖ ^ 2 + 2 * ⟪a,Z w⟫) P := (integrable_const _).add hi'
    rw [integral_add i0 hz.norm.integrable_sq,
      integral_add (integrable_const _) hi', integral_const_mul, integral_inner izi, iz]
    simpa [a] using add_le_add (le_refl (‖a‖^2)) hbound
  · intro ξ hξ
    let D := fun i => X i - ξ i
    have hD (i : Fin τ) : MemLp (D i) 2 P :=
      (memLp_two_iff_integrable_sq_norm
        ((hx i).2.1.sub (hξ i).1.2.1).aestronglyMeasurable).2 (hξ i).2.1
    have hL (i : Fin τ) : MemLp (ξ i) 2 P := by
      simpa [D] using (hX i).sub (hD i)
    have h1 := (memLp_finsetSum univ (fun i _ => hL i)).norm.integrable_sq
    have h2 := (memLp_finsetSum univ (fun i _ => hD i)).norm.integrable_sq
    have h3 : (∫ w, ‖∑ i, D i w‖ ^ 2 ∂P) ≤ (τ : ℝ) * σ ^ 2 := by
      apply le_trans (scMD (X := X) (ξ := ξ) (P := P)
        (fun i => ⟨(hx i).1,(hx i).2.1⟩) (fun i => (hξ i).1) hD).le
      apply (sum_le_sum (s := univ) (fun i _ => (hξ i).2.2)).trans
      simp
    apply (integral_mono hsum.norm.integrable_sq ((h1.const_mul 2).add (h2.const_mul 2)) ?_).trans
    · simp only [Pi.add_apply]
      rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul]
      linarith only [h3]
    · intro w
      change ‖∑ i, X i w‖ ^ 2 ≤ 2 * ‖∑ i, ξ i w‖ ^ 2 + 2 * ‖∑ i, D i w‖ ^ 2
      have he : ∑ i, X i w = (∑ i, ξ i w) + ∑ i, D i w := by
        simp [D,sum_sub_distrib]
      rw [he]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      nlinarith only [sq_nonneg (‖∑ i, ξ i w‖ - ‖∑ i, D i w‖)]

open ProbabilityTheory

theorem scIndOne {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T] (P : Measure Ω)
    [IsProbabilityMeasure P] (z : Fin 1 × Fin 1 → Ω → T) : iIndepFun z P := by
  rw [iIndepFun_iff]
  intro s f _
  rcases s.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · simp [he]
  · have h : s = {a} := by
      ext b
      rw [Subsingleton.elim b a]
      simp [ha]
    simp [h]

noncomputable def scAvg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (v : Fin N → E) : E := ((N : ℝ)⁻¹) • ∑ i, v i

theorem scAvgOne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin 1 → E) : scAvg v = v 0 := by simp [scAvg]

def scNoise {E Ω T : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω] [MeasurableSpace T]
    {N K : ℕ} (P : Measure Ω) (z : Fin N × Fin K → Ω → T)
    (f : Fin N → E → ℝ) (g : Fin N → E → E)
    (L : Fin N → E → T → ℝ) (U : Fin N → E → T → E) (σ : ℝ) : Prop :=
  iIndepFun z P ∧ (∀ j, Measurable (z j)) ∧
  (∀ i k k', P.map (z (i,k)) = P.map (z (i,k'))) ∧
  (∀ i x t, HasGradientAt (fun y => L i y t) (U i x t) x) ∧
  ∀ i k x, Integrable (fun w => L i x (z (i,k) w)) P ∧
    (∫ w, L i x (z (i,k) w) ∂P) = f i x ∧
    Integrable (fun w => U i x (z (i,k) w)) P ∧ (∫ w, U i x (z (i,k) w) ∂P) = g i x ∧
    Integrable (fun w => ‖U i x (z (i,k) w) - g i x‖ ^ 2) P ∧
    (∫ w, ‖U i x (z (i,k) w) - g i x‖ ^ 2 ∂P) ≤ σ ^ 2

def scPath {E Ω T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N K : ℕ}
    (X : Ω → E) (Y : Fin N → ℕ → Ω → E) (z : Fin N × Fin K → Ω → T)
    (U : Fin N → E → T → E) (b : Fin N → Ω → E) (η : ℝ) : Prop :=
  (∀ i w, Y i 0 w = X w) ∧ ∀ i (k : Fin K) w,
    Y i (k.val + 1) w = Y i k.val w - η • (U i (Y i k.val w) (z (i,k) w) + b i w)

def scConv {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (f : Fin N → E → ℝ) (g : Fin N → E → E) (μ : ℝ) : Prop :=
  ∀ i x y, f i x + ⟪g i x, y - x⟫ + μ / 2 * ‖x - y‖ ^ 2 ≤ f i y

def scSmooth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : ℕ} (f : Fin N → E → ℝ) (g : Fin N → E → E) (β : ℝ) : Prop :=
  (∀ i x, HasGradientAt (f i) (g i x) x) ∧ ∀ i x y, ‖g i x - g i y‖ ≤ β * ‖x - y‖

def scBGD {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (f : Fin N → E → ℝ) (g : Fin N → E → E) (a : E) (G B β : ℝ) : Prop :=
  (∀ x, scAvg (fun i => ‖g i x‖ ^ 2) ≤ G ^ 2 + B ^ 2 * ‖scAvg (fun i => g i x)‖ ^ 2) ∨
  (∀ x, scAvg (fun i => ‖g i x‖ ^ 2) ≤ G ^ 2 +
    2 * β * B ^ 2 * (scAvg (fun i => f i x) - scAvg (fun i => f i a)))

def claim_8 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (N K : ℕ), 0 < N → 0 < K →
  ∀ (f : Fin N → E → ℝ) (g : Fin N → E → E) (L : Fin N → E → T → ℝ)
    (U : Fin N → E → T → E) (z : Fin N × Fin K → Ω → T)
    (X : Ω → E) (Y : Fin N → ℕ → Ω → E) (a : E) (G B β μ σ l p : ℝ),
    0 ≤ G → 1 ≤ B → 0 < β → 0 ≤ μ → 0 ≤ σ → 0 < p → 0 < l →
    l ≤ 1 / ((1 + B ^ 2) * 8 * β * K * p) →
    scSmooth f g β → scConv f g μ → scBGD f g a G B β →
    (∀ x, scAvg (fun i => f i a) ≤ scAvg (fun i => f i x)) →
    scNoise P z f g L U σ → (∀ i, Measurable (Function.uncurry (U i))) → Measurable X → IndepFun X (fun w j => z j w) P →
    scPath X Y z U (fun _ _ => 0) l →
    (∀ i (k : Fin K), Measurable (Y i (k.val+1)) ∧
        Integrable (fun w => ‖Y i (k.val+1) w - X w‖ ^ 2) P) →
    Integrable (fun w => scAvg (fun i => f i (X w))) P →
    let t := (K : ℝ) * p * l
    let drift := scAvg (fun k : Fin K => scAvg (fun i =>
      ∫ w, ‖Y i (k.val+1) w - X w‖ ^ 2 ∂P))
    3 * β * t * drift ≤ (2 * t / 3) * (∫ w, scAvg (fun i => f i (X w)) ∂P) -
      scAvg (fun i => f i a) + t ^ 2 * σ ^ 2 / (2 * K * p ^ 2) + 18 * β * t ^ 3 * G ^ 2

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have : IsProbabilityMeasure scFair := scFairProb
  have mass : scFair.real {false, true} = 1 := by
    rw [show ({false, true} : Set Bool) = Set.univ by ext b; cases b <;> simp]
    exact probReal_univ
  have hn : scNoise (E := ℝ) (N := 1) (K := 1) scFair (fun _ _ => false)
      (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 1) (fun _ _ _ => 0) 0 := by
    refine ⟨scIndOne _ _, fun _ => measurable_const, fun _ _ _ => rfl,
      fun _ x _ => hasGradientAt_const x 1, ?_⟩
    intro i k x
    simp [mass]
  have bad := h ℝ Bool Bool scFair 1 1 (by decide) (by decide)
    (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ => false)
    (fun _ => 0) (fun _ _ _ => 0) 0 1 1 1 0 0 (1/32) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨fun _ x => hasGradientAt_const x 1, by intros; simp⟩
    (by intro i x y; simp)
    (Or.inl (by intro x; simp [scAvgOne]))
    (fun _ => le_rfl) hn (fun _ => measurable_const) measurable_const (indepFun_const_left _ _)
    (by simp [scPath]) (fun _ _ => ⟨measurable_const, Integrable.of_finite⟩)
    Integrable.of_finite
  norm_num [scAvgOne, mass] at bad

def claim_7 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (N K : ℕ), 0 < N → 0 < K →
  ∀ (f : Fin N → E → ℝ) (g : Fin N → E → E) (L : Fin N → E → T → ℝ)
    (U : Fin N → E → T → E) (z : Fin N × Fin K → Ω → T)
    (X : Ω → E) (Y : Fin N → ℕ → Ω → E) (a : E) (G B β μ σ l p : ℝ),
    0 ≤ G → 1 ≤ B → 0 < β → 0 ≤ μ → 0 ≤ σ → 0 < p → 0 < l →
    l ≤ 1 / ((1 + B ^ 2) * 8 * β * K * p) →
    scSmooth f g β → scConv f g μ → scBGD f g a G B β →
    (∀ x, scAvg (fun i => f i a) ≤ scAvg (fun i => f i x)) →
    scNoise P z f g L U σ → (∀ i, Measurable (Function.uncurry (U i))) → Measurable X → IndepFun X (fun w j => z j w) P →
    scPath X Y z U (fun _ _ => 0) l →
    (∀ i (k : Fin K), Measurable (Y i (k.val+1)) ∧
        Integrable (fun w => ‖Y i (k.val+1) w - X w‖ ^ 2) P) →
    Integrable (fun w => scAvg (fun i => f i (X w))) P →
    ∀ (S : ℕ) (I : Ω → Finset (Fin N)), 0 < S → S ≤ N →
    Measurable I → (∀ w, (I w).card = S) →
    (∀ J : Finset (Fin N), J.card = S → P.real {w | I w = J} = 1 / (N.choose S : ℝ)) →
    IndepFun I (fun w => (X w, fun j => z j w)) P →
    let X' := fun w => X w + (p / S) • (∑ i ∈ I w, (Y i K w - X w))
    Integrable (fun w => ‖X w - a‖ ^ 2) P → Integrable (fun w => ‖X' w - a‖ ^ 2) P →
    let t := (K : ℝ) * p * l
    let drift := scAvg (fun k : Fin K => scAvg (fun i =>
      ∫ w, ‖Y i (k.val+1) w - X w‖ ^ 2 ∂P))
    (∫ v, ‖X' v - a‖ ^ 2 ∂P) ≤
      (1 - μ * t / 2) * (∫ v, ‖X v - a‖ ^ 2 ∂P) + t ^ 2 * σ ^ 2 / (K * S) +
      (1 - (S : ℝ) / N) * (4 * t ^ 2 / S) * G ^ 2 -
      t * ((∫ v, scAvg (fun i => f i (X v)) ∂P) - scAvg (fun i => f i a)) +
      3 * β * t * drift

end Audit.A4079
