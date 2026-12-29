import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10807

open MeasureTheory ProbabilityTheory

noncomputable def slMul {n p : ℕ} (X : Fin n → Fin p → ℝ) (b : Fin p → ℝ) (i : Fin n) :=
  ∑ j, X i j * b j

noncomputable def slMS {n : ℕ} (v : Fin n → ℝ) := (∑ i, v i ^ 2) / (n : ℝ)

noncomputable def slEucl {p : ℕ} (d : Fin p → ℝ) := Real.sqrt (∑ j, d j ^ 2)

noncomputable def slPred {n p : ℕ} (X : Fin n → Fin p → ℝ) (d : Fin p → ℝ) :=
  Real.sqrt (slMS (slMul X d))

noncomputable def slOne {p : ℕ} (T : Finset (Fin p)) (d : Fin p → ℝ) :=
  ∑ j ∈ T, |d j|

noncomputable def slResponse {n p : ℕ} (X : Fin n → Fin p → ℝ) (b : Fin p → ℝ)
    (σ : ℝ) (e : Fin n → ℝ) (i : Fin n) := slMul X b i + σ * e i

noncomputable def slObj {n p : ℕ} (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (b : Fin p → ℝ) :=
  Real.sqrt (slMS (y - slMul X b)) + lam / n * slOne Finset.univ b

def slCone {p : ℕ} (T : Finset (Fin p)) (c : ℝ) (d : Fin p → ℝ) : Prop :=
  d ≠ 0 ∧ slOne Tᶜ d ≤ (c+1)/(c-1) * slOne T d

def slRE {n p : ℕ} (X : Fin n → Fin p → ℝ) (T : Finset (Fin p)) (c k kt : ℝ) : Prop :=
  IsLeast {a : ℝ | ∃ d, slCone T c d ∧
    a = Real.sqrt T.card * slPred X d / slOne T d} k ∧
  IsLeast {a : ℝ | ∃ d, slCone T c d ∧ a = slPred X d / slEucl d} kt

-- For c>1, bounding the maximum absolute score is the same as bounding every coordinate.
def slRegular {n p : ℕ} (X : Fin n → Fin p → ℝ) (c lam : ℝ) (e : Fin n → ℝ) : Prop :=
  0 < slMS e ∧ ∀ j, c * (n * |((∑ i, X i j * e i) / (n : ℝ)) / Real.sqrt (slMS e)|) ≤ lam

noncomputable def slRate (n s : ℕ) (c k ρ σ u lam : ℝ) :=
  (2 * (1 + 1/c) / (k * (1-ρ^2))) * σ * u * (lam * Real.sqrt s / n)

-- Identical draws from the product law μ^n, with the common noise law the image of μ under ξ.
noncomputable def slNoise {E : Type} {n : ℕ} (ξ : E → ℝ) (w : Fin n → E) (i : Fin n) := ξ (w i)

noncomputable def slCoin : Measure Bool :=
  bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩

noncomputable def slSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def slX (i j : Fin 25) : ℝ := if i = j then 5 else 0

noncomputable def slTruth (i : Fin 25) : ℝ := if i = 0 then 1 else 0

noncomputable def slL : ℝ := 19681 / 96481
noncomputable def slU : ℝ := 19280 / 96481

noncomputable def slFit (w : Fin 25 → Bool) (i : Fin 25) : ℝ :=
  if w 0 then (if i = 0 then 2 - slL / slU else 0)
  else (if i = 0 then 0 else slSign (w i))

noncomputable def slDual (w : Fin 25 → Bool) (i : Fin 25) : ℝ :=
  if w 0 then (if i = 0 then slL else slU * slSign (w i))
  else (if i = 0 then 0 else slL * slSign (w i))


lemma slCoinProb : IsProbabilityMeasure slCoin := by
  unfold slCoin
  infer_instance

lemma slCoinTrue : slCoin.real {true} = 1/2 := by
  unfold slCoin
  exact bernoulliMeasure_real_apply_of_mem_of_notMem _
    (measurableSet_singleton _) (by simp) (by simp)

lemma slCoinFalse : slCoin.real {false} = 1/2 := by
  unfold slCoin
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
    (by simp) (by simp)]
  norm_num

lemma slSignSq (b : Bool) : slSign b ^ 2 = 1 := by
  cases b <;> norm_num [slSign]

lemma slSignAbs (b : Bool) : |slSign b| = 1 := by
  cases b <;> norm_num [slSign]

lemma slMoments : (∫ b, slSign b ∂slCoin) = 0 ∧ (∫ b, slSign b ^ 2 ∂slCoin) = 1 := by
  let _ := slCoinProb
  constructor <;> rw [integral_fintype Integrable.of_finite, Fintype.sum_bool,
    slCoinTrue, slCoinFalse] <;> norm_num [slSign]

lemma slHalf : (Measure.pi (fun _ : Fin 25 => slCoin)).real
    {w : Fin 25 → Bool | w 0 = true} = 1/2 := by
  let _ := slCoinProb
  have h := (measurePreserving_eval (fun _ : Fin 25 => slCoin) 0).map_eq
  rw [← slCoinTrue]
  conv_rhs => rw [← h, map_measureReal_apply (measurable_pi_apply _) (measurableSet_singleton _)]
  rfl

lemma slMulX (d : Fin 25 → ℝ) (i : Fin 25) : slMul slX d i = 5 * d i := by
  simp [slMul, slX, ite_mul]

lemma slNormalize (j : Fin 25) : slMS (fun i => slX i j) = 1 := by
  norm_num [slMS, slX, ite_pow]

lemma slNoiseMS (w : Fin 25 → Bool) : slMS (slNoise slSign w) = 1 := by
  norm_num [slMS, slNoise, slSignSq]

-- All coordinates have the same absolute scaled score, hence every quantile is 5.
lemma slScoreFive (w : Fin 25 → Bool) (j : Fin 25) :
    25 * |((∑ i, slX i j * slNoise slSign w i) / 25) /
      Real.sqrt (slMS (slNoise slSign w))| = 5 := by
  rw [slNoiseMS]
  norm_num [slX, ite_mul, abs_div, abs_mul, slNoise, slSignAbs]

lemma slRegAll (w : Fin 25 → Bool) : slRegular slX (5*slL) (25*slL) (slNoise slSign w) := by
  unfold slRegular
  refine ⟨by rw [slNoiseMS]; norm_num, fun j => ?_⟩
  simp only [Nat.cast_ofNat, slScoreFive]
  exact le_of_eq (by ring)

lemma slPredX (d : Fin 25 → ℝ) : slPred slX d = slEucl d := by
  unfold slPred slMS slEucl
  simp only [slMulX, mul_pow, ← Finset.mul_sum]
  norm_num

lemma slSupport (j : Fin 25) : j ∈ ({0} : Finset (Fin 25)) ↔ slTruth j ≠ 0 := by
  by_cases h : j = 0 <;> simp [slTruth, h]

lemma slTruthEucl : slEucl slTruth = 1 := by
  norm_num [slEucl, slTruth, ite_pow]

lemma slTruthCone : slCone {0} (5 * slL) slTruth := by
  constructor
  · intro h
    have z := congrFun h 0
    norm_num [slTruth] at z
  · have zero : slOne ({0} : Finset (Fin 25))ᶜ slTruth = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ≠ 0 := by simpa using hi
      simp [slTruth, hi']
    rw [zero]
    norm_num [slOne, slTruth, slL]

lemma slHeadPos (d : Fin 25 → ℝ) (hd : slCone {0} (5 * slL) d) : 0 < |d 0| := by
  apply abs_pos.mpr
  intro hz
  have h := hd.2
  rw [show slOne {0} d = 0 by simp [slOne, hz], mul_zero] at h
  apply hd.1
  funext i
  change d i = 0
  by_cases hi : i = 0
  · exact hi ▸ hz
  · have m : i ∈ ({0} : Finset (Fin 25))ᶜ := by simp [hi]
    exact abs_nonpos_iff.mp ((Finset.single_le_sum (f := fun j => |d j|)
      (fun j _ => abs_nonneg _) m).trans h)

lemma slHeadLe (d : Fin 25 → ℝ) : |d 0| ≤ slEucl d := by
  exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => d j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ 0))

lemma slRestricted : slRE slX {0} (5*slL) 1 1 := by
  constructor
  · constructor
    · refine ⟨slTruth, slTruthCone, ?_⟩
      rw [slPredX, slTruthEucl]
      norm_num [slOne, slTruth]
    · rintro a ⟨d, hd, rfl⟩
      rw [slPredX]
      simp only [Finset.card_singleton, Nat.cast_one, Real.sqrt_one, one_mul, slOne,
        Finset.sum_singleton]
      exact (le_div_iff₀ (slHeadPos d hd)).mpr (by simpa using slHeadLe d)
  · constructor
    · refine ⟨slTruth, slTruthCone, ?_⟩
      rw [slPredX, slTruthEucl, div_one]
    · rintro a ⟨d, hd, rfl⟩
      have h : 0 < slEucl d := lt_of_lt_of_le (slHeadPos d hd) (slHeadLe d)
      rw [slPredX, div_self h.ne']

noncomputable def slZ (w : Fin 25 → Bool) (i : Fin 25) := slTruth i + slSign (w i)

-- The estimator only needs the response: its first coordinate is either 0 or 10.
lemma slFromData : ∃ estimate : (Fin 25 → ℝ) → Fin 25 → ℝ,
    ∀ w, slFit w = estimate (slResponse slX slTruth 5 (slNoise slSign w)) := by
  classical
  refine ⟨fun y i => if y 0 = 0 then y i / 5 else
    (if i = 0 then 2 - slL / slU else 0), ?_⟩
  intro w
  funext i
  by_cases hi : i = 0
  · subst i
    cases hw : w 0 <;> norm_num [slFit, slResponse, slMulX, slTruth, slNoise, hw, slSign]
  · cases hw : w 0 <;> cases hwi : w i <;>
      norm_num [slFit, slResponse, slMulX, slTruth, slNoise, hw, hi, hwi, slSign]

lemma slObjX (w : Fin 25 → Bool) (a : Fin 25 → ℝ) :
    slObj slX (slResponse slX slTruth 5 (slNoise slSign w)) (25*slL) a =
      slEucl (slZ w - a) + slL * slOne Finset.univ a := by
  have h : slResponse slX slTruth 5 (slNoise slSign w) - slMul slX a =
      slMul slX (slZ w - a) := by
    funext i
    simp only [Pi.sub_apply, slResponse, slMulX, slZ, slNoise]
    ring
  unfold slObj
  rw [h, ← slPredX]
  norm_num [slPred, slL]

lemma slSquareDual (w : Fin 25 → Bool) : (∑ i, slDual w i ^ 2) ≤ 1 := by
  rw [Fin.sum_univ_succ]
  cases h : w 0 <;> norm_num [slDual, h, mul_pow, slSignSq, slL, slU]

lemma slMaxDual (w : Fin 25 → Bool) (i : Fin 25) : |slDual w i| ≤ slL := by
  by_cases hi : i = 0
  · subst i
    cases h : w 0 <;> norm_num [slDual, h, slL]
  · cases h : w 0 <;> norm_num [slDual, h, hi, abs_mul, slSignAbs, slL, slU]

-- A lower bound valid for every competitor, including interpolating fits.
lemma slDualBound (w : Fin 25 → Bool) (a : Fin 25 → ℝ) :
    (∑ i, slDual w i * slZ w i) ≤
      slEucl (slDual w) * slEucl (slZ w - a) + slL * slOne Finset.univ a := by
  have hres := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (slDual w) (slZ w - a)
  have hl1 : (∑ i, slDual w i * a i) ≤ slL * slOne Finset.univ a := by
    unfold slOne
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (slMaxDual w i) (abs_nonneg _)
  refine le_trans (le_of_eq ?_) (add_le_add hres hl1)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.sub_apply]
  ring

lemma slSignMul (b : Bool) : slSign b * slSign b = 1 := by
  rw [← sq, slSignSq]

lemma slAttain (w : Fin 25 → Bool) :
    slEucl (slZ w - slFit w) + slL * slOne Finset.univ (slFit w) =
      ∑ i, slDual w i * slZ w i := by
  unfold slEucl slOne
  simp only [Fin.sum_univ_succ (n := 24)]
  have mulSign (a : ℝ) (b : Bool) : a * slSign b * slSign b = a := by
    rw [mul_assoc, slSignMul, mul_one]
  cases hw : w 0
  · have neg : slSign false = -1 := rfl
    simp [slZ, slTruth, slFit, slDual, hw, neg, slSignAbs, mulSign]
    exact mul_comm _ _
  · have pos : slSign true = 1 := rfl
    have sqrtId : Real.sqrt ((slL / slU)^2 + 24) = 1/slU := by
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num [slL, slU]) (by norm_num [slU])).mpr
      norm_num [slL, slU]
    have cancel : (1:ℝ) + 1 - (2 - slL / slU) = slL / slU := by ring
    simp [slZ, slTruth, slFit, slDual, hw, pos, slSignSq, mulSign, cancel]
    rw [sqrtId]
    norm_num [slL, slU]

lemma slOptimal (w : Fin 25 → Bool) (a : Fin 25 → ℝ) :
    slObj slX (slResponse slX slTruth 5 (slNoise slSign w)) (25*slL) (slFit w) ≤
      slObj slX (slResponse slX slTruth 5 (slNoise slSign w)) (25*slL) a := by
  rw [slObjX, slObjX, slAttain]
  apply (slDualBound w a).trans
  have h := Real.sqrt_le_sqrt (slSquareDual w)
  rw [Real.sqrt_one] at h
  exact add_le_add (mul_le_of_le_one_left (Real.sqrt_nonneg _) h) le_rfl

-- On the failing branch, strict dual feasibility forces every optimum to interpolate.
lemma slUnique (w : Fin 25 → Bool) (hw : w 0 = false) (a : Fin 25 → ℝ)
    (ha : slObj slX (slResponse slX slTruth 5 (slNoise slSign w)) (25*slL) a ≤
      slObj slX (slResponse slX slTruth 5 (slNoise slSign w)) (25*slL) (slFit w)) :
    a = slFit w := by
  rw [slObjX, slObjX, slAttain] at ha
  have hlt : slEucl (slDual w) < 1 := by
    have h : (∑ i, slDual w i ^ 2) < 1 := by
      rw [Fin.sum_univ_succ]
      norm_num [slDual, hw, mul_pow, slSignSq, slL]
    have q := (Real.sqrt_lt_sqrt_iff_of_pos (by norm_num : (0:ℝ) < 1)).mpr h
    rw [Real.sqrt_one] at q
    exact q
  have hres := le_of_add_le_add_right (ha.trans (slDualBound w a))
  have hz : slEucl (slZ w - a) ≤ 0 := by
    apply le_of_not_gt
    intro hp
    exact (mul_lt_of_lt_one_left hp hlt).not_ge hres
  have hzfit : slZ w = slFit w := by
    funext i
    by_cases hi : i = 0 <;> simp [slZ, slTruth, slFit, hi, hw, slSign]
  rw [← hzfit]
  funext i
  have hi : |(slZ w - a) i| ≤ slEucl (slZ w - a) :=
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => (slZ w - a) j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp (hi.trans hz))).symm

lemma slError (w : Fin 25 → Bool) :
    slPred slX (slFit w - slTruth) = if w 0 then 401 / 19280 else 5 := by
  rw [slPredX]
  unfold slEucl
  rw [Fin.sum_univ_succ]
  cases hw : w 0
  · have root : Real.sqrt 25 = 5 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num [slFit, slTruth, hw, slSignSq, root]
  · simp [slFit, slTruth, hw, Real.sqrt_sq_eq_abs]
    norm_num [slL, slU]

-- Substitute the same fit into Step 2. The score norm is 5/25 by slScoreFive.
-- The first inequality is L969. The strict inequality reverses L977.
lemma slStepGap (w : Fin 25 → Bool) (hw : w 0 = false) :
    let y := slResponse slX slTruth 5 (slNoise slSign w)
    let d := slFit w - slTruth
    let D := slPred slX d
    let q := Real.sqrt (slMS (y - slMul slX (slFit w)))
    let q₀ := Real.sqrt (slMS (y - slMul slX slTruth))
    let cross := 2 * q₀ * (5 / 25) * slOne Finset.univ d
    let r := slL * D
    let off := slL * slOne {0}ᶜ d
    D ^ 2 ≤ cross + (q + q₀) * (r - off) ∧
      cross + 2 * q₀ * r + r ^ 2 - 2 * q₀ * off < D ^ 2 := by
  have hd : slFit w - slTruth = slNoise slSign w := by
    funext i
    by_cases hi : i = 0 <;> simp [slFit, slTruth, slNoise, hi, hw, slSign]
  have hy : slResponse slX slTruth 5 (slNoise slSign w) = slMul slX (slFit w) := by
    rw [← hd]
    funext i
    simp only [slResponse, Pi.sub_apply, slMulX]
    ring
  have hsub : slMul slX (slFit w) - slMul slX slTruth = slMul slX (slFit w - slTruth) := by
    funext i
    simp only [Pi.sub_apply, slMulX, mul_sub]
  have hD : slPred slX (slFit w - slTruth) = 5 := by simp [slError, hw]
  have hfull : slOne Finset.univ (slFit w - slTruth) = 25 := by
    rw [hd]; norm_num [slOne, slNoise, slSignAbs]
  have hoff : slOne ({0} : Finset (Fin 25))ᶜ (slFit w - slTruth) = 24 := by
    rw [hd]; norm_num [slOne, slNoise, slSignAbs, Finset.card_compl]
  have hzero : slMS (0 : Fin 25 → ℝ) = 0 := by norm_num [slMS]
  dsimp only
  rw [hy, sub_self, hzero, Real.sqrt_zero, hsub, ← slPred, hD, hfull, hoff]
  norm_num [slL]

lemma slPrintedRate : slRate 25 1 (5*slL) 1 (1/4) 5 1 (25*slL) = 2078784 / 482405 := by
  norm_num [slRate, slL]

lemma slPointFailure (w : Fin 25 → Bool) (hw : w 0 = false) (a : Fin 25 → ℝ)
    (ha : ∀ b, slObj slX (slResponse slX slTruth 5 (slNoise slSign w)) (25*slL) a ≤
      slObj slX (slResponse slX slTruth 5 (slNoise slSign w)) (25*slL) b) :
    slRegular slX (5*slL) (25*slL) (slNoise slSign w) ∧
    slRate 25 1 (5*slL) 1 (1/4) 5 (Real.sqrt (slMS (slNoise slSign w))) (25*slL) <
      slPred slX (a - slTruth) := by
  refine ⟨slRegAll w, ?_⟩
  rw [slUnique w hw a (ha _), slNoiseMS, Real.sqrt_one, slPrintedRate, slError, hw]
  norm_num

lemma slGoodMass : (Measure.pi (fun _ : Fin 25 => slCoin)).real
    {w | 1 * slEucl (slFit w - slTruth) ≤ slPred slX (slFit w - slTruth) ∧
      slPred slX (slFit w - slTruth) ≤ slRate 25 1 (5*slL) 1 (1/4) 5 1 (25*slL)} = 1/2 := by
  rw [← slHalf]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, one_mul, ← slPredX, le_refl, true_and]
  cases hw : w 0
  · have h := (slPointFailure w hw (slFit w) (slOptimal w)).2
    rw [slNoiseMS, Real.sqrt_one] at h
    simpa using h
  · rw [slError, hw, slPrintedRate]
    norm_num


-- Theorem 1, arXiv:1009.5689v5. The fixed support size is T.card.
-- [REPAIR] IMPLICIT_GUARD L375, L683-689. Require nonempty support since otherwise the cone contains no nonzero vector and the printed minima are undefined.
-- [REPAIR] IMPLICIT_GUARD L364. Require both moments to be integrable since finite expectations are intended and a default integral could disguise divergence.
-- [REPAIR] IMPLICIT_GUARD L425-431, L950-955. Take a positive penalty as in the derivation which cancels λ/n to obtain the cone condition.
-- [REPAIR] IMPLICIT_GUARD L688, L739. Take κ positive since it is a minimum of nonnegative ratios and the rate divides by it.
-- [REPAIR] IMPLICIT_GUARD L484. Count score domination only for positive empirical second moment since the displayed score divides by its square root.
-- [REPAIR] IMPLICIT_GUARD L425, L741-744. Express the fit as a function of observations and require measurability for the probability assertion so its error defines an event.
-- [REPAIR] IMPLICIT_GUARD L741-742. Use 0 < α < 1 and 0 ≤ γ ≤ 1 since these are failure probabilities. The witness uses 1/10 for each.
-- [REPAIR] IMPLICIT_GUARD L742-744. Use nonnegative ω since it bounds the root mean square via the threshold ω².
def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Fin n → Fin p → ℝ) (b : Fin p → ℝ) (T : Finset (Fin p))
    (σ c lam ρ k kt : ℝ) (E : Type) [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (ξ : E → ℝ) (fit : (Fin n → E) → Fin p → ℝ),
    (∀ j, j ∈ T ↔ b j ≠ 0) → 0 < T.card → T.card < n →
    (∀ j, slMS (fun i => X i j) = 1) → 0 < σ →
    Measurable ξ → Integrable ξ μ → Integrable (fun z => ξ z ^ 2) μ →
    (∫ z, ξ z ∂μ) = 0 → (∫ z, ξ z ^ 2 ∂μ) = 1 →
    1 < c → 0 < lam → ρ < 1 → slRE X T c k kt → 0 < k →
    lam * Real.sqrt T.card ≤ n * k * ρ →
    (∃ estimate : (Fin n → ℝ) → Fin p → ℝ,
      ∀ w, fit w = estimate (slResponse X b σ (slNoise ξ w))) →
    (∀ w a, slObj X (slResponse X b σ (slNoise ξ w)) lam (fit w) ≤
      slObj X (slResponse X b σ (slNoise ξ w)) lam a) →
    let P := Measure.pi (fun _ : Fin n => μ)
    (∀ w, slRegular X c lam (slNoise ξ w) →
      slPred X (fit w - b) ≤ slRate n T.card c k ρ σ (Real.sqrt (slMS (slNoise ξ w))) lam) ∧
    (Measurable fit → ∀ α γ ω : ℝ, 0 < α → α < 1 → 0 ≤ γ → γ ≤ 1 → 0 ≤ ω →
      1-α ≤ P.real {w | slRegular X c lam (slNoise ξ w)} →
      1-γ ≤ P.real {w | slMS (slNoise ξ w) ≤ ω ^ 2} →
      1-α-γ ≤ P.real {w | kt * slEucl (fit w - b) ≤ slPred X (fit w - b) ∧
        slPred X (fit w - b) ≤ slRate n T.card c k ρ σ ω lam})

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let _ := slCoinProb
  have both := h 25 25 slX slTruth {0} 5 (5*slL) (25*slL) (1/4) 1 1 Bool slCoin
    slSign slFit slSupport (by simp) (by simp) slNormalize (by norm_num)
    (measurable_of_finite _) Integrable.of_finite Integrable.of_finite
    slMoments.1 slMoments.2 (by norm_num [slL]) (by norm_num [slL]) (by norm_num)
    slRestricted (by norm_num) (by norm_num [slL]) slFromData slOptimal
  have score : {w : Fin 25 → Bool | slRegular slX (5*slL) (25*slL) (slNoise slSign w)}
      = Set.univ := Set.eq_univ_of_forall slRegAll
  have energy : {w : Fin 25 → Bool | slMS (slNoise slSign w) ≤ (1:ℝ)^2}
      = Set.univ := Set.eq_univ_of_forall fun w => by simp [slNoiseMS]
  have prob := both.2 (measurable_of_finite _) (1/10) (1/10) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [score, probReal_univ]; norm_num)
    (by rw [energy, probReal_univ]; norm_num)
  rw [Finset.card_singleton, slGoodMass] at prob
  norm_num at prob

end Audit.A10807
