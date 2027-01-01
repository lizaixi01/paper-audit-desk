import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11478

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Matrix.Norms.L2Operator Topology

noncomputable def bCov {Ω : Type} {n : ℕ} {ι : Type} (X : Fin n → Ω → ι → ℝ) (w : Ω) :
    Matrix (ι) (ι) ℝ := Matrix.of fun j l =>
  (n:ℝ)⁻¹ * (∑ i, X i w j * X i w l) -
    ((n:ℝ)⁻¹ * ∑ i, X i w j) * ((n:ℝ)⁻¹ * ∑ i, X i w l)

def bLaw {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {ι : Type} (P : Measure Ω)
    (X : Fin n → Ω → ι → ℝ) (S : Matrix (ι) (ι) ℝ) (M : ℝ) : Prop :=
  iIndepFun X P ∧
  (∀ j, ∃ v : ℝ≥0, (v : ℝ) = S j j ∧ (v : ℝ) ≤ M ∧
    ∀ i, HasLaw (fun w => X i w j) (gaussianReal 0 v) P) ∧
  ∀ j l, ∀ a : ℝ, (a = 1 ∨ a = -1) → ∃ v : ℝ≥0,
    (v : ℝ) = S j j + S l l + 2*a*S j l ∧ (v : ℝ) ≤ 4*M ∧
    ∀ i, HasLaw (fun w => X i w j + a * X i w l) (gaussianReal 0 v) P


noncomputable def sObs {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (S : Matrix ι ι ℝ) :
    Measure (Fin n → EuclideanSpace ℝ ι) :=
  Measure.pi fun _ : Fin n => multivariateGaussian 0 S

noncomputable def sData {ι : Type} [Fintype ι] {n : ℕ}
    (i : Fin n) (x : Fin n → EuclideanSpace ℝ ι) (j : ι) : ℝ := x i j

noncomputable def sCut {ι : Type} (t : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if t ≤ |A i j| then A i j else 0

def sLow {ι : Type} [Fintype ι] (S : Matrix ι ι ℝ) (a : ℝ) : Prop :=
  ∀ x : ι → ℝ, a * (∑ i, x i ^ 2) ≤ dotProduct x (S.mulVec x)

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma bSquareExact (v : ℝ≥0) (s : ℝ) (hd : 0 < 1 - 2*(s*v)) :
    (∫ x, Real.exp (s * (x ^ 2 - v)) ∂gaussianReal 0 v) =
      Real.exp (-(s*v)) * Real.sqrt ((1 - 2*(s*v))⁻¹) := by
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 < (v : ℝ) := by positivity
  let d := 1 - 2*(s*v)
  let c := 2*Real.pi*v
  have hc : 0 < c := by unfold c; positivity
  have hd' : 0 < d := hd
  calc
    _ = ∫ x, gaussianPDFReal 0 v x * Real.exp (s * (x ^ 2 - v)) := by
      simp_rw [integral_gaussianReal_eq_integral_smul hv, smul_eq_mul]
    _ = Real.exp (-(s*v)) * ((Real.sqrt c)⁻¹ *
        ∫ x : ℝ, Real.exp (-(d/(2*v)) * x^2)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have he : -x^2 / (2*v) + s*(x^2 - v) = -(s*v) + -(d/(2*v)) * x^2 := by
        unfold d
        field_simp
        ring
      change (Real.sqrt c)⁻¹ * Real.exp (-(x-0)^2 / (2*v)) * Real.exp (s*(x^2-v)) =
        Real.exp (-(s*v)) * ((Real.sqrt c)⁻¹ * Real.exp (-(d/(2*v)) * x^2))
      rw [sub_zero, mul_assoc, ← Real.exp_add, he, Real.exp_add]
      exact mul_left_comm _ _ _
    _ = _ := by
      have he : c⁻¹ * (Real.pi / (d / (2*v))) = d⁻¹ := by
        unfold c
        field_simp
      rw [integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), he]

private lemma bSquareLog {a : ℝ} (h : 1/2 ≤ 1 - 2*a) :
    Real.exp (-a) * Real.sqrt ((1 - 2*a)⁻¹) ≤ Real.exp (4*a^2) := by
  have hd : 0 < 1 - 2*a := by linarith
  have hi := inv_pos.mpr hd
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_sqrt hi.le]
  calc
    _ ≤ ((1 - 2*a)⁻¹ - 1) / 2 - a := by linarith [Real.log_le_sub_one_of_pos hi]
    _ = 2*a^2 / (1 - 2*a) := by field_simp; ring
    _ ≤ _ := by
      apply (div_le_iff₀ hd).mpr
      linarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

lemma bSquare {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {v : ℝ≥0} {M s : ℝ} (hy : HasLaw Y (gaussianReal 0 v) P)
    (_hM : 0 < M) (hv : (v : ℝ) ≤ 4*M) (hs : |s| * (16*M) ≤ 1) :
    Integrable (fun w => Real.exp (s * (Y w ^ 2 - v))) P ∧
    mgf (fun w => Y w ^ 2 - v) P s ≤ Real.exp (64*M^2*s^2) := by
  have h1 : s * (v:ℝ) ≤ |s| * (4*M) :=
    mul_le_mul (le_abs_self s) hv v.property (abs_nonneg s)
  have hd : 1/2 ≤ 1 - 2*(s*v) := by linarith only [h1, hs]
  have hp : 0 < 1 - 2*(s*v) := by linarith
  have he : mgf (fun w => Y w ^ 2 - v) P s =
      Real.exp (-(s*v)) * Real.sqrt ((1 - 2*(s*v))⁻¹) :=
    (hy.integral_comp (f := fun x => Real.exp (s * (x ^ 2 - v))) (by fun_prop)).trans
      (bSquareExact v s hp)
  refine ⟨mgf_pos_iff.mp ?_, ?_⟩
  · rw [he]
    positivity
  · rw [he]
    refine (bSquareLog hd).trans (Real.exp_le_exp.mpr ?_)
    calc
      _ = 4*s^2*(v:ℝ)^2 := by ring
      _ ≤ 4*s^2*(4*M)^2 := by gcongr
      _ = _ := by ring

open MeasureTheory ProbabilityTheory
open scoped NNReal

-- Positivity of the product gives integrability for Chernoff via mgf_pos_iff.
private lemma bSumTail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} {X : Fin n → Ω → ℝ} {s T c : ℝ}
    (hp : 0 < p) (hs : 0 ≤ s) (hi : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i t, |t| = s → 0 < mgf (X i) P t ∧ mgf (X i) P t ≤ Real.exp c)
    (hd : -s*T + n*c ≤ -(4 * Real.log p)) :
    P.real {w | T < |∑ i, X i w|} ≤ 2/(p:ℝ)^4 := by
  have H (t : ℝ) (ht : |t| = s) :
      0 < mgf (∑ i, X i) P t ∧ mgf (∑ i, X i) P t ≤ Real.exp (n*c) := by
    rw [hi.mgf_sum₀ hm Finset.univ]
    refine ⟨Finset.prod_pos fun i _ => (hb i t ht).1, ?_⟩
    calc
      _ ≤ ∏ _i : Fin n, Real.exp c :=
        Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => (hb i t ht).2)
      _ = Real.exp (n*c) := by simp [Real.exp_nat_mul]
  have D : Real.exp (-s*T) * Real.exp (n*c) ≤ ((p:ℝ)^4)⁻¹ := by
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.mpr hd).trans_eq ?_
    rw [Real.exp_neg]
    have he := Real.exp_nat_mul (Real.log (p:ℝ)) 4
    rw [Real.exp_log (by positivity)] at he
    norm_num at he
    rw [he]
  have h₁ := H s (abs_of_nonneg hs)
  have h₂ := H (-s) (by rw [abs_neg, abs_of_nonneg hs])
  calc
    _ ≤ P.real ({w | T ≤ (∑ i, X i) w} ∪ {w | (∑ i, X i) w ≤ -T}) := by
      refine measureReal_mono ?_
      intro w hw
      simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_apply]
      by_contra! h
      exact (not_lt_of_ge (abs_le.mpr ⟨h.2.le, h.1.le⟩)) hw
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ ((p:ℝ)^4)⁻¹ + ((p:ℝ)^4)⁻¹ := by
      refine add_le_add ?_ ?_
      · exact (measure_ge_le_exp_mul_mgf T hs (mgf_pos_iff.mp h₁.1)).trans
          ((mul_le_mul_of_nonneg_left h₁.2 (Real.exp_pos _).le).trans D)
      · have h := measure_le_le_exp_mul_mgf (-T) (neg_nonpos.mpr hs) (mgf_pos_iff.mp h₂.1)
        rw [neg_neg, mul_neg, ← neg_mul] at h
        exact h.trans ((mul_le_mul_of_nonneg_left h₂.2 (Real.exp_pos _).le).trans D)
    _ = 2/(p:ℝ)^4 := by rw [div_eq_mul_inv, two_mul]

lemma bTails {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} {Y : Fin n → Ω → ℝ} {v : ℝ≥0} {M r : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) (hr : 0 < r) (hr1 : r ≤ 1/4)
    (he : (n:ℝ) * r^2 = Real.log p)
    (hi : iIndepFun Y P) (hd : ∀ i, HasLaw (Y i) (gaussianReal 0 v) P) :
    ((v:ℝ) ≤ 4*M → P.real {w | 32*M*n*r < |∑ i, (Y i w ^ 2 - (v:ℝ))|} ≤ 2/(p:ℝ)^4) ∧
    ((v:ℝ) ≤ M → P.real {w | 4*Real.sqrt M*n*r < |∑ i, Y i w|} ≤ 2/(p:ℝ)^4) := by
  constructor
  · intro hv
    refine bSumTail (X := fun i w => Y i w ^ 2 - (v:ℝ))
      (s := r/(4*M)) (c := 4*r^2) hp (by positivity) ?_ ?_ ?_ ?_
    · exact hi.comp (fun _ x => x ^ 2 - (v:ℝ)) (by intro i; fun_prop)
    · exact fun i => ((hd i).aemeasurable.pow_const 2).sub aemeasurable_const
    · intro i t ht
      have hs : |t| * (16*M) ≤ 1 := by
        rw [ht, show r/(4*M) * (16*M) = 4*r by field_simp; ring]
        linarith only [hr1]
      obtain ⟨ha, hb⟩ := bSquare (hd i) hM hv hs
      refine ⟨mgf_pos ha, hb.trans_eq ?_⟩
      rw [← sq_abs t, ht]
      congr 1
      field_simp
      ring
    · rw [← he]
      apply le_of_eq
      field_simp
      ring
  · intro hv
    have hq : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
    refine bSumTail (s := 4*r/Real.sqrt M) (c := 8*r^2) hp (by positivity) hi
      (fun i => (hd i).aemeasurable) ?_ ?_
    · intro i t ht
      rw [mgf_gaussianReal (hd i), zero_mul, zero_add]
      refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
      calc
        _ ≤ M * t^2 / 2 := by gcongr
        _ = 8*r^2 := by
          rw [← sq_abs t, ht, div_pow, Real.sq_sqrt hM.le]
          field_simp
          ring
    · rw [← he]
      calc
        _ = -8 * ((n:ℝ)*r^2) := by field_simp; ring
        _ ≤ -(4 * ((n:ℝ)*r^2)) := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right (by norm_num)
            (mul_nonneg (Nat.cast_pos.mpr hn).le (sq_nonneg r))

open MeasureTheory ProbabilityTheory

private lemma bEntry {n : ℕ} (x y : Fin n → ℝ) (s t d : ℝ) {M r : ℝ}
    (hn : 0 < n) (hM : 0 < M) (hr : 0 < r) (hr1 : r ≤ 1/4)
    (hx : |∑ i, x i| ≤ 4*Real.sqrt M*n*r) (hy : |∑ i, y i| ≤ 4*Real.sqrt M*n*r)
    (hq : ∀ a : ℝ, a = 1 ∨ a = -1 →
      |∑ i, ((x i + a*y i)^2 - (s+t+2*a*d))| ≤ 32*M*n*r) :
    |(n:ℝ)⁻¹ * (∑ i, x i * y i) -
      ((n:ℝ)⁻¹ * ∑ i, x i) * ((n:ℝ)⁻¹ * ∑ i, y i) - d| ≤ 32*M*r := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl (z : ℝ) (h : |z| ≤ 4*Real.sqrt M*n*r) :
      |(n:ℝ)⁻¹ * z| ≤ 4*Real.sqrt M*r := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn'), inv_mul_le_iff₀ hn']
    exact h.trans_eq (by ring)
  have hb : |((n:ℝ)⁻¹ * ∑ i, x i) * ((n:ℝ)⁻¹ * ∑ i, y i)| ≤ 16*M*r := by
    rw [abs_mul]
    refine (mul_le_mul (hl _ hx) (hl _ hy) (abs_nonneg _) (by positivity)).trans ?_
    calc
      _ = 16 * Real.sqrt M ^ 2 * r ^ 2 := by ring
      _ ≤ _ := by
        rw [Real.sq_sqrt hM.le]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hr.le (by linarith) (by decide))
          (by positivity)
  let Q := fun a : ℝ => ∑ i, ((x i + a*y i)^2 - (s+t+2*a*d))
  have heq : Q 1 - Q (-1) = 4 * ((∑ i, x i * y i) - n*d) := by
    unfold Q
    rw [show (n:ℝ)*d = ∑ _ : Fin n, d by simp, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ha : |(n:ℝ)⁻¹ * (∑ i, x i * y i) - d| ≤ 16*M*r := by
    have h := (abs_sub (Q 1) (Q (-1))).trans
      (add_le_add (hq 1 (.inl rfl)) (hq (-1) (.inr rfl)))
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at h
    rw [← inv_mul_cancel_left₀ hn'.ne' d, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn'),
      inv_mul_le_iff₀ hn']
    linarith only [h]
  rw [sub_right_comm]
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (by ring))

lemma bUniform {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type} [Fintype ι] {n p : ℕ} (hcard : Fintype.card ι = p) {X : Fin n → Ω → ι → ℝ} {S : Matrix (ι) (ι) ℝ} {M r : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) (hr : 0 < r) (hr1 : r ≤ 1/4)
    (he : (n:ℝ) * r^2 = Real.log p) (h : bLaw P X S M) :
    P.real {w | ∃ j l, 32*M*r < |bCov X w j l - S j l|} ≤ 6/(p:ℝ)^2 := by
  let A := fun j : ι => {w | 4*Real.sqrt M*n*r < |∑ i, X i w j|}
  let B := fun (a : ℝ) (j l : ι) =>
    {w | 32*M*n*r < |∑ i, ((X i w j + a*X i w l)^2 - (S j j + S l l + 2*a*S j l))|}
  have hA (j : ι) : P.real (A j) ≤ 2/(p:ℝ)^4 := by
    obtain ⟨v, _, hv, hd⟩ := h.2.1 j
    have hi : iIndepFun (fun i w => X i w j) P :=
      h.1.comp (fun _ x => x j) (fun _ => measurable_pi_apply j)
    exact (bTails hn hp hM hr hr1 he hi hd).2 hv
  have hB (a : ℝ) (ha : a = 1 ∨ a = -1) (j l : ι) :
      P.real (B a j l) ≤ 2/(p:ℝ)^4 := by
    obtain ⟨v, hv, hv', hd⟩ := h.2.2 j l a ha
    have hi : iIndepFun (fun i w => X i w j + a*X i w l) P :=
      h.1.comp (fun _ x => x j + a*x l)
        (fun _ => (measurable_pi_apply j).add (measurable_const.mul (measurable_pi_apply l)))
    have hb := (bTails hn hp hM hr hr1 he hi hd).1 hv'
    rw [hv] at hb
    exact hb
  have hu (F : ι → Set Ω) (b : ℝ) (hf : ∀ i, P.real (F i) ≤ b) :
      P.real (⋃ i, F i) ≤ p*b := by
    refine (measureReal_iUnion_fintype_le F).trans ?_
    exact (Finset.sum_le_sum (fun i _ => hf i)).trans_eq (by simp [hcard])
  have hq (a : ℝ) (ha : a = 1 ∨ a = -1) :
      P.real (⋃ j, ⋃ l, B a j l) ≤ p*(p*(2/(p:ℝ)^4)) :=
    hu _ _ fun j => hu _ _ (hB a ha j)
  refine le_trans (b := P.real ((⋃ j, A j) ∪
    ((⋃ j, ⋃ l, B 1 j l) ∪ (⋃ j, ⋃ l, B (-1) j l)))) ?_ ?_
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro w ⟨j, l, hw⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hc
    refine hw.not_ge (bEntry (fun i => X i w j) (fun i => X i w l)
      (S j j) (S l l) (S j l) hn hM hr hr1 (not_lt.mp (hc.1 j)) (not_lt.mp (hc.1 l)) ?_)
    rintro a (rfl | rfl)
    · exact not_lt.mp (hc.2.1 j l)
    · exact not_lt.mp (hc.2.2 j l)
  · refine (measureReal_union_le _ _).trans ((add_le_add (hu _ _ hA)
      ((measureReal_union_le _ _).trans (add_le_add (hq 1 (.inl rfl)) (hq (-1) (.inr rfl))))).trans ?_)
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
    field_simp
    nlinarith

private lemma sPairVar {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hp : S.PosSemidef) (j l : ι) (a : ℝ) (ha : a ^ 2 = 1) :
    Var[fun x => x j + a * x l; multivariateGaussian 0 S] =
      S j j + S l l + 2 * a * S j l := by
  have h (k : ι) : MemLp (fun x => x k) 2 (multivariateGaussian 0 S) :=
    IsGaussian.memLp_dual _ (EuclideanSpace.proj k) 2 (by simp)
  rw [variance_fun_add (h j) ((h l).const_mul a), covariance_const_mul_right,
    variance_const_mul, covariance_eval_multivariateGaussian hp,
    variance_eval_multivariateGaussian hp, variance_eval_multivariateGaussian hp, ha]
  ring

lemma sLaw {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (n : ℕ)
    (hp : S.PosSemidef) (hd : ∀ i, S i i ≤ 2) : bLaw (sObs n S) sData S 2 := by
  have row (i : Fin n) : MeasurePreserving (fun x => x i) (sObs n S)
      (multivariateGaussian 0 S) :=
    measurePreserving_eval (fun _ : Fin n => multivariateGaussian 0 S) i
  refine ⟨?_, ?_, ?_⟩
  · exact iIndepFun_pi (μ := fun _ : Fin n => multivariateGaussian 0 S)
      (X := fun _ (x : EuclideanSpace ℝ ι) => fun j => x j)
      (fun _ => Measurable.aemeasurable (by fun_prop))
  · intro j
    have hv := Real.coe_toNNReal (S j j) hp.diag_nonneg
    refine ⟨(S j j).toNNReal, hv, hv.trans_le (hd j), fun i => ?_⟩
    exact ((measurePreserving_eval_multivariateGaussian (μ := 0) (i := j) hp).comp (row i)).hasLaw
  · intro j l a ha
    have ha2 : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> simp
    let L : StrongDual ℝ (EuclideanSpace ℝ ι) := EuclideanSpace.proj j + a • EuclideanSpace.proj l
    have hv : Var[L; multivariateGaussian 0 S] = S j j + S l l + 2 * a * S j l :=
      sPairVar hp j l a ha2
    have he := (Real.coe_toNNReal _ (variance_nonneg _ _)).trans hv
    refine ⟨Var[L; multivariateGaussian 0 S].toNNReal, he, he.trans_le ?_, ?_⟩
    · -- The variance with the opposite sign is nonnegative.
      have h := (variance_nonneg _ _).trans_eq (sPairVar hp j l (-a) (by simpa using ha2))
      linarith only [h, hd j, hd l]
    · have hl : MeasurePreserving L (multivariateGaussian 0 S)
          (gaussianReal 0 Var[L; multivariateGaussian 0 S].toNNReal) := by
        refine ⟨L.continuous.measurable, ?_⟩
        rw [IsGaussian.map_eq_gaussianReal, L.integral_comp_id_comm IsGaussian.integrable_id,
          integral_id_multivariateGaussian, map_zero]
      exact fun i => (hl.comp (row i)).hasLaw

-- A single active star, plus optional isolated coordinates with u i = 0.
noncomputable def sStar {ι : Type} [DecidableEq ι] (u : ι → ℝ) (d : ℝ) :
    Matrix (Option ι) (Option ι) ℝ := Matrix.of fun i j =>
  match i, j with
  | none, none => 1+d
  | none, some t => u t
  | some t, none => u t
  | some t, some v => if t = v then 1+d else u t * u v

open Matrix in
lemma sStarLow {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → ℝ} {d : ℝ}
    (hd : 0 < d) (hn : (∑ i, u i ^ 2) = 1) (hu : ∀ i, u i ^ 2 ≤ d) :
    (sStar u d).PosSemidef ∧ sLow (sStar u d) (1/3) ∧ IsUnit (sStar u d) ∧
      (sStar u d)⁻¹ none none ≤ 3 := by
  -- The rank-one term contributes (x₀ + ⟨u,v⟩)².
  let w : Option ι → ℝ := fun i => i.elim 1 u
  have he : sStar u d = vecMulVec w w + diagonal (fun i => 1+d-w i^2) := by
    ext i j
    cases i <;> cases j <;> simp [sStar, w, vecMulVec_apply, diagonal_apply]
    split <;> subst_vars <;> ring
  have hl : sLow (sStar u d) (1/3) := by
    intro x
    let v := fun i : ι => x (some i)
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    rw [hn, one_mul] at hc
    have hv : (∑ i, v i ^ 2) ≤ ∑ i, v i * ((1+d-u i^2)*v i) := by
      apply Finset.sum_le_sum
      intro i _
      linarith only [mul_nonneg (sub_nonneg.mpr (hu i)) (sq_nonneg (v i))]
    rw [he, add_mulVec, dotProduct_add, dotProduct_mulVec, vecMul_vecMulVec,
      smul_dotProduct, smul_eq_mul, dotProduct_comm x w, ← sq]
    simp only [dotProduct, mulVec_diagonal, Fintype.sum_option, w, Option.elim,
      one_mul, one_pow]
    dsimp [v] at hc hv
    linarith only [hc, hv, mul_nonneg hd.le (sq_nonneg (x none)),
      sq_nonneg (x none + 2 * ∑ i, u i * x (some i)),
      sq_nonneg (x none + ∑ i, u i * x (some i))]
  have hp : (sStar u d).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · rw [he]
      exact IsHermitian.add (by simpa using (posSemidef_vecMulVec_self_star w).isHermitian)
        (isHermitian_diagonal _)
    · rw [star_trivial]
      have hx' : 0 < ∑ i, x i ^ 2 := by
        simpa [dotProduct, sq] using dotProduct_star_self_pos_iff.mpr hx
      exact lt_of_lt_of_le (mul_pos (by norm_num) hx') (hl x)
  refine ⟨hp.posSemidef, hl, hp.isUnit, ?_⟩
  -- Test the lower bound on the center column of the inverse.
  have hi := hl ((sStar u d)⁻¹.mulVec (Pi.single none 1))
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hp.isUnit),
    one_mulVec, dotProduct_single_one, mulVec_single_one, Fintype.sum_option] at hi
  simp only [col_apply] at hi
  linarith only [hi, sq_nonneg ((sStar u d)⁻¹ none none - 3),
    Finset.sum_nonneg (s := Finset.univ)
      (fun i : ι => fun _ => sq_nonneg ((sStar u d)⁻¹ (some i) none))]

lemma sSchur {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Option ι) (Option ι) ℝ) (d : ℝ) (hd : 0 < d) (ha : A.IsSymm)
    (hz : ∀ i j, i ≠ j → A (some i) (some j) = 0)
    (hp : ∀ i, 0 < A (some i) (some i))
    (hs : 0 < A none none - (∑ i, A none (some i) ^ 2 / A (some i) (some i)))
    (hb : A none none - (∑ i, A none (some i) ^ 2 / A (some i) (some i)) ≤ 3*d) :
    A.PosDef ∧ 1/(3*d) ≤ A⁻¹ none none := by
  set s := A none none - (∑ i, A none (some i) ^ 2 / A (some i) (some i)) with hsdef
  have row (x : Option ι → ℝ) (i : ι) : A.mulVec x (some i) =
      A none (some i)*x none + A (some i) (some i)*x (some i) := by
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_option, ha.apply none (some i),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    exact fun j _ h => by rw [hz i j h.symm, zero_mul]
  -- Eliminate the leaf coordinates from the central row.
  have top (x : Option ι → ℝ) : A.mulVec x none = s*x none +
      ∑ i, A none (some i)*A.mulVec x (some i) / A (some i) (some i) := by
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_option, hsdef, sub_mul,
      sub_add_eq_add_sub, eq_sub_iff_add_eq, add_assoc, add_right_inj,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [row]
    field_simp [(hp i).ne']
    ring
  have pd : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr ha)
      fun x hx => ?_
    have sq (i : ι) : x none * (A none (some i)*A.mulVec x (some i) / A (some i) (some i))
        + x (some i)*A.mulVec x (some i) = A.mulVec x (some i)^2 / A (some i) (some i) := by
      rw [row]
      field_simp [(hp i).ne']
    rw [star_trivial, dotProduct, Fintype.sum_option, top, mul_add, add_assoc,
      Finset.mul_sum, ← Finset.sum_add_distrib, show x none * (s*x none) = s*x none^2 by ring]
    simp_rw [sq]
    have u := mul_nonneg hs.le (sq_nonneg (x none))
    have v (i : ι) (_ : i ∈ Finset.univ) :=
      div_nonneg (sq_nonneg (A.mulVec x (some i))) (hp i).le
    refine lt_of_le_of_ne (add_nonneg u (Finset.sum_nonneg v)) fun e => hx ?_
    obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg u (Finset.sum_nonneg v)).mp e.symm
    have h : x none = 0 := by simpa [hs.ne'] using a
    funext i
    cases i with
    | none => exact h
    | some i => simpa [row, h, (hp i).ne'] using
        (Finset.sum_eq_zero_iff_of_nonneg v).mp b i (Finset.mem_univ _)
  -- Apply the same identity to the first column of the inverse.
  have hm (i : Option ι) : A.mulVec (fun j => A⁻¹ j none) i = if i = none then 1 else 0 := by
    change (A * A⁻¹) i none = _
    rw [A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp pd.isUnit), Matrix.one_apply]
  have he := top (fun j => A⁻¹ j none)
  simp [hm] at he
  have hle : 1/(3*d) ≤ 1/s :=
    (div_le_div_iff₀ (mul_pos (by norm_num) hd) hs).mpr (by simpa using hb)
  refine ⟨pd, hle.trans_eq ?_⟩
  rw [div_eq_iff hs.ne', mul_comm]
  exact he

-- The cutoff retains the diagonal and the active spokes of the star.
lemma sMask {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → ℝ} {a d t : ℝ}
    (ha : 0 < a) (hd : d = 256*a) (hd1 : d ≤ 1) (hn : (∑ i, u i ^ 2) = 1)
    (hu : ∀ i, u i = 0 ∨ u i = a) (ht : 65*a^2 < t) (ht' : t ≤ a/2)
    (B : Matrix (Option ι) (Option ι) ℝ) (hB : B.IsSymm)
    (hc : ∀ i j, |B i j - sStar u d i j| ≤ 64*a^2) :
    (sCut t B).PosDef ∧ 1/(3*d) ≤ (sCut t B)⁻¹ none none := by
  let A := sCut t B
  have hd0 : 0 < d := by linarith
  have diag (i) : 1 + 3*d/4 ≤ A i i ∧ A i i ≤ 1 + 5*d/4 := by
    have h := abs_le.mp (hc i i)
    rw [show sStar u d i i = 1 + d by cases i <;> simp [sStar]] at h
    have keep : t ≤ |B i i| := le_trans (by linarith) (le_abs_self _)
    simp only [A, sCut, Matrix.of_apply, ite_eq_left keep]
    constructor <;> linarith
  have hp (i) : 0 < A (some i) (some i) := by linarith [(diag (some i)).1]
  have hz (i j) (hij : i ≠ j) : A (some i) (some j) = 0 := by
    have h := abs_le.mp (hc (some i) (some j))
    simp only [sStar, Matrix.of_apply, ite_eq_right hij] at h
    have bounds : 0 ≤ u i * u j ∧ u i * u j ≤ a^2 := by
      rcases hu i with hi | hi <;> rcases hu j with hj | hj <;>
        simp [hi, hj, pow_two, mul_self_nonneg]
    exact ite_eq_right (not_le.mpr (abs_lt.mpr (by constructor <;> linarith)))
  have edge (i) : (1-d/4) * u i ≤ A none (some i) ∧
      A none (some i) ≤ (1+d/4) * u i := by
    have h := abs_le.mp (hc none (some i))
    change -(64*a^2) ≤ B none (some i) - u i ∧ B none (some i) - u i ≤ 64*a^2 at h
    rcases hu i with hi | hi <;> rw [hi] at h ⊢
    · have drop : |B none (some i)| < t := abs_lt.mpr (by constructor <;> linarith [sq_nonneg a])
      simp [A, sCut, not_le.mpr drop]
    · have keep : t ≤ |B none (some i)| := le_trans (by linarith) (le_abs_self _)
      simp only [A, sCut, Matrix.of_apply, ite_eq_left keep, hd]
      constructor <;> linarith
  -- Bound each term of the Schur complement before summing.
  have term (i) : (1-7*d/4) * u i ^ 2 ≤ A none (some i) ^ 2 / A (some i) (some i) ∧
      A none (some i) ^ 2 / A (some i) (some i) ≤ u i ^ 2 := by
    obtain ⟨hl, hr⟩ := edge i
    obtain ⟨hlo, hhi⟩ := diag (some i)
    have hu0 : 0 ≤ u i := by rcases hu i with h | h <;> linarith
    have h0 : 0 ≤ (1-d/4) * u i := mul_nonneg (by linarith) hu0
    constructor
    · rw [le_div_iff₀ (hp i), mul_right_comm]
      refine le_trans ?_ (pow_le_pow_left₀ h0 hl 2)
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [hhi, mul_le_mul_of_nonneg_left hlo hd0.le, sq_nonneg d]
    · rw [div_le_iff₀ (hp i), mul_comm (u i ^ 2)]
      refine le_trans (pow_le_pow_left₀ (h0.trans hl) hr 2) ?_
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [hlo, hd0, mul_le_mul_of_nonneg_left hd1 hd0.le]
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (term i).1)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (term i).2)
  rw [← Finset.mul_sum, hn, mul_one] at lower
  rw [hn] at upper
  have hA : A.IsSymm := by
    ext i j
    simp [A, sCut, hB.apply i j]
  exact sSchur A d hd0 hA hz hp (by linarith [(diag none).1]) (by linarith [(diag none).2])

-- Rounding the sample size up keeps the rate between a²/2 and a².
lemma sScale (A K η : ℝ) (N : ℕ) (hA : 132 ≤ A) (hK : 0 < K) (he : 0 < η) :
    ∃ k n : ℕ,
      let a := (k:ℝ)⁻¹
      let p : ℕ := (k^2+1)^3
      let r := Real.sqrt (Real.log p / n)
      N ≤ p ∧ N ≤ n ∧ 5 ≤ p ∧ 0 < n ∧ 0 < a ∧ 256*a ≤ 1 ∧ 0 < r ∧ r ≤ 1/4 ∧
      (n:ℝ)*r^2 = Real.log p ∧ Real.log p / n < η ∧ r ≤ a^2 ∧ 65*a^2 < A*r ∧
      A*r ≤ a/2 ∧ K*((k:ℝ)^2+1)*r + 3 < 1/(3*(256*a)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 256 (max (N:ℝ) (max (Real.exp 1)
    (max (2*A) (max η⁻¹ (768*(2*K+3)))))))
  simp only [max_lt_iff] at hk
  obtain ⟨hb, hN, hx, hAk, het, hKk⟩ := hk
  have hk1 : 1 ≤ (k:ℝ) := by linarith only [hb]
  have hk0 := zero_lt_one.trans_le hk1
  let p := (k^2+1)^3
  have hkp : (k:ℝ) ≤ p := by
    dsimp [p]
    push_cast
    exact ((le_self_pow₀ hk1 (by decide : (2:ℕ) ≠ 0)).trans
      (le_add_of_nonneg_right zero_le_one)).trans
        (le_self_pow₀ (le_add_of_nonneg_left (sq_nonneg _)) (by decide))
  have hl : 1 ≤ Real.log p :=
    (Real.le_log_iff_exp_le (hk0.trans_le hkp)).2 (hx.le.trans hkp)
  let n := ⌈(k:ℝ)^4 * Real.log p⌉₊
  have ht : (k:ℝ) ≤ (k:ℝ)^4 * Real.log p :=
    (le_self_pow₀ hk1 (by decide : (4:ℕ) ≠ 0)).trans (le_mul_of_one_le_right (by positivity) hl)
  have hlo : (k:ℝ)^4 * Real.log p ≤ n := Nat.le_ceil _
  have hhi : (n:ℝ) ≤ 4*((k:ℝ)^4 * Real.log p) := by
    have h : (n:ℝ) < (k:ℝ)^4 * Real.log p + 1 := Nat.ceil_lt_add_one (hk0.trans_le ht).le
    linarith only [h, ht, hk1]
  have hkn := ht.trans hlo
  have hn0 := hk0.trans_le hkn
  let a := (k:ℝ)⁻¹
  let r := Real.sqrt (Real.log p / n)
  have ha : 0 < a := inv_pos.mpr hk0
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hsmall : 256*a ≤ 1 := by
    unfold a
    field_simp
    linarith only [hb]
  have hrlo : a^2/2 ≤ r := by
    apply Real.le_sqrt_of_sq_le
    unfold a
    field_simp
    linarith only [hhi]
  have hrhi : r ≤ a^2 := by
    refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _, ?_⟩
    unfold a
    field_simp
    linarith only [hlo]
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hrlo
  have hra : r ≤ a := hrhi.trans (pow_le_of_le_one ha.le ha1 (by decide))
  have hr2 : r^2 = Real.log p / n :=
    Real.sq_sqrt (div_nonneg (zero_le_one.trans hl) hn0.le)
  refine ⟨k, n, ?_, ?_, ?_, ?_, ha, hsmall, hr0, ?_, ?_, ?_, hrhi, ?_, ?_, ?_⟩
  · exact_mod_cast hN.le.trans hkp
  · exact_mod_cast hN.le.trans hkn
  · exact_mod_cast (show (5:ℝ) ≤ p by linarith only [hb, hkp])
  · exact_mod_cast hn0
  · change r ≤ 1/4
    linarith only [hsmall, hra]
  · change (n:ℝ)*r^2 = Real.log p
    rw [hr2, mul_div_cancel₀ _ hn0.ne']
  · change Real.log p / n < η
    rw [← hr2]
    exact ((pow_le_of_le_one hr0.le (hra.trans ha1) (by decide)).trans hra).trans_lt
      ((inv_lt_comm₀ hk0 he).2 het)
  · change 65*a^2 < A*r
    linarith only [hrlo, hr0, mul_le_mul_of_nonneg_right hA hr0.le]
  · change A*r ≤ a/2
    refine (mul_le_mul_of_nonneg_left hrhi (by linarith only [hA] : 0 ≤ A)).trans ?_
    unfold a
    field_simp
    linarith only [hAk]
  · have hbound : ((k:ℝ)^2+1)*r ≤ 2 := by
      refine (mul_le_mul_of_nonneg_left hrhi (by positivity : 0 ≤ (k:ℝ)^2+1)).trans ?_
      unfold a
      field_simp
      linarith only [one_le_pow₀ hk1 (n := 2)]
    have hlast : 2*K+3 < 1/(3*(256*a)) := by
      unfold a
      field_simp
      linarith only [hKk]
    change K*((k:ℝ)^2+1)*r + 3 < 1/(3*(256*a))
    linarith only [mul_le_mul_of_nonneg_left hbound hK.le, hlast]

abbrev sIndex (k : ℕ) := Fin (k^2) ⊕ Fin ((k^2+1)^3 - (k^2+1))

lemma sSparse (k : ℕ) (hk : 0 < (k : ℝ)⁻¹) :
    ∃ u : sIndex k → ℝ,
      Fintype.card (Option (sIndex k)) = (k^2+1)^3 ∧
      (∑ i, u i ^ 2) = 1 ∧
      (∀ i, u i = 0 ∨ u i = (k : ℝ)⁻¹) ∧
      ∀ (d : ℝ) (i : Option (sIndex k)),
        (∑ j, if sStar u d i j = 0 then (0 : ℝ) else 1) ≤ (k : ℝ)^2+1 := by
  let u : sIndex k → ℝ := Sum.elim (fun _ => (k : ℝ)⁻¹) (fun _ => 0)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · simp only [sIndex, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_self_pow (by decide : 3 ≠ 0) _)]
  · have hk0 : (k : ℝ) ≠ 0 := (inv_pos.mp hk).ne'
    simp [sIndex, u, Fintype.sum_sum_type]
    field_simp
  · intro i
    cases i <;> simp [u]
  intro d i
  have hone (x : ℝ) : (if x = 0 then (0 : ℝ) else 1) ≤ 1 := by split <;> simp
  by_cases h : ∃ p, i = some (.inr p)
  · -- An isolated row has at most its diagonal entry.
    obtain ⟨p, rfl⟩ := h
    calc
      _ ≤ ∑ j : Option (sIndex k), if some (.inr p) = j then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro j _
        cases j with
        | none => simp [sStar, u]
        | some t =>
          by_cases ht : Sum.inr p = t
          · subst t
            simpa using hone (sStar u d (some (.inr p)) (some (.inr p)))
          · simp [sStar, u, ht]
      _ = 1 := by simp
      _ ≤ (k : ℝ)^2+1 := le_add_of_nonneg_left (sq_nonneg _)
  · -- All other rows are supported on the center and the first k² leaves.
    let w : Option (sIndex k) → ℝ
      | some (.inr _) => 0
      | _ => 1
    calc
      _ ≤ ∑ j, w j := by
        apply Finset.sum_le_sum
        intro j _
        cases j with
        | none => exact hone _
        | some t =>
          cases t with
          | inl q => exact hone _
          | inr q =>
            cases i with
            | none => simp [sStar, u, w]
            | some t =>
              have ht : t ≠ Sum.inr q := fun e => h ⟨q, congrArg some e⟩
              simp [sStar, u, w, ht]
      _ = (k : ℝ)^2+1 := by
        simp [sIndex, w, Fintype.sum_option, Fintype.sum_sum_type, add_comm]

lemma sEntry {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    A i i ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have ha := A.l2_opNorm_mulVec e
  rw [he, mul_one] at ha
  have ht := (PiLp.norm_apply_le _ i).trans ha
  have hx : (e : ι → ℝ) = Pi.single i 1 := by rfl
  rw [hx, Matrix.mulVec_single_one] at ht
  exact (le_abs_self _).trans ht

lemma sCovSymm {ι Ω : Type} {n : ℕ} (X : Fin n → Ω → ι → ℝ) (w : Ω) :
    (bCov X w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, bCov, Matrix.of_apply]
  simp_rw [mul_comm (X _ w j) (X _ w i)]
  ring

noncomputable def sCount (p : ℕ) := (p:ℝ) ^ (((3:ℕ):ℝ)⁻¹)

lemma sCount_eq (n : ℕ) : sCount (n^3) = n := by
  rw [sCount, Nat.cast_pow]
  exact Real.pow_rpow_inv_natCast (by positivity) (by decide)

-- At q=0 count the nonzero entries of each row.
-- [REPAIR] TYPO_FIX: the text projection at L217 shows 6= for ≠.
-- Count nonzero entries as in the displayed formula on PDF page 5.
def sSparseClass {ι : Type} [Fintype ι] (S : Matrix ι ι ℝ) (q M c : ℝ) : Prop :=
  ∀ i, S i i ≤ M ∧ (∑ j, if S i j = 0 then (0:ℝ) else |S i j| ^ q) ≤ c

-- [REPAIR] CONSERVATIVE_NARROWING: use centered Gaussian rows (L297).
-- Take M > 0 and c₀(p) ≥ 0, as for a nonempty inverse class.
-- Require n > 0 and p > 1 on the asymptotic tail.
-- Dimensions are cardinalities of finite index types, with Euclidean operator norm.
-- [REPAIR] IMPLICIT_GUARD: write both uniform probability orders using
-- epsilon bounds for n,p sufficiently large with log(p)/n sufficiently small.
-- Common K,N,η can be obtained by taking maxima and a minimum.
-- [REPAIR] CONSERVATIVE_WEAKENING: count inverse violations only for
-- positive definite estimates. No convention for singular inverses is used.
def claim_1 : Prop :=
  ∀ (q M e : ℝ) (c : ℕ → ℝ), 0 ≤ q → q < 1 → 0 < M → 0 < e →
  (∀ p, 0 ≤ c p) → ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
  ∀ ε : ℝ, 0 < ε → ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∃ N : ℕ,
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (S : Matrix ι ι ℝ),
  let p := Fintype.card ι
  1 < p → N ≤ p → 0 < n → N ≤ n → Real.log p / n < η →
  S.PosSemidef → sSparseClass S q M (c p) →
  let r := Real.sqrt (Real.log p / n)
  let B := fun w => sCut (A*r) (bCov (n := n) (ι := ι) sData w)
  let R := K * c p * r ^ (1-q)
  (sObs n S).real {w | R < ‖B w - S‖} ≤ ε ∧
  (sLow S e → (sObs n S).real {w | (B w).PosDef ∧ R < ‖(B w)⁻¹ - S⁻¹‖} ≤ ε)

theorem refute_claim_1 : ¬claim_1 := by
  intro h
  obtain ⟨A₀, _, h₀⟩ := h 0 2 (1/3) sCount (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun p => by unfold sCount; positivity)
  let A := max A₀ 132
  obtain ⟨K,η,hK,hη,N,H⟩ :=
    h₀ A (le_max_left _ _) (1/2) (by norm_num)
  obtain ⟨k,n,hk⟩ := sScale A K η N (le_max_right _ _) hK hη
  let a := (k:ℝ)⁻¹
  let p : ℕ := (k^2+1)^3
  let r := Real.sqrt (Real.log p / n)
  obtain ⟨hNp,hNn,hp,hn,ha,hd,hr,hr1,he,hsmall,hr2,ht,ht',hbig⟩ := hk
  obtain ⟨u,hcard,hu,hv,hw⟩ := sSparse k ha
  let S := sStar u (256*a)
  have hdi (i) : S i i ≤ 2 := by
    have ha' : 1+256*a ≤ 2 := by unfold a; linarith
    cases i <;> simpa [S,sStar] using ha'
  have hcl : sSparseClass S 0 2 (sCount p) := by
    intro i
    refine ⟨hdi i, ?_⟩
    simpa only [Real.rpow_zero, S, p, sCount_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      using hw (256*a) i
  obtain ⟨hS,hlo,_,hsi⟩ := sStarLow (d := 256*a) (by unfold a; positivity) hu (by
    intro i
    rcases hv i with heq | heq <;> rw [heq] <;> unfold a <;> nlinarith)
  specialize H (Option (sIndex k)) n S
  dsimp only at H
  rw [hcard] at H
  have h₁ := (H (by omega) hNp hn hNn hsmall hS hcl).2 hlo
  let P := sObs n S
  have : IsProbabilityMeasure P := by unfold P sObs; infer_instance
  let X := @sData (Option (sIndex k)) _ n
  let B := fun w => sCut (A*r) (bCov X w)
  let U := {w | ∃ j l, 32*2*r < |bCov X w j l - S j l|}
  let V := {w | (B w).PosDef ∧ K*((k:ℝ)^2+1)*r < ‖(B w)⁻¹ - S⁻¹‖}
  have hV : P.real V ≤ 1/2 := by
    simpa only [V, P, B, r, X, p, sub_zero, Real.rpow_one, sCount_eq,
      Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h₁
  have hU : P.real U ≤ 6/(p:ℝ)^2 :=
    bUniform hcard hn (by omega) (by norm_num) hr hr1 he (sLaw n hS hdi)
  have hall : Set.univ ⊆ U ∪ V := by
    intro w _
    by_cases hg : w ∈ U
    · exact Or.inl hg
    right
    have hc (i j) : |bCov X w i j - S i j| ≤ 64*a^2 := by
      have he' : |bCov X w i j - S i j| ≤ 32*2*r := le_of_not_gt fun h => hg ⟨i,j,h⟩
      exact he'.trans (by unfold r p a; linarith only [hr2])
    obtain ⟨hpd,hbi⟩ := sMask ha rfl hd hu hv ht ht' _ (sCovSymm X w) hc
    refine ⟨hpd, lt_of_lt_of_le ?_ (sEntry _ none)⟩
    change K*((k:ℝ)^2+1)*r < (B w)⁻¹ none none - S⁻¹ none none
    change K*((k:ℝ)^2+1)*r + 3 < 1/(3*(256*a)) at hbig
    change 1/(3*(256*a)) ≤ (B w)⁻¹ none none at hbi
    exact lt_sub_iff_add_lt.mpr ((add_le_add le_rfl hsi).trans_lt (hbig.trans_le hbi))
  have hab := (measureReal_mono hall (measure_ne_top P _)).trans (measureReal_union_le U V)
  rw [probReal_univ] at hab
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hsmall' : 6/(p:ℝ)^2 < 1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith only [hab,hU,hV,hsmall']

end Audit.A11478
