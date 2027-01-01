import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11466

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Matrix.Norms.L2Operator

noncomputable def bCov {Ω : Type} {n p : ℕ} (X : Fin n → Ω → Fin p → ℝ) (w : Ω) :
    Matrix (Fin p) (Fin p) ℝ := Matrix.of fun j l =>
  (n:ℝ)⁻¹ * (∑ i, X i w j * X i w l) -
    ((n:ℝ)⁻¹ * ∑ i, X i w j) * ((n:ℝ)⁻¹ * ∑ i, X i w l)

def bLaw {Ω : Type} [MeasurableSpace Ω] {n p : ℕ} (P : Measure Ω)
    (X : Fin n → Ω → Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) (M : ℝ) : Prop :=
  iIndepFun X P ∧
  (∀ j, ∃ v : ℝ≥0, (v : ℝ) = S j j ∧ (v : ℝ) ≤ M ∧
    ∀ i, HasLaw (fun w => X i w j) (gaussianReal 0 v) P) ∧
  ∀ j l, ∀ a : ℝ, (a = 1 ∨ a = -1) → ∃ v : ℝ≥0,
    (v : ℝ) = S j j + S l l + 2*a*S j l ∧ (v : ℝ) ≤ 4*M ∧
    ∀ i, HasLaw (fun w => X i w j + a * X i w l) (gaussianReal 0 v) P

def bTail {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) (t : ℝ) : Prop :=
  ∀ i, (∑ j : Fin p, if k < Nat.dist i.val j.val then |S i j| else 0) ≤ t

noncomputable def bCut {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => if Nat.dist i.val j.val ≤ k then A i j else 0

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
    {n p : ℕ} {X : Fin n → Ω → Fin p → ℝ} {S : Matrix (Fin p) (Fin p) ℝ} {M r : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) (hr : 0 < r) (hr1 : r ≤ 1/4)
    (he : (n:ℝ) * r^2 = Real.log p) (h : bLaw P X S M) :
    P.real {w | ∃ j l, 32*M*r < |bCov X w j l - S j l|} ≤ 6/(p:ℝ)^2 := by
  let A := fun j : Fin p => {w | 4*Real.sqrt M*n*r < |∑ i, X i w j|}
  let B := fun (a : ℝ) (j l : Fin p) =>
    {w | 32*M*n*r < |∑ i, ((X i w j + a*X i w l)^2 - (S j j + S l l + 2*a*S j l))|}
  have hA (j : Fin p) : P.real (A j) ≤ 2/(p:ℝ)^4 := by
    obtain ⟨v, _, hv, hd⟩ := h.2.1 j
    have hi : iIndepFun (fun i w => X i w j) P :=
      h.1.comp (fun _ x => x j) (fun _ => measurable_pi_apply j)
    exact (bTails hn hp hM hr hr1 he hi hd).2 hv
  have hB (a : ℝ) (ha : a = 1 ∨ a = -1) (j l : Fin p) :
      P.real (B a j l) ≤ 2/(p:ℝ)^4 := by
    obtain ⟨v, hv, hv', hd⟩ := h.2.2 j l a ha
    have hi : iIndepFun (fun i w => X i w j + a*X i w l) P :=
      h.1.comp (fun _ x => x j + a*x l)
        (fun _ => (measurable_pi_apply j).add (measurable_const.mul (measurable_pi_apply l)))
    have hb := (bTails hn hp hM hr hr1 he hi hd).1 hv'
    rw [hv] at hb
    exact hb
  have hu (F : Fin p → Set Ω) (b : ℝ) (hf : ∀ i, P.real (F i) ≤ b) :
      P.real (⋃ i, F i) ≤ p*b := by
    refine (measureReal_iUnion_fintype_le F).trans ?_
    exact (Finset.sum_le_sum (fun i _ => hf i)).trans_eq (by simp)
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

open scoped Matrix.Norms.L2Operator

-- Symmetry lets the same row bound control both terms in the bilinear estimate.
lemma bSymmRows {p : ℕ} {E : Matrix (Fin p) (Fin p) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hs : E.IsSymm) (hr : ∀ i, ∑ j, |E i j| ≤ B) : ‖E‖ ≤ B := by
  have hw (z : EuclideanSpace ℝ (Fin p)) (hz : ‖z‖ = 1) :
      ∑ i, ∑ j, |E i j| * z i ^ 2 ≤ B := by
    calc
      _ ≤ ∑ i, B * z i ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
      _ = B := by rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, hz, one_pow, mul_one]
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hB fun x y hx hy => ?_
  rw [RCLike.re_to_real, real_inner_comm, Matrix.inner_toEuclideanCLM]
  have he (i j : Fin p) :
      2 * (y i * (E i j * x j)) ≤ |E i j| * y i ^ 2 + |E j i| * x j ^ 2 := by
    rw [hs.apply i j]
    calc
      _ ≤ 2 * |y i * (E i j * x j)| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ = |E i j| * (2 * |y i| * |x j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |E i j| * (y i ^ 2 + x j ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith only [sq_nonneg (|y i| - |x j|), sq_abs (y i), sq_abs (x j)]
      _ = _ := mul_add _ _ _
  have hsum : ∑ i, ∑ j, 2 * (y i * (E i j * x j)) ≤
      ∑ i, ∑ j, (|E i j| * y i ^ 2 + |E j i| * x j ^ 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_comm (f := fun i j => |E j i| * x j ^ 2)] at hsum
  change ∑ i, y i * ∑ j, E i j * x j ≤ B
  linarith only [hsum, hw y hy, hw x hx]

lemma bBandCount {p : ℕ} (i : Fin p) (k : ℕ) :
    (Finset.univ.filter fun j : Fin p => Nat.dist i.val j.val ≤ k).card ≤ 2*k+1 := by
  have hm (j : Fin p) (hj : j ∈ Finset.univ.filter fun l : Fin p => Nat.dist i.val l.val ≤ k) :
      i.val - j.val + (j.val - i.val) ≤ k := (Finset.mem_filter.mp hj).2
  -- Inside the band the subtraction in j + k - i never truncates.
  rw [← Finset.card_range (2*k+1)]
  apply Finset.card_le_card_of_injOn (fun j : Fin p => j.val + k - i.val)
  · intro j hj
    have hj' := hm j hj
    apply Finset.mem_range.mpr
    change j.val + k - i.val < 2*k+1
    omega
  · intro j hj l hl h
    have hj' := hm j hj
    have hl' := hm l hl
    change j.val + k - i.val = l.val + k - i.val at h
    apply Fin.ext
    omega

lemma bPerturb {p : ℕ} {S T : Matrix (Fin p) (Fin p) ℝ} {M B : ℝ}
    (hM : 0 < M) (hu : IsUnit S) (hi : ‖S⁻¹‖ ≤ M) (he : ‖T - S‖ ≤ B)
    (hsmall : M * B ≤ 1/2) : IsUnit T ∧ ‖T⁻¹ - S⁻¹‖ ≤ 2*M^2*B := by
  -- Factor T = (1 - R) S before using its inverse.
  let R := (S - T) * S⁻¹
  have hr : ‖R‖ ≤ M * B := by
    calc
      ‖R‖ ≤ ‖S - T‖ * ‖S⁻¹‖ := norm_mul_le (S - T) S⁻¹
      _ ≤ B * M := mul_le_mul (by rwa [norm_sub_rev]) hi (norm_nonneg _)
        ((norm_nonneg _).trans he)
      _ = M * B := mul_comm _ _
  have hsu := S.isUnit_iff_isUnit_det.mp hu
  have ht : IsUnit T := by
    have h := (isUnit_one_sub_of_norm_lt_one
      (hr.trans_lt (hsmall.trans_lt (by norm_num : (1:ℝ)/2 < 1)))).mul hu
    have hRS : R * S = S - T := by
      unfold R
      rw [mul_assoc, S.nonsing_inv_mul hsu, mul_one]
    rwa [sub_mul, one_mul, hRS, sub_sub_cancel] at h
  refine ⟨ht, ?_⟩
  have hid : T⁻¹ - S⁻¹ = T⁻¹ * R := by
    unfold R
    rw [sub_mul, S.mul_nonsing_inv hsu, mul_sub, mul_one, ← mul_assoc,
      T.nonsing_inv_mul (T.isUnit_iff_isUnit_det.mp ht), one_mul]
  have hit : ‖T⁻¹‖ ≤ 2 * M := by
    have h := norm_sub_norm_le T⁻¹ S⁻¹
    rw [hid] at h
    have h' := (norm_mul_le T⁻¹ R).trans
      (mul_le_mul_of_nonneg_left (hr.trans hsmall) (norm_nonneg _))
    linarith only [h, h', hi]
  rw [hid]
  calc
    _ ≤ (2*M) * (M*B) := (norm_mul_le _ _).trans (mul_le_mul hit hr (norm_nonneg _) (by positivity))
    _ = _ := by ring

lemma bMat {p k : ℕ} {S A : Matrix (Fin p) (Fin p) ℝ} {M t d B : ℝ}
    (hM : 0 < M) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hs : S.IsSymm) (ha : A.IsSymm) (hu : IsUnit S) (hi : ‖S⁻¹‖ ≤ M)
    (tail : bTail S k t) (cl : ∀ i j, |A i j - S i j| ≤ d)
    (hb : (2*(k:ℝ)+1)*d+t ≤ B) (hsmall : M*B ≤ 1/2) :
    ‖bCut A k - S‖ ≤ B ∧ IsUnit (bCut A k) ∧ ‖(bCut A k)⁻¹ - S⁻¹‖ ≤ 2*M^2*B := by
  have he : ‖bCut A k - S‖ ≤ B := by
    apply bSymmRows (le_trans (by positivity) hb)
    · apply Matrix.IsSymm.ext
      intro i j
      simp only [Matrix.sub_apply, bCut, Matrix.of_apply, Nat.dist_comm j.val i.val,
        ha.apply i j, hs.apply i j]
    intro i
    calc
      _ ≤ ∑ j : Fin p, ((if Nat.dist i.val j.val ≤ k then d else 0) +
          (if k < Nat.dist i.val j.val then |S i j| else 0)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : Nat.dist i.val j.val ≤ k
        · simpa [bCut, h, not_lt.mpr h] using cl i j
        · simp [bCut, h, lt_of_not_ge h]
      _ ≤ (2*(k:ℝ)+1)*d + t := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast bBandCount i k) hd)
          (tail i)
      _ ≤ B := hb
  exact ⟨he, bPerturb hM hu hi he hsmall⟩

lemma bRate {a M C lo hi : ℝ} (ha : 0 < a) (hM : 0 < M) (hC : 0 ≤ C)
    (hl : 0 < lo) (hh : 0 < hi) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℝ) (k : ℕ), 0 < q → 0 < k →
      lo * q ^ (-1 / (2*(a+1))) ≤ (k:ℝ) →
      (k:ℝ) ≤ hi * q ^ (-1 / (2*(a+1))) →
      (2*(k:ℝ)+1)*(32*M*Real.sqrt q) + C*(k:ℝ)^(-a) ≤ D*q^(a/(2*(a+1))) := by
  refine ⟨96*M*hi + C*lo^(-a), by positivity, ?_⟩
  intro q k hq hk hkl hkh
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hpow := Real.rpow_pos_of_pos hq (-1 / (2*(a+1)))
  have es : -1 / (2*(a+1)) + 1/2 = a / (2*(a+1)) := by field_simp; ring
  have et : (-1 / (2*(a+1))) * (-a) = a / (2*(a+1)) := by ring
  rw [add_mul (96*M*hi)]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ (3 * (hi * q ^ (-1 / (2*(a+1))))) * (32*M*Real.sqrt q) :=
        mul_le_mul_of_nonneg_right (by linarith only [hk1, hkh]) (by positivity)
      _ = 96*M*hi * (q ^ (-1 / (2*(a+1))) * Real.sqrt q) := by ring
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq, es]
  · calc
      _ ≤ C * (lo * q ^ (-1 / (2*(a+1)))) ^ (-a) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (mul_pos hl hpow) hkl (neg_nonpos.mpr ha.le)) hC
      _ = _ := by rw [Real.mul_rpow hl.le hpow.le, ← Real.rpow_mul hq.le, et, mul_assoc]

open Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

-- [REPAIR] IMPLICIT_GUARD: use the regime stated in the abstract and Sec. 2:
-- n,p grow, q = log p / n tends to zero. Positive bandwidth and fixed
-- positive comparison constants express the two sides of the asymptotic order.
-- [REPAIR] SAFE_GENERALIZATION: M = 1/ε₀. For Gaussian rows, projection on eⱼ
-- and eⱼ ± eₗ gives bLaw. Their squared lengths are 1 and at most 4, so the
-- variance bounds follow from the upper spectral bound. The lower bound
-- gives invertibility and inverse L2 norm ≤ M. We use just these consequences,
-- independence and the tail at the chosen bandwidth, not the whole class.
-- [REPAIR] SAFE_GENERALIZATION: uniformly for all sufficiently small q,
-- simultaneous L2 operator bounds hold except on an event of outer
-- probability ≤ 6/p², tending to zero as p grows. Singular estimates count
-- as failures. The two O_P statements in (10) need not have equal errors.
-- [REPAIR] IMPLICIT_GUARD: α > 0 is the decay regime of (5), (10) and the consistency remark after Theorem 1. The display (5) alone does not specify the sign. No assertion for nondecaying tails.
-- [REPAIR] IMPLICIT_GUARD: C ≥ 0 follows from the nonnegative tail. As n,p grow, n > 0 and p > 1 hold eventually. The positive bandwidth lower bound then forces k > 0.
def claim_1 : Prop :=
  ∀ a M C lo hi : ℝ, 0 < a → 0 < M → 0 ≤ C → 0 < lo → 0 < hi →
  ∃ D H : ℝ, 0 < D ∧ 0 < H ∧
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ (n p k : ℕ), 0 < n → 1 < p → 0 < k → k < p →
      q = Real.log p / n →
      lo * q ^ (-1 / (2*(a+1))) ≤ (k:ℝ) → (k:ℝ) ≤ hi * q ^ (-1 / (2*(a+1))) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin n → Ω → Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ),
      bLaw P X S M → S.IsSymm → IsUnit S → ‖S⁻¹‖ ≤ M →
      bTail S k (C*(k:ℝ)^(-a)) →
      P.real {w | ¬ (‖bCut (bCov X w) k - S‖ ≤ D*q^(a/(2*(a+1))) ∧
        IsUnit (bCut (bCov X w) k) ∧
        ‖(bCut (bCov X w) k)⁻¹ - S⁻¹‖ ≤ H*q^(a/(2*(a+1))))} ≤ 6/(p:ℝ)^2

theorem prove_claim_1 : claim_1 := by
  intro a M C lo hi ha hM hc hl hh
  obtain ⟨D,hD,rate⟩ := bRate ha hM hc hl hh
  refine ⟨D, 2*M^2*D, hD, by positivity, ?_⟩
  let v := a / (2*(a+1))
  have hv : 0 < v := by unfold v; positivity
  have tend : Tendsto (fun q : ℝ => M*(D*q^v)) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    have ht := (Real.continuousAt_rpow_const 0 v (.inr hv.le)).tendsto
    simpa [Real.zero_rpow hv.ne'] using
      ((ht.const_mul D).const_mul M).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have rt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt
      (s := Set.Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, tend.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    rt.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with q hq hb hr
  have hpos : 0 < q := hq
  intro n p k hn hp hk _ he low high Ω _ P _ X S law hs hu hi tail
  have heq : (n:ℝ) * Real.sqrt q ^ 2 = Real.log p := by
    rw [Real.sq_sqrt hpos.le,he, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  apply le_trans _ (bUniform hn (Nat.zero_lt_of_lt hp) hM (Real.sqrt_pos.2 hpos)
    (le_of_lt hr) heq law)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w fail
  by_contra h
  have good : ∀ i j, |bCov X w i j - S i j| ≤ 32*M*Real.sqrt q :=
    fun i j => le_of_not_gt fun bad => h ⟨i,j,bad⟩
  have sym : (bCov X w).IsSymm := by
    change (bCov X w).transpose = bCov X w
    ext i j
    simp [bCov,mul_comm]
  obtain ⟨b,u,r⟩ := bMat hM (by positivity) (by positivity) hs sym hu hi tail good
    (rate q k hpos hk low high) (le_of_lt hb)
  exact fail ⟨b,u,by simpa only [mul_assoc] using r⟩

end Audit.A11466
