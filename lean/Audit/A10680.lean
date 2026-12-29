import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10680

open Finset Real

-- Binomial probabilities and cumulative probabilities, indexed from zero.
noncomputable def bin56 (n : ℕ) (x : ℝ) (s : ℕ) : ℝ :=
  (n.choose s : ℝ) * x^s * (1-x)^(n-s)

noncomputable def cdf56 (n : ℕ) (x : ℝ) (s : ℕ) : ℝ :=
  ∑ k ∈ range (s+1), bin56 n x k

noncomputable def rho56 (x y : ℝ) : ℝ :=
  Real.sqrt (x*y) + Real.sqrt ((1-x)*(1-y))

-- For 0 ≤ s ≤ n, these are the CDF and density of Beta(s+1,n-s+1).
noncomputable def beta56 (n s : ℕ) (x : ℝ) : ℝ :=
  1 - cdf56 (n+1) x s

noncomputable def density56 (n s : ℕ) (x : ℝ) : ℝ :=
  ((n:ℝ)+1) * bin56 n x s

noncomputable def odds56 (n : ℕ) (y : ℝ) (s : ℕ) : ℝ :=
  (1 - cdf56 (n+1) y s) / cdf56 (n+1) y s

noncomputable def trial56 (n : ℕ) (p : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ s ∈ range (n+1), bin56 n p s * g s

noncomputable def noise56 (p y : ℝ) : ℝ := (p-y)^2 / (4*(1-y))


theorem binNonneg56 (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (s : ℕ) :
    0 ≤ bin56 n x s :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _))
    (pow_nonneg (sub_nonneg.mpr hx1) _)

theorem binPos56 {n : ℕ} {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {s : ℕ} (hs : s ≤ n) :
    0 < bin56 n x s :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hs)) (pow_pos hx _))
    (pow_pos (sub_pos.mpr hx1) _)

theorem binSum56 (n : ℕ) (x : ℝ) : ∑ s ∈ range (n+1), bin56 n x s = 1 := by
  calc
    ∑ s ∈ range (n+1), bin56 n x s =
        ∑ s ∈ range (n+1), x^s * (1-x)^(n-s) * (n.choose s : ℝ) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [bin56, mul_assoc, mul_comm (n.choose s : ℝ)]
    _ = (x + (1-x))^n := (add_pow x (1-x) n).symm
    _ = 1 := by rw [show x + (1-x) = 1 by ring, one_pow]

theorem cdfPos56 (n : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (s : ℕ) :
    0 < cdf56 n x s := by
  unfold cdf56
  exact Finset.sum_pos' (fun k _ => binNonneg56 n hx.le hx1.le k)
    ⟨0, mem_range.mpr (Nat.zero_lt_succ s), binPos56 hx hx1 (Nat.zero_le n)⟩

theorem cdfMem56 (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) {s : ℕ} (hs : s ≤ n) :
    cdf56 n x s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cdf56
  refine ⟨Finset.sum_nonneg (fun k _ => binNonneg56 n hx hx1 k), ?_⟩
  calc
    ∑ k ∈ range (s+1), bin56 n x k ≤ ∑ k ∈ range (n+1), bin56 n x k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hs))
        (fun k _ _ => binNonneg56 n hx hx1 k)
    _ = 1 := binSum56 n x



theorem betaStepDeriv56 (n s : ℕ) :
    beta56 n (s+1) = fun t => beta56 n s t - bin56 (n+1) t (s+1) := by
  funext t
  unfold beta56 cdf56
  rw [sum_range_succ, sub_add_eq_sub_sub]

-- The product rule gives consecutive densities without dividing by t or 1-t.
theorem binStepDeriv56 (n s : ℕ) (x : ℝ) :
    HasDerivAt (fun t => bin56 (n+1) t (s+1))
      (density56 n s x - density56 n (s+1) x) x := by
  have h₁ : ((n:ℝ)+1) * (n.choose s : ℝ) =
      ((n+1).choose (s+1) : ℝ) * ((s+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n s
  have h₂ : ((n:ℝ)+1) * (n.choose (s+1) : ℝ) =
      ((n+1).choose (s+1) : ℝ) * ((n-s : ℕ) : ℝ) := by
    have h := Nat.choose_mul_succ_eq n (s+1)
    rw [Nat.add_sub_add_right] at h
    rw [mul_comm]
    exact_mod_cast h
  have d := ((hasDerivAt_pow (s+1) x).const_mul ((n+1).choose (s+1) : ℝ)).mul
    (((hasDerivAt_id' x).const_sub 1).pow (n-s))
  simp only [bin56, Nat.add_sub_add_right]
  apply d.congr_deriv
  simp only [density56, bin56, Pi.pow_apply, Nat.add_sub_cancel, Nat.sub_sub]
  rw [← mul_assoc _ ((n.choose s : ℝ) * x^s), ← mul_assoc _ (n.choose s : ℝ),
    ← mul_assoc _ ((n.choose (s+1) : ℝ) * x^(s+1)), ← mul_assoc _ (n.choose (s+1) : ℝ),
    h₁, h₂]
  ring

theorem betaDeriv56 {n s : ℕ} (hs : s ≤ n) (x : ℝ) :
    HasDerivAt (beta56 n s) (density56 n s x) x := by
  induction s with
  | zero =>
    have h : beta56 n 0 = fun t => 1 - (1-t)^(n+1) := by
      funext t
      simp [beta56, cdf56, bin56]
    rw [h]
    apply ((((hasDerivAt_id' x).const_sub 1).pow (n+1)).const_sub 1).congr_deriv
    simp [density56, bin56]
  | succ s ih =>
    rw [betaStepDeriv56]
    apply ((ih (Nat.le_of_succ_le hs)).sub (binStepDeriv56 n s x)).congr_deriv
    ring

theorem betaZero56 {n s : ℕ} (hs : s ≤ n) : beta56 n s 0 = 0 := by
  induction s with
  | zero => simp [beta56, cdf56, bin56]
  | succ s ih =>
    rw [betaStepDeriv56]
    simp [ih (Nat.le_of_succ_le hs), bin56]

theorem betaOne56 {n s : ℕ} (hs : s ≤ n) : beta56 n s 1 = 1 := by
  have h : cdf56 (n+1) 1 s = 0 := by
    refine sum_eq_zero ?_
    intro k hk
    have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hk' : n+1-k ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (hks.trans hs)))
    simp [bin56, zero_pow hk']
  simp [beta56, h]



-- For independent continuous Beta draws, the chance that arm i wins is
-- its posterior density integrated against the CDFs of all competitors.
noncomputable def win56 {K : ℕ} (n s : Fin K → ℕ) (i : Fin K) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    density56 (n i) (s i) x * ∏ b ∈ univ.erase i, beta56 (n b) (s b) x


theorem betaCont56 {n s : ℕ} (hs : s ≤ n) : Continuous (beta56 n s) :=
  continuous_iff_continuousAt.mpr fun x => (betaDeriv56 hs x).continuousAt

theorem densityCont56 (n s : ℕ) : Continuous (density56 n s) := by
  unfold density56 bin56
  fun_prop

theorem densityNonneg56 (n s : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ density56 n s x := by
  unfold density56
  exact mul_nonneg (by positivity) (binNonneg56 n hx.1 hx.2 s)

theorem densityInt56 {n s : ℕ} (hs : s ≤ n) (a b : ℝ) :
    (∫ x in a..b, density56 n s x) = beta56 n s b - beta56 n s a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => betaDeriv56 hs x)
    ((densityCont56 n s).intervalIntegrable a b)

theorem betaMono56 {n s : ℕ} (hs : s ≤ n) :
    MonotoneOn (beta56 n s) (Set.Icc 0 1) := by
  intro a ha b hb hab
  rw [← sub_nonneg, ← densityInt56 hs]
  exact intervalIntegral.integral_nonneg hab fun _ hx =>
    densityNonneg56 n s ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩

theorem betaMem56 {n s : ℕ} (hs : s ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    beta56 n s x ∈ Set.Icc (0:ℝ) 1 := by
  have h := cdfMem56 (n+1) hx.1 hx.2 (hs.trans (Nat.le_succ n))
  exact ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩


-- Split the winning probability at y. Below y the other draws must all
-- be at most y, and above y that condition suffices for i to win.
theorem boundsWin56 {K : ℕ} (n s : Fin K → ℕ) (h : ∀ i, s i ≤ n i)
    (i : Fin K) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    cdf56 (n i + 1) y (s i) * (∏ j ∈ univ.erase i, beta56 (n j) (s j) y) ≤
      win56 n s i ∧
    win56 n s i ≤ cdf56 (n i + 1) y (s i) + ∏ j, beta56 (n j) (s j) y := by
  let d := density56 (n i) (s i)
  let g := fun x => ∏ j ∈ univ.erase i, beta56 (n j) (s j) x
  let f := fun x => d x * g x
  have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy, hy1⟩
  have hd : Continuous d := densityCont56 _ _
  have hg : Continuous g :=
    continuous_finsetProd (f := fun j => beta56 (n j) (s j)) (univ.erase i)
      (fun j _ => betaCont56 (h j))
  have hf : Continuous f := hd.mul hg
  have hm : MonotoneOn g (Set.Icc 0 1) := by
    intro x hx z hz hxz
    exact Finset.prod_le_prod₀ (fun j _ => (betaMem56 (h j) hx).1)
      (fun j _ => betaMono56 (h j) hx hz hxz)
  have hgI (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : g x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg (fun j _ => (betaMem56 (h j) hx).1),
     Finset.prod_le_one₀ (fun j _ => (betaMem56 (h j) hx).1)
       (fun j _ => (betaMem56 (h j) hx).2)⟩
  have htail : (∫ x in y..1, d x) = cdf56 (n i + 1) y (s i) := by
    dsimp only [d]
    rw [densityInt56 (h i), betaOne56 (h i), beta56, sub_sub_cancel]
  have hsplit : (∫ x in 0..y, f x) + (∫ x in y..1, f x) = win56 n s i :=
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 y)
      (hf.intervalIntegrable y 1)
  rw [← hsplit]
  constructor
  · have hz : 0 ≤ ∫ x in 0..y, f x := by
      refine intervalIntegral.integral_nonneg hy fun x hx => ?_
      have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hy1⟩
      exact mul_nonneg (densityNonneg56 (n i) (s i) hxI) (hgI x hxI).1
    refine le_trans ?_ (le_add_of_nonneg_left hz)
    change cdf56 (n i + 1) y (s i) * g y ≤ ∫ x in y..1, f x
    rw [← htail, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hy1
      ((hd.mul continuous_const).intervalIntegrable y 1) (hf.intervalIntegrable y 1)
      fun x hx => ?_
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.trans hx.1, hx.2⟩
    exact mul_le_mul_of_nonneg_left (hm hyI hxI hx.1) (densityNonneg56 (n i) (s i) hxI)
  · rw [add_comm (cdf56 (n i + 1) y (s i))]
    refine add_le_add ?_ ?_
    · calc
        (∫ x in 0..y, f x) ≤ ∫ x in 0..y, d x * g y := by
          refine intervalIntegral.integral_mono_on hy (hf.intervalIntegrable 0 y)
            ((hd.mul continuous_const).intervalIntegrable 0 y) fun x hx => ?_
          have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hy1⟩
          exact mul_le_mul_of_nonneg_left (hm hxI hyI hx.2) (densityNonneg56 (n i) (s i) hxI)
        _ = beta56 (n i) (s i) y * g y := by
          rw [intervalIntegral.integral_mul_const]
          dsimp only [d]
          rw [densityInt56 (h i), betaZero56 (h i), sub_zero]
        _ = ∏ j, beta56 (n j) (s j) y :=
          Finset.mul_prod_erase univ (fun j => beta56 (n j) (s j) y) (mem_univ i)
    · rw [← htail]
      refine intervalIntegral.integral_mono_on hy1 (hf.intervalIntegrable y 1)
        (hd.intervalIntegrable y 1) fun x hx => ?_
      have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.trans hx.1, hx.2⟩
      exact mul_le_of_le_one_right (densityNonneg56 (n i) (s i) hxI) (hgI x hxI).2

theorem winOdds56 {K : ℕ} (n s : Fin K → ℕ) (h : ∀ i, s i ≤ n i)
    (a b : Fin K) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    win56 n s a ≤ cdf56 (n a + 1) y (s a) + win56 n s b * odds56 (n b) y (s b) := by
  have hp := cdfPos56 (n b + 1) hy hy1 (s b)
  have hb : 0 ≤ beta56 (n b) (s b) y := (betaMem56 (h b) ⟨hy.le, hy1.le⟩).1
  have ho : 0 ≤ odds56 (n b) y (s b) := div_nonneg hb hp.le
  have hc : cdf56 (n b + 1) y (s b) * odds56 (n b) y (s b) = beta56 (n b) (s b) y :=
    mul_div_cancel₀ _ hp.ne'
  refine (boundsWin56 n s h a hy.le hy1.le).2.trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (boundsWin56 n s h b hy.le hy1.le).1 ho)
  rw [mul_right_comm (cdf56 (n b + 1) y (s b)), hc,
    Finset.mul_prod_erase univ (fun j => beta56 (n j) (s j) y) (mem_univ b)]


theorem winNonneg56 {K : ℕ} (n s : Fin K → ℕ) (h : ∀ i, s i ≤ n i) (a : Fin K) :
    0 ≤ win56 n s a := by
  unfold win56
  refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
  exact mul_nonneg (densityNonneg56 _ _ hx)
    (Finset.prod_nonneg fun i _ => (betaMem56 (h i) hx).1)

-- The sum of the winning densities is the derivative of the CDF of the maximum.
theorem sumWin56 {K : ℕ} (n s : Fin K → ℕ) (h : ∀ i, s i ≤ n i) (b : Fin K) :
    ∑ i, win56 n s i = 1 := by
  let g : Fin K → ℝ → ℝ := fun i x =>
    density56 (n i) (s i) x * ∏ j ∈ univ.erase i, beta56 (n j) (s j) x
  have hc (i : Fin K) : Continuous (g i) :=
    (densityCont56 (n i) (s i)).mul (continuous_finsetProd
      (f := fun j : Fin K => beta56 (n j) (s j)) (univ.erase i)
      fun j _ => betaCont56 (h j))
  have hd (x : ℝ) : HasDerivAt (fun t => ∏ i, beta56 (n i) (s i) t) (∑ i, g i x) x := by
    have hp := HasDerivAt.fun_finsetProd (u := univ)
      (f := fun i : Fin K => beta56 (n i) (s i))
      (f' := fun i => density56 (n i) (s i) x) (x := x)
      (fun i _ => betaDeriv56 (h i) x)
    apply hp.congr_deriv
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (smul_eq_mul _ _).trans (mul_comm _ _)
  have h₀ : (∏ i, beta56 (n i) (s i) 0) = 0 :=
    Finset.prod_eq_zero (mem_univ b) (betaZero56 (h b))
  have h₁ : (∏ i, beta56 (n i) (s i) 1) = 1 :=
    Finset.prod_eq_one fun i _ => betaOne56 (h i)
  calc
    ∑ i, win56 n s i = ∫ x in (0 : ℝ)..1, ∑ i, g i x :=
      (intervalIntegral.integral_finsetSum (s := univ) (f := g)
        (fun i _ => (hc i).intervalIntegrable 0 1)).symm
    _ = (∏ i, beta56 (n i) (s i) 1) - (∏ i, beta56 (n i) (s i) 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((continuous_finsetSum (f := g) univ (fun i _ => hc i)).intervalIntegrable 0 1)
    _ = 1 := by rw [h₀, h₁, sub_zero]


-- Expected future charges when this arm is drawn repeatedly until T.
noncomputable def pot56 (T : ℕ) (p : ℝ) (g : ℕ → ℕ → ℝ) (n s : ℕ) : ℝ :=
  ∑ j ∈ range T,
    if n ≤ j then trial56 (j-n) p (fun r => g j (s+r)) else 0

noncomputable def highCharge56 (L : ℕ) (y : ℝ) (n s : ℕ) : ℝ :=
  if L ≤ n then cdf56 (n+1) y s else 0

noncomputable def lowCharge56 (y : ℝ) (n s : ℕ) : ℝ := odds56 n y s

noncomputable def upper56 (T L t : ℕ) (p u y : ℝ) (j k n s : ℕ) : ℝ :=
  pot56 T p (lowCharge56 y) j k + ((L - n : ℕ) : ℝ) +
    (t:ℝ) * pot56 T u (highCharge56 L y) n s


-- Average the one-step bound using the actual posterior winning weights.
-- The threshold comparison follows the idea of Agrawal and Goyal (2013),
-- Lemma 1. The weighted potentials are finite sums, not stopping times.
theorem avg56 {K L : ℕ} (n s : Fin K → ℕ) (h : ∀ i, s i ≤ n i)
    (a b : Fin K) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) (V : ℝ) :
    (∑ i, win56 n s i * (V - (if i = b then odds56 (n b) y (s b) else 0) +
        (if i = a ∧ L ≤ n a then 1 else 0) - highCharge56 L y (n a) (s a))) ≤ V := by
  have term (j : Fin K) (x : ℝ) :
      (∑ i, win56 n s i * (if i = j then x else 0)) = win56 n s j * x := by
    simp [mul_ite]
  simp_rw [show ∀ i : Fin K, (if i = a ∧ L ≤ n a then (1:ℝ) else 0) =
        (if i = a then (if L ≤ n a then 1 else 0) else 0) from by
      intro i; by_cases hi : i = a <;> simp [hi]]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [term,term, ← Finset.sum_mul, ← Finset.sum_mul, sumWin56 n s h b]
  simp only [one_mul]
  by_cases hL : L ≤ n a
  · simp only [hL, ite_true, highCharge56, mul_one]
    linarith only [winOdds56 n s h a b hy hy1]
  · simp only [hL, ite_false, highCharge56, mul_zero, add_zero, sub_zero]
    exact sub_le_self _ (mul_nonneg (winNonneg56 n s h b)
      (div_nonneg (show 0 ≤ beta56 (n b) (s b) y from
        (betaMem56 (h b) ⟨hy.le,hy1.le⟩).1)
        (cdfPos56 (n b + 1) hy hy1 (s b)).le))


-- Pascal's identity, also valid past the support of the binomial weights.
theorem binStepRec56 (n : ℕ) (p : ℝ) (s : ℕ) :
    bin56 (n+1) p (s+1) = (1-p) * bin56 n p (s+1) + p * bin56 n p s := by
  unfold bin56
  rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right, pow_succ p]
  by_cases h : s + 1 ≤ n
  · have hs : n - s = n - (s + 1) + 1 := by omega
    rw [hs, pow_succ (1-p)]
    ring
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero]
    ring

-- The weighted finite sum admits a common recursion for CDFs and expectations.
theorem sumStepRec56 (n : ℕ) (p : ℝ) (g : ℕ → ℝ) (s : ℕ) :
    (∑ k ∈ range (s+1), bin56 (n+1) p k * g k) =
      (1-p) * (∑ k ∈ range (s+1), bin56 n p k * g k) +
      p * ∑ k ∈ range s, bin56 n p k * g (k+1) := by
  induction s with
  | zero =>
    have hz : bin56 (n+1) p 0 = (1-p) * bin56 n p 0 := by
      simp [bin56, pow_succ, mul_comm]
    simp [hz, mul_assoc]
  | succ s ih =>
    rw [sum_range_succ _ (s+1), ih,
        sum_range_succ (fun k => bin56 n p k * g k) (s+1),
        sum_range_succ (fun k => bin56 n p k * g (k+1)) s, binStepRec56]
    ring

theorem trialRec56 (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    trial56 (n+1) p g =
      (1-p) * trial56 n p g + p * trial56 n p (fun s => g (s+1)) := by
  unfold trial56
  rw [sumStepRec56, sum_range_succ (fun k => bin56 n p k * g k) (n+1)]
  have hz : bin56 n p (n+1) = 0 := by simp [bin56]
  rw [hz, zero_mul, add_zero]

theorem cdfRec56 (n : ℕ) (p : ℝ) (s : ℕ) :
    cdf56 (n+1) p s = (1-p) * cdf56 n p s + p * ∑ k ∈ range s, bin56 n p k := by
  simpa only [cdf56, mul_one] using sumStepRec56 n p (fun _ => 1) s

theorem meanBin56 (n : ℕ) (p : ℝ) :
    (∑ s ∈ range (n+1), bin56 n p s * (s:ℝ)) = (n:ℝ)*p := by
  have hconst (k : ℕ) : trial56 k p (fun _ => 1) = 1 := by
    induction k with
    | zero => simp [trial56, bin56]
    | succ k ih =>
      rw [trialRec56, ih]
      ring
  change trial56 n p (fun s => (s:ℝ)) = (n:ℝ)*p
  induction n with
  | zero => simp [trial56]
  | succ n ih =>
    have hshift : trial56 n p (fun s => ((s+1:ℕ):ℝ)) =
        trial56 n p (fun s => (s:ℝ)) + trial56 n p (fun _ => 1) := by
      simp only [trial56, Nat.cast_add, Nat.cast_one, mul_add, sum_add_distrib]
    rw [trialRec56, hshift, ih, hconst, Nat.cast_succ]
    ring


theorem potRec56 {T n : ℕ} (p : ℝ) (g : ℕ → ℕ → ℝ) (s : ℕ) (hn : n < T) :
    pot56 T p g n s = g n s +
      ((1-p) * pot56 T p g (n+1) s + p * pot56 T p g (n+1) (s+1)) := by
  have hnow : g n s = ∑ j ∈ range T, if j = n then g n s else 0 := by
    simp [hn]
  unfold pot56
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hnow,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j n with hj | hj | hj
  · have hlt : j < n + 1 := Nat.lt_succ_of_lt hj
    simp [not_le.mpr hj, not_le.mpr hlt, hj.ne]
  · subst j
    simp [trial56, bin56]
  · have hstep : n + 1 ≤ j := hj
    have hd : j - n = j - (n+1) + 1 := by omega
    have hshift : (fun r => g j (s + (r+1))) = (fun r => g j (s+1+r)) := by
      funext r
      rw [Nat.add_right_comm s 1 r, Nat.add_assoc]
    simp only [ite_eq_left hj.le, ite_eq_right (Ne.symm hj.ne), ite_eq_left hstep, zero_add]
    rw [hd, trialRec56, hshift]

theorem potNonneg56 {T n s : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (g : ℕ → ℕ → ℝ) (hg : ∀ j k, k ≤ j → 0 ≤ g j k) (hs : s ≤ n) :
    0 ≤ pot56 T p g n s := by
  unfold pot56
  refine Finset.sum_nonneg fun j _ => ?_
  split
  next hj =>
    unfold trial56
    refine Finset.sum_nonneg fun r hr => ?_
    have hr' := mem_range.mp hr
    exact mul_nonneg (binNonneg56 (j-n) hp hp1 r) (hg j (s+r) (by omega))
  next => exact le_rfl

theorem potHere56 {T n s : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (g : ℕ → ℕ → ℝ) (hg : ∀ j k, k ≤ j → 0 ≤ g j k) (hs : s ≤ n) (hn : n < T) :
    g n s ≤ pot56 T p g n s := by
  rw [potRec56 p g s hn]
  exact le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hp1) (potNonneg56 hp hp1 g hg (Nat.le_succ_of_le hs)))
    (mul_nonneg hp (potNonneg56 hp hp1 g hg (Nat.succ_le_succ hs))))


def inc56 {K : ℕ} (n : Fin K → ℕ) (i : Fin K) : Fin K → ℕ :=
  fun j => if j = i then n j + 1 else n j

-- Expected number of pulls of a in t more steps, from trial counts n
-- and success counts s, after integrating out independent Bernoulli trials.
noncomputable def pulls56 {K : ℕ} (p : Fin K → ℝ) (a : Fin K) :
    ℕ → (Fin K → ℕ) → (Fin K → ℕ) → ℝ
  | 0, _, _ => 0
  | t+1, n, s => ∑ i : Fin K, win56 n s i *
      ((if i = a then 1 else 0) +
        ((1-p i) * pulls56 p a t (inc56 n i) s +
          p i * pulls56 p a t (inc56 n i) (inc56 s i)))


-- Conditioning on the outcome of arm i changes the potential of arm j
-- only when the two indices coincide.
theorem updateDrift56 {K T : ℕ} (p : Fin K → ℝ) (i j : Fin K) (n s : Fin K → ℕ)
    (g : ℕ → ℕ → ℝ) (hn : n j < T) :
    (1 - p i) * pot56 T (p j) g (inc56 n i j) (s j) +
      p i * pot56 T (p j) g (inc56 n i j) (inc56 s i j) =
    pot56 T (p j) g (n j) (s j) - (if i = j then g (n j) (s j) else 0) := by
  by_cases hij : i = j
  · subst i
    simp [inc56]
    rw [potRec56 (p j) g (s j) hn]
    ring
  · simp [inc56, hij, Ne.symm hij]
    ring

theorem upperBase56 {T L : ℕ} {p u y : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hy : 0 < y) (hy1 : y < 1) (j k n s : ℕ) (hk : k ≤ j) :
    0 ≤ upper56 T L 0 p u y j k n s := by
  have hg (m r : ℕ) (hr : r ≤ m) : 0 ≤ lowCharge56 y m r :=
    div_nonneg (sub_nonneg.mpr (cdfMem56 (m+1) hy.le hy1.le (Nat.le_succ_of_le hr)).2)
      (cdfPos56 (m+1) hy hy1 r).le
  rw [upper56, Nat.cast_zero, zero_mul, add_zero]
  exact add_nonneg (potNonneg56 hp.1 hp.2 _ hg hk) (Nat.cast_nonneg _)

theorem drift56 {K T t L : ℕ} (p : Fin K → ℝ) (a b i : Fin K) (n s : Fin K → ℕ)
    {y : ℝ} (hy : 0 < y) (hy1 : y < 1) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ j, s j ≤ n j) (hn : ∀ j, n j < T) :
    (if i = a then (1:ℝ) else 0) +
      ((1-p i) * upper56 T L t (p b) (p a) y (inc56 n i b) (s b) (inc56 n i a) (s a) +
        p i * upper56 T L t (p b) (p a) y (inc56 n i b) (inc56 s i b)
          (inc56 n i a) (inc56 s i a)) ≤
    upper56 T L (t+1) (p b) (p a) y (n b) (s b) (n a) (s a) -
      (if i = b then odds56 (n b) y (s b) else 0) +
      (if i = a ∧ L ≤ n a then 1 else 0) - highCharge56 L y (n a) (s a) := by
  have hbudget : (if i = a then (1:ℝ) else 0) + ((L - inc56 n i a : ℕ) : ℝ) =
      ((L - n a : ℕ) : ℝ) + (if i = a ∧ L ≤ n a then 1 else 0) := by
    by_cases hia : i = a
    · subst i
      by_cases hL : L ≤ n a
      · simp [inc56, hL, Nat.sub_eq_zero_of_le hL,
          Nat.sub_eq_zero_of_le (hL.trans (Nat.le_succ _))]
      · have he : L - n a = 1 + (L - (n a + 1)) := by omega
        simp [inc56, hL, he]
    · simp [inc56, hia, Ne.symm hia]
  have hg (m r : ℕ) (_hr : r ≤ m) : 0 ≤ highCharge56 L y m r := by
    unfold highCharge56
    split
    · exact (cdfPos56 _ hy hy1 _).le
    · exact le_rfl
  have hhere := potHere56 (hp a).1 (hp a).2 _ hg (hs a) (hn a)
  have hb := updateDrift56 p i b n s (lowCharge56 y) (hn b)
  have ha := updateDrift56 p i a n s (highCharge56 L y) (hn a)
  have hz : 0 ≤ (if i = a then highCharge56 L y (n a) (s a) else 0) :=
    ite_nonneg (hg _ _ (hs a)) le_rfl
  have hscaled := mul_le_mul_of_nonneg_left (ha.le.trans (sub_le_self _ hz))
    (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  unfold upper56
  rw [Nat.cast_succ, show odds56 (n b) y (s b) = lowCharge56 y (n b) (s b) from rfl]
  linarith only [hbudget, hhere, hb, hscaled]


theorem pullsUpper56 {K T L : ℕ} (p : Fin K → ℝ) (a b : Fin K)
    {y : ℝ} (hy : 0 < y) (hy1 : y < 1) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (t : ℕ) (n s : Fin K → ℕ) (hs : ∀ j, s j ≤ n j) (hn : ∀ j, n j + t ≤ T) :
    pulls56 p a t n s ≤ upper56 T L t (p b) (p a) y (n b) (s b) (n a) (s a) := by
  induction t generalizing n s with
  | zero =>
    rw [pulls56]
    exact upperBase56 (hp b) hy hy1 _ _ _ _ (hs b)
  | succ t ih =>
    rw [pulls56]
    refine le_trans ?_ (avg56 (L := L) n s hs a b hy hy1 _)
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (winNonneg56 n s hs i)
    have step (j : Fin K) : n j < T := by specialize hn j; omega
    have less (j : Fin K) : inc56 n i j + t ≤ T := by
      specialize hn j
      unfold inc56
      split <;> omega
    have h1 (j : Fin K) : s j ≤ inc56 n i j := by
      specialize hs j
      unfold inc56
      split <;> omega
    have h2 (j : Fin K) : inc56 s i j ≤ inc56 n i j := by
      specialize hs j
      unfold inc56
      split <;> omega
    refine le_trans ?_ (drift56 (T := T) (t := t) (L := L) p a b i n s hy hy1 hp hs step)
    exact add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left (ih (inc56 n i) s h1 less) (sub_nonneg.mpr (hp i).2))
      (mul_le_mul_of_nonneg_left (ih (inc56 n i) (inc56 s i) h2 less) (hp i).1))



open MeasureTheory

abbrev Reward56 := Set.Icc (0:ℝ) 1

noncomputable def mean56 (ν : Measure Reward56) : ℝ := ∫ r, (r:ℝ) ∂ν

-- Algorithm 2. Each call uses the same arm law independently. For a
-- reward r, update the posterior as a success with probability r.
noncomputable def plays56 {K : ℕ} (ν : Fin K → Measure Reward56) (a : Fin K) :
    ℕ → (Fin K → ℕ) → (Fin K → ℕ) → ℝ
  | 0, _, _ => 0
  | t+1, n, s => ∑ i : Fin K, win56 n s i *
      ((if i = a then 1 else 0) +
        (∫ r, ((1-(r:ℝ)) * plays56 ν a t (inc56 n i) s +
          (r:ℝ) * plays56 ν a t (inc56 n i) (inc56 s i)) ∂(ν i)))

noncomputable def regret56 {K : ℕ} (ν : Fin K → Measure Reward56) (b : Fin K)
    (T : ℕ) : ℝ :=
  ∑ a : Fin K, (mean56 (ν b) - mean56 (ν a)) * plays56 ν a T 0 0


theorem integrableBern56 (ν : Measure Reward56) [IsProbabilityMeasure ν] :
    Integrable (fun r : Reward56 => (r : ℝ)) ν := by
  refine (integrable_const (μ := ν) (1 : ℝ)).mono' measurable_subtype_coe.aestronglyMeasurable ?_
  refine ae_of_all ν fun r => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg r.2.1]
  exact r.2.2

theorem meanMem56 (ν : Measure Reward56) (hv : IsProbabilityMeasure ν) :
    mean56 ν ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mean56
  refine ⟨integral_nonneg (fun r => r.2.1), ?_⟩
  calc
    (∫ r : Reward56, (r : ℝ) ∂ν) ≤ ∫ _ : Reward56, (1 : ℝ) ∂ν :=
      integral_mono (integrableBern56 ν) (integrable_const _) (fun r => r.2.2)
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

-- The two continuation values are fixed before the current reward is drawn.
theorem stepBern56 (ν : Measure Reward56) [IsProbabilityMeasure ν] (x y : ℝ) :
    (∫ r : Reward56, (1 - (r : ℝ)) * x + (r : ℝ) * y ∂ν) =
      (1 - mean56 ν) * x + mean56 ν * y := by
  have hr := integrableBern56 ν
  have ho := integrable_const (μ := ν) (1 : ℝ)
  unfold mean56
  rw [integral_add ((ho.sub' hr).mul_const x) (hr.mul_const y),
    integral_mul_const, integral_mul_const, integral_sub ho hr,
    integral_const, probReal_univ, one_smul]

theorem bernoulli56 {K : ℕ} (ν : Fin K → Measure Reward56)
    (hv : ∀ i, IsProbabilityMeasure (ν i)) (a : Fin K) (t : ℕ) (n s : Fin K → ℕ) :
    plays56 ν a t n s = pulls56 (fun i => mean56 (ν i)) a t n s := by
  induction t generalizing n s with
  | zero => rw [plays56, pulls56]
  | succ t ih =>
    rw [plays56, pulls56]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprob : IsProbabilityMeasure (ν i) := hv i
    rw [stepBern56, ih, ih]


theorem tailSplitCDF56 (n : ℕ) (x : ℝ) {s : ℕ} (hs : s ≤ n+1) :
    (∑ r ∈ range (n+1), if s ≤ r then bin56 n x r else 0) =
      1 - ∑ r ∈ range s, bin56 n x r := by
  have hsmall : (∑ r ∈ range s, bin56 n x r) =
      ∑ r ∈ range (n+1), if r < s then bin56 n x r else 0 := by
    have hset : (range (n+1)).filter (fun r => r < s) = range s := by
      apply Finset.ext
      intro r
      simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hs, h⟩⟩
    rw [← Finset.sum_filter, hset]
  rw [eq_sub_iff_add_eq, hsmall, ← Finset.sum_add_distrib, ← binSum56 n x]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : s ≤ r
  · rw [ite_eq_left hr, ite_eq_right (not_lt.mpr hr), add_zero]
  · rw [ite_eq_right hr, ite_eq_left (lt_of_not_ge hr), zero_add]

-- On the strict upper tail, every outcome contributes at least s+1 to the mean.
theorem markov56 (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) {s : ℕ}
    (hs : s ≤ n) (hm : (n:ℝ)*x ≤ s) : 1 / ((n:ℝ)+1) ≤ cdf56 n x s := by
  have htail : (1 - cdf56 n x s) * ((s:ℝ)+1) ≤ (n:ℝ)*x := by
    rw [cdf56, ← tailSplitCDF56 n x (Nat.succ_le_succ hs), Finset.sum_mul, ← meanBin56 n x]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hr : s+1 ≤ r
    · rw [ite_eq_left hr]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (binNonneg56 n hx hx1 r)
    · rw [ite_eq_right hr, zero_mul]
      exact mul_nonneg (binNonneg56 n hx hx1 r) (Nat.cast_nonneg _)
  have hsmall : 1 ≤ cdf56 n x s * ((s:ℝ)+1) := by linarith
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  exact hsmall.trans (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hs) (le_refl _))
    (cdfMem56 n hx hx1 hs).1)

theorem cdfLower56 (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (s : ℕ) :
    (1 - x) * cdf56 n x s ≤ cdf56 (n+1) x s := by
  rw [cdfRec56]
  exact le_add_of_nonneg_right (mul_nonneg hx (sum_nonneg fun k _ => binNonneg56 n hx hx1 k))

theorem cdfUpper56 (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (s : ℕ) :
    cdf56 (n+1) x s ≤ cdf56 n x s := by
  rw [cdfRec56, cdf56, sum_range_succ]
  linarith [mul_nonneg hx (binNonneg56 n hx hx1 s)]

theorem cdfTail56 (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) {s : ℕ}
    (hs : s ≤ n) :
    1 - cdf56 (n+1) x s ≤ ∑ r ∈ range (n+1), if s ≤ r then bin56 n x r else 0 := by
  rw [tailSplitCDF56 n x (Nat.le_succ_of_le hs), cdfRec56, cdf56, sum_range_succ]
  linarith [mul_nonneg (sub_nonneg.mpr hx1) (binNonneg56 n hx hx1 s)]


theorem aff56 (n : ℕ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 1) :
    (∑ s ∈ range (n+1), Real.sqrt (bin56 n x s * bin56 n y s)) = rho56 x y ^ n := by
  have hx0 := hy.trans hyx.le
  have hx1 := sub_nonneg.mpr hx
  have hy1 := sub_nonneg.mpr (hyx.le.trans hx)
  unfold rho56
  rw [add_pow]
  refine sum_congr rfl ?_
  intro s _
  unfold bin56
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  rw [mul_pow, mul_pow, pow_right_comm (Real.sqrt (x*y)) s 2,
    pow_right_comm (Real.sqrt ((1-x)*(1-y))) (n-s) 2,
    Real.sq_sqrt (mul_nonneg hx0 hy), Real.sq_sqrt (mul_nonneg hx1 hy1),
    mul_pow, mul_pow]
  ring

theorem monoPair56 {n s r : ℕ} {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 1)
    (hs : s ≤ r) (hr : r ≤ n) :
    bin56 n x s * bin56 n y r ≤ bin56 n y s * bin56 n x r := by
  have hx0 := hy.trans hyx.le
  have hx1 := sub_nonneg.mpr hx
  have hy1 := sub_nonneg.mpr (hyx.le.trans hx)
  have hpow := pow_le_pow_left₀ (mul_nonneg hy hx1)
    (show y * (1-x) ≤ x * (1-y) by linarith) (r-s)
  have hsucc (z : ℝ) : z^r = z^s * z^(r-s) := (pow_mul_pow_sub z hs).symm
  have hfail (z : ℝ) : z^(n-s) = z^(n-r) * z^(r-s) := by
    rw [← pow_add, show n-r+(r-s) = n-s by omega]
  let c := (n.choose s : ℝ) * n.choose r * x^s * y^s * (1-x)^(n-r) * (1-y)^(n-r)
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    bin56 n x s * bin56 n y r = c * (y * (1-x))^(r-s) := by
      unfold bin56 c
      rw [hsucc y, hfail (1-x), mul_pow]
      ring
    _ ≤ c * (x * (1-y))^(r-s) := mul_le_mul_of_nonneg_left hpow hc
    _ = bin56 n y s * bin56 n x r := by
      unfold bin56 c
      rw [hsucc x, hfail (1-y), mul_pow]
      ring


theorem noiseBound56 {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 1) :
    0 < noise56 x y ∧ noise56 x y ≤ 1 ∧ noise56 x y ≤ 2 * (1 - rho56 x y) := by
  have hx0 : 0 ≤ x := hy.trans hyx.le
  have hxc : 0 ≤ 1 - x := sub_nonneg.mpr hx
  have hyc : 0 < 1 - y := sub_pos.mpr (hyx.trans_le hx)
  have hd : 0 < 4 * (1 - y) := mul_pos (by norm_num) hyc
  have hgap : 0 < x - y := sub_pos.mpr hyx
  unfold noise56
  refine ⟨div_pos (pow_pos hgap 2) hd, (div_le_iff₀ hd).mpr ?_, ?_⟩
  · calc
      (x - y)^2 = (x - y) * (x - y) := sq _
      _ ≤ 1 * (1 - y) :=
        mul_le_mul (by linarith only [hx, hy]) (by linarith only [hx]) hgap.le zero_le_one
      _ ≤ 1 * (4 * (1 - y)) := by linarith only [hyc]
  · have hfactor : x - y =
        (√(1 - y) + √(1 - x)) * (√(1 - y) - √(1 - x)) := by
      rw [← sq_sub_sq, Real.sq_sqrt hyc.le, Real.sq_sqrt hxc]
      ring
    have hsum : (√(1 - y) + √(1 - x))^2 ≤ 4 * (1 - y) := by
      calc
        _ ≤ (2 * √(1 - y))^2 := pow_le_pow_left₀
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (by linarith only [Real.sqrt_le_sqrt (sub_le_sub_left hyx.le (1 : ℝ))]) 2
        _ = 4 * (1 - y) := by rw [mul_pow, Real.sq_sqrt hyc.le]; norm_num
    calc
      (x - y)^2 / (4 * (1 - y)) ≤ (√(1 - y) - √(1 - x))^2 := by
        apply (div_le_iff₀ hd).mpr
        rw [hfactor, mul_pow, mul_comm ((√(1 - y) - √(1 - x))^2)]
        exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
      _ ≤ (√x - √y)^2 + (√(1 - y) - √(1 - x))^2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      _ = 2 * (1 - rho56 x y) := by
        rw [rho56, Real.sqrt_mul hx0, Real.sqrt_mul hxc, sub_sq, sub_sq,
          Real.sq_sqrt hx0, Real.sq_sqrt hy, Real.sq_sqrt hyc.le, Real.sq_sqrt hxc]
        ring

theorem rhoDecay56 {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 1) (n : ℕ) :
    (rho56 x y ^ n)^2 ≤ Real.exp (-(n : ℝ) * noise56 x y) := by
  have hr0 : 0 ≤ rho56 x y := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr : rho56 x y ≤ Real.exp (-noise56 x y / 2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [(noiseBound56 hy hyx hx).2.2]
  calc
    (rho56 x y ^ n)^2 ≤ (Real.exp (-noise56 x y / 2) ^ n)^2 :=
      pow_le_pow_left₀ (pow_nonneg hr0 _) (pow_le_pow_left₀ hr0 hr n) 2
    _ = Real.exp (-(n : ℝ) * noise56 x y) := by
      rw [← Real.exp_nat_mul, sq, ← Real.exp_add]
      congr 1
      ring


theorem pairCross56 (n : ℕ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 1) :
    (∑ s ∈ range (n+1), ∑ r ∈ range (n+1),
      if s ≤ r then bin56 n x s * bin56 n y r else 0) ≤
    Real.exp (-(n : ℝ) * noise56 x y) := by
  have bx := binNonneg56 n (hy.trans hyx.le) hx
  have by0 := binNonneg56 n hy (hyx.le.trans hx)
  refine le_trans ?_ (rhoDecay56 hy hyx hx n)
  rw [← aff56 n hy hyx hx, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  by_cases hsr : s ≤ r
  · have hp := monoPair56 hy hyx hx hsr (Nat.le_of_lt_succ (mem_range.mp hr))
    rw [ite_eq_left hsr, ← Real.sqrt_mul (mul_nonneg (bx s) (by0 s))]
    apply Real.le_sqrt_of_sq_le
    calc
      (bin56 n x s * bin56 n y r)^2 =
          (bin56 n x s * bin56 n y r) * (bin56 n x s * bin56 n y r) := sq _
      _ ≤ (bin56 n x s * bin56 n y r) * (bin56 n y s * bin56 n x r) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg (bx s) (by0 r))
      _ = (bin56 n x s * bin56 n y s) * (bin56 n x r * bin56 n y r) := by ring
  · rw [ite_eq_right hsr]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)


-- A pointwise likelihood bound that also applies to a zero numerator.
theorem factorLik56 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    q * Real.sqrt (p / q) = Real.sqrt (p * q) ∧
    p ≤ q * Real.exp (2 * (Real.sqrt (p / q) - 1)) := by
  constructor
  · calc
      q * Real.sqrt (p / q) = Real.sqrt (q ^ 2 * (p / q)) := by
        rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]
      _ = Real.sqrt (p * q) := by
        rw [sq, mul_assoc, mul_div_cancel₀ _ hq.ne', mul_comm q p]
  · have h : Real.sqrt (p / q) ≤ Real.exp (Real.sqrt (p / q) - 1) := by
      simpa only [sub_add_cancel] using Real.add_one_le_exp (Real.sqrt (p / q) - 1)
    calc
      p = q * Real.sqrt (p / q) ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hp hq.le), mul_div_cancel₀ _ hq.ne']
      _ ≤ q * Real.exp (Real.sqrt (p / q) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2) hq.le
      _ = q * Real.exp (2 * (Real.sqrt (p / q) - 1)) := by
        rw [two_mul, Real.exp_add, sq]

theorem low56 {n s : ℕ} {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x ≤ 1)
    (hs : s ≤ n) (hsy : (s : ℝ) ≤ (n : ℝ) * y) :
    bin56 n x s ≤ bin56 n y s * Real.exp ((n : ℝ) * (2 * (rho56 x y - 1))) := by
  have hx0 := (hy.trans hyx).le
  have hx1 := sub_nonneg.mpr hx
  have hy1 := sub_pos.mpr (hyx.trans_le hx)
  let A := Real.sqrt (x / y)
  let B := Real.sqrt ((1 - x) / (1 - y))
  have ha : 1 ≤ A := Real.one_le_sqrt.mpr ((one_le_div hy).mpr hyx.le)
  have hb : B ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one hy1).mpr (sub_le_sub_left hyx.le 1))
  obtain ⟨hA, hxA⟩ := factorLik56 hx0 hy
  obtain ⟨hB, hxB⟩ := factorLik56 hx1 hy1
  have hrho : y * A + (1 - y) * B = rho56 x y := congrArg₂ (· + ·) hA hB
  have hw : (s : ℝ) * (2 * (A - 1)) + ((n - s : ℕ) : ℝ) * (2 * (B - 1)) ≤
      (n : ℝ) * (2 * (rho56 x y - 1)) := by
    rw [← hrho, Nat.cast_sub hs]
    linarith only [mul_nonneg (sub_nonneg.mpr hsy) (sub_nonneg.mpr (hb.trans ha))]
  have hbin : 0 ≤ bin56 n y s :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.le _)) (pow_nonneg hy1.le _)
  calc
    bin56 n x s ≤ (n.choose s : ℝ) * (y * Real.exp (2 * (A - 1))) ^ s *
        ((1 - y) * Real.exp (2 * (B - 1))) ^ (n - s) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxA s) (Nat.cast_nonneg _))
        (pow_le_pow_left₀ hx1 hxB (n - s)) (pow_nonneg hx1 _) (by positivity)
    _ = bin56 n y s * Real.exp ((s : ℝ) * (2 * (A - 1)) +
        ((n - s : ℕ) : ℝ) * (2 * (B - 1))) := by
      rw [bin56, mul_pow, mul_pow, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) hbin


-- Below the mean use the point mass at s. Above it retain the upper tail
-- so that all pairs (s,r) can be summed in one crossing estimate.
theorem termOdds56 {n s : ℕ} {p y : ℝ} (hy : 0 < y) (hyp : y < p) (hp : p ≤ 1)
    (hs : s ≤ n) :
    bin56 n p s * odds56 n y s ≤ Real.exp (-(n:ℝ) * noise56 p y) / (1-y) +
      ((n:ℝ)+1) / (1-y) * (∑ r ∈ range (n+1),
        if s ≤ r then bin56 n p s * bin56 n y r else 0) := by
  have hy1 := hyp.trans_le hp
  have hc := cdfPos56 (n+1) hy hy1 s
  have hd := sub_pos.mpr hy1
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hw := (div_pos hn hd).le
  have hb := binNonneg56 n (hy.trans hyp).le hp s
  have hlower := cdfLower56 n hy.le hy1.le s
  let t := ∑ r ∈ range (n+1), if s ≤ r then bin56 n y r else 0
  have htail : 1 - cdf56 (n+1) y s ≤ t := cdfTail56 n hy.le hy1.le hs
  have ht : 0 ≤ t :=
    (sub_nonneg.mpr (cdfMem56 (n+1) hy.le hy1.le (Nat.le_succ_of_le hs)).2).trans htail
  have hrow : (∑ r ∈ range (n+1), if s ≤ r then bin56 n p s * bin56 n y r else 0) =
      bin56 n p s * t := by
    simp only [t, Finset.mul_sum, mul_ite, mul_zero]
  rw [hrow, odds56, ← mul_div_assoc]
  rcases le_total (s:ℝ) ((n:ℝ)*y) with hsy | hys
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hw (mul_nonneg hb ht)))
    apply (div_le_iff₀ hc).mpr
    have hmass : bin56 n y s ≤ cdf56 n y s := by
      rw [cdf56, Finset.sum_range_succ]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => binNonneg56 n hy.le hy1.le k)
    have hdecay : Real.exp ((n:ℝ) * (2 * (rho56 p y - 1))) ≤
        Real.exp (-(n:ℝ) * noise56 p y) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (noiseBound56 hy.le hyp hp).2.2
        (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    calc
      bin56 n p s * (1 - cdf56 (n+1) y s) ≤ bin56 n p s :=
        mul_le_of_le_one_right hb (sub_le_self _ hc.le)
      _ ≤ bin56 n y s * Real.exp (-(n:ℝ) * noise56 p y) :=
        (low56 hy hyp hp hs hsy).trans
          (mul_le_mul_of_nonneg_left hdecay (binPos56 hy hy1 hs).le)
      _ = Real.exp (-(n:ℝ) * noise56 p y) / (1-y) * ((1-y) * bin56 n y s) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hd.ne', mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hmass hd.le).trans hlower)
        (div_nonneg (Real.exp_pos _).le hd.le)
  · refine le_trans ?_ (le_add_of_nonneg_left (div_nonneg (Real.exp_pos _).le hd.le))
    apply (div_le_iff₀ hc).mpr
    have hgain : 1 ≤ ((n:ℝ)+1) / (1-y) * cdf56 (n+1) y s := by
      calc
        1 = ((n:ℝ)+1) / (1-y) * ((1-y) * (1 / ((n:ℝ)+1))) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hd.ne', mul_div_cancel₀ _ hn.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (markov56 n hy.le hy1.le hs hys) hd.le).trans hlower) hw
    calc
      bin56 n p s * (1 - cdf56 (n+1) y s) ≤ bin56 n p s * t :=
        mul_le_mul_of_nonneg_left htail hb
      _ ≤ _ := by
        rw [mul_right_comm (((n:ℝ)+1) / (1-y)) _ (cdf56 (n+1) y s)]
        exact le_mul_of_one_le_left (mul_nonneg hb ht) hgain

theorem oddsTrial56 (n : ℕ) {p y : ℝ} (hy : 0 < y) (hyp : y < p) (hp : p ≤ 1) :
    trial56 n p (odds56 n y) ≤
      (2 / (1-y)) * (((n:ℝ)+1) * Real.exp (-(n:ℝ) * noise56 p y)) := by
  have hw : 0 ≤ ((n:ℝ)+1) / (1-y) :=
    div_nonneg (by positivity) (sub_nonneg.mpr (hyp.le.trans hp))
  calc
    trial56 n p (odds56 n y) ≤ ∑ s ∈ range (n+1),
        (Real.exp (-(n:ℝ) * noise56 p y) / (1-y) +
          ((n:ℝ)+1) / (1-y) * (∑ r ∈ range (n+1),
            if s ≤ r then bin56 n p s * bin56 n y r else 0)) :=
      Finset.sum_le_sum fun _ hs => termOdds56 hy hyp hp (Nat.le_of_lt_succ (mem_range.mp hs))
    _ ≤ ((n:ℝ)+1) * (Real.exp (-(n:ℝ) * noise56 p y) / (1-y)) +
        ((n:ℝ)+1) / (1-y) * Real.exp (-(n:ℝ) * noise56 p y) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_succ, ← Finset.mul_sum]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (pairCross56 n hy.le hyp hp) hw)
    _ = _ := by ring


theorem highTrial56 (n : ℕ) {u y : ℝ} (hu : 0 ≤ u) (huy : u < y) (hy : y ≤ 1) :
    trial56 n u (fun s => cdf56 (n+1) y s) ≤
      Real.exp (-(n : ℝ) * ((y-u)^2 / 4)) := by
  have hu1 := huy.trans_le hy
  have hnoise : (y-u)^2 / 4 ≤ noise56 y u := by
    unfold noise56
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (by norm_num) (sub_pos.mpr hu1)) (by linarith only [hu])
  refine le_trans ?_ ((pairCross56 n hu huy hy).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hnoise (neg_nonpos.mpr (Nat.cast_nonneg n)))))
  rw [Finset.sum_comm]
  unfold trial56
  refine Finset.sum_le_sum fun r hr => ?_
  have hset : (range (n+1)).filter (fun s => s ≤ r) = range (r+1) := by
    apply Finset.ext
    intro s
    simp only [mem_filter, mem_range]
    exact ⟨fun h => Nat.lt_succ_of_le h.2, fun h =>
      ⟨lt_of_le_of_lt (Nat.le_of_lt_succ h) (mem_range.mp hr), Nat.le_of_lt_succ h⟩⟩
  refine le_trans (mul_le_mul_of_nonneg_left (cdfUpper56 n (hu.trans huy.le) hy r)
    (binNonneg56 n hu hu1.le r)) (le_of_eq ?_)
  rw [← Finset.sum_filter, hset, cdf56, mul_comm (bin56 n u r), Finset.sum_mul]


-- One step of the geometric bound, with 2 / D as the initial allowance.
theorem geoDrop56 {D : ℝ} (hd : 0 < D) (hd1 : D ≤ 1) :
    1 + Real.exp (-D) * (2 / D) ≤ 2 / D := by
  have hprod : Real.exp D * Real.exp (-D) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h : D + 2 * Real.exp (-D) ≤ 2 := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos D)
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp D)
      (show 0 ≤ 2 - D by linarith only [hd1])
    linarith only [he, hprod, mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  field_simp
  linarith only [h]

theorem geoShift56 (D : ℝ) (j : ℕ) :
    Real.exp (-((j + 1 : ℕ) : ℝ) * D) =
      Real.exp (-(j : ℝ) * D) * Real.exp (-D) := by
  rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

theorem geoTel56 (f g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (hstep : ∀ j, f j + g (j + 1) ≤ g j) (t : ℕ) :
    (∑ j ∈ range t, f j) ≤ g 0 := by
  have hs : (∑ j ∈ range t, f j) + g t ≤ g 0 := by
    induction t with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, add_assoc]
      exact (add_le_add (le_refl (∑ k ∈ range j, f k)) (hstep j)).trans ih
  exact (le_add_of_nonneg_right (hg t)).trans hs

theorem geoW56 {D : ℝ} (hd : 0 < D) (hd1 : D ≤ 1) (t : ℕ) :
    (∑ j ∈ range t, ((j : ℝ) + 1) * Real.exp (-(j : ℝ) * D)) ≤ 4 / D^2 := by
  let a : ℝ := 2 / D
  have ha : 0 < a := div_pos (by norm_num) hd
  have hdrop : 1 + Real.exp (-D) * a ≤ a := geoDrop56 hd hd1
  let g : ℕ → ℝ := fun j => Real.exp (-(j : ℝ) * D) * a * ((j : ℝ) + a)
  calc
    _ ≤ g 0 := by
      apply geoTel56 (g := g)
      · intro j
        unfold g
        positivity
      · intro j
        unfold g
        rw [geoShift56, Nat.cast_add, Nat.cast_one]
        have h := mul_le_mul_of_nonneg_right hdrop
          (show 0 ≤ Real.exp (-(j : ℝ) * D) * ((j : ℝ) + 1 + a) by positivity)
        linarith only [h]
    _ = a^2 := by simp [g, sq]
    _ = 4 / D^2 := by rw [show a = 2 / D from rfl, div_pow]; norm_num

theorem geoTail56 {D : ℝ} (hd : 0 < D) (hd1 : D ≤ 1) (L t : ℕ) :
    (∑ j ∈ range t, if L ≤ j then Real.exp (-(j : ℝ) * D) else 0) ≤
      Real.exp (-(L : ℝ) * D) * (2 / D) := by
  let g : ℕ → ℝ := fun j => Real.exp (-((max j L : ℕ) : ℝ) * D) * (2 / D)
  calc
    _ ≤ g 0 := by
      apply geoTel56 (g := g)
      · intro j
        unfold g
        positivity
      · intro j
        unfold g
        by_cases hj : L ≤ j
        · rw [ite_eq_left hj, max_eq_left (hj.trans (Nat.le_succ j)), max_eq_left hj, geoShift56]
          have h := mul_le_mul_of_nonneg_left (geoDrop56 hd hd1)
            (Real.exp_pos (-(j : ℝ) * D)).le
          linarith only [h]
        · have hl : j < L := Nat.lt_of_not_ge hj
          simp only [ite_eq_right hj, max_eq_right (show j + 1 ≤ L from hl), max_eq_right hl.le,
            zero_add, le_refl]
    _ = Real.exp (-(L : ℝ) * D) * (2 / D) := by simp [g]



-- At the midpoint the factor 1 - y cancels one inverse power from the odds.
theorem initOdds56 (T : ℕ) {p y d : ℝ} (hy : 0 < y) (hyp : y < p) (hp : p ≤ 1)
    (hd : 0 < d) (hgap : p - y = d / 2) :
    pot56 T p (lowCharge56 y) 0 0 ≤ 2048 * (1 / d^2)^2 := by
  have hc : 0 < 1 - y := sub_pos.mpr (hyp.trans_le hp)
  obtain ⟨hD, hD1, _⟩ := noiseBound56 hy.le hyp hp
  calc
    pot56 T p (lowCharge56 y) 0 0 =
        ∑ j ∈ range T, trial56 j p (odds56 j y) := by simp [pot56, lowCharge56]
    _ ≤ (2 / (1-y)) * ∑ j ∈ range T,
        ((j : ℝ) + 1) * Real.exp (-(j : ℝ) * noise56 p y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => oddsTrial56 j hy hyp hp
    _ ≤ (2 / (1-y)) * (4 / noise56 p y ^ 2) :=
      mul_le_mul_of_nonneg_left (geoW56 hD hD1 T) (div_nonneg (by norm_num) hc.le)
    _ = 2048 * (1-y) * (1 / d^2)^2 := by
      rw [noise56, hgap]
      field_simp
      ring
    _ ≤ 2048 * (1 / d^2)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hy]) (sq_nonneg _)

-- Choosing L so that L * D ≥ log T absorbs the horizon multiplying the tail.
theorem initHigh56 (T L : ℕ) {u y D : ℝ} (hT : 0 < (T : ℝ))
    (hu : 0 ≤ u) (huy : u < y) (hy : y ≤ 1) (hgap : (y-u)^2 / 4 = D)
    (hD : 0 < D) (hD1 : D ≤ 1) (hL : Real.log (T : ℝ) / D ≤ (L : ℝ)) :
    (T : ℝ) * pot56 T u (highCharge56 L y) 0 0 ≤ 2 / D := by
  have hsum : pot56 T u (highCharge56 L y) 0 0 ≤
      ∑ j ∈ range T, if L ≤ j then Real.exp (-(j : ℝ) * D) else 0 := by
    unfold pot56
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : L ≤ j
    · simpa [highCharge56, hj, hgap] using highTrial56 j hu huy hy
    · simp [highCharge56, hj, trial56]
  have hcut : Real.exp (-(L : ℝ) * D) ≤ (T : ℝ)⁻¹ := by
    calc
      _ ≤ Real.exp (-Real.log (T : ℝ)) := by
        rw [neg_mul]
        exact Real.exp_le_exp.mpr (neg_le_neg ((div_le_iff₀ hD).mp hL))
      _ = (T : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hT]
  calc
    _ ≤ (T : ℝ) * (Real.exp (-(L : ℝ) * D) * (2 / D)) :=
      mul_le_mul_of_nonneg_left (hsum.trans (geoTail56 hD hD1 L T)) hT.le
    _ ≤ (T : ℝ) * ((T : ℝ)⁻¹ * (2 / D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcut (by positivity)) hT.le
    _ = 2 / D := by rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

theorem init56 (T : ℕ) (hT : 3 ≤ T) {u p : ℝ} (hu : 0 ≤ u) (hup : u < p) (hp : p ≤ 1) :
    ∃ L : ℕ, (p-u) * upper56 T L T p u ((p+u)/2) 0 0 0 0 ≤
      2097 * Real.log (T : ℝ) * (1 / (p-u)^2)^2 := by
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : 0 < (T : ℝ) := by linarith only [hT3]
  have hlog : 1 ≤ Real.log (T : ℝ) :=
    (Real.le_log_iff_exp_le hT0).mpr (Real.exp_one_lt_three.le.trans hT3)
  have hlog0 := zero_le_one.trans hlog
  let y := (p + u) / 2
  let d := p - u
  have huy : u < y := by unfold y; linarith only [hup]
  have hyp : y < p := by unfold y; linarith only [hup]
  have hd : 0 < d := sub_pos.mpr hup
  have hd1 : d ≤ 1 := by unfold d; linarith only [hp, hu]
  have hsq : d^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hd.le hd1 2
  let a := 1 / d^2
  have ha : 1 ≤ a := (one_le_div₀ (pow_pos hd 2)).mpr hsq
  let D := d^2 / 16
  have hD : 0 < D := by unfold D; positivity
  have hD1 : D ≤ 1 := by unfold D; linarith only [hsq]
  let L := ⌈Real.log (T : ℝ) / D⌉₊
  have hL : (L : ℝ) ≤ 16 * Real.log (T : ℝ) * a + 1 := by
    calc
      _ ≤ Real.log (T : ℝ) / D + 1 := (Nat.ceil_lt_add_one (div_nonneg hlog0 hD.le)).le
      _ = 16 * Real.log (T : ℝ) * a + 1 := by unfold D a; field_simp
  have hlo : pot56 T p (lowCharge56 y) 0 0 ≤ 2048 * a^2 :=
    initOdds56 T (hu.trans_lt huy) hyp hp hd (by unfold y d; ring)
  have hhi : (T : ℝ) * pot56 T u (highCharge56 L y) 0 0 ≤ 32 * a := by
    calc
      _ ≤ 2 / D := initHigh56 T L hT0 hu huy (hyp.le.trans hp)
        (by unfold y D d; ring) hD hD1 (Nat.le_ceil _)
      _ = 32 * a := by unfold D a; field_simp; ring
  have hupper : upper56 T L T p u y 0 0 0 0 ≤ 2097 * Real.log (T : ℝ) * a^2 := by
    rw [upper56, Nat.sub_zero]
    have haa : a ≤ a^2 := by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans ha) ha
    have hlog2 := le_mul_of_one_le_left (sq_nonneg a) hlog
    have hlog1 := mul_le_mul_of_nonneg_left haa hlog0
    linarith only [hlo, hhi, hL, ha, haa, hlog2, hlog1]
  refine ⟨L, ?_⟩
  exact (mul_le_mul_of_nonneg_left hupper hd.le).trans
    (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) hlog0) (sq_nonneg a)) hd1)


-- Theorem 2. Numbering the unique best arm b instead of 1 is immaterial.
-- [REPAIR] TYPO_FIX The displayed sum over t = 1,...,T is authoritative.
-- With pre-play counters this uses k_i(T+1), not k_i(T), at the horizon.
-- [REPAIR] TYPO_FIX The unique optimum compares means, not a mean with
-- the index returned by argmax. The index b is fixed before the horizon.
-- [REPAIR] SAFE_GENERALIZATION The proof gives the same witnesses
-- C = 2097 and T₀ = 3 for all admissible instances.
def claim_1 : Prop :=
  ∀ (K : ℕ) (ν : Fin K → Measure Reward56) (b : Fin K),
    (∀ i, IsProbabilityMeasure (ν i)) →
    (∀ i, i ≠ b → mean56 (ν i) < mean56 (ν b)) →
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      regret56 ν b T ≤ C *
        (∑ a ∈ univ.erase b, 1 / (mean56 (ν b) - mean56 (ν a))^2)^2 *
        Real.log (T:ℝ)

theorem uniform56 {K : ℕ} (ν : Fin K → Measure Reward56) (b : Fin K)
    (hv : ∀ i, IsProbabilityMeasure (ν i))
    (hb : ∀ i, i ≠ b → mean56 (ν i) < mean56 (ν b)) (T : ℕ) (hT : 3 ≤ T) :
    regret56 ν b T ≤ 2097 *
      (∑ a ∈ univ.erase b, 1 / (mean56 (ν b) - mean56 (ν a))^2)^2 *
      Real.log (T:ℝ) := by
  let p := fun i => mean56 (ν i)
  let r := fun a => 1 / (p b - p a)^2
  let S := univ.erase b
  let D := 2097 * Real.log (T:ℝ)
  have hd : 0 ≤ D := mul_nonneg (by norm_num) (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ T by omega)))
  have hm : ∀ i, p i ∈ Set.Icc (0:ℝ) 1 := fun i => meanMem56 (ν i) (hv i)
  have hr : ∀ i, 0 ≤ r i := fun i => div_nonneg zero_le_one (sq_nonneg _)
  have arm (a : Fin K) (ha : a ∈ S) :
      (p b - p a) * plays56 ν a T 0 0 ≤ D * (r a)^2 := by
    rw [bernoulli56 ν hv]
    have hgap : p a < p b := hb a (mem_erase.mp ha).1
    have hy : 0 < (p b + p a)/2 := by linarith only [hgap,(hm a).1]
    have hy1 : (p b + p a)/2 < 1 := by linarith only [hgap,(hm b).2]
    obtain ⟨L,hL⟩ := init56 T hT (hm a).1 hgap (hm b).2
    exact (mul_le_mul_of_nonneg_left
      (pullsUpper56 (T := T) (L := L) p a b hy hy1 hm T 0 0
        (fun _ => le_rfl) (by simp)) (sub_nonneg.mpr hgap.le)).trans hL
  have hsum : (∑ a ∈ S, (r a)^2) ≤ (∑ a ∈ S, r a)^2 := by
    rw [sq (∑ a ∈ S, r a), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a ha
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hr i) ha) (hr a)
  unfold regret56
  rw [← Finset.add_sum_erase _ _ (mem_univ b), sub_self, zero_mul, zero_add]
  calc
    _ ≤ ∑ a ∈ S, D * (r a)^2 := Finset.sum_le_sum arm
    _ = D * (∑ a ∈ S, (r a)^2) := (Finset.mul_sum ..).symm
    _ ≤ D * (∑ a ∈ S, r a)^2 := mul_le_mul_of_nonneg_left hsum hd
    _ = _ := by unfold D S r p; ring

theorem prove_claim_1 : claim_1 := by
  intro K ν b hv hb
  exact ⟨2097, by norm_num, 3, uniform56 ν b hv hb⟩

end Audit.A10680
