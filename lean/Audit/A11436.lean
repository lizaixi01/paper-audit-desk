import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Topology
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11436

open MeasureTheory
open scoped BigOperators

variable {d n k : ℕ}

noncomputable def q107pred (v : Fin k → ℝ) (W : Fin k → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j, v j * (W j ⬝ᵥ x)^2

noncomputable def q107res (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (v : Fin k → ℝ)
    (W : Fin k → Fin d → ℝ) (i : Fin n) : ℝ := q107pred v W (X i) - y i

noncomputable def q107loss (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (v : Fin k → ℝ)
    (W : Fin k → Fin d → ℝ) : ℝ :=
  1 / (2 * (n : ℝ)) * ∑ i, (q107res X y v W i)^2

noncomputable def q107mix (v : Fin k → ℝ) (W U : Fin k → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j, v j * (W j ⬝ᵥ x) * (U j ⬝ᵥ x)

noncomputable def q107B (X : Fin n → Fin d → ℝ) (r : Fin n → ℝ) (a b : Fin d → ℝ) : ℝ :=
  ∑ i, r i * (a ⬝ᵥ X i) * (b ⬝ᵥ X i)

def q107crit (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (v : Fin k → ℝ)
    (W : Fin k → Fin d → ℝ) : Prop :=
  ∀ U : Fin k → Fin d → ℝ, deriv (fun t : ℝ => q107loss X y v (W + t • U)) 0 = 0

noncomputable def q107curve (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (v : Fin k → ℝ)
    (W U : Fin k → Fin d → ℝ) : ℝ :=
  deriv (deriv (fun t : ℝ => q107loss X y v (W + t • U))) 0

def q107sign (d : ℕ) (v : Fin k → ℝ) : Prop :=
  (∃ p : Fin d ↪ Fin k, ∀ i, 0 < v (p i)) ∧ (∃ m : Fin d ↪ Fin k, ∀ i, v (m i) < 0)

open MeasureTheory

theorem q107_null_line {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) (h0 : g 0 ≠ 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), g t ≠ 0 := by
  have h := (hg.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
    (fun he => h0 (he (Set.mem_univ 0)))
  simpa only [Measure.restrict_univ] using
    h.filter_mono (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ)

theorem q107_null {n d : ℕ} {f : (Fin n → Fin d → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ x, f x ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (Fin n → Fin d → ℝ)), f x ≠ 0 := by
  obtain ⟨a, ha⟩ := hne
  have hlines : ∀ᵐ x ∂(volume : Measure (Fin n → Fin d → ℝ)),
      ∀ᵐ t ∂(volume : Measure ℝ), f (a + t • x) ≠ 0 := by
    refine Filter.Eventually.of_forall fun x => q107_null_line ?_ ?_
    · intro t _
      have hl : AnalyticAt ℝ (fun s : ℝ => a + s • x) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact (hf _ (Set.mem_univ _)).comp hl
    · simpa using ha
  have hc : Continuous (fun z : (Fin n → Fin d → ℝ) × ℝ => f (a + z.2 • z.1)) :=
    hf.continuous.comp (continuous_const.add (continuous_snd.smul continuous_fst))
  have hswap := (Measure.ae_ae_comm (p := fun x t => f (a + t • x) ≠ 0)
    (isOpen_ne_fun hc continuous_const).measurableSet).mp hlines
  obtain ⟨t, ht, h⟩ := ((volume.ae_ne (0 : ℝ)).and hswap).exists
  apply (eventually_add_left_iff volume a (p := fun y => f y ≠ 0)).mp
  simpa only [smul_inv_smul₀ ht] using
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht)).ae h

theorem q107_pairs (hsize : 4 * n ≤ d ^ 2) :
    ∃ L R : Fin n → Fin d, (∀ i j, L i ≠ R j) ∧
      ∀ i j, L i = L j → R i = R j → i = j := by
  have hsplit : ∃ a b : ℕ, a + b = d ∧ n ≤ a * b := by
    have h : d = d / 2 + d / 2 ∨ d = d / 2 + (d / 2 + 1) := by omega
    generalize d / 2 = a at h
    rcases h with h | h
    · refine ⟨a, a, h.symm, ?_⟩
      rw [h] at hsize
      nlinarith
    · refine ⟨a, a + 1, h.symm, ?_⟩
      rw [h] at hsize
      by_contra! hn
      have := Nat.succ_le_of_lt hn
      nlinarith
  obtain ⟨a, b, rfl, hcard⟩ := hsplit
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin a × Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  let L : Fin n → Fin (a + b) := fun i => Fin.castAdd b (e i).1
  let R : Fin n → Fin (a + b) := fun i => Fin.natAdd a (e i).2
  refine ⟨L, R, ?_, ?_⟩
  · intro i j he
    have hv : (e i).1.val = a + (e j).2.val := congrArg Fin.val he
    omega
  · intro i j hl hr
    apply e.injective
    apply Prod.ext
    · exact Fin.ext (congrArg (@Fin.val (a + b)) hl)
    · have hv : a + (e i).2.val = a + (e j).2.val := congrArg Fin.val hr
      exact Fin.ext (Nat.add_left_cancel hv)

noncomputable def q107_featureMatrix (L R : Fin n → Fin d) (X : Fin n → Fin d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => X i (L j) * X i (R j)

theorem q107_featureAnalytic (L R : Fin n → Fin d) :
    AnalyticOnNhd ℝ (fun X => (q107_featureMatrix L R X).det) Set.univ := by
  have hev (i : Fin n) (j : Fin d) :
      AnalyticOnNhd ℝ (fun X : Fin n → Fin d → ℝ => X i j) Set.univ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin d → ℝ) i)).analyticOnNhd _
  simp only [Matrix.det_apply']
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ => ?_
  refine AnalyticOnNhd.mul analyticOnNhd_const ?_
  refine Finset.analyticOnNhd_fun_prod _ fun j _ => ?_
  exact (hev (σ j) (L j)).mul (hev (σ j) (R j))

theorem q107_featureWitness (L R : Fin n → Fin d) (hdisj : ∀ i j, L i ≠ R j)
    (hinj : ∀ i j, L i = L j → R i = R j → i = j) :
    ∃ X, (q107_featureMatrix L R X).det ≠ 0 := by
  let X : Fin n → Fin d → ℝ := fun i j => if j = L i ∨ j = R i then 1 else 0
  have hM : q107_featureMatrix L R X = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [q107_featureMatrix, X]
    · have hne : ¬ (L j = L i ∧ R j = R i) :=
        fun h => hij (hinj j i h.1 h.2).symm
      by_cases hl : L j = L i
      · have hr : R j ≠ R i := fun hr => hne ⟨hl, hr⟩
        simp [q107_featureMatrix, X, hij, (hdisj i j).symm, hr]
      · simp [q107_featureMatrix, X, hij, hl, hdisj j i]
  exact ⟨X, by rw [hM, Matrix.det_one]; exact one_ne_zero⟩

theorem q107_featureSolve (L R : Fin n → Fin d) (X : Fin n → Fin d → ℝ)
    (hdet : (q107_featureMatrix L R X).det ≠ 0) (y : Fin n → ℝ) :
    ∃ A : Fin d → Fin d → ℝ, ∀ i, (∑ j, X i j * (A j ⬝ᵥ X i)) = y i := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨a, ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu y
  refine ⟨fun j => ∑ t, Pi.single (R t) (if j = L t then a t else 0), ?_⟩
  intro i
  rw [← ha]
  simp only [sum_dotProduct, single_dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  change _ = ∑ t, X i (L t) * X i (R t) * a t
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ac_rfl

theorem q107_features
    (nullset : ∀ {f : (Fin n → Fin d → ℝ) → ℝ}, AnalyticOnNhd ℝ f Set.univ →
      (∃ x, f x ≠ 0) → ∀ᵐ x ∂(volume : Measure (Fin n → Fin d → ℝ)), f x ≠ 0)
    (hsize : 4 * n ≤ d ^ 2) :
    ∀ᵐ X ∂(volume : Measure (Fin n → Fin d → ℝ)), ∀ y : Fin n → ℝ,
      ∃ A : Fin d → Fin d → ℝ, ∀ i, (∑ j, X i j * (A j ⬝ᵥ X i)) = y i := by
  obtain ⟨L, R, hdisj, hinj⟩ := q107_pairs hsize
  exact (nullset (q107_featureAnalytic L R) (q107_featureWitness L R hdisj hinj)).mono
    fun X hX => q107_featureSolve L R X hX

theorem q107fit_scale {a : ℝ} (ha : 0 < a) (u : ℝ) :
    a * ((2 * Real.sqrt a)⁻¹ * u)^2 = u^2 / 4 := by
  rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt ha.le, mul_inv_rev,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha.ne']
  ring

theorem q107_fit (v : Fin k → ℝ) (hv : q107sign d v) (A : Fin d → Fin d → ℝ) :
    ∃ W : Fin k → Fin d → ℝ, ∀ x, q107pred v W x = ∑ j, x j * (A j ⬝ᵥ x) := by
  obtain ⟨⟨p, hp⟩, ⟨m, hm⟩⟩ := hv
  have sep (i j : Fin d) : p i ≠ m j := by
    intro he
    have hi := hp i
    rw [he] at hi
    exact (hm j).not_ge hi.le
  have hd : Disjoint (Finset.univ.map p) (Finset.univ.map m) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ht
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hu
    exact sep i j (hi.trans hj.symm)
  let P : Fin d → Fin d → ℝ := fun i =>
    (2 * Real.sqrt (v (p i)))⁻¹ • (Pi.single i 1 + A i)
  let M : Fin d → Fin d → ℝ := fun i =>
    (2 * Real.sqrt (-v (m i)))⁻¹ • (Pi.single i 1 - A i)
  let W := Function.extend p P (Function.extend m M 0)
  have wp (i : Fin d) : W (p i) = P i := p.injective.extend_apply _ _ _
  have wm (i : Fin d) : W (m i) = M i := by
    have ho : ¬∃ j, p j = m i := fun ⟨j, hj⟩ => sep j i hj
    unfold W
    rw [Function.extend_apply' _ _ _ ho, m.injective.extend_apply]
  refine ⟨W, ?_⟩
  intro x
  let f := fun t => v t * (W t ⬝ᵥ x)^2
  calc
    q107pred v W x = ∑ t ∈ Finset.univ.map p ∪ Finset.univ.map m, f t := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
        not_or] at ht
      unfold f W
      rw [Function.extend_apply' _ _ _ ht.1, Function.extend_apply' _ _ _ ht.2]
      simp
    _ = ∑ i, (f (p i) + f (m i)) := by
      rw [Finset.sum_union hd, Finset.sum_map, Finset.sum_map, Finset.sum_add_distrib]
    _ = ∑ j, x j * (A j ⬝ᵥ x) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, wp, wm, P, M, smul_dotProduct, smul_eq_mul, add_dotProduct,
        sub_dotProduct, single_one_dotProduct]
      rw [q107fit_scale (hp i), ← neg_neg (v (m i) * _), ← neg_mul,
        q107fit_scale (neg_pos.mpr (hm i))]
      ring

theorem q107_dep (X : Fin n → Fin d → ℝ) (r : Fin n → ℝ)
    (W : Fin k → Fin d → ℝ) (p : Fin d ↪ Fin k) (b : Fin d → ℝ)
    (hb : q107B X r b b ≠ 0) (h : ∀ i, q107B X r (W (p i)) b = 0) :
    ∃ c : Fin d → ℝ, (∃ i, c i ≠ 0) ∧
      ∀ x : Fin d → ℝ, ∑ i, c i * (W (p i) ⬝ᵥ x) = 0 := by
  have hdep : ¬ LinearIndependent ℝ (fun i => W (p i)) := by
    intro hli
    have hspan := hli.span_eq_top_of_card_eq_finrank' (Module.finrank_pi ℝ).symm
    have hmem : b ∈ Submodule.span ℝ (Set.range (fun i => W (p i))) := by
      rw [hspan]
      exact Submodule.mem_top
    apply hb
    refine Submodule.span_induction (p := fun a _ => q107B X r a b = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      exact h i
    · simp [q107B]
    · intro a z _ _ ha hz
      calc
        q107B X r (a + z) b = q107B X r a b + q107B X r z b := by
          simp only [q107B, add_dotProduct, mul_add, add_mul, Finset.sum_add_distrib]
        _ = 0 := by rw [ha, hz, zero_add]
    · intro t a _ ha
      calc
        q107B X r (t • a) b = t * q107B X r a b := by
          simp only [q107B, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_left_comm (r i) t, mul_assoc t]
        _ = 0 := by rw [ha, mul_zero]
  obtain ⟨c, hc, hn⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c, hn, fun x => ?_⟩
  simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] using
    congrArg (fun a => a ⬝ᵥ x) hc

theorem q107_direction (X : Fin n → Fin d → ℝ) (r : Fin n → ℝ)
    (v : Fin k → ℝ) (W : Fin k → Fin d → ℝ)
    (dep : ∀ p : Fin d ↪ Fin k, ∀ b : Fin d → ℝ, q107B X r b b ≠ 0 →
      (∀ i, q107B X r (W (p i)) b = 0) →
      ∃ c : Fin d → ℝ, (∃ i, c i ≠ 0) ∧
        ∀ x : Fin d → ℝ, ∑ i, c i * (W (p i) ⬝ᵥ x) = 0)
    (hv : q107sign d v)
    (hker : ∀ (j : Fin k) (b : Fin d → ℝ), v j * q107B X r (W j) b = 0)
    (hneg : ∃ (j : Fin k) (b : Fin d → ℝ), v j * q107B X r b b < 0) :
    ∃ U : Fin k → Fin d → ℝ, (∀ x, q107mix v W U x = 0) ∧
      (∑ j, v j * q107B X r (U j) (U j)) < 0 := by
  obtain ⟨j, b, hj⟩ := hneg
  have hb := (mul_ne_zero_iff.mp hj.ne).2
  have hex : ∃ p : Fin d ↪ Fin k, ∀ i, v (p i) * q107B X r b b < 0 := by
    rcases mul_neg_iff.mp hj with ⟨_, hn⟩ | ⟨_, hp⟩
    · obtain ⟨p, hvp⟩ := hv.1
      exact ⟨p, fun i => mul_neg_of_pos_of_neg (hvp i) hn⟩
    · obtain ⟨p, hvp⟩ := hv.2
      exact ⟨p, fun i => mul_neg_of_neg_of_pos (hvp i) hp⟩
  obtain ⟨p, hp⟩ := hex
  have hpn : ∀ i, v (p i) ≠ 0 := fun i => (mul_ne_zero_iff.mp (hp i).ne).1
  obtain ⟨c, ⟨i₀, hi₀⟩, hc⟩ := dep p b hb
    (fun i => (mul_eq_zero.mp (hker (p i) b)).resolve_left (hpn i))
  let a : Fin d → ℝ := fun i => c i / v (p i)
  let U : Fin k → Fin d → ℝ := Function.extend p (fun i => a i • b) (fun _ => 0)
  have hsum (f : Fin k → (Fin d → ℝ) → ℝ) (hf : ∀ l, f l 0 = 0) :
      ∑ l, f l (U l) = ∑ i, f (p i) (a i • b) := by
    symm
    refine Fintype.sum_of_injective p p.injective _ _ ?_ ?_
    · intro l hl
      unfold U
      rw [Function.extend_apply' _ _ _ hl, hf]
    · intro i
      unfold U
      rw [p.injective.extend_apply]
  refine ⟨U, ?_, ?_⟩
  · intro x
    unfold q107mix
    rw [hsum (fun l z => v l * (W l ⬝ᵥ x) * (z ⬝ᵥ x)) (by simp)]
    calc
      _ = ∑ i, c i * (W (p i) ⬝ᵥ x) * (b ⬝ᵥ x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_dotProduct, smul_eq_mul]
        have ha : v (p i) * a i = c i := mul_div_cancel₀ _ (hpn i)
        rw [← ha]
        ring
      _ = 0 := by rw [← Finset.sum_mul, hc, zero_mul]
  · rw [hsum (fun l z => v l * q107B X r z z) (by simp [q107B])]
    have hscale (i : Fin d) :
        v (p i) * q107B X r (a i • b) (a i • b) =
          v (p i) * q107B X r b b * (a i)^2 := by
      unfold q107B
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_dotProduct, smul_eq_mul]
      ring
    simp_rw [hscale]
    refine Finset.sum_neg' (fun i _ => mul_nonpos_of_nonpos_of_nonneg
      (hp i).le (sq_nonneg _)) ⟨i₀, Finset.mem_univ _, ?_⟩
    exact mul_neg_of_neg_of_pos (hp i₀) (sq_pos_of_ne_zero (div_ne_zero hi₀ (hpn i₀)))

theorem q107crit_pair (X : Fin n → Fin d → ℝ) (r : Fin n → ℝ) (v : Fin k → ℝ)
    (A : Fin k → Fin d → ℝ) :
    (∑ i, r i * q107pred v A (X i)) = ∑ j, v j * q107B X r (A j) (A j) := by
  simp only [q107pred, q107B, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem q107_critical (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (v : Fin k → ℝ)
    (W Z : Fin k → Fin d → ℝ)
    (hc : ∀ U : Fin k → Fin d → ℝ,
      (∑ j, v j * q107B X (q107res X y v W) (W j) (U j)) = 0)
    (hlt : q107loss X y v Z < q107loss X y v W) :
    (∀ (j : Fin k) (b : Fin d → ℝ), v j * q107B X (q107res X y v W) (W j) b = 0) ∧
    ∃ (j : Fin k) (b : Fin d → ℝ), v j * q107B X (q107res X y v W) b b < 0 := by
  constructor
  · intro j b
    have h := hc (fun l => if l = j then b else 0)
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro l _ hlj
      simp [hlj, q107B]
    · simp
  · by_contra hneg
    let r := q107res X y v W
    have hz : 0 ≤ ∑ i, r i * q107pred v Z (X i) := by
      rw [q107crit_pair]
      exact Finset.sum_nonneg fun j _ => le_of_not_gt fun hj => hneg ⟨j, Z j, hj⟩
    have hw : (∑ i, r i * q107pred v W (X i)) = 0 := by
      rw [q107crit_pair]
      exact hc W
    have hstep (i : Fin n) :
        (r i)^2 + 2 * (r i * q107pred v Z (X i)) ≤
        (q107res X y v Z i)^2 + 2 * (r i * q107pred v W (X i)) := by
      dsimp only [r, q107res]
      nlinarith only [sq_nonneg (q107pred v Z (X i) - q107pred v W (X i))]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hstep i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hw, mul_zero, add_zero] at hs
    apply hlt.not_ge
    unfold q107loss
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (mul_nonneg (by positivity) hz)).trans hs) (by positivity)

theorem q107diff_dot (W U : Fin k → Fin d → ℝ) (x : Fin d → ℝ) (j : Fin k) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (W + s • U) j ⬝ᵥ x) (U j ⬝ᵥ x) t := by
  simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact (hasDerivAt_mul_const (x := t) (U j ⬝ᵥ x)).const_add (W j ⬝ᵥ x)

theorem q107diff_sq {f : ℝ → ℝ} {a t : ℝ} (h : HasDerivAt f a t) :
    HasDerivAt (fun s => (f s)^2) (2 * (f t * a)) t := by
  rw [show 2 * (f t * a) = a * f t + f t * a by ring]
  simp only [sq]
  exact h.mul h

theorem q107diff_res (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (v : Fin k → ℝ)
    (W U : Fin k → Fin d → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => q107res X y v (W + s • U) i)
      (2 * q107mix v (W + t • U) U (X i)) t := by
  unfold q107res q107pred q107mix
  rw [Finset.mul_sum]
  apply HasDerivAt.sub_const
  apply HasDerivAt.fun_sum
  intro j _
  rw [show 2 * (v j * ((W + t • U) j ⬝ᵥ X i) * (U j ⬝ᵥ X i)) =
      v j * (2 * (((W + t • U) j ⬝ᵥ X i) * (U j ⬝ᵥ X i))) by ring]
  exact (q107diff_sq (q107diff_dot W U (X i) j t)).const_mul (v j)

theorem q107diff_mix (v : Fin k → ℝ) (W U : Fin k → Fin d → ℝ) (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => q107mix v (W + s • U) U x) (q107mix v U U x) t := by
  unfold q107mix
  apply HasDerivAt.fun_sum
  intro j _
  exact ((q107diff_dot W U x j t).const_mul (v j)).mul_const (U j ⬝ᵥ x)

theorem q107diff_loss (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (v : Fin k → ℝ)
    (W U : Fin k → Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => q107loss X y v (W + s • U))
      (2 / (n : ℝ) * ∑ i, q107res X y v (W + t • U) i * q107mix v (W + t • U) U (X i)) t := by
  unfold q107loss
  rw [show 2 / (n : ℝ) = 1 / (2 * (n : ℝ)) * 4 by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring, mul_assoc, Finset.mul_sum]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  rw [show ∀ a b : ℝ, 4 * (a * b) = 2 * (a * (2 * b)) by intros; ring]
  exact q107diff_sq (q107diff_res X y v W U i t)

theorem q107diff_pairs (X : Fin n → Fin d → ℝ) (r : Fin n → ℝ) (v : Fin k → ℝ)
    (W U : Fin k → Fin d → ℝ) :
    (∑ i, r i * q107mix v W U (X i)) = ∑ j, v j * q107B X r (W j) (U j) := by
  simp only [q107mix, q107B, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem q107_diff (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (v : Fin k → ℝ)
    (W U : Fin k → Fin d → ℝ) :
    (∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ => q107loss X y v (W + s • U)) t) ∧
    DifferentiableAt ℝ (deriv (fun s : ℝ => q107loss X y v (W + s • U))) (0 : ℝ) ∧
    deriv (fun t : ℝ => q107loss X y v (W + t • U)) 0 =
      2 / (n : ℝ) * (∑ j, v j * q107B X (q107res X y v W) (W j) (U j)) ∧
    q107curve X y v W U = 2 / (n : ℝ) *
      ((2 * ∑ i, (q107mix v W U (X i))^2) +
        ∑ j, v j * q107B X (q107res X y v W) (U j) (U j)) := by
  have h₂ : HasDerivAt (deriv (fun s : ℝ => q107loss X y v (W + s • U)))
      (2 / (n : ℝ) * ((2 * ∑ i, (q107mix v W U (X i))^2) +
        ∑ j, v j * q107B X (q107res X y v W) (U j) (U j))) (0 : ℝ) := by
    rw [funext (fun t => (q107diff_loss X y v W U t).deriv), ← q107diff_pairs]
    apply HasDerivAt.const_mul
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    have hi := (q107diff_res X y v W U i 0).mul (q107diff_mix v W U (X i) 0)
    simp only [zero_smul, add_zero] at hi
    rw [sq, ← mul_assoc]
    exact hi
  refine ⟨fun t => (q107diff_loss X y v W U t).differentiableAt, h₂.differentiableAt, ?_, h₂.deriv⟩
  rw [(q107diff_loss X y v W U 0).deriv, zero_smul, add_zero, q107diff_pairs]

open scoped Topology

theorem q107_ext (f : ℝ → ℝ) (h : IsLocalMin f 0) (hf : ∀ t, DifferentiableAt ℝ f t)
    (hd : DifferentiableAt ℝ (deriv f) 0) :
    deriv f 0 = 0 ∧ 0 ≤ deriv (deriv f) 0 := by
  refine ⟨h.deriv_eq_zero, le_of_not_gt fun hneg => ?_⟩
  have hmin : ∀ᶠ x in 𝓝[>] (0 : ℝ), f 0 ≤ f x :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds h
  have hs : ∀ᶠ x in 𝓝[>] (0 : ℝ), slope (deriv f) 0 x < 0 :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2.eventually (gt_mem_nhds hneg)
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hmin.and hs)
  have hfb : f 0 ≤ f b := (hsub (show b ∈ Set.Ioc 0 b from ⟨hb, le_rfl⟩)).1
  have hdiff : Differentiable ℝ f := hf
  obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope f (show 0 < b from hb)
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hdc : 0 ≤ deriv f c := by
    rw [hder, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hfb) (le_of_lt hb)
  have hsc : slope (deriv f) 0 c < 0 :=
    (hsub (show c ∈ Set.Ioc 0 b from ⟨hc.1, hc.2.le⟩)).2
  rw [slope_def_field, h.deriv_eq_zero, sub_zero, sub_zero] at hsc
  exact (not_lt_of_ge (div_nonneg hdc hc.1.le)) hsc

-- [REPAIR] IMPLICIT_GUARD: The sample count is positive since the displayed loss divides by 2n. Even zero input dimension is allowed.
-- [REPAIR] SAFE_GENERALIZATION: Every nonglobal critical point has negative curvature, including every saddle. For this polynomial loss the Hessian form is the second derivative along a line.
-- [REPAIR] SAFE_GENERALIZATION: Take c = 1/4. A single full-measure set of data works simultaneously for every choice of real labels.
def claim_1 : Prop :=
  ∀ (d n k : ℕ), 0 < n → 2 * d ≤ k →
    ∀ v : Fin k → ℝ, q107sign d v →
    (∀ (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (W : Fin k → Fin d → ℝ),
      (IsLocalMin (q107loss X y v) W → ∀ Z, q107loss X y v W ≤ q107loss X y v Z) ∧
      (q107crit X y v W → (∃ Z, q107loss X y v Z < q107loss X y v W) →
        ∃ U, q107curve X y v W U < 0)) ∧
    (d ≤ n → 4 * n ≤ d^2 →
      ∀ᵐ X ∂(volume : Measure (Fin n → Fin d → ℝ)), ∀ y : Fin n → ℝ,
        ∃ W, q107loss X y v W = 0 ∧ ∀ Z, q107loss X y v W ≤ q107loss X y v Z)

theorem q107_saddle (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (v : Fin k → ℝ) (hv : q107sign d v) (W : Fin k → Fin d → ℝ)
    (hc : q107crit X y v W) (h : ∃ Z, q107loss X y v Z < q107loss X y v W) :
    ∃ U, q107curve X y v W U < 0 := by
  obtain ⟨Z, hlt⟩ := h
  have hn' : 0 < 2 / (n : ℝ) := by positivity
  have hz := q107_critical X y v W Z (fun U =>
    (mul_eq_zero.mp ((q107_diff X y v W U).2.2.1.symm.trans (hc U))).resolve_left hn'.ne') hlt
  obtain ⟨U, hU, hdir⟩ := q107_direction X _ v W (q107_dep X _ W) hv hz.1 hz.2
  refine ⟨U, ?_⟩
  rw [(q107_diff X y v W U).2.2.2]
  apply mul_neg_of_pos_of_neg hn'
  simp only [hU, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero, zero_add]
  exact hdir

theorem prove_claim_1 : claim_1 := by
  intro d n k hn _ v hv
  constructor
  · intro X y W
    refine ⟨?_, q107_saddle hn X y v hv W⟩
    intro hmin Z
    have aux (U : Fin k → Fin d → ℝ) :
        deriv (fun t : ℝ => q107loss X y v (W + t • U)) 0 = 0 ∧ 0 ≤ q107curve X y v W U := by
      have h := q107_diff X y v W U
      have hloc : IsLocalMin (q107loss X y v) (W + (0 : ℝ) • U) := by simpa using hmin
      have ht : ContinuousAt (fun t : ℝ => W + t • U) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      exact q107_ext _ (hloc.comp_continuous (g := fun t : ℝ => W + t • U) (b := 0) ht) h.1 h.2.1
    apply le_of_not_gt
    intro hz
    obtain ⟨U, hu⟩ := q107_saddle hn X y v hv W (fun U => (aux U).1) ⟨Z, hz⟩
    exact (aux U).2.not_gt hu
  · intro _ hs
    have hall := q107_features (n := n) (d := d) (fun {_} => q107_null) hs
    refine hall.mono fun X hX y => ?_
    obtain ⟨A, hA⟩ := hX y
    obtain ⟨W, hw⟩ := q107_fit v hv A
    have he : q107loss X y v W = 0 := by
      simp [q107loss, q107res, hw, hA]
    refine ⟨W, he, fun Z => ?_⟩
    rw [he]
    unfold q107loss
    positivity

end Audit.A11436
