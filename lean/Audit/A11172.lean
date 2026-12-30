import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11172

open Filter Topology
open scoped RealInnerProductSpace

noncomputable def adMode (d r l : ℝ) : ℝ :=
  (r ^ 2 + d * l) / ((l + r) * (d + r))

noncomputable def adRate (d a b r : ℝ) : ℝ :=
  adMode d r (if d ≤ r then a else b)

noncomputable def adBest (d a b : ℝ) : ℝ :=
  if d < a then Real.sqrt (d * a)
  else if b < d then Real.sqrt (d * b) else d

noncomputable def adValue (d a b : ℝ) : ℝ :=
  if d < a then (1 + (d + a) / (2 * Real.sqrt (d * a)))⁻¹
  else if b < d then (1 + (d + b) / (2 * Real.sqrt (d * b)))⁻¹
  else 1 / 2

theorem adMode_bounds {d r l : ℝ} (hd : 0 < d) (hr : 0 < r) (hl : 0 < l) :
    0 < adMode d r l ∧ adMode d r l < 1 := by
  unfold adMode
  refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
  nlinarith [mul_pos hl hr, mul_pos hr hd]

theorem adMode_le {d r l p : ℝ} (hd : 0 < d) (hr : 0 < r) (hl : 0 < l)
    (hp : 0 < p) (h : 0 ≤ (r - d) * (l - p)) : adMode d r l ≤ adMode d r p := by
  unfold adMode
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith only [mul_nonneg (mul_pos hr (add_pos hd hr)).le h]

theorem adRate_upper {d a b r l : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hr : 0 < r) (hal : a ≤ l) (hlb : l ≤ b) :
    adMode d r l ≤ adRate d a b r := by
  have hl := ha.trans_le hal
  unfold adRate
  split
  next h =>
    exact adMode_le hd hr hl ha (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hal))
  next h =>
    exact adMode_le hd hr hl (hl.trans_le hlb)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)) (sub_nonpos.mpr hlb))

theorem adMode_opt {d l : ℝ} (hd : 0 < d) (hl : 0 < l) :
    let s := Real.sqrt (d * l)
    adMode d s l = (1 + (d + l) / (2 * s))⁻¹ ∧
    ∀ r : ℝ, 0 < r → adMode d s l ≤ adMode d r l := by
  intro s
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hd hl)
  have he : s ^ 2 = d * l := Real.sq_sqrt (mul_pos hd hl).le
  constructor
  · unfold adMode
    rw [← one_div (1 + _)]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    field_simp
    linarith only [congrArg (fun x : ℝ => x * (d + l)) he]
  intro r hr
  unfold adMode
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [← he]
  linarith only [mul_nonneg (mul_pos (add_pos hd hl) hs).le (sq_nonneg (r - s)), congrArg (fun x : ℝ => x * (r ^ 2 - s ^ 2)) he]

theorem adRate_opt {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b) :
    0 < adBest d a b ∧ adRate d a b (adBest d a b) = adValue d a b ∧
    ∀ r : ℝ, 0 < r → adRate d a b (adBest d a b) ≤ adRate d a b r := by
  have hb := ha.trans_le hab
  unfold adBest adValue
  by_cases h : d < a
  · rw [ite_eq_left h, ite_eq_left h]
    have hs : d ≤ Real.sqrt (d * a) := by
      nlinarith [Real.sq_sqrt (mul_pos hd ha).le, Real.sqrt_nonneg (d * a), mul_pos hd (sub_pos.mpr h)]
    rw [show adRate d a b (Real.sqrt (d * a)) = adMode d (Real.sqrt (d * a)) a by
      unfold adRate
      rw [ite_eq_left hs]]
    exact ⟨hd.trans_le hs, (adMode_opt hd ha).1, fun r hr =>
      ((adMode_opt hd ha).2 r hr).trans (adRate_upper hd ha hr le_rfl hab)⟩
  rw [ite_eq_right h, ite_eq_right h]
  by_cases g : b < d
  · rw [ite_eq_left g, ite_eq_left g]
    have hs : Real.sqrt (d * b) < d := by
      nlinarith [Real.sq_sqrt (mul_pos hd hb).le, mul_pos hd (sub_pos.mpr g)]
    rw [show adRate d a b (Real.sqrt (d * b)) = adMode d (Real.sqrt (d * b)) b by
      unfold adRate
      rw [ite_eq_right (not_le.mpr hs)]]
    exact ⟨Real.sqrt_pos.2 (mul_pos hd hb), (adMode_opt hd hb).1, fun r hr =>
      ((adMode_opt hd hb).2 r hr).trans (adRate_upper hd ha hr hab le_rfl)⟩
  rw [ite_eq_right g, ite_eq_right g]
  have hv : adRate d a b d = 1 / 2 := by
    unfold adRate adMode
    rw [ite_eq_left le_rfl]
    field_simp
    ring
  refine ⟨hd, hv, ?_⟩
  rw [hv]
  intro r hr
  unfold adRate adMode
  split
  next h' =>
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr ((le_of_not_gt h).trans h'))]
  next h' =>
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    have hrd := le_of_not_ge h'
    nlinarith [mul_nonneg (sub_nonneg.mpr hrd) (sub_nonneg.mpr (hrd.trans (le_of_not_gt g)))]



-- [REPAIR] Implicit domain: n+1 ranges over all positive dimensions, as required by the spectral endpoints.
abbrev AdSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

def adPD {n : ℕ} (Q : AdSpace n →ₗ[ℝ] AdSpace n) : Prop :=
  ∀ v, v ≠ 0 → 0 < ⟪v, Q v⟫

noncomputable def adObjective {n : ℕ} (Q : AdSpace n →ₗ[ℝ] AdSpace n)
    (q : AdSpace n) (d : ℝ) (x z : AdSpace n) : ℝ :=
  ⟪x, Q x⟫ / 2 + ⟪q, x⟫ + d / 2 * ‖z‖ ^ 2

def adPath {n : ℕ} (Q : AdSpace n →ₗ[ℝ] AdSpace n) (q : AdSpace n) (d r : ℝ)
    (x z m : ℕ → AdSpace n) : Prop :=
  ∀ k, Q (x (k+1)) + r • x (k+1) = r • z k - m k - q ∧
    (d+r) • z (k+1) = m k + r • x (k+1) ∧
    m (k+1) = m k + r • (x (k+1) - z (k+1))

theorem adInvert {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hp : adPD Q)
    {r : ℝ} (hr : 0 < r) (u : AdSpace n) : ∃! v, Q v + r • v = u := by
  let A : AdSpace n →ₗ[ℝ] AdSpace n := Q + r • LinearMap.id
  have hi : Function.Injective A := by
    intro v w he
    have h : Q (v - w) + r • (v - w) = 0 := by
      change A (v - w) = 0
      rw [map_sub, he, sub_self]
    by_contra hn
    have ht := congrArg (fun y => ⟪v - w, y⟫) h
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at ht
    exact (add_pos_of_pos_of_nonneg (hp _ (sub_ne_zero.mpr hn))
      (mul_nonneg hr.le (sq_nonneg _))).ne' ht
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hi u
  exact ⟨v, hv, fun w hw => hi (hw.trans hv.symm)⟩

theorem adExist {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hp : adPD Q)
    (q : AdSpace n) {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (x₀ z₀ m₀ : AdSpace n) :
    ∃ x z m, adPath Q q d r x z m ∧ x 0 = x₀ ∧ z 0 = z₀ ∧ m 0 = m₀ := by
  have hs : ∀ u : AdSpace n, ∃ v, Q v + r • v = u := fun u => (adInvert hp hr u).exists
  choose A hA using hs
  let step := fun p : AdSpace n × AdSpace n × AdSpace n =>
    let x := A (r • p.2.1 - p.2.2 - q)
    let z := (d+r)⁻¹ • (p.2.2 + r • x)
    (x, z, p.2.2 + r • (x - z))
  let t : ℕ → AdSpace n × AdSpace n × AdSpace n :=
    Nat.rec (motive := fun _ => AdSpace n × AdSpace n × AdSpace n) (x₀, z₀, m₀) (fun _ p => step p)
  refine ⟨fun k => (t k).1, fun k => (t k).2.1, fun k => (t k).2.2, ?_, rfl, rfl, rfl⟩
  intro k
  refine ⟨hA (r • (t k).2.1 - (t k).2.2 - q), ?_, rfl⟩
  exact smul_inv_smul₀ (add_pos hd hr).ne' ((t k).2.2 + r • (t (k+1)).1)

theorem adMin {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hQ : Q.IsSymmetric)
    (hp : adPD Q) {q w : AdSpace n} {d : ℝ} (hd : 0 < d)
    (hw : Q w + d • w = -q) (x z : AdSpace n) (hxz : x = z) (hn : x ≠ w) :
    adObjective Q q d w w < adObjective Q q d x z := by
  subst z
  have he : q = -(Q w + d • w) := by rw [hw, neg_neg]
  have ha := hp (x-w) (sub_ne_zero.mpr hn)
  have hb := mul_nonneg hd.le (sq_nonneg ‖x-w‖)
  rw [← real_inner_self_eq_norm_sq] at hb
  unfold adObjective
  rw [he, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [map_sub, inner_sub_left, inner_sub_right, inner_neg_left, inner_add_left,
    real_inner_smul_left] at ha hb ⊢
  rw [real_inner_comm w x] at hb
  rw [← hQ w x, real_inner_comm x (Q w)] at ha
  rw [hQ w w, real_inner_comm x (Q w)]
  linarith only [ha, hb]

noncomputable def adEig {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hQ : Q.IsSymmetric) :=
  hQ.eigenvalues (n := n + 1) finrank_euclideanSpace_fin

noncomputable def adBasis {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hQ : Q.IsSymmetric) :=
  hQ.eigenvectorBasis (n := n + 1) finrank_euclideanSpace_fin

theorem adPositive {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hQ : Q.IsSymmetric)
    (hp : adPD Q) (i : Fin (n+1)) : 0 < adEig hQ i := by
  have hn := (adBasis hQ).orthonormal.norm_eq_one i
  have hv : adBasis hQ i ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have he : Q (adBasis hQ i) = adEig hQ i • adBasis hQ i :=
    hQ.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have ht := hp _ hv
  rwa [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at ht

theorem adMu {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} {q : AdSpace n}
    {d r : ℝ} {x z m : ℕ → AdSpace n} (h : adPath Q q d r x z m) (k : ℕ) :
    m (k+1) = d • z (k+1) := by
  rw [(h k).2.2, smul_sub, ← add_sub_assoc, ← (h k).2.1, add_smul, add_sub_cancel_right]

theorem adScalar {d r l X Z Z' W M C : ℝ} (hd : 0 < d) (hr : 0 < r) (hl : 0 < l)
    (hx : l * X + r * X = r * Z - M - C) (hz : (d+r) * Z' = M + r * X)
    (hw : l * W + d * W = -C) (hm : M = d * Z) :
    Z' - W = adMode d r l * (Z - W) := by
  subst M
  unfold adMode
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (l + r) * (d + r) ≠ 0)]
  linarith only [congrArg (fun y => r * y) hx, congrArg (fun y => (l + r) * y) hz,
    congrArg (fun y => r * y) hw]

theorem adDiagonal {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hQ : Q.IsSymmetric)
    (hp : adPD Q) {q w : AdSpace n} {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hw : Q w + d • w = -q) {x z m : ℕ → AdSpace n} (h : adPath Q q d r x z m)
    (k : ℕ) (hm : m k = d • z k) (i : Fin (n+1)) :
    (adBasis hQ).repr (z (k+1) - w) i =
      adMode d r (adEig hQ i) * (adBasis hQ).repr (z k - w) i := by
  have he : ∀ v, (adBasis hQ).repr (Q v) i = adEig hQ i * (adBasis hQ).repr v i :=
    fun v => hQ.eigenvectorBasis_apply_self_apply finrank_euclideanSpace_fin v i
  let f := fun v => (adBasis hQ).repr v i
  have hx := congrArg f (h k).1
  have hz := congrArg f (h k).2.1
  have hw' := congrArg f hw
  have hm' := congrArg f hm
  simp only [f, map_add, map_sub, map_smul, map_neg, PiLp.add_apply, PiLp.sub_apply,
    PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, he] at hx hz hw' hm' ⊢
  exact adScalar hd hr (adPositive hQ hp i) hx hz hw' hm'


noncomputable def adFactor {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hQ : Q.IsSymmetric)
    (d r : ℝ) := adRate d (adEig hQ (Fin.last n)) (adEig hQ 0) r

theorem adWorst {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hQ : Q.IsSymmetric)
    (d r : ℝ) : ∃ i, adFactor hQ d r = adMode d r (adEig hQ i) := by
  unfold adFactor adRate
  split
  · exact ⟨Fin.last n, rfl⟩
  · exact ⟨0, rfl⟩

theorem adBound {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hQ : Q.IsSymmetric)
    (hp : adPD Q) {q w : AdSpace n} {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hw : Q w + d • w = -q) {x z m : ℕ → AdSpace n} (h : adPath Q q d r x z m)
    (k : ℕ) (hm : m k = d • z k) :
    ‖z (k+1) - w‖ ≤ adFactor hQ d r * ‖z k - w‖ := by
  have ha := adPositive hQ hp (Fin.last n)
  have ht : Antitone (adEig hQ) := hQ.eigenvalues_antitone finrank_euclideanSpace_fin
  have hu (i : Fin (n+1)) : adMode d r (adEig hQ i) ≤ adFactor hQ d r :=
    adRate_upper hd ha hr (ht (Fin.le_last i)) (ht (Fin.zero_le i))
  have hl (i : Fin (n+1)) := (adMode_bounds hd hr (adPositive hQ hp i)).1
  have hf := (hl 0).trans_le (hu 0)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hf.le (norm_nonneg _))).mp
  rw [mul_pow, ← (adBasis hQ).repr.norm_map (z (k+1) - w),
    ← (adBasis hQ).repr.norm_map (z k - w), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [adDiagonal hQ hp hd hr hw h k hm i, mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (hl i).le hf.le).mpr (hu i)) (sq_nonneg _)

theorem adConverge {n : ℕ} {z : ℕ → AdSpace n} {w : AdSpace n}
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (h : ∀ k, ‖z (k+1) - w‖ ≤ c * ‖z k - w‖) :
    Tendsto z atTop (𝓝 w) := by
  have hb (k : ℕ) : ‖z k - w‖ ≤ c ^ k * ‖z 0 - w‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (h k).trans (mul_le_mul_of_nonneg_left ih hc.le)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  apply squeeze_zero (fun k => norm_nonneg _) hb
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').mul_const ‖z 0 - w‖

theorem adXlimit {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n}
    {q w : AdSpace n} {d r : ℝ} (hr : 0 < r)
    {x z m : ℕ → AdSpace n} (h : adPath Q q d r x z m)
    (hz : Tendsto z atTop (𝓝 w)) : Tendsto x atTop (𝓝 w) := by
  have hm : Tendsto m atTop (𝓝 (d • w)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simp_rw [adMu h]
    exact ((tendsto_add_atTop_iff_nat 1).mpr hz).const_smul d
  have ht := (((tendsto_add_atTop_iff_nat 1).mpr hz).const_smul (d+r)).sub hm
  have ht' := ht.const_smul r⁻¹
  have he (k : ℕ) : r⁻¹ • ((d+r) • z (k+1) - m k) = x (k+1) := by
    rw [(h k).2.1, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have hw : r⁻¹ • ((d+r) • w - d • w) = w := by
    rw [add_smul, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [he, hw] using ht'

theorem adAttain {n : ℕ} {Q : AdSpace n →ₗ[ℝ] AdSpace n} (hQ : Q.IsSymmetric)
    (hp : adPD Q) {q w : AdSpace n} {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hw : Q w + d • w = -q) :
    ∃ x z m, adPath Q q d r x z m ∧ z 1 ≠ w ∧
      ‖z 2 - w‖ = adFactor hQ d r * ‖z 1 - w‖ := by
  obtain ⟨i, hi⟩ := adWorst hQ d r
  have hc : 0 < adFactor hQ d r := by
    rw [hi]
    exact (adMode_bounds hd hr (adPositive hQ hp i)).1
  let v := adBasis hQ i
  obtain ⟨x, z, m, h, _, hz, hm⟩ := adExist hp q hd hr 0 (v + w) (d • (v + w))
  have hm' (k : ℕ) : m k = d • z k := by
    cases k with
    | zero => rw [hm, hz]
    | succ k => exact adMu h k
  have he (k : ℕ) : z k - w = (adFactor hQ d r ^ k) • v := by
    induction k with
    | zero => rw [hz, add_sub_cancel_right, pow_zero, one_smul]
    | succ k ih =>
      apply (adBasis hQ).repr.injective
      ext j
      rw [adDiagonal hQ hp hd hr hw h k (hm' k) j, ih]
      by_cases hj : j = i
      · subst j
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, hi, pow_succ', mul_assoc]
      · simp [v, map_smul, OrthonormalBasis.repr_self, EuclideanSpace.single, hj]
  have hn : ‖v‖ = 1 := (adBasis hQ).orthonormal.norm_eq_one i
  have hn' (k : ℕ) : ‖z k - w‖ = adFactor hQ d r ^ k := by
    rw [he, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (pow_pos hc k)]
  refine ⟨x, z, m, h, ?_, ?_⟩
  · apply sub_ne_zero.mp
    apply norm_ne_zero_iff.mp
    rw [hn', pow_one]
    exact hc.ne'
  · rw [hn', hn', pow_one, sq]

-- [REPAIR] Indexing: read the indexed sequence in Theorem 1 literally as z^(k+1).
-- The multiplier identity is automatic after the first update. At k=0 the
-- unshifted estimate is also included whenever the initial pair is compatible.
-- [REPAIR] Strengthening: include sharpness via an actual trajectory and existence for all
-- starts, making the uniform worst-case interpretation of the appendix explicit.
def claim_1 : Prop :=
  ∀ (n : ℕ) (Q : AdSpace n →ₗ[ℝ] AdSpace n) (hQ : Q.IsSymmetric),
    adPD Q → ∀ (q : AdSpace n) (d : ℝ), 0 < d →
    ∃ w : AdSpace n,
      (∀ x z, x = z → x ≠ w → adObjective Q q d w w < adObjective Q q d x z) ∧
      (∀ r : ℝ, 0 < r →
        0 < adFactor hQ d r ∧ adFactor hQ d r < 1 ∧
        (∀ x₀ z₀ m₀, ∃ x z m, adPath Q q d r x z m ∧ x 0 = x₀ ∧ z 0 = z₀ ∧ m 0 = m₀) ∧
        (∀ x z m, adPath Q q d r x z m →
          Tendsto x atTop (𝓝 w) ∧ Tendsto z atTop (𝓝 w) ∧
          (∀ k, ‖z (k+2) - w‖ ≤ adFactor hQ d r * ‖z (k+1) - w‖) ∧
          (m 0 = d • z 0 → ‖z 1 - w‖ ≤ adFactor hQ d r * ‖z 0 - w‖)) ∧
        (∃ x z m, adPath Q q d r x z m ∧ z 1 ≠ w ∧
          ‖z 2 - w‖ = adFactor hQ d r * ‖z 1 - w‖)) ∧
      (let a := adEig hQ (Fin.last n)
       let b := adEig hQ 0
       let s := adBest d a b
       0 < s ∧ adFactor hQ d s = adValue d a b ∧
       ∀ r : ℝ, 0 < r → adFactor hQ d s ≤ adFactor hQ d r)

theorem prove_claim_1 : claim_1 := by
  intro n Q hQ hp q d hd
  obtain ⟨w, hw, _⟩ := adInvert hp hd (-q)
  refine ⟨w, adMin hQ hp hd hw, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi⟩ := adWorst hQ d r
    have hc : 0 < adFactor hQ d r ∧ adFactor hQ d r < 1 := by
      rw [hi]
      exact adMode_bounds hd hr (adPositive hQ hp i)
    refine ⟨hc.1, hc.2, adExist hp q hd hr, ?_, adAttain hQ hp hd hr hw⟩
    intro x z m h
    have hb := adBound hQ hp hd hr hw h
    have hb' (k : ℕ) := hb (k+1) (adMu h k)
    have hz : Tendsto z atTop (𝓝 w) :=
      (tendsto_add_atTop_iff_nat 1).mp (adConverge (z := fun k => z (k+1)) hc.1 hc.2 hb')
    exact ⟨adXlimit hr h hz, hz, hb', hb 0⟩
  · have ht : Antitone (adEig hQ) := hQ.eigenvalues_antitone finrank_euclideanSpace_fin
    exact adRate_opt hd (adPositive hQ hp (Fin.last n)) (ht (Fin.zero_le (Fin.last n)))

end Audit.A11172
