import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11479

open Matrix Filter
open scoped Topology

variable {n p : ℕ}

noncomputable def lassoCost (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (t : ℝ) (b : Fin p → ℝ) : ℝ :=
  (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / 2 + t * ∑ j, |b j|

def lassoFit (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (t : ℝ) (b : Fin p → ℝ) : Prop :=
  ∀ z, lassoCost X y t b ≤ lassoCost X y t z

noncomputable def corr (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (b : Fin p → ℝ) : Fin p → ℝ :=
  Xᵀ *ᵥ (y - X *ᵥ b)

def rowDominant (A : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| ≤ |A i i|

def coordinateKKT (t : ℝ) (b c : Fin p → ℝ) : Prop :=
  ∀ i, |c i| ≤ t ∧ (0 < b i → c i = t) ∧ (b i < 0 → c i = -t)

lemma linearTermNonpos {q a m : ℝ} (hm : 0 < m)
    (h : ∀ r : ℝ, 0 < r → r < m → r * q ≤ r ^ 2 * a / 2) : q ≤ 0 := by
  have lim : Tendsto (fun r : ℝ => r * a / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have l : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (l.mul_const a).div_const 2
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT hm] with r hr
  apply le_of_mul_le_mul_left _ hr.1
  linarith only [h r hr.1 hr.2]

lemma coordinateRight {b c t a : ℝ} (ht : 0 ≤ t)
    (h : ∀ r : ℝ, 0 ≤ r ^ 2 * a / 2 - r * c + t * (|b + r| - |b|)) :
    c ≤ t ∧ (b < 0 → c ≤ -t) := by
  constructor
  · apply sub_nonpos.mp
    apply linearTermNonpos (a := a) (show (0 : ℝ) < 1 from zero_lt_one)
    intro r hr _
    have h1 := abs_add_le b r
    rw [abs_of_pos hr] at h1
    linarith only [h r, mul_le_mul_of_nonneg_left h1 ht]
  · intro hb
    apply sub_nonpos.mp
    apply linearTermNonpos (a := a) (neg_pos.mpr hb)
    intro r _ hr
    have e := h r
    rw [abs_of_neg hb, abs_of_neg (show b + r < 0 by linarith)] at e
    linarith only [e]

lemma coordinateOptimal {b c t a : ℝ} (ht : 0 ≤ t)
    (h : ∀ r : ℝ, 0 ≤ r ^ 2 * a / 2 - r * c + t * (|b + r| - |b|)) :
    |c| ≤ t ∧ (0 < b → c = t) ∧ (b < 0 → c = -t) := by
  obtain ⟨hu, hn⟩ := coordinateRight ht h
  have h' : ∀ r : ℝ, 0 ≤ r ^ 2 * a / 2 - r * (-c) + t * (|-b + r| - |-b|) := by
    intro r
    rw [show -b + r = -(b + -r) by ring, abs_neg, abs_neg]
    linarith only [h (-r)]
  obtain ⟨hl, hp⟩ := coordinateRight ht h'
  refine ⟨abs_le.mpr ⟨by linarith, hu⟩, ?_, ?_⟩
  · intro hb
    linarith only [hp (neg_neg_of_pos hb), hu]
  · intro hb
    linarith only [hn hb, hl]

lemma perturbL1 (b : Fin p → ℝ) (j : Fin p) (r : ℝ) :
    (∑ i, |(b + r • (Pi.single j (1 : ℝ) : Fin p → ℝ)) i|) =
      |b j + r| - |b j| + ∑ i, |b i| := by
  rw [← Finset.add_sum_erase Finset.univ (fun i => |b i|) (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun i => |(b + r • (Pi.single j (1 : ℝ) : Fin p → ℝ)) i|)
        (Finset.mem_univ j)]
  have er : (∑ i ∈ Finset.univ.erase j, |(b + r • (Pi.single j (1 : ℝ) : Fin p → ℝ)) i|) =
      ∑ i ∈ Finset.univ.erase j, |b i| := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
  rw [er]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  ring

lemma perturbSq (z x : Fin n → ℝ) (r : ℝ) :
    (z - r • x) ⬝ᵥ (z - r • x) / 2 =
      z ⬝ᵥ z / 2 + r ^ 2 * (x ⬝ᵥ x) / 2 - r * (x ⬝ᵥ z) := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm z x]
  ring

lemma fitKKT {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {t : ℝ}
    {b : Fin p → ℝ} (ht : 0 ≤ t) (hb : lassoFit X y t b) :
    coordinateKKT t b (corr X y b) := by
  intro j
  apply coordinateOptimal (a := X.col j ⬝ᵥ X.col j) ht
  intro r
  have h := hb (b + r • (Pi.single j (1 : ℝ) : Fin p → ℝ))
  unfold lassoCost at h
  rw [perturbL1, mulVec_add, mulVec_smul, mulVec_single_one, ← sub_sub, perturbSq] at h
  change 0 ≤ r ^ 2 * (X.col j ⬝ᵥ X.col j) / 2 -
    r * (X.col j ⬝ᵥ (y - X *ᵥ b)) + t * (|b j + r| - |b j|)
  linarith only [h]

lemma boundarySign {A : Matrix (Fin p) (Fin p) ℝ} (hp : A.PosDef) (hd : rowDominant A)
    {d : ℝ} (hd0 : 0 ≤ d) {u : Fin p → ℝ} (hu : ∀ j, |u j| ≤ d)
    {i : Fin p} (hi : u i = d) : 0 ≤ (A *ᵥ u) i := by
  have off : |∑ j ∈ Finset.univ.erase i, A i j * u j| ≤ A i i * d := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * d := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have h := hd i
        rw [abs_of_pos hp.diag_pos] at h
        exact mul_le_mul_of_nonneg_right h hd0
  change 0 ≤ ∑ j, A i j * u j
  rw [← Finset.add_sum_erase Finset.univ (fun j => A i j * u j) (Finset.mem_univ i), hi]
  linarith only [(abs_le.mp off).1]

-- Clip to the box and test the excess vector against the positive definite form.
lemma boxComparison {A : Matrix (Fin p) (Fin p) ℝ} (hp : A.PosDef) (hd : rowDominant A)
    {d : ℝ} (hd0 : 0 ≤ d) {v : Fin p → ℝ}
    (hpos : ∀ i, d < v i → (A *ᵥ v) i ≤ 0)
    (hneg : ∀ i, v i < -d → 0 ≤ (A *ᵥ v) i) :
    ∀ i, |v i| ≤ d := by
  let u : Fin p → ℝ := fun i => max (-d) (min d (v i))
  have hu : ∀ i, |u i| ≤ d := by
    intro i
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have he : v - u = 0 := by
    by_contra hne
    have hstrict : 0 < (v - u) ⬝ᵥ (A *ᵥ (v - u)) := by
      simpa only [star_trivial] using hp.dotProduct_mulVec_pos hne
    apply (not_le.mpr hstrict)
    rw [mulVec_sub, dotProduct]
    apply Finset.sum_nonpos
    intro i _
    simp only [Pi.sub_apply]
    by_cases hi : d < v i
    · have hui : u i = d := by
        simp only [u, min_eq_left hi.le, max_eq_right (show -d ≤ d by linarith)]
      have ha := boundarySign hp hd hd0 hu hui
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr ((hpos i hi).trans ha))
    by_cases hj : v i < -d
    · have hui : u i = -d := by
        simp only [u, min_eq_right (le_of_not_gt hi), max_eq_left hj.le]
      have ha := boundarySign hp hd hd0 (u := -u)
        (fun j => by simpa using hu j) (i := i) (by simp [hui])
      rw [mulVec_neg, Pi.neg_apply] at ha
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hneg i hj])
    have hui : u i = v i := by
      simp only [u, min_eq_right (le_of_not_gt hi), max_eq_right (le_of_not_gt hj)]
    simp [hui]
  exact (sub_eq_zero.mp he).symm ▸ hu

lemma kktOrder {s t : ℝ} {b z c f : Fin p → ℝ}
    (hb : coordinateKKT s b c) (hz : coordinateKKT t z f)
    (i : Fin p) (hi : |s - t| < c i - f i) : z i ≤ b i := by
  obtain ⟨hc, _, hn⟩ := hb i
  obtain ⟨hf, hp, _⟩ := hz i
  have h1 := le_abs_self (s - t)
  have h2 := neg_le_abs (s - t)
  have hz0 : z i ≤ 0 := by
    by_contra! hz'
    linarith [(abs_le.mp hc).2, hp hz']
  have hb0 : 0 ≤ b i := by
    by_contra! hb'
    linarith [(abs_le.mp hf).1, hn hb']
  exact hz0.trans hb0

lemma gramCancel {X : Matrix (Fin n) (Fin p) ℝ} (hg : (Xᵀ * X).PosDef)
    (b : Fin p → ℝ) : (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ b)) = b := by
  rw [mulVec_mulVec b Xᵀ X, mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hg.isUnit),
    one_mulVec]

lemma compareFits {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    (hg : (Xᵀ * X).PosDef) (hd : rowDominant (Xᵀ * X)⁻¹)
    {s t : ℝ} {b z : Fin p → ℝ}
    (hb : coordinateKKT s b (corr X y b)) (hz : coordinateKKT t z (corr X y z)) :
    ∀ i, |corr X y b i - corr X y z i| ≤ |s - t| := by
  have eq : (Xᵀ * X)⁻¹ *ᵥ (corr X y b - corr X y z) = z - b := by
    unfold corr
    rw [← mulVec_sub, sub_sub_sub_cancel_left, ← mulVec_sub, gramCancel hg]
  apply boxComparison hg.inv hd (abs_nonneg (s - t)) (v := corr X y b - corr X y z)
  · intro i hi
    rw [eq, Pi.sub_apply]
    exact sub_nonpos.mpr (kktOrder hb hz i hi)
  · intro i hi
    rw [eq, Pi.sub_apply]
    apply sub_nonneg.mpr
    apply kktOrder hz hb i
    rw [abs_sub_comm]
    rw [Pi.sub_apply] at hi
    linarith

lemma fitExists {X : Matrix (Fin n) (Fin p) ℝ} (hg : (Xᵀ * X).PosDef)
    (y : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ b, lassoFit X y t b := by
  let R := y ⬝ᵥ y + 1
  let box : Set (Fin n → ℝ) := Set.Icc (fun _ => -R) (fun _ => R)
  let lift : (Fin n → ℝ) → (Fin p → ℝ) :=
    fun z => (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (y - z))
  have hc : Continuous lift :=
    continuous_const.matrix_mulVec (continuous_const.matrix_mulVec
      (continuous_const.sub continuous_id))
  have hf : Continuous (lassoCost X y t) := by
    have hr : Continuous (fun b => y - X *ᵥ b) :=
      continuous_const.sub (continuous_const.matrix_mulVec continuous_id)
    exact ((hr.dotProduct hr).div_const 2).add
      (continuous_const.mul (continuous_finsetSum
        (f := fun (i : Fin p) (a : Fin p → ℝ) => |a i|) Finset.univ
        fun i _ => (continuous_apply i).abs))
  have cover : ∀ b, lassoCost X y t b ≤ lassoCost X y t 0 → b ∈ lift '' box := by
    intro b hb
    refine ⟨y - X *ᵥ b, ?_, ?_⟩
    · have h0 : lassoCost X y t 0 = y ⬝ᵥ y / 2 := by simp [lassoCost]
      rw [h0] at hb
      unfold lassoCost at hb
      have hn : 0 ≤ t * ∑ j, |b j| :=
        mul_nonneg ht (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      let z := y - X *ᵥ b
      have hz : z ⬝ᵥ z ≤ y ⬝ᵥ y := by
        dsimp only [z]
        linarith only [hb, hn]
      have bound : ∀ i, -R ≤ z i ∧ z i ≤ R := by
        intro i
        have hi : z i * z i ≤ z ⬝ᵥ z :=
          Finset.single_le_sum (f := fun j => z j * z j)
            (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        dsimp only [R]
        constructor <;> linarith only [hi, hz, sq_nonneg (z i - 1), sq_nonneg (z i + 1),
          mul_self_nonneg (z i)]
      exact ⟨fun i => (bound i).1, fun i => (bound i).2⟩
    · dsimp only [lift]
      rw [sub_sub_cancel, gramCancel hg]
  have h0 := cover 0 le_rfl
  have hk : IsCompact box := isCompact_Icc
  obtain ⟨b, _, h⟩ := (hk.image hc).exists_isMinOn ⟨0, h0⟩ hf.continuousOn
  refine ⟨b, fun z => ?_⟩
  rcases le_total (lassoCost X y t z) (lassoCost X y t 0) with hz | hz
  · exact h (cover z hz)
  · exact (h h0).trans hz

lemma slopeEstimate {f : ℝ → ℝ} {t d : ℝ} (ht : 0 ≤ t)
    (hl : ∀ s, 0 ≤ s → |f s - f t| ≤ |s - t|)
    (hd : HasDerivWithinAt f d (Set.Ici 0) t) : |d| ≤ 1 := by
  have hright : HasDerivWithinAt f d (Set.Ioi t) t :=
    hd.mono fun _ hs => ht.trans (le_of_lt hs)
  have lim := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hright
  apply le_of_tendsto lim.abs
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hts : t < s := hs
  rw [slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hts.ne')),
    one_mul]
  exact hl s (ht.trans hts.le)

lemma screenZero {s t c f b : ℝ} (ht : t ≤ s) (hl : |c - f| ≤ |t - s|)
    (hp : 0 < b → c = t) (hn : b < 0 → c = -t)
    (h : |f| < 2 * t - s) : b = 0 := by
  rw [abs_of_nonpos (sub_nonpos.mpr ht)] at hl
  have hc : |c| < t := by linarith only [hl, h, abs_sub_abs_le_abs_sub c f]
  rcases lt_trichotomy b 0 with hb | hb | hb
  · linarith only [hn hb, neg_le_abs c, hc]
  · exact hb
  · linarith only [hp hb, le_abs_self c, hc]

-- Every penalty on the half-line has a fit by fitExists.
-- The path parameter in Theorem 1 therefore has actual witnesses.
lemma hasLassoPath {X : Matrix (Fin n) (Fin p) ℝ} (hg : (Xᵀ * X).PosDef)
    (y : Fin n → ℝ) :
    ∃ B : ℝ → Fin p → ℝ, ∀ t, 0 ≤ t → lassoFit X y t (B t) := by
  refine ⟨fun t => if ht : 0 ≤ t then Classical.choose (fitExists hg y ht) else 0, ?_⟩
  intro t ht
  simp only [dite_eq_left ht]
  exact Classical.choose_spec (fitExists hg y ht)

-- [REPAIR] IMPLICIT_GUARD: P > 0 makes the finite maximum at L386 nonempty.
-- L720 gives N ≥ P. A queried coordinate j : Fin P itself requires P > 0.
-- L221–222 require zero column sums and zero response sum, with no intercept.
-- [REPAIR] SAFE_GENERALIZATION: lambda is nonnegative (L230). The derivative
-- within this domain is ordinary for t > 0 and includes the right derivative at 0.
-- B is constrained only on this domain. No smoothness is assumed of the path.
-- Existence and the estimate for two penalties are auxiliary lemmas only.
def claim_1 : Prop :=
  ∀ (N P : ℕ) (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ),
    0 < P → P ≤ N → (∀ j, (∑ i, X i j) = 0) → (∑ i, y i) = 0 →
    Function.Injective X.mulVec → rowDominant (Xᵀ * X)⁻¹ →
    ∀ B : ℝ → Fin P → ℝ, (∀ t, 0 ≤ t → lassoFit X y t (B t)) →
    ∀ (j : Fin P) (t : ℝ), 0 ≤ t →
      (∀ d, HasDerivWithinAt (fun s => corr X y (B s) j) d (Set.Ici 0) t → |d| ≤ 1) ∧
      (∀ M, IsGreatest (Set.range (fun i => |(Xᵀ *ᵥ y) i|)) M →
        |(Xᵀ *ᵥ y) j| < 2 * t - M → B t j = 0) ∧
      (∀ s, t < s → |corr X y (B s) j| < 2 * t - s → B t j = 0)

theorem prove_claim_1 : claim_1 := by
  intro N P X y _ _ _ _ hX hd
  have hg : (Xᵀ * X).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self X hX
  intro B hB j t ht
  have hK := fun (s : ℝ) (hs : 0 ≤ s) => fitKKT hs (hB s hs)
  have hl := fun (s : ℝ) (hs : 0 ≤ s) => compareFits hg hd (hK s hs) (hK t ht) j
  obtain ⟨_, hp, hn⟩ := hK t ht j
  refine ⟨fun _ h => slopeEstimate ht hl h, ?_, ?_⟩
  · intro M hM h
    let s := max t M
    have h0 : coordinateKKT s 0 (corr X y 0) := by
      intro i
      have hi : |(Xᵀ *ᵥ y) i| ≤ M := hM.2 ⟨i, rfl⟩
      simpa [corr, s] using hi.trans (le_max_right t M)
    have hL := compareFits hg hd (hK t ht) h0 j
    have hr : corr X y 0 j = (Xᵀ *ᵥ y) j := by simp [corr]
    apply screenZero (le_max_left t M) hL hp hn
    rw [hr]
    rcases le_total t M with htm | hmt
    · rwa [max_eq_right htm]
    rw [max_eq_left hmt]
    rcases hmt.eq_or_lt with he | he
    · linarith
    · linarith only [he, show |(Xᵀ *ᵥ y) j| ≤ M from hM.2 ⟨j, rfl⟩]
  · intro s hs h
    exact screenZero hs.le (compareFits hg hd (hK t ht) (hK s (ht.trans hs.le)) j) hp hn h

end Audit.A11479
