import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11456

-- Kingma and Ba, arXiv 1412.6980v9, official PDF, printed page numbers.
-- Theorem 4.1 on p.4 is restated as Theorem 10.5 on pp.13-14.
-- PDF SHA256 eab9c73ae2ceda884b94830bda99312254bac4806f6c9f045cbab90721ecda31
-- Algorithm 1 and §2.1 are on p.2. Equation (5) and the online protocol are on p.4.
-- Coordinates are indexed by Fin d. Time starts at 1, with m and v also used at 0.
abbrev AdamVec (d : ℕ) := Fin d → ℝ

structure AdamData (d : ℕ) where
  α : ℝ
  β₁ : ℝ
  β₂ : ℝ
  decay : ℝ
  G : ℝ
  Gi : ℝ
  D : ℝ
  Di : ℝ
  X : Set (AdamVec d)
  best : AdamVec d
  f : ℕ → AdamVec d → ℝ
  grad : ℕ → AdamVec d → AdamVec d
  θ : ℕ → AdamVec d
  g : ℕ → AdamVec d
  m : ℕ → AdamVec d
  v : ℕ → AdamVec d
  mh : ℕ → AdamVec d
  vh : ℕ → AdamVec d

noncomputable def adamNorm {d : ℕ} (x : AdamVec d) : ℝ :=
  Real.sqrt (∑ i, (x i) ^ 2)

noncomputable def AdamData.gamma {d : ℕ} (a : AdamData d) : ℝ :=
  a.β₁ ^ 2 / Real.sqrt a.β₂

-- [REPAIR] IMPLICIT_GUARD: positive stepsize, nonnegative norm bounds, β₂ > 0 for the printed ratio defining gamma.
def AdamData.params {d : ℕ} (a : AdamData d) : Prop :=
  0 < a.α ∧ 0 ≤ a.β₁ ∧ a.β₁ < 1 ∧ 0 < a.β₂ ∧ a.β₂ < 1 ∧
  a.gamma < 1 ∧ 0 < a.decay ∧ a.decay < 1 ∧
  0 ≤ a.G ∧ 0 ≤ a.Gi ∧ 0 ≤ a.D ∧ 0 ≤ a.Di

-- Definition 10.1 and the global gradient assumptions of Theorem 4.1.
-- The derivative acts by the dot product with grad. Infinity bounds are coordinatewise.
def AdamData.losses {d : ℕ} (a : AdamData d) (T : ℕ) : Prop :=
  ∀ t ∈ Finset.Icc 1 T,
    (∀ (x y : AdamVec d) (s : ℝ), 0 ≤ s → s ≤ 1 →
      a.f t (s • x + (1 - s) • y) ≤ s * a.f t x + (1 - s) * a.f t y) ∧
    (∀ x : AdamVec d,
      (∃ L : AdamVec d →L[ℝ] ℝ, HasFDerivAt (a.f t) L x ∧
        ∀ u, L u = ∑ i, a.grad t x i * u i) ∧
      adamNorm (a.grad t x) ≤ a.G ∧ ∀ i, |a.grad t x i| ≤ a.Gi)

def AdamData.minimizer {d : ℕ} (a : AdamData d) (T : ℕ) : Prop :=
  a.best ∈ a.X ∧ ∀ x ∈ a.X,
    (∑ t ∈ Finset.Icc 1 T, a.f t a.best) ≤ ∑ t ∈ Finset.Icc 1 T, a.f t x

def AdamData.distances {d : ℕ} (a : AdamData d) (T : ℕ) : Prop :=
  ∀ n ∈ Finset.Icc 1 T, ∀ m ∈ Finset.Icc 1 T,
    adamNorm (a.θ n - a.θ m) ≤ a.D ∧ ∀ i, |a.θ m i - a.θ n i| ≤ a.Di

-- [REPAIR] CONSERVATIVE_NARROWING: θ 1 is the input θ₀ of Algorithm 1. In §4 and on p.14
-- round t plays θ t, observes g t there, then produces θ (t+1). Use the p.14
-- correction 1 - β₁^t with the decaying coefficient in the moment recurrence.
-- [REPAIR] IMPLICIT_GUARD: require real square roots and positive update denominators.
-- The p.14 update uses ε = 0. The same trace below also covers Algorithm 1 with ε > 0.
def AdamData.run {d : ℕ} (a : AdamData d) (T : ℕ) (ε : ℝ) : Prop :=
  a.m 0 = 0 ∧ a.v 0 = 0 ∧
  ∀ t ∈ Finset.Icc 1 T,
    let b := a.β₁ * a.decay ^ (t - 1)
    let η := a.α / Real.sqrt (t : ℝ)
    a.g t = a.grad t (a.θ t) ∧ ∀ i,
      a.m t i = b * a.m (t - 1) i + (1 - b) * a.g t i ∧
      a.v t i = a.β₂ * a.v (t - 1) i + (1 - a.β₂) * (a.g t i) ^ 2 ∧
      a.mh t i = a.m t i / (1 - a.β₁ ^ t) ∧
      a.vh t i = a.v t i / (1 - a.β₂ ^ t) ∧
      0 ≤ a.vh t i ∧ 0 < Real.sqrt (a.vh t i) + ε ∧
      a.θ (t + 1) i = a.θ t i - η * a.mh t i / (Real.sqrt (a.vh t i) + ε)

def AdamData.valid {d : ℕ} (a : AdamData d) (T : ℕ) (ε : ℝ) : Prop :=
  a.params ∧ a.losses T ∧ a.minimizer T ∧ a.distances T ∧ a.run T ε

-- Equation (5).
noncomputable def AdamData.regret {d : ℕ} (a : AdamData d) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (a.f t (a.θ t) - a.f t a.best)

noncomputable def AdamData.firstTerm {d : ℕ} (a : AdamData d) (T : ℕ) : ℝ :=
  a.D ^ 2 / (2 * a.α * (1 - a.β₁)) * ∑ i, Real.sqrt ((T : ℝ) * a.vh T i)

noncomputable def AdamData.middleTerm {d : ℕ} (a : AdamData d) (T : ℕ) : ℝ :=
  a.α * (1 + a.β₁) * a.Gi /
    ((1 - a.β₁) * Real.sqrt (1 - a.β₂) * (1 - a.gamma) ^ 2) *
    ∑ i, Real.sqrt (∑ t ∈ Finset.Icc 1 T, (a.g t i) ^ 2)

noncomputable def AdamData.lastTerm {d : ℕ} (a : AdamData d) : ℝ :=
  ∑ _i : Fin d, a.Di ^ 2 * a.Gi * Real.sqrt (1 - a.β₂) /
    (2 * a.α * (1 - a.β₁) * (1 - a.decay) ^ 2)

noncomputable def AdamData.bound {d : ℕ} (a : AdamData d) (T : ℕ) : ℝ :=
  a.firstTerm T + a.middleTerm T + a.lastTerm

-- [REPAIR] CONSERVATIVE_NARROWING: use positive dimension and the online update on p.14,
-- i.e. ε = 0. The counterexample is also verified with positive stabilization.
def claim_1 : Prop :=
  ∀ (d T : ℕ), 0 < d → 1 ≤ T → ∀ a : AdamData d,
    a.valid T 0 → a.regret T ≤ a.bound T

noncomputable def adamSlope : ℝ := 1 / 10000000000

theorem adamSlope_pos : 0 < adamSlope := by norm_num [adamSlope]

noncomputable def adamExample (ε : ℝ) : AdamData 1 where
  α := 1
  β₁ := 1 / 4
  β₂ := 399 / 400
  decay := 1 / 10
  G := adamSlope
  Gi := adamSlope
  D := 1
  Di := 1
  X := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  best := 0
  f := fun _ x => adamSlope * x 0
  grad := fun _ _ _ => adamSlope
  θ := fun t _ => if t = 1 then 1 else 1 - adamSlope / (adamSlope + ε)
  g := fun _ _ => adamSlope
  m := fun t _ => if t = 0 then 0 else (1 - 1 / 4) * adamSlope
  v := fun t _ => if t = 0 then 0 else (1 - 399 / 400) * adamSlope ^ 2
  mh := fun _ _ => adamSlope
  vh := fun _ _ => adamSlope ^ 2

theorem adamGammaBound (ε : ℝ) : (adamExample ε).gamma ≤ 1 / 2 := by
  have hs : (1 : ℝ) / 2 ≤ Real.sqrt (399 / 400) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  change (1 / 4 : ℝ) ^ 2 / Real.sqrt (399 / 400) ≤ 1 / 2
  rw [div_le_iff₀ (by linarith : 0 < Real.sqrt (399 / 400 : ℝ))]
  linarith

theorem adamParams (ε : ℝ) : (adamExample ε).params := by
  have h : (adamExample ε).gamma < 1 :=
    lt_of_le_of_lt (adamGammaBound ε) (by norm_num)
  unfold AdamData.params
  refine ⟨?_, ?_, ?_, ?_, ?_, h, ?_, ?_, adamSlope_pos.le, adamSlope_pos.le, ?_, ?_⟩ <;>
    norm_num [adamExample]

theorem adamLosses (ε : ℝ) : (adamExample ε).losses 1 := by
  intro t _
  constructor
  · intro x y s _ _
    change adamSlope * (s * x 0 + (1 - s) * y 0) ≤
      s * (adamSlope * x 0) + (1 - s) * (adamSlope * y 0)
    exact le_of_eq (by ring)
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · let L : AdamVec 1 →L[ℝ] ℝ :=
        adamSlope • (ContinuousLinearMap.proj 0 : AdamVec 1 →L[ℝ] ℝ)
      refine ⟨L, L.hasFDerivAt, ?_⟩
      intro u
      rw [Fin.sum_univ_one]
      rfl
    · unfold adamNorm
      rw [Fin.sum_univ_one]
      exact (Real.sqrt_sq adamSlope_pos.le).le
    · intro i
      exact (abs_of_pos adamSlope_pos).le

theorem adamMinimizer (ε : ℝ) : (adamExample ε).minimizer 1 := by
  constructor
  · intro i
    exact ⟨le_rfl, zero_le_one⟩
  · intro x hx
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact mul_le_mul_of_nonneg_left (hx 0).1 adamSlope_pos.le

theorem adamDistances (ε : ℝ) : (adamExample ε).distances 1 := by
  simp [AdamData.distances, adamNorm, adamExample]

theorem adamRun (ε : ℝ) (hε : 0 ≤ ε) : (adamExample ε).run 1 ε := by
  refine ⟨rfl, rfl, ?_⟩
  intro t ht
  have ht' : t = 1 := by simpa using ht
  subst t
  refine ⟨rfl, ?_⟩
  intro i
  refine ⟨?_, ?_, ?_, ?_, sq_nonneg adamSlope, ?_, ?_⟩
  · norm_num [adamExample, adamSlope]
  · norm_num [adamExample, adamSlope]
  · norm_num [adamExample, adamSlope]
  · norm_num [adamExample, adamSlope]
  · change 0 < Real.sqrt (adamSlope ^ 2) + ε
    rw [Real.sqrt_sq adamSlope_pos.le]
    exact add_pos_of_pos_of_nonneg adamSlope_pos hε
  · change 1 - adamSlope / (adamSlope + ε) =
      1 - 1 / Real.sqrt ((1 : ℕ) : ℝ) * adamSlope / (Real.sqrt (adamSlope ^ 2) + ε)
    rw [Nat.cast_one, Real.sqrt_one, div_one, one_mul, Real.sqrt_sq adamSlope_pos.le]

theorem adamValid (ε : ℝ) (hε : 0 ≤ ε) : (adamExample ε).valid 1 ε :=
  ⟨adamParams ε, adamLosses ε, adamMinimizer ε, adamDistances ε, adamRun ε hε⟩

-- NOTE adamFeasible and adamDiameter cover the entire interval, including the
-- NOTE prediction, next iterate and comparator. This also covers the distance used on p.15.
theorem adamFeasible (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ t, (adamExample ε).θ t ∈ (adamExample ε).X := by
  have hp := add_pos_of_pos_of_nonneg adamSlope_pos hε
  intro t i
  change 0 ≤ (if t = 1 then 1 else 1 - adamSlope / (adamSlope + ε)) ∧
    (if t = 1 then 1 else 1 - adamSlope / (adamSlope + ε)) ≤ 1
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (le_add_of_nonneg_right hε)),
      sub_le_self _ (div_nonneg adamSlope_pos.le hp.le)⟩

theorem adamDiameter (ε : ℝ) (x y : AdamVec 1)
    (hx : x ∈ (adamExample ε).X) (hy : y ∈ (adamExample ε).X) :
    adamNorm (x - y) ≤ (adamExample ε).D ∧
      ∀ i, |x i - y i| ≤ (adamExample ε).Di := by
  have h : ∀ i, |x i - y i| ≤ 1 := by
    intro i
    have hxi : 0 ≤ x i ∧ x i ≤ 1 := hx i
    have hyi : 0 ≤ y i ∧ y i ≤ 1 := hy i
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, h⟩
  unfold adamNorm
  rw [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  exact h 0

theorem adamRegretOne (ε : ℝ) : (adamExample ε).regret 1 = adamSlope := by
  simp [AdamData.regret, adamExample]

theorem adamSqrtOneSub : Real.sqrt (1 - (399 : ℝ) / 400) = 1 / 20 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

theorem adamFirst (ε : ℝ) : (adamExample ε).firstTerm 1 = 2 / 3 * adamSlope := by
  unfold AdamData.firstTerm
  rw [Fin.sum_univ_one, Nat.cast_one, one_mul]
  change (1 : ℝ) ^ 2 / (2 * 1 * (1 - 1 / 4)) * Real.sqrt (adamSlope ^ 2) =
    2 / 3 * adamSlope
  rw [Real.sqrt_sq adamSlope_pos.le]
  ring

theorem adamMiddle (ε : ℝ) : (adamExample ε).middleTerm 1 < adamSlope / 1000 := by
  have hg := adamGammaBound ε
  have hs : 1 / 4 ≤ (1 - (adamExample ε).gamma) ^ 2 := by
    nlinarith only [hg, sq_nonneg (1 / 2 - (adamExample ε).gamma)]
  have hd : 3 / 320 ≤ (1 - 1 / 4) * (1 / 20) * (1 - (adamExample ε).gamma) ^ 2 := by
    linarith only [hs]
  unfold AdamData.middleTerm
  rw [Fin.sum_univ_one, Finset.Icc_self, Finset.sum_singleton]
  change (1 : ℝ) * (1 + 1 / 4) * adamSlope /
      ((1 - 1 / 4) * Real.sqrt (1 - 399 / 400) * (1 - (adamExample ε).gamma) ^ 2) *
      Real.sqrt (adamSlope ^ 2) < adamSlope / 1000
  rw [adamSqrtOneSub, Real.sqrt_sq adamSlope_pos.le, div_mul_eq_mul_div,
    div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hd)]
  unfold adamSlope
  linarith only [hd]

theorem adamLast (ε : ℝ) : (adamExample ε).lastTerm = 10 / 243 * adamSlope := by
  unfold AdamData.lastTerm
  rw [Fin.sum_univ_one]
  change 1 ^ 2 * adamSlope * Real.sqrt (1 - 399 / 400) /
    (2 * 1 * (1 - 1 / 4) * (1 - 1 / 10) ^ 2) = 10 / 243 * adamSlope
  rw [adamSqrtOneSub]
  ring

theorem adamStrictBound (ε : ℝ) : (adamExample ε).bound 1 < 4 / 5 * adamSlope := by
  unfold AdamData.bound
  rw [adamFirst, adamLast]
  linarith only [adamMiddle ε, adamSlope_pos]

theorem adamCounterexample (ε : ℝ) (hε : 0 ≤ ε) :
    (adamExample ε).valid 1 ε ∧ (adamExample ε).bound 1 < (adamExample ε).regret 1 := by
  refine ⟨adamValid ε hε, ?_⟩
  rw [adamRegretOne]
  linarith only [adamStrictBound ε, adamSlope_pos]

-- NOTE adamCounterexample works for every ε ≥ 0. Even charging the loss AFTER the
-- NOTE step with Algorithm 1's default ε = 10⁻⁸ fails, as checked by adamAfterDefault.
theorem adamAfterDefault :
    let a := adamExample (1 / 100000000)
    a.valid 1 (1 / 100000000) ∧ a.bound 1 < a.f 1 (a.θ 2) - a.f 1 a.best := by
  refine ⟨adamValid _ (by norm_num), lt_trans (adamStrictBound _) ?_⟩
  norm_num [adamExample, adamSlope]

-- NOTE On p.15 the very last display uses β₁ in place of 1 - β₁ in the last term.
-- NOTE adamPageFifteen checks that even that larger expression is below 4g/5.
theorem adamPageFifteen (ε : ℝ) :
    let a := adamExample ε
    a.firstTerm 1 + a.middleTerm 1 +
      (∑ _i : Fin 1, a.Di ^ 2 * a.Gi * Real.sqrt (1 - a.β₂) /
        (2 * a.α * a.β₁ * (1 - a.decay) ^ 2)) < 4 / 5 * adamSlope := by
  dsimp only
  rw [adamFirst, Fin.sum_univ_one]
  change 2 / 3 * adamSlope + (adamExample ε).middleTerm 1 +
    1 ^ 2 * adamSlope * Real.sqrt (1 - 399 / 400) /
      (2 * 1 * (1 / 4) * (1 - 1 / 10) ^ 2) < 4 / 5 * adamSlope
  have hlast : 1 ^ 2 * adamSlope * (1 / 20) /
      (2 * 1 * (1 / 4) * (1 - 1 / 10) ^ 2) = 10 / 81 * adamSlope := by ring
  rw [adamSqrtOneSub, hlast]
  linarith only [adamMiddle ε, adamSlope_pos]

-- NOTE At T = 1, p.12 Lemma 10.3 would require g ≤ 2g². Thus the p.13 step
-- NOTE Apply Lemma 10.3 fails. Its resulting estimate differs from Lemma 10.4 as stated.
-- NOTE After We apply Lemma 10.4 on p.14 the sum would give g ≤ 5g/6 + B,
-- NOTE where B is the middle term, strictly below g/1000. The m₀ cross term is zero.
theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hv : (adamExample 0).valid 1 0 :=
    ⟨adamParams 0, adamLosses 0, adamMinimizer 0, adamDistances 0, adamRun 0 le_rfl⟩
  have hb := h 1 1 Nat.one_pos le_rfl (adamExample 0) hv
  rw [adamRegretOne, AdamData.bound, adamFirst, adamLast] at hb
  linarith only [hb, adamMiddle 0, adamSlope_pos]

end Audit.A11456
