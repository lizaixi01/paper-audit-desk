import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4082

/-- 有限集上的平坦分布：在集合 A 上均匀，其余处为 0。 -/
noncomputable def flatDist (n : ℕ) (A : Finset (Fin n)) (ω : Fin n) : ℚ :=
  if ω ∈ A then (A.card : ℚ)⁻¹ else 0

/-- 两个有理值分布的全变差距离。 -/
noncomputable def tvDist (n : ℕ) (P Q : Fin n → ℚ) : ℚ :=
  (2 : ℚ)⁻¹ * ∑ ω, |P ω - Q ω|

lemma sum_flat (n : ℕ) (A : Finset (Fin n)) (hA : 0 < A.card) :
    (∑ ω : Fin n, flatDist n A ω) = 1 := by
  unfold flatDist
  simp [hA.ne']

lemma flat_nonneg (n : ℕ) (A : Finset (Fin n)) (ω : Fin n) : 0 ≤ flatDist n A ω := by
  unfold flatDist
  split <;> positivity

lemma abs_eq_add_sub_two_min {x y : ℚ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    |x - y| = x + y - 2 * min x y := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have hyx : y ≤ x := le_of_not_ge h
    rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring

lemma geom_bound (n : ℕ) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ((Finset.range n).sum fun i => q ^ i) ≤ (1 - q)⁻¹ := by
  have h := geom_sum_mul q n
  have h2 : (1 - q) * ((Finset.range n).sum fun i => q ^ i) = 1 - q ^ n := by
    nlinarith
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hpow : 0 ≤ q ^ n := pow_nonneg hq0 n
  have hle : (1 - q) * ((Finset.range n).sum fun i => q ^ i) ≤ 1 := by
    rw [h2]
    linarith
  have hres := (le_inv_mul_iff₀ hp).mpr (by simpa [mul_comm] using hle)
  simpa [mul_one] using hres

lemma min_flat (n : ℕ) (A B : Finset (Fin n)) (hA : 0 < A.card) (hB : 0 < B.card) (ω : Fin n) :
    min (flatDist n A ω) (flatDist n B ω) =
      if ω ∈ A ∩ B then ((max A.card B.card : ℕ) : ℚ)⁻¹ else 0 := by
  unfold flatDist
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
  · have hpa : (0 : ℚ) < (A.card : ℚ) := by exact_mod_cast hA
    have hpb : (0 : ℚ) < (B.card : ℚ) := by exact_mod_cast hB
    by_cases hab : A.card ≤ B.card
    · have hinv : ((B.card : ℚ)⁻¹) ≤ ((A.card : ℚ)⁻¹) := by
        exact (inv_le_inv₀ hpb hpa).2 (by exact_mod_cast hab)
      have habQ : (A.card : ℚ) ≤ (B.card : ℚ) := by exact_mod_cast hab
      rw [min_eq_right hinv]
      simp [Nat.cast_max, max_eq_right habQ]
    · have hba : B.card ≤ A.card := le_of_not_ge hab
      have hinv : ((A.card : ℚ)⁻¹) ≤ ((B.card : ℚ)⁻¹) := by
        exact (inv_le_inv₀ hpa hpb).2 (by exact_mod_cast hba)
      have hbaQ : (B.card : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast hba
      rw [min_eq_left hinv]
      simp [Nat.cast_max, max_eq_left hbaQ]

lemma tv_flat (n : ℕ) (A B : Finset (Fin n)) (hA : 0 < A.card) (hB : 0 < B.card) :
    tvDist n (flatDist n A) (flatDist n B) =
      1 - ((A ∩ B).card : ℚ) / ((max A.card B.card : ℕ) : ℚ) := by
  have hsum_min : (∑ ω : Fin n, min (flatDist n A ω) (flatDist n B ω)) =
      ((A ∩ B).card : ℚ) * ((max A.card B.card : ℕ) : ℚ)⁻¹ := by
    simp_rw [min_flat n A B hA hB]
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun ω : Fin n => ω ∈ A ∩ B) = A ∩ B := by
      ext ω
      simp
    rw [hf]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_abs : (∑ ω : Fin n, |flatDist n A ω - flatDist n B ω|) =
      2 - 2 * (((A ∩ B).card : ℚ) * ((max A.card B.card : ℕ) : ℚ)⁻¹) := by
    calc
      (∑ ω : Fin n, |flatDist n A ω - flatDist n B ω|)
          = ∑ ω : Fin n, (flatDist n A ω + flatDist n B ω -
              2 * min (flatDist n A ω) (flatDist n B ω)) := by
                apply Finset.sum_congr rfl
                intro ω hω
                exact abs_eq_add_sub_two_min (flat_nonneg n A ω) (flat_nonneg n B ω)
      _ = (∑ ω : Fin n, flatDist n A ω) + (∑ ω : Fin n, flatDist n B ω) -
              2 * (∑ ω : Fin n, min (flatDist n A ω) (flatDist n B ω)) := by
                rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 - 2 * (((A ∩ B).card : ℚ) * ((max A.card B.card : ℕ) : ℚ)⁻¹) := by
                rw [sum_flat n A hA, sum_flat n B hB, hsum_min]
                ring
  unfold tvDist
  rw [hsum_abs]
  ring

/-- Fact 2.3：平坦分布的全变差距离等于 Jaccard 型表达式 1-|A∩B|/max(|A|,|B|)。 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (A B : Finset (Fin n)), 0 < A.card → 0 < B.card →
    tvDist n (flatDist n A) (flatDist n B) =
      1 - ((A ∩ B).card : ℚ) / ((max A.card B.card : ℕ) : ℚ)

theorem prove_claim_1 : claim_1 := by
  intro n A B hA hB
  exact tv_flat n A B hA hB

/- ===== Lemma 2.2: 完整的 constrained agreement 下界 ===== -/

/-- 每个元素独立地以概率 p 属于 A（或 B）时，子集 A 的概率质量。 -/
noncomputable def probSet (n : ℕ) (p : ℚ) (A : Finset (Fin n)) : ℚ :=
  p ^ A.card * (1 - p) ^ (n - A.card)

/-- 约束一致博弈的策略：Alice 从 A 选一个元素，Bob 从 B 选一个元素。 -/
structure ConstrainedStrategy (n : ℕ) where
  f : Finset (Fin n) → Fin n
  g : Finset (Fin n) → Fin n
  hf : ∀ A : Finset (Fin n), A.Nonempty → f A ∈ A
  hg : ∀ B : Finset (Fin n), B.Nonempty → g B ∈ B

/-- err_{D_p}(f,g) = 1 - Pr[f(A)=g(B)]；空集上无元素可选，故空集对必然算作不一致。 -/
noncomputable def caErr (n : ℕ) (p : ℚ) (s : ConstrainedStrategy n) : ℚ :=
  ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
    probSet n p A * probSet n p B *
      (if A.Nonempty ∧ B.Nonempty then
         (if s.f A = s.g B then (0 : ℚ) else 1)
       else 1)

/-- Lemma 2.2：对 p ∈ [0,1]，任何 constrained agreement 策略的误差至少为
2(1-p)/(2-p)。空集对按“无法一致”计入误差，使 p=0 端点也得到 1≥1；
没有把 p 缩到开区间。 -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (p : ℚ), 0 ≤ p → p ≤ 1 →
    ∀ s : ConstrainedStrategy n,
      caErr n p s ≥ 2 * (1 - p) / (2 - p)

/- ===== Theorem 1.3: 完整的 correlated sampling 下界 ===== -/

/-- 有限集上的实值概率分布。 -/
def IsProb (n : ℕ) (P : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1

/-- 有限集上的全变差距离（半和定义）。 -/
noncomputable def tvDistR (n : ℕ) (P Q : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, |P i - Q i|

/-- 定义 1.1 的 correlated sampling 策略：允许任意概率空间 (R, μ) 作为共享随机源，
两侧在分布 P、Q 上的输出分别服从 P、Q，且不一致概率受 ε(δ) 控制。 -/
def IsCorrSampling (n : ℕ) (R : Type) [MeasurableSpace R] (μ : MeasureTheory.Measure R)
    [MeasureTheory.IsProbabilityMeasure μ]
    (f g : (Fin n → ℝ) → R → Fin n) (ε : ℝ → ℝ) : Prop :=
  (∀ P, Measurable (f P)) ∧ (∀ Q, Measurable (g Q)) ∧
  ∀ δ, 0 ≤ δ → δ ≤ 1 →
    ∀ P Q, IsProb n P → IsProb n Q → tvDistR n P Q ≤ δ →
      (∀ i, μ.real {r : R | f P r = i} = P i) ∧
      (∀ i, μ.real {r : R | g Q r = i} = Q i) ∧
      μ.real {r : R | f P r ≠ g Q r} ≤ ε δ

/-- Theorem 1.3：任意 δ,γ∈(0,1)，对充分大的 n，任意 n 元集合上的相关采样策略
（误差函数 ε:[0,1]→[0,1]，共享随机源可为任意概率空间）在 δ 处满足
ε(δ) ≥ 2δ/(1+δ)-γ。 -/
def claim_3 : Prop :=
  ∀ δ γ : ℝ, 0 < δ → δ < 1 → 0 < γ → γ < 1 →
    ∃ N : ℕ, ∀ n ≥ N, ∀ (R : Type) [MeasurableSpace R] (μ : MeasureTheory.Measure R)
      [MeasureTheory.IsProbabilityMeasure μ] (ε : ℝ → ℝ),
      (∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ ε x ∧ ε x ≤ 1) →
      (∀ f g : (Fin n → ℝ) → R → Fin n, IsCorrSampling n R μ f g ε →
        ε δ ≥ 2 * δ / (1 + δ) - γ)

end Audit.A4082
