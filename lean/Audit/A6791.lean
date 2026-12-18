import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6791

open scoped BigOperators

/-- 论文中的 a(s) = (s - 1) ζ(s)。 -/
noncomputable def aFun (s : ℂ) : ℂ := (s - 1) * riemannZeta s

/-- N(T)：满足 0 < Re ρ < 1 且 0 < Im ρ < T 的 ζ 零点 ρ 按重数计的总数。 -/
noncomputable def zeroCount (T : ℝ) : ℕ :=
  ∑ᶠ ρ : ℂ,
    if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T then
      (meromorphicOrderAt riemannZeta ρ).untop₀.toNat
    else 0

/-- Riemann–Siegel θ(T) = Im log Γ(1/4 + iT/2) - (T/2) log π，取 θ(0) = 0 的连续分支，
用其导数 (1/2) Re ψ(1/4 + it/2) - (1/2) log π 从 0 到 T 积分定义。 -/
noncomputable def riemannTheta (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    ((1 / 2) * (Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).re -
      (1 / 2) * Real.log Real.pi)

/-- S(T)：临界线上 ζ 的辐角除以 π，按 (N2) 的标准关系 N(T) = θ(T)/π + 1 + S(T) 定义为
N(T) - θ(T)/π - 1。 -/
noncomputable def riemannS (T : ℝ) : ℝ :=
  (zeroCount T : ℝ) - riemannTheta T / Real.pi - 1

/-- Theorem 1：对所有 T ≥ e，|S(T)| ≤ 0.111 log T + 0.275 log log T + 2.450，
其中 S(T) 由 riemannS 给出，即 (N2) 的标准关系 N(T) = θ(T)/π + 1 + S(T)。 -/
def claim_1 : Prop :=
  ∀ T : ℝ, Real.exp 1 ≤ T →
    |riemannS T| ≤ 0.111 * Real.log T + 0.275 * Real.log (Real.log T) + 2.450

/-- Corollary 1：对所有 T ≥ T0 ≥ e，
|N(T) - (T/2π) log(T/(2πe)) - 7/8| ≤ 0.111 log T + 0.275 log log T + 2.450 + 0.2/T0。 -/
def claim_2 : Prop :=
  ∀ T T0 : ℝ, Real.exp 1 ≤ T0 → T0 ≤ T →
    |(zeroCount T : ℝ) -
        (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) - 7 / 8| ≤
      0.111 * Real.log T + 0.275 * Real.log (Real.log T) + 2.450 + 0.2 / T0

/-- Lemma 1（Jensen 公式，照印刷版）：f 在闭圆盘 |z - a| ≤ R 上解析、f(a) ≠ 0，
圆盘内零点（按重数）为 z_1, ..., z_n，则
log(R^n / |r_1 ... r_n|) = (1/2π) ∫_0^{2π} log f(a + R e^{iφ}) dφ - log |f(a)|，
被积函数是 log f 而不是 log |f|，等式按复数的等号写（左边与末项由实数嵌入复数）。 -/
def claim_4 : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℂ) (R : ℝ) (n : ℕ) (z : Fin n → ℂ),
    0 < R →
    AnalyticOnNhd ℂ f (Metric.closedBall a R) →
    f a ≠ 0 →
    (∀ k : Fin n, z k ∈ Metric.closedBall a R) →
    (∀ k : Fin n, f (z k) = 0) →
    (∀ u : ℂ, MeromorphicOn.divisor f (Metric.closedBall a R) u =
      ((Finset.univ.filter (fun k => z k = u)).card : ℤ)) →
    ((Real.log (R ^ n / ∏ k : Fin n, ‖z k - a‖) : ℝ) : ℂ) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.log (f (a + (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) / (2 * Real.pi) -
        ((Real.log ‖f a‖ : ℝ) : ℂ)


/-- Lemma 2（Backlund 技巧）：(i) 设 N 是正整数、T ≥ T0 ≥ 1，并设
|Δ_+ arg a(s) + Δ_- arg a(s)| < E，其中 E = E(δ, T0)。若 Re a(σ + iT)^N 在 [1/2, σ1] 上
恰有 n 个零点，则在 [1 - σ1, 1/2] 上至少有 n - 1 - [NE/π] 个零点。
(ii) 把 [1/2, σ1] 上的零点按降序记为 a_ν（u），把 [1 - σ1, 1/2] 上的零点按升序记为 a'_ν（v），
则 a_ν ≥ 1 - a'_ν 对 ν = 1, ..., n - 1 - [NE/π] 成立，且当 σ1 = 1/2 + √2(η + 1/2) 时
∏_{ν=1}^{n} |1 + η - a_ν| ∏_{ν=1}^{n-1-[NE/π]} |1 + η - a'_ν| ≤ (1/2 + η)^{2n-1-[NE/π]}。
Δ_± arg a(s) 用以极坐标形式连续提升 a(σ + iT) 的辐角 θp、θm 在端点上的差编码。 -/
def claim_3 : Prop :=
  ∀ (N : ℕ) (T T0 δ σ1 η : ℝ) (E : ℝ → ℝ → ℝ) (n n' : ℕ)
    (u v : ℕ → ℝ) (θp θm : ℝ → ℝ),
    0 < N →
    1 ≤ T0 → T0 ≤ T →
    0 < δ →
    0 < η → η ≤ 1 / 2 →
    ContinuousOn θp (Set.Icc (1 / 2 : ℝ) (1 / 2 + δ)) →
    ContinuousOn θm (Set.Icc (1 / 2 - δ : ℝ) (1 / 2)) →
    (∀ σ ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + δ),
      aFun ((σ : ℂ) + (T : ℂ) * Complex.I) =
        (‖aFun ((σ : ℂ) + (T : ℂ) * Complex.I)‖ : ℂ) *
          Complex.exp ((θp σ : ℂ) * Complex.I)) →
    (∀ σ ∈ Set.Icc (1 / 2 - δ : ℝ) (1 / 2),
      aFun ((σ : ℂ) + (T : ℂ) * Complex.I) =
        (‖aFun ((σ : ℂ) + (T : ℂ) * Complex.I)‖ : ℂ) *
          Complex.exp ((θm σ : ℂ) * Complex.I)) →
    |(θp (1 / 2 + δ) - θp (1 / 2)) + (θm (1 / 2 - δ) - θm (1 / 2))| < E δ T0 →
    (∀ ν : ℕ, 1 ≤ ν → ν ≤ n → u ν ∈ Set.Icc (1 / 2 : ℝ) σ1) →
    (∀ ν : ℕ, 1 ≤ ν → ν ≤ n →
      Complex.re ((aFun (((u ν : ℝ) : ℂ) + (T : ℂ) * Complex.I)) ^ N) = 0) →
    (∀ σ ∈ Set.Icc (1 / 2 : ℝ) σ1,
      Complex.re ((aFun (((σ : ℝ) : ℂ) + (T : ℂ) * Complex.I)) ^ N) = 0 →
        ∃ ν : ℕ, 1 ≤ ν ∧ ν ≤ n ∧ u ν = σ) →
    (∀ ν μ : ℕ, 1 ≤ ν → ν ≤ n → 1 ≤ μ → μ ≤ n → u ν = u μ → ν = μ) →
    (∀ ν μ : ℕ, 1 ≤ ν → ν ≤ μ → μ ≤ n → u μ ≤ u ν) →
    (∀ ν : ℕ, 1 ≤ ν → ν ≤ n' → v ν ∈ Set.Icc (1 - σ1) (1 / 2 : ℝ)) →
    (∀ ν : ℕ, 1 ≤ ν → ν ≤ n' →
      Complex.re ((aFun (((v ν : ℝ) : ℂ) + (T : ℂ) * Complex.I)) ^ N) = 0) →
    (∀ σ ∈ Set.Icc (1 - σ1) (1 / 2 : ℝ),
      Complex.re ((aFun (((σ : ℝ) : ℂ) + (T : ℂ) * Complex.I)) ^ N) = 0 →
        ∃ ν : ℕ, 1 ≤ ν ∧ ν ≤ n' ∧ v ν = σ) →
    (∀ ν μ : ℕ, 1 ≤ ν → ν ≤ n' → 1 ≤ μ → μ ≤ n' → v ν = v μ → ν = μ) →
    (∀ ν μ : ℕ, 1 ≤ ν → ν ≤ μ → μ ≤ n' → v ν ≤ v μ) →
    let mf : ℕ := Nat.floor ((N : ℝ) * E δ T0 / Real.pi)
    ((n : ℤ) - 1 - (mf : ℤ) ≤ (n' : ℤ)) ∧
    (∀ ν : ℕ, 1 ≤ ν → (ν : ℤ) ≤ (n : ℤ) - 1 - (mf : ℤ) → 1 - v ν ≤ u ν) ∧
    (σ1 = 1 / 2 + Real.sqrt 2 * (1 / 2 + η) →
      (∏ ν ∈ Finset.Icc 1 n, |1 + η - u ν|) *
          (∏ ν ∈ Finset.Icc 1 (Int.toNat ((n : ℤ) - 1 - (mf : ℤ))), |1 + η - v ν|) ≤
        (1 / 2 + η) ^ (2 * (n : ℤ) - 1 - (mf : ℤ)))

end Audit.A6791
