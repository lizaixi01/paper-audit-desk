import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7376

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Problem (d N : ℕ) where
  p : Fin N → ℝ
  p_nonneg : ∀ k, 0 ≤ p k
  p_sum : ∑ k, p k = 1
  F : Fin N → Vec d → ℝ
  L : ℝ
  mu : ℝ
  L_pos : 0 < L
  mu_pos : 0 < mu
  differentiable : ∀ k, Differentiable ℝ (F k)
  smooth : ∀ k x y, F k y ≤ F k x + inner ℝ (gradient (F k) x) (y - x) + L / 2 * ‖y - x‖ ^ 2
  convex : ∀ k x y, F k x + inner ℝ (gradient (F k) x) (y - x) + mu / 2 * ‖y - x‖ ^ 2 ≤ F k y
  localMin : Fin N → Vec d
  local_minimal : ∀ k, IsMinOn (F k) Set.univ (localMin k)
  optimum : Vec d
  global_minimal : IsMinOn (fun x => ∑ k, p k * F k x) Set.univ optimum

noncomputable def globalF {d N} (P : Problem d N) (x : Vec d) : ℝ := ∑ k, P.p k * P.F k x
noncomputable def gap {d N} (P : Problem d N) : ℝ := globalF P P.optimum - ∑ k, P.p k * P.F k (P.localMin k)
noncomputable def weightedMean {d N} (p : Fin N → ℝ) (x : Fin N → Vec d) : Vec d := ∑ k, p k • x k
noncomputable def sampleI {d N K} (v : Fin N → Vec d) (s : Fin K → Fin N) : Vec d := (1 / (K : ℝ)) • ∑ j, v (s j)
noncomputable def sampleII {d N} (K : ℕ) (v : Fin N → Vec d) (s : Finset (Fin N)) : Vec d := (1 / (K : ℝ)) • ∑ j ∈ s, v j
noncomputable def expectI {N K} {V : Type*} [AddCommMonoid V] [Module ℝ V] (p : Fin N → ℝ) (f : (Fin K → Fin N) → V) : V := ∑ s, (∏ j, p (s j)) • f s
noncomputable def expectII {N} {V : Type*} [AddCommMonoid V] [Module ℝ V] (K : ℕ) (f : Finset (Fin N) → V) : V := (1 / ((Finset.univ : Finset (Fin N)).powersetCard K).card : ℝ) • ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, f s

structure FedProcess (Ω : Type*) (d N K : ℕ) where
  w : ℕ → Fin N → Ω → Vec d
  g : ℕ → Fin N → Ω → Vec d
  eta : ℕ → ℝ
  E : ℕ
  E_pos : 0 < E
  indices : ℕ → Ω → (Fin K → Fin N)
  subsets : ℕ → Ω → Finset (Fin N)

noncomputable def wbar {Ω d N K} (P : Problem d N) (R : FedProcess Ω d N K) (t : ℕ) (ω : Ω) : Vec d := weightedMean P.p (fun k => R.w t k ω)
noncomputable def vlocal {Ω d N K} (R : FedProcess Ω d N K) (t : ℕ) (ω : Ω) (k : Fin N) : Vec d := R.w t k ω - R.eta t • R.g t k ω
noncomputable def vbar {Ω d N K} (P : Problem d N) (R : FedProcess Ω d N K) (t : ℕ) (ω : Ω) : Vec d := weightedMean P.p (vlocal R t ω)
noncomputable def noise {Ω d N K} (P : Problem d N) (R : FedProcess Ω d N K) (t : ℕ) (k : Fin N) (ω : Ω) : Vec d := R.g t k ω - gradient (P.F k) (R.w t k ω)
noncomputable def gnoise {Ω d N K} (P : Problem d N) (R : FedProcess Ω d N K) (t : ℕ) (ω : Ω) : Vec d := weightedMean P.p (fun k => noise P R t k ω)
noncomputable def dispersion {Ω d N K} (P : Problem d N) (R : FedProcess Ω d N K) (t : ℕ) (ω : Ω) : ℝ := ∑ k, P.p k * ‖wbar P R t ω - R.w t k ω‖ ^ 2

def Sync (E t : ℕ) : Prop := 0 < t ∧ E ∣ t

instance (E t : ℕ) : Decidable (Sync E t) := inferInstanceAs (Decidable (0 < t ∧ E ∣ t))

structure NoiseLaw {Ω d N K} [MeasurableSpace Ω] (P : Problem d N) (R : FedProcess Ω d N K) (prob : Measure Ω) where
  history : ℕ → MeasurableSpace Ω
  history_le : ∀ t, history t ≤ ‹MeasurableSpace Ω›
  increasing : Monotone history
  adapted : ∀ t k, StronglyMeasurable[history t] (R.w t k)
  g_L2 : ∀ t k, MemLp (R.g t k) 2 prob
  grad_L2 : ∀ t k, MemLp (fun ω => gradient (P.F k) (R.w t k ω)) 2 prob
  w_L2 : ∀ t k, MemLp (R.w t k) 2 prob
  unbiased : ∀ t k, prob[R.g t k | history t] =ᵐ[prob] fun ω => gradient (P.F k) (R.w t k ω)
  orthogonal : ∀ t i j, i ≠ j → (∫ ω, inner ℝ (noise P R t i ω) (noise P R t j ω) ∂prob) = 0
  inner_integrable : ∀ t i j, Integrable (fun ω => inner ℝ (noise P R t i ω) (noise P R t j ω)) prob

structure RunLaw {Ω d N K} [MeasurableSpace Ω] (P : Problem d N) (R : FedProcess Ω d N K) (prob : Measure Ω) (scheme : ℕ) : Prop where
  initial : ∀ i j, R.w 1 i =ᵐ[prob] R.w 1 j
  update : ∀ t, 1 ≤ t → ∀ k, R.w (t+1) k =ᵐ[prob] fun ω =>
    if Sync R.E (t+1) then
      if scheme = 0 then vbar P R t ω
      else if scheme = 1 then sampleI (vlocal R t ω) (R.indices (t+1) ω)
      else sampleII K (vlocal R t ω) (R.subsets (t+1) ω)
    else vlocal R t ω k
  index_measurable : ∀ t, Measurable (R.indices t)
  subset_measurable : ∀ t, Measurable (R.subsets t)
  index_independent : ∀ t, IndepFun (R.indices (t+1)) (fun ω k => vlocal R t ω k) prob
  subset_independent : ∀ t, IndepFun (R.subsets (t+1)) (fun ω k => vlocal R t ω k) prob
  index_law : scheme = 1 → ∀ t, Measure.map (R.indices t) prob = ∑ s : Fin K → Fin N, ENNReal.ofReal (∏ j, P.p (s j)) • Measure.dirac s
  subset_law : scheme = 2 → ∀ t, Measure.map (R.subsets t) prob = (((Finset.univ : Finset (Fin N)).powersetCard K).card : ℝ≥0∞)⁻¹ • ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard K, Measure.dirac s

/-- Lemma 5：部分设备参与时，聚合后的 w̄_{t+1} 与全设备加权平均 v̄_{t+1} 之差的期望平方界。
原文写 E_{S_{t+1}}，但原文证明在同一串不等式里也对随机梯度取了期望（用 E_B 和 E‖∇F_k‖² ≤ G²），
只对采样取期望的几乎处处版本并不成立，故这里按无条件期望写。t 从 1 起：原文以 w_1 为初值。 -/
def LemmaFive (scheme : ℕ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (prob : Measure Ω) [IsProbabilityMeasure prob]
    (d N K : ℕ) (P : Problem d N) (R : FedProcess Ω d N K),
    NoiseLaw P R prob → 0 < K → RunLaw P R prob scheme →
    (scheme = 2 → K < N ∧ 1 < N ∧ ∀ k, P.p k = 1 / (N : ℝ)) →
    (∀ s, 0 ≤ R.eta s) → Antitone R.eta → (∀ s, R.eta s ≤ 2 * R.eta (s + R.E)) →
    ∀ (G : ℝ) (t : ℕ), 1 ≤ t → Sync R.E (t + 1) →
    (∀ s k, 1 ≤ s → s ≤ t → (∫ ω, ‖R.g s k ω‖ ^ 2 ∂prob) ≤ G ^ 2) →
    (∫ ω, ‖vbar P R t ω - wbar P R (t + 1) ω‖ ^ 2 ∂prob) ≤
      (if scheme = 1 then 1 else ((N : ℝ) - K) / ((N : ℝ) - 1)) * (4 / (K : ℝ)) * R.eta t ^ 2 * (R.E : ℝ) ^ 2 * G ^ 2

def claim_1 : Prop := LemmaFive 1 ∧ LemmaFive 2

end Audit.A7376
