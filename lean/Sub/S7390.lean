import Mathlib
import Audit.A3679

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7390

open Audit.A3679
open Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma fedVarRoundDrift {N K d : ℕ} {p : FedWeights (Fin N)} {q : FedBatch p K}
    {L σ μ : ℝ} {F : Fin N → ClientVector d → ℝ} {g : Fin N → ClientVector d → ClientVector d}
    {w : ClientVector d} {u : Fin N → ClientVector d}
    (hL : 0 < L) (hμ : 0 < μ) (hμ3 : 3*L ≤ μ)
    (hFg : ∀ i, fedGradient (F i) (g i)) (hS : ∀ i, fedGradSmooth (g i) L)
    (hH : ∀ i, fedLowerHessian (g i) 0)
    (hVar : fedVariance p (fun i => g i w) ≤ σ^2)
    (hi : ∀ i, fedInexact (g i) μ 0 w (u i)) :
    fedExpect q.samples (fun s => fedGlobal p F (fedAverage q u s)) ≤
      fedGlobal p F w - 1/(2*μ)*‖fedMean p (fun i => g i w)‖^2 + L*σ^2/μ^2 := by
  have hp : SecondFed_Weights p.weight := ⟨p.nonnegative, p.total⟩
  have hq : SecondFed_Weights q.samples.weight := ⟨q.samples.nonnegative, q.samples.total⟩
  have hμLm : 0 < μ - 0 := by simpa using hμ
  let g0 : Fin N → ClientVector d := fun i => g i w
  let g1 : Fin N → ClientVector d := fun i => g i (u i)
  let dd : Fin N → ClientVector d := fun i => u i - w
  let sample : (Fin K → Fin N) → ClientVector d := fun s => fedAverage q u s - w
  have hgSmooth : ∀ i, ‖g1 i - g0 i‖ ≤ L*‖dd i‖ := fun i => (hS i).2 w (u i)
  have hd : ∀ i, ‖dd i‖ ≤ ‖g0 i‖/μ := by
    intro i
    have h := fedLocalDisplacement (hH i) hμLm (hi i)
    simpa [dd, g0, div_eq_mul_inv, mul_comm] using h
  have hresidual : ∀ i, μ • dd i = -g1 i := by
    intro i
    have h0 : fedProxGrad (g i) μ w (u i) = 0 := by
      have h := (hi i).2.2
      simp only [zero_mul] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    rw [fedProxGrad] at h0
    have h1 : μ • dd i = -g1 i := by
      dsimp only [dd, g1]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h0
    exact h1
  have hmean : SecondFed_expect q.samples.weight
      (fun s => ⟪SecondFed_mean p.weight g0, sample s⟫_ℝ) =
      ⟪SecondFed_mean p.weight g0, SecondFed_mean p.weight dd⟫_ℝ := by
    have h1 : ∀ s, ⟪SecondFed_mean p.weight g0, sample s⟫_ℝ =
        fedExpect (fedUniform K q.positive) (fun j => ⟪SecondFed_mean p.weight g0, dd (s j)⟫_ℝ) := by
      intro s
      dsimp only [sample]
      rw [fedAverageSub, fedAverage, fedMeanRightInner]
    simp_rw [h1]
    have h2 : SecondFed_expect q.samples.weight
        (fun s => fedExpect (fedUniform K q.positive) (fun j => ⟪SecondFed_mean p.weight g0, dd (s j)⟫_ℝ)) =
        ⟪SecondFed_mean p.weight g0, SecondFed_mean p.weight dd⟫_ℝ := by
      have h3 : SecondFed_expect q.samples.weight
          (fun s => fedExpect (fedUniform K q.positive) (fun j => ⟪SecondFed_mean p.weight g0, dd (s j)⟫_ℝ)) =
          fedExpect p (fun i => ⟪SecondFed_mean p.weight g0, dd i⟫_ℝ) := by
        change fedExpect q.samples
          (fun s => fedExpect (fedUniform K q.positive) (fun j => ⟪SecondFed_mean p.weight g0, dd (s j)⟫_ℝ)) = _
        exact q.averageMean (fun i => ⟪SecondFed_mean p.weight g0, dd i⟫_ℝ)
      rw [h3]
      change fedExpect p (fun i => ⟪SecondFed_mean p.weight g0, dd i⟫_ℝ) =
        ⟪SecondFed_mean p.weight g0, fedMean p dd⟫_ℝ
      rw [fedMeanRightInner]
    exact h2
  have hsecond : SecondFed_expect q.samples.weight (fun s => ‖sample s‖^2) ≤
      SecondFed_expect p.weight (fun i => ‖dd i‖^2) := by
    have h1 : ∀ s, ‖sample s‖^2 ≤ fedExpect (fedUniform K q.positive) (fun j => ‖dd (s j)‖^2) := by
      intro s
      dsimp only [sample]
      rw [fedAverageSub, fedAverage]
      exact fedSqMean (fedUniform K q.positive) _
    have h2 := SecondFed_expect_mono hq h1
    have h3 : SecondFed_expect q.samples.weight
        (fun s => fedExpect (fedUniform K q.positive) (fun j => ‖dd (s j)‖^2)) =
        fedExpect p (fun i => ‖dd i‖^2) := by
      change fedExpect q.samples
        (fun s => fedExpect (fedUniform K q.positive) (fun j => ‖dd (s j)‖^2)) = _
      exact q.averageMean (fun i => ‖dd i‖^2)
    rwa [h3] at h2
  have globalSmooth : fedGradSmooth (fun z => fedMean p (fun i => g i z)) L := by
    refine ⟨hL.le,?_⟩
    intro x y
    rw [← fedMeanSub]
    apply (fedMeanNorm p _).trans
    have hz := fedExpectMono p (fun i => (hS i).2 x y)
    rw [fedExpectConst] at hz
    exact hz
  have hupper : ∀ s, fedGlobal p F (w + sample s) ≤
      fedGlobal p F w + ⟪SecondFed_mean p.weight g0, sample s⟫_ℝ + L/2*‖sample s‖^2 := by
    intro s
    have h := fedTaylorFromSmooth (fedGlobalDerivative p F g hFg) globalSmooth w (w + sample s)
    rwa [show w + sample s - w = sample s from by abel] at h
  have hdrift := SecondFed_variance_exact_convex_drift hp hq (fedGlobal p F) w L μ σ
    hL.le hμ g0 g1 dd sample hgSmooth hd hresidual hVar hmean hsecond hupper
  have hrelax := SecondFed_variance_exact_convex_relaxation L μ σ
    ‖SecondFed_mean p.weight g0‖ (fedGlobal p F w) hμ hμ3
  have heqfun : (fun s => fedGlobal p F (w + sample s)) = (fun s => fedGlobal p F (fedAverage q u s)) := by
    funext s
    rw [show w + sample s = fedAverage q u s from by dsimp only [sample]; abel]
  rw [heqfun] at hdrift
  refine (hdrift.trans hrelax).trans_eq ?_
  rw [show ‖SecondFed_mean p.weight g0‖^2/(2*μ) = 1/(2*μ)*‖fedMean p (fun i => g i w)‖^2 from by
    dsimp only [g0, SecondFed_mean, fedMean]
    rw [one_div, mul_comm]
    congr 1
    ring]

theorem solution : Audit.A3679.claim_19 := by
  intro N K d p F g w0 L σ fStar hL hConv hStar hVar
  let Δ := fedGlobal p F w0 - fStar
  have hΔ0 : 0 ≤ Δ := by dsimp only [Δ]; linarith [hStar.1 (Set.mem_range_self w0)]
  refine ⟨17 + 1/(L*Δ), 1, by positivity, by norm_num, ?_⟩
  intro ε he _
  obtain ⟨hμpos, hμ3, hμε⟩ := SecondFed_variance_convex_exact_schedule L σ ε hL he
  let μ := 4*L*(1+σ^2/ε)
  refine ⟨μ, hμpos, hμ3, hμε, ?_⟩
  intro run hExact
  have hFg : ∀ i, fedGradient (F i) (g i) := fun i => (hConv i).1
  have hS : ∀ i, fedGradSmooth (g i) L := fun i => (hConv i).2.1
  have hH : ∀ i, fedLowerHessian (g i) 0 := fun i => (hConv i).2.2.2
  let cost := fun t => fedExpect (run.stateLaw t) (fun a => fedGlobal p F (run.state t a))
  have costZero : cost 0 = fedGlobal p F w0 := by
    change fedExpect (run.stateLaw 0) (fun a => fedGlobal p F (run.state 0 a)) = _
    simp_rw [run.initial]
    exact fedExpectConst _ _
  have lower (t : ℕ) : fStar ≤ cost t := by
    have h := fedExpectMono (run.stateLaw t) (fun a => hStar.1 (Set.mem_range_self (run.state t a)))
    rwa [fedExpectConst] at h
  have drift (t : ℕ) : cost (t+1) ≤ cost t - 1/(2*μ)*fedTrajectoryMoment run g t + L*σ^2/μ^2 := by
    change fedExpect (run.stateLaw (t+1)) (fun a => fedGlobal p F (run.state (t+1) a)) ≤ _
    rw [run.tower t (fedGlobal p F)]
    have one (a : Fin (run.outcomes t)) :
        fedExpect (run.draws t a).samples
          (fun s => fedGlobal p F (fedAverage (run.draws t a) (run.localPoint t a) s)) ≤
        fedGlobal p F (run.state t a) - 1/(2*μ)*‖fedMean p (fun i => g i (run.state t a))‖^2 + L*σ^2/μ^2 :=
      fedVarRoundDrift hL hμpos hμ3 hFg hS hH (hVar (run.state t a)) (hExact t a)
    have h := fedExpectMono (run.stateLaw t) one
    simp only [fedExpectAdd, fedExpectConst, fedExpectSub, fedExpectScale] at h
    exact h
  have average (T : ℕ) (hT : 0 < T) (hTB : 4*μ*(cost 0 - fStar) ≤ ε*(T:ℝ)) :
      (∑ t ∈ range T, fedTrajectoryMoment run g t)/(T:ℝ) ≤ ε :=
    SecondFed_variance_convex_average cost (fedTrajectoryMoment run g) fStar L μ σ ε hL.le hμpos he
      lower (fun t => by rw [show fedTrajectoryMoment run g t/(2*μ) = 1/(2*μ)*fedTrajectoryMoment run g t from by ring]; exact drift t) T hT hμε hTB
  let q := 4*μ*Δ/ε
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  let T := ⌈q⌉₊ + 1
  have hT : 0 < T := Nat.succ_pos _
  have hTB : 4*μ*(cost 0 - fStar) ≤ ε*(T:ℝ) := by
    rw [costZero]
    have h1 : q ≤ (T:ℝ) := by
      have hh := Nat.le_ceil q
      dsimp only [T]
      push_cast
      linarith
    calc 4*μ*Δ = ε*(4*μ*Δ/ε) := by field_simp [he.ne']
      _ ≤ ε*(T:ℝ) := by
          apply mul_le_mul_of_nonneg_left h1 he.le
  refine ⟨T, hT, ?_, average T hT hTB⟩
  have hTle : (T:ℝ) ≤ 2 + q := by
    have hh := Nat.ceil_lt_add_one hq
    dsimp only [T]
    push_cast
    linarith
  by_cases hzero : Δ = 0
  · have hz : fedGlobal p F w0 - fStar = 0 := hzero
    have hq0 : q = 0 := by
      dsimp only [q, Δ]
      simp [hz]
    have hT1 : (T:ℝ) = 1 := by
      dsimp only [T]
      simp [hq0]
    rw [hT1]
    rw [hz]
    norm_num
  · have hpos : 0 < Δ := lt_of_le_of_ne hΔ0 (Ne.symm hzero)
    have hLΔ : 0 < L*Δ := mul_pos hL hpos
    have hfac : 1 ≤ (1+σ^2/ε)/ε := by
      have h1 : 1 ≤ 1/ε := by
        rw [le_div_iff₀ he]
        linarith
      have h2 : 0 ≤ σ^2/ε^2 := by positivity
      have eq : (1+σ^2/ε)/ε = 1/ε + σ^2/ε^2 := by field_simp [he.ne']
      rw [eq]
      linarith
    have hy : L*Δ ≤ L*Δ*((1+σ^2/ε)/ε) := by
      have := mul_le_mul_of_nonneg_left hfac hLΔ.le
      simpa using this
    have hcoef : 0 ≤ 1/(L*Δ) := by positivity
    have hkey : 1 ≤ (1/(L*Δ))*(L*Δ*((1+σ^2/ε)/ε)) := by
      have h := mul_le_mul_of_nonneg_left hy hcoef
      have e : (1/(L*Δ))*(L*Δ) = 1 := by
        rw [one_div, inv_mul_cancel₀ hLΔ.ne']
      rwa [e] at h
    have hqeq : q = 16*(L*Δ*((1+σ^2/ε)/ε)) := by
      dsimp only [q, μ]
      field_simp [he.ne']
      norm_num
    have hgoal : 2 + q ≤ 1 + (17+1/(L*Δ))*(L*Δ/ε + L*Δ*σ^2/ε^2) := by
      have eq2 : L*Δ/ε + L*Δ*σ^2/ε^2 = L*Δ*((1+σ^2/ε)/ε) := by
        field_simp [he.ne']
      rw [eq2, hqeq]
      nlinarith [hkey, hy]
    linarith [hTle, hgoal]

end Sub.S7390
