import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s29

noncomputable def localObjective (d N : ℕ) (Npos : 0 < N) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => ∑ k, p k * F k w

noncomputable def localGrad (d N : ℕ) (Npos : 0 < N) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin N) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun w => gradient (F k) w

noncomputable def globalGrad (d N : ℕ) (Npos : 0 < N) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun w => gradient (localObjective d N Npos p F) w

noncomputable def proxGrad (d N : ℕ) (Npos : 0 < N) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) (k : Fin N)
    (wt : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun w => localGrad d N Npos p F k w + μ • (w - wt)

noncomputable def expGradNormSq (d N : ℕ) (Npos : 0 < N) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => ∑ k, p k * ‖localGrad d N Npos p F k w‖ ^ 2

noncomputable def expGradNorm (d N : ℕ) (Npos : 0 < N) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => ∑ k, p k * ‖localGrad d N Npos p F k w‖

noncomputable def dissimilarityB (d N : ℕ) (Npos : 0 < N) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => Real.sqrt (expGradNormSq d N Npos p F w /
    ‖globalGrad d N Npos p F w‖ ^ 2)

def boundedDissimilarity (d N : ℕ) (Npos : 0 < N) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ε Bε : ℝ) : Prop :=
  ∀ w, ε < ‖globalGrad d N Npos p F w‖ ^ 2 →
    dissimilarityB d N Npos p F w ≤ Bε

def claim_1 : Prop :=
  ∀ (d N : ℕ) (Npos : 0 < N) (p : Fin N → ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
  ∀ (hpn : ∀ k, 0 ≤ p k) (hps : ∑ k, p k = 1),
  ∀ (hdiff : ∀ k, Differentiable ℝ (F k)),
  ∀ (L Lminus μ γ B Bε ε : ℝ),
  ∀ (hε : 0 < ε) (hBε : 0 ≤ Bε),
  ∀ (hass : boundedDissimilarity d N Npos p F ε Bε),
  ∀ (hsmooth : ∀ k, LipschitzWith (Real.toNNReal L) (localGrad d N Npos p F k)),
  ∀ (hLminus : 0 < Lminus),
  ∀ (hhess : ∀ k, ∀ w v : EuclideanSpace ℝ (Fin d),
      -Lminus * ‖v‖ ^ 2 ≤
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          ((fderiv ℝ (localGrad d N Npos p F k) w) v) v),
  ∀ (hμbar : 0 < μ - Lminus),
  ∀ (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1),
  ∀ (t : ℕ) (wt : EuclideanSpace ℝ (Fin d)),
  ∀ (wkt : Fin N → EuclideanSpace ℝ (Fin d))
    (wk : Fin N → EuclideanSpace ℝ (Fin d)),
  ∀ (hstat : ‖globalGrad d N Npos p F wt‖ ≠ 0),
  ∀ (hB : dissimilarityB d N Npos p F wt ≤ B),
  ∀ (hinexact : ∀ k,
      ‖proxGrad d N Npos p F μ k wt (wk k)‖ ≤
        γ * ‖proxGrad d N Npos p F μ k wt wt‖),
  let ek : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun k => proxGrad d N Npos p F μ k wt (wk k)
  let Mt : EuclideanSpace ℝ (Fin d) :=
    ∑ k, p k • (localGrad d N Npos p F k (wk k) -
      localGrad d N Npos p F k (wkt k) - ek k)
  ‖Mt‖ ≤ ∑ k, p k * (L * ‖wk k - wkt k‖ + ‖ek k‖) ∧
  (∑ k, p k * (L * ‖wk k - wkt k‖ + ‖ek k‖)) ≤
    (L * (1 + γ) / (μ - Lminus) + γ) * expGradNorm d N Npos p F wt ∧
  (L * (1 + γ) / (μ - Lminus) + γ) * expGradNorm d N Npos p F wt ≤
    (L * (1 + γ) / (μ - Lminus) + γ) * B * ‖globalGrad d N Npos p F wt‖

end Audit.A3728s29
