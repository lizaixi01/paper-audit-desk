import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8353

open scoped BigOperators Matrix

-- ============================================================================
-- Core Definitions (Qu and Li, arXiv:1605.07112)
-- ============================================================================

abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

def IsSmooth {N : ℕ} (β : ℝ) (f : Euc N → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y : Euc N, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖

def IsStronglyConvex {N : ℕ} (α : ℝ) (f : Euc N → ℝ) : Prop :=
  Differentiable ℝ f ∧
    ∀ x y : Euc N, f y ≥ f x + inner ℝ (gradient f x) (y - x) + (α / 2) * ‖y - x‖ ^ 2

noncomputable def avgObj {n N : ℕ} (f : Fin n → Euc N → ℝ) (x : Euc N) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, f i x

def IsConsensusMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, (G.Adj i j → 0 < W i j) ∧ (i = j → 0 < W i j) ∧
    (¬ G.Adj i j ∧ i ≠ j → W i j = 0)) ∧
  (∀ j : Fin n, ∑ i : Fin n, W i j = 1) ∧
  (∀ i : Fin n, ∑ j : Fin n, W i j = 1)

noncomputable def vecNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

noncomputable def vecNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (vecNormSq v)

noncomputable def matDiffAvg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (∑ j : Fin n, W i j * v j) - (1 / (n : ℝ)) * ∑ j : Fin n, v j

noncomputable def spectralNormDiff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin n → ℝ, vecNorm v = 1 ∧ r = vecNorm (matDiffAvg W v)}

noncomputable def frobNormSq {n N : ℕ} (X : Fin n → Euc N) : ℝ :=
  ∑ i : Fin n, ‖X i‖ ^ 2

noncomputable def frobNorm {n N : ℕ} (X : Fin n → Euc N) : ℝ :=
  Real.sqrt (frobNormSq X)

noncomputable def avgVec {n N : ℕ} (X : Fin n → Euc N) : Euc N :=
  (1 / (n : ℝ)) • ∑ i : Fin n, X i

noncomputable def gradMat {n N : ℕ} (f : Fin n → Euc N → ℝ) (X : Fin n → Euc N) :
    Fin n → Euc N :=
  fun i => gradient (f i) (X i)

noncomputable def algoStep {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (st : (Fin n → Euc N) × (Fin n → Euc N)) :
    (Fin n → Euc N) × (Fin n → Euc N) :=
  let xNext : Fin n → Euc N := fun i => (∑ j : Fin n, W i j • st.1 j) - η • st.2 i
  let sNext : Fin n → Euc N :=
    fun i => (∑ j : Fin n, W i j • st.2 j) + gradient (f i) (xNext i) - gradient (f i) (st.1 i)
  (xNext, sNext)

noncomputable def algoSeq {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) :
    ℕ → (Fin n → Euc N) × (Fin n → Euc N)
  | 0 => (x0, gradMat f x0)
  | t + 1 => algoStep f W η (algoSeq f W η x0 t)

noncomputable def xSeq {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Fin n → Euc N :=
  (algoSeq f W η x0 t).1

noncomputable def sSeq {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Fin n → Euc N :=
  (algoSeq f W η x0 t).2

noncomputable def xBar {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Euc N :=
  avgVec (xSeq f W η x0 t)

noncomputable def sBar {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Euc N :=
  avgVec (sSeq f W η x0 t)

noncomputable def gAvg {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Euc N :=
  avgVec (gradMat f (xSeq f W η x0 t))

noncomputable def hGrad {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Euc N :=
  gradient (avgObj f) (xBar f W η x0 t)

noncomputable def xHat {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) (i : Fin n) : Euc N :=
  (1 / ((t : ℝ) + 1)) • ∑ k ∈ Finset.range (t + 1), xSeq f W η x0 (k + 1) i

def lamConst (α β η : ℝ) : ℝ :=
  max |1 - α * η| |1 - β * η|

def gMat (σ α β η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => σ + β * η
    | 0, 1 => β * (η * β + 2)
    | 0, 2 => η * β ^ 2
    | 1, 0 => η
    | 1, 1 => σ
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => η * β
    | 2, 2 => lamConst α β η

noncomputable def specRad3 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : ℂ, ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
    (M.map Complex.ofReal).mulVec v = μ • v ∧ r = ‖μ‖}

noncomputable def lazyMetropolis {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    by
      classical
      let deg : Fin n → ℕ := fun u => (Finset.univ.filter (G.Adj u)).card
      exact if i = j then
          1 - ∑ q ∈ Finset.univ.filter (G.Adj i),
            (1 : ℝ) / (2 * (max (deg i) (deg q) : ℝ))
        else if G.Adj i j then
          (1 : ℝ) / (2 * (max (deg i) (deg j) : ℝ))
        else 0

def DecaysLinearly (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ t : ℕ, a t ≤ C * κ ^ t

def HasBigORate (a : ℕ → ℝ) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, a t ≤ C * r ^ t

noncomputable def impSeq {N : ℕ} (H : Euc N × Euc N → Euc N) (F : Euc N × Euc N → Euc N)
    (η : ℕ → ℝ) (f1 f2 : Euc N → ℝ) (x10 x20 : Euc N) : ℕ → Euc N × Euc N
  | 0 => (x10, x20)
  | t + 1 =>
    let p := impSeq H F η f1 f2 x10 x20 t
    (F (H (p.1, p.2), η (t + 1) • gradient f1 p.1),
     F (H (p.2, p.1), η (t + 1) • gradient f2 p.2))

-- ============================================================================
-- Statements of All 11 Numbered Claims (in paper order)
-- ============================================================================

/-- Theorem 1 (thm:str_cvx) -/
def claim_1 : Prop :=
  ∀ (n N : ℕ) (_hn : 0 < n) (G : SimpleGraph (Fin n)) (_hconn : G.Connected)
    (W : Matrix (Fin n) (Fin n) ℝ) (_hW : IsConsensusMatrix G W)
    (α β η : ℝ) (_hα : 0 < α) (_hβ : 0 < β) (_hη : 0 < η)
    (f : Fin n → Euc N → ℝ)
    (_hsmooth : ∀ i, IsSmooth β (f i))
    (_hstr : ∀ i, IsStronglyConvex α (f i))
    (x0 : Fin n → Euc N) (xStar : Euc N) (_hmin : IsMinOn (avgObj f) Set.univ xStar),
    let σ := spectralNormDiff W
    let r := specRad3 (gMat σ α β η)
    r < 1 →
    ∀ i : Fin n,
      HasBigORate (fun t => ‖xBar f W η x0 t - xStar‖) r ∧
      HasBigORate (fun t => ‖xSeq f W η x0 t i - xBar f W η x0 t‖) r ∧
      HasBigORate (fun t => ‖sSeq f W η x0 t i - gAvg f W η x0 t‖) r ∧
      HasBigORate (fun t => avgObj f (xSeq f W η x0 t i) - avgObj f xStar) (r ^ 2)

/-- Lemma 2 (lem:step_size) -/
def claim_2 : Prop :=
  ∀ (σ α β : ℝ), 0 ≤ σ → σ < 1 → 0 < α → α ≤ β →
    (∀ η : ℝ, 0 < η → η < 1 / β →
      specRad3 (gMat σ α β η) ≤
        max (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))) ∧
    (let η0 := (α / β ^ 2) * ((1 - σ) / 6) ^ 2
     specRad3 (gMat σ α β η0) ≤ 1 - (1 / 2) * ((α / β) * ((1 - σ) / 6)) ^ 2 ∧
     1 - (1 / 2) * ((α / β) * ((1 - σ) / 6)) ^ 2 < 1)

/-- Theorem 3 (thm:nsc) -/
def claim_3 : Prop :=
  ∀ (n N : ℕ) (_hn : 0 < n) (G : SimpleGraph (Fin n)) (_hconn : G.Connected)
    (W : Matrix (Fin n) (Fin n) ℝ) (_hW : IsConsensusMatrix G W)
    (β η : ℝ) (_hβ : 0 < β) (_hη0 : 0 < η)
    (f : Fin n → Euc N → ℝ)
    (_hcvx : ∀ i, ConvexOn ℝ Set.univ (f i))
    (_hsmooth : ∀ i, IsSmooth β (f i))
    (x0 : Fin n → Euc N) (xStar : Euc N) (_hmin : IsMinOn (avgObj f) Set.univ xStar),
    let σ := spectralNormDiff W
    η ≤ (1 - σ) ^ 2 / (160 * β) →
    (∀ t : ℕ,
      (1 / (n : ℝ)) * ∑ i : Fin n, (avgObj f (xHat f W η x0 t i) - avgObj f xStar) ≤
        (1 / ((t : ℝ) + 1)) *
          (‖xBar f W η x0 0 - xStar‖ ^ 2 / (2 * η) +
           (36 * β / (1 - σ) ^ 2) *
             ((1 / (β * Real.sqrt (n : ℝ))) *
                frobNorm (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0) +
              (2 / Real.sqrt (n : ℝ)) *
                frobNorm (fun i => xSeq f W η x0 0 i - xBar f W η x0 0)) ^ 2)) ∧
    (∀ t : ℕ, 0 < t →
      (Finset.range (t + 1)).inf' (⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩)
          (fun k => frobNormSq (fun i => xSeq f W η x0 k i - xBar f W η x0 k)) ≤
        (1 / (t : ℝ)) *
          ((1740 / (1 - σ) ^ 4) *
             ((1 / β) * frobNorm (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0) +
              2 * frobNorm (fun i => xSeq f W η x0 0 i - xBar f W η x0 0)) ^ 2 +
           (24 / (1 - σ) ^ 2) * frobNormSq (fun _ : Fin n => xBar f W η x0 0 - xStar)))

/-- Corollary 4 (cor:nsc) -/
def claim_4 : Prop :=
  ∀ (n N : ℕ) (_hn : 0 < n) (G : SimpleGraph (Fin n)) (_hconn : G.Connected)
    (W : Matrix (Fin n) (Fin n) ℝ) (_hW : IsConsensusMatrix G W)
    (β η : ℝ) (_hβ : 0 < β) (_hη0 : 0 < η)
    (f : Fin n → Euc N → ℝ)
    (_hcvx : ∀ i, ConvexOn ℝ Set.univ (f i))
    (_hsmooth : ∀ i, IsSmooth β (f i))
    (x0 : Fin n → Euc N) (xStar : Euc N) (_hmin : IsMinOn (avgObj f) Set.univ xStar),
    let σ := spectralNormDiff W
    η ≤ (1 - σ) ^ 2 / (160 * β) →
    ∀ (t : ℕ) (i : Fin n),
      avgObj f (xHat f W η x0 t i) - avgObj f xStar ≤
        (1 / ((t : ℝ) + 1)) *
          (frobNormSq (fun _ : Fin n => xBar f W η x0 0 - xStar) / (2 * η) +
           (36 * β / (1 - σ) ^ 2) *
             ((1 / β) * frobNorm (fun j => sSeq f W η x0 0 j - gAvg f W η x0 0) +
              2 * frobNorm (fun j => xSeq f W η x0 0 j - xBar f W η x0 0)) ^ 2)

/-- Corollary 5 (unlabeled lazy Metropolis corollary, Section II-C) -/
def claim_5 : Prop :=
  ∀ (n N : ℕ) (_hn : 0 < n) (G : SimpleGraph (Fin n)) (_hconn : G.Connected)
    (U : ℝ) (_hU : (n : ℝ) ≤ U),
    let W := lazyMetropolis G
    let σ := spectralNormDiff W
    (∀ (α β : ℝ) (_hN : 0 < N) (_hα : 0 < α) (_hβ : 0 < β)
      (f : Fin n → Euc N → ℝ)
      (_hsmooth : ∀ i, IsSmooth β (f i))
      (_hstr : ∀ i, IsStronglyConvex α (f i))
      (x0 : Fin n → Euc N) (xStar : Euc N) (_hmin : IsMinOn (avgObj f) Set.univ xStar),
      let η := (α / β ^ 2) * (1 / (426 * U ^ 2)) ^ 2
      let r := specRad3 (gMat σ α β η)
      r ≤ 1 - (1 / 2) * ((α / β) * (1 / (426 * U ^ 2))) ^ 2 ∧
      ∀ i : Fin n,
        HasBigORate (fun t => ‖xBar f W η x0 t - xStar‖) r ∧
        HasBigORate (fun t => ‖xSeq f W η x0 t i - xBar f W η x0 t‖) r ∧
        HasBigORate (fun t => ‖sSeq f W η x0 t i - gAvg f W η x0 t‖) r ∧
        HasBigORate (fun t => avgObj f (xSeq f W η x0 t i) - avgObj f xStar) (r ^ 2)) ∧
    (∀ (β η : ℝ) (_hβ : 0 < β) (_hη0 : 0 < η)
      (_hη : η ≤ 1 / (160 * β * (71 * U ^ 2) ^ 2))
      (f : Fin n → Euc N → ℝ)
      (_hcvx : ∀ i, ConvexOn ℝ Set.univ (f i))
      (_hsmooth : ∀ i, IsSmooth β (f i))
      (x0 : Fin n → Euc N) (xStar : Euc N) (_hmin : IsMinOn (avgObj f) Set.univ xStar),
      (∀ t : ℕ,
        (1 / (n : ℝ)) * ∑ i : Fin n, (avgObj f (xHat f W η x0 t i) - avgObj f xStar) ≤
          (1 / ((t : ℝ) + 1)) *
            (‖xBar f W η x0 0 - xStar‖ ^ 2 / (2 * η) +
             (36 * β / (1 - σ) ^ 2) *
               ((1 / (β * Real.sqrt (n : ℝ))) *
                  frobNorm (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0) +
                (2 / Real.sqrt (n : ℝ)) *
                  frobNorm (fun i => xSeq f W η x0 0 i - xBar f W η x0 0)) ^ 2)) ∧
      (∀ t : ℕ, 0 < t →
        (Finset.range (t + 1)).inf' (⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩)
            (fun k => frobNormSq (fun i => xSeq f W η x0 k i - xBar f W η x0 k)) ≤
          (1 / (t : ℝ)) *
            ((1740 / (1 - σ) ^ 4) *
               ((1 / β) * frobNorm (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0) +
                2 * frobNorm (fun i => xSeq f W η x0 0 i - xBar f W η x0 0)) ^ 2 +
             (24 / (1 - σ) ^ 2) * frobNormSq (fun _ : Fin n => xBar f W η x0 0 - xStar))) ∧
      (∀ (t : ℕ) (i : Fin n),
        avgObj f (xHat f W η x0 t i) - avgObj f xStar ≤
          (1 / ((t : ℝ) + 1)) *
            (frobNormSq (fun _ : Fin n => xBar f W η x0 0 - xStar) / (2 * η) +
             (36 * β / (1 - σ) ^ 2) *
               ((1 / β) * frobNorm (fun j => sSeq f W η x0 0 j - gAvg f W η x0 0) +
                2 * frobNorm (fun j => xSeq f W η x0 0 j - xBar f W η x0 0)) ^ 2)))

/-- Theorem 6 (thm:impossible) — Note: proof explicitly uses continuity of F (lines 55, 62). -/
def claim_6 : Prop :=
  ∀ (N : ℕ) (α β : ℝ) (L : NNReal) (_hα : 0 < α) (_hαβ : α ≤ β)
    (H F : Euc N × Euc N → Euc N) (η : ℕ → ℝ) (ηStar : ℝ)
    (_hH : Continuous H) (_hFcont : Continuous F)
    (_hFlip : ∀ u : Euc N, LipschitzWith L (fun v => F (u, v)))
    (_hηlim : Filter.Tendsto η Filter.atTop (nhds ηStar))
    (_hconv : ∀ (f1 f2 : Euc N → ℝ) (x10 x20 xStar : Euc N),
      IsStronglyConvex α f1 → IsSmooth β f1 →
      IsStronglyConvex α f2 → IsSmooth β f2 →
      IsMinOn (fun x => f1 x + f2 x) Set.univ xStar →
      Filter.Tendsto (fun t => (impSeq H F η f1 f2 x10 x20 t).1) Filter.atTop (nhds xStar) ∧
      Filter.Tendsto (fun t => (impSeq H F η f1 f2 x10 x20 t).2) Filter.atTop (nhds xStar)),
    ∃ (f1 f2 : Euc N → ℝ) (x10 x20 xStar : Euc N),
      IsStronglyConvex α f1 ∧ IsSmooth β f1 ∧
      IsStronglyConvex α f2 ∧ IsSmooth β f2 ∧
      IsMinOn (fun x => f1 x + f2 x) Set.univ xStar ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
        ‖(impSeq H F η f1 f2 x10 x20 (t + 1)).1 - xStar‖ ≥
          δ * ‖(impSeq H F η f1 f2 x10 x20 t).1 - xStar‖ ∧
        ‖(impSeq H F η f1 f2 x10 x20 (t + 1)).2 - xStar‖ ≥
          δ * ‖(impSeq H F η f1 f2 x10 x20 t).2 - xStar‖

/-- Lemma 7 (lem:ave) -/
def claim_7 : Prop :=
  ∀ (n N : ℕ) (_hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ)
    (_hcol : ∀ j : Fin n, ∑ i : Fin n, W i j = 1)
    (η : ℝ) (f : Fin n → Euc N → ℝ) (x0 : Fin n → Euc N) (t : ℕ),
    (sBar f W η x0 (t + 1) = sBar f W η x0 t + gAvg f W η x0 (t + 1) - gAvg f W η x0 t ∧
     sBar f W η x0 t + gAvg f W η x0 (t + 1) - gAvg f W η x0 t = gAvg f W η x0 (t + 1)) ∧
    (xBar f W η x0 (t + 1) = xBar f W η x0 t - η • sBar f W η x0 t ∧
     xBar f W η x0 t - η • sBar f W η x0 t = xBar f W η x0 t - η • gAvg f W η x0 t)

/-- Lemma 8 (lem:ineq_useful) -/
def claim_8 : Prop :=
  ∀ (n N : ℕ) (_hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ)
    (β η : ℝ) (_hβ : 0 ≤ β)
    (f : Fin n → Euc N → ℝ) (_hsmooth : ∀ i, IsSmooth β (f i))
    (x0 : Fin n → Euc N),
    (∀ t : ℕ, 1 ≤ t →
      frobNorm (fun i => gradMat f (xSeq f W η x0 t) i - gradMat f (xSeq f W η x0 (t - 1)) i) ≤
        β * frobNorm (fun i => xSeq f W η x0 t i - xSeq f W η x0 (t - 1) i)) ∧
    (∀ t : ℕ, 1 ≤ t →
      ‖gAvg f W η x0 t - gAvg f W η x0 (t - 1)‖ ≤
        β * (1 / Real.sqrt (n : ℝ)) *
          frobNorm (fun i => xSeq f W η x0 t i - xSeq f W η x0 (t - 1) i)) ∧
    (∀ t : ℕ,
      ‖gAvg f W η x0 t - hGrad f W η x0 t‖ ≤
        β * (1 / Real.sqrt (n : ℝ)) *
          frobNorm (fun i => xSeq f W η x0 t i - xBar f W η x0 t))

/-- Proposition 9 (prop:circular) -/
def claim_9 : Prop :=
  ∀ (n N : ℕ) (_hn : 0 < n) (G : SimpleGraph (Fin n)) (_hconn : G.Connected)
    (W : Matrix (Fin n) (Fin n) ℝ) (_hW : IsConsensusMatrix G W)
    (α β η : ℝ) (_hα : 0 < α) (_hβ : 0 < β) (_hη0 : 0 < η)
    (f : Fin n → Euc N → ℝ)
    (_hsmooth : ∀ i, IsSmooth β (f i))
    (_hstr : ∀ i, IsStronglyConvex α (f i))
    (x0 : Fin n → Euc N) (xStar : Euc N) (_hmin : IsMinOn (avgObj f) Set.univ xStar),
    (DecaysLinearly (fun t => frobNorm (fun i => sSeq f W η x0 t i - gAvg f W η x0 t)) →
      DecaysLinearly (fun t => frobNorm (fun i => xSeq f W η x0 t i - xStar))) ∧
    (DecaysLinearly (fun t => frobNorm (fun i => xSeq f W η x0 t i - xStar)) →
      DecaysLinearly (fun t => frobNorm (fun i => sSeq f W η x0 t i - gAvg f W η x0 t)))

/-- Lemma 10 (lem:str_cvx_decent_err) -/
def claim_10 : Prop :=
  ∀ (N : ℕ) (α β η : ℝ) (_hα : 0 < α) (_hβ : 0 < β) (_hη0 : 0 < η) (_hη1 : η < 2 / β)
    (f : Euc N → ℝ) (xStar : Euc N)
    (_hstr : IsStronglyConvex α f) (_hsmooth : IsSmooth β f)
    (_hmin : IsMinOn f Set.univ xStar) (x : Euc N),
    ‖x - η • gradient f x - xStar‖ ≤ lamConst α β η * ‖x - xStar‖

/-- Lemma 11 (lem:appendix_bubeck) -/
def claim_11 : Prop :=
  ∀ (N : ℕ) (α β : ℝ) (_hα : 0 < α) (_hβ : 0 < β)
    (f : Euc N → ℝ) (_hstr : IsStronglyConvex α f) (_hsmooth : IsSmooth β f),
    (∀ x y : Euc N,
      inner ℝ (gradient f x - gradient f y) (x - y) ≥
        (α * β / (α + β)) * ‖x - y‖ ^ 2 +
        (1 / (α + β)) * ‖gradient f x - gradient f y‖ ^ 2) ∧
    (∀ xStar : Euc N, IsMinOn f Set.univ xStar → ∀ x : Euc N,
      inner ℝ (gradient f x) (x - xStar) ≥
        (α * β / (α + β)) * ‖x - xStar‖ ^ 2 +
        (1 / (α + β)) * ‖gradient f x‖ ^ 2)

-- ============================================================================
-- Section A: Smoothness, Strong Convexity, and Basic Gradient Lemmas
-- ============================================================================

private lemma grad_zero_of_isMinOn {N : ℕ} {f : Euc N → ℝ} {xStar : Euc N}
    (hd : Differentiable ℝ f) (hmin : IsMinOn f Set.univ xStar) :
    gradient f xStar = 0 := by
  have h0 : fderiv ℝ f xStar = 0 := (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hg : HasGradientAt f (gradient f xStar) xStar := (hd xStar).hasGradientAt
  have hf : HasFDerivAt f (innerSL ℝ (gradient f xStar)) xStar := hg.hasFDerivAt
  have heq : innerSL ℝ (gradient f xStar) = 0 := hf.fderiv.symm.trans h0
  have hinner : inner ℝ (gradient f xStar) (gradient f xStar) = 0 := by
    have := congr_arg (fun L => L (gradient f xStar)) heq
    simpa [innerSL_apply_apply] using this
  exact inner_self_eq_zero.mp hinner

private lemma smooth_quad_upper {N : ℕ} {β : ℝ} {f : Euc N → ℝ}
    (hs : IsSmooth β f) (x y : Euc N) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + (β / 2) * ‖y - x‖ ^ 2 := by
  set φ : ℝ → ℝ := fun t => f (x + t • (y - x))
  set ψ : ℝ → ℝ := fun t =>
    φ t - f x - t * inner ℝ (gradient f x) (y - x) - (β / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (inner ℝ (gradient f (x + t • (y - x))) (y - x)) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
      simpa using (hasDerivAt_id t).smul_const (y - x) |>.const_add x
    have hg : HasFDerivAt f (innerSL ℝ (gradient f (x + t • (y - x)))) (x + t • (y - x)) :=
      (hs.1 _).hasGradientAt.hasFDerivAt
    have hc := hg.comp_hasDerivAt t hline
    change HasDerivAt φ (innerSL ℝ (gradient f (x + t • (y - x))) (y - x)) t at hc
    rwa [innerSL_apply_apply] at hc
  have hψ_deriv : ∀ t : ℝ,
      HasDerivAt ψ
        (inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x) -
          β * t * ‖y - x‖ ^ 2) t := by
    intro t
    have h1 := hφ_deriv t
    have h2 : HasDerivAt (fun s : ℝ => s * inner ℝ (gradient f x) (y - x))
        (inner ℝ (gradient f x) (y - x)) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (gradient f x) (y - x))
    have h3 : HasDerivAt (fun s : ℝ => (β / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        (β * t * ‖y - x‖ ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      convert (hp.const_mul (β / 2)).mul_const (‖y - x‖ ^ 2) using 1
      ring
    have hsub := ((h1.sub_const (f x)).sub h2).sub h3
    convert hsub using 1
    rw [inner_sub_left]
  have hψ_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv ψ t ≤ 0 := by
    intro t ht
    rw [(hψ_deriv t).deriv]
    have hcs : inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x) ≤
        ‖gradient f (x + t • (y - x)) - gradient f x‖ * ‖y - x‖ :=
      real_inner_le_norm _ _
    have hlip := hs.2 (x + t • (y - x)) x
    have hnorm : ‖x + t • (y - x) - x‖ = t * ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    rw [hnorm] at hlip
    have h1 : ‖gradient f (x + t • (y - x)) - gradient f x‖ * ‖y - x‖ ≤
        β * (t * ‖y - x‖) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
    nlinarith
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact (fun t _ => (hψ_deriv t).differentiableAt.continuousAt.continuousWithinAt)
    · exact (fun t _ => (hψ_deriv t).differentiableAt.differentiableWithinAt)
    · intro t ht
      exact hψ_nonpos t (interior_subset ht)
  have hle : ψ 1 ≤ ψ 0 := hanti (by norm_num) (by norm_num) (by norm_num)
  simp only [ψ, φ, zero_smul, add_zero, sub_self, zero_mul, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, one_smul,
    add_sub_cancel, one_mul, one_pow] at hle
  linarith

private lemma convex_grad_lower {N : ℕ} {f : Euc N → ℝ}
    (hd : Differentiable ℝ f) (hcvx : ConvexOn ℝ Set.univ f) (x y : Euc N) :
    f y ≥ f x + inner ℝ (gradient f x) (y - x) := by
  set φ : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hφ_deriv : HasDerivAt φ (inner ℝ (gradient f (x + (0 : ℝ) • (y - x))) (y - x)) 0 := by
    have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (y - x) |>.const_add x
    have hg : HasFDerivAt f (innerSL ℝ (gradient f (x + (0 : ℝ) • (y - x))))
        (x + (0 : ℝ) • (y - x)) := (hd _).hasGradientAt.hasFDerivAt
    have hc := hg.comp_hasDerivAt 0 hline
    change HasDerivAt φ (innerSL ℝ (gradient f (x + (0 : ℝ) • (y - x))) (y - x)) 0 at hc
    rwa [innerSL_apply_apply] at hc
  have hslope_le : ∀ t : ℝ, 0 < t → t ≤ 1 → (φ t - φ 0) / t ≤ f y - f x := by
    intro t ht0 ht1
    have hc := hcvx.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : 0 ≤ 1 - t)
      ht0.le (by ring)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hpt] at hc
    simp only [smul_eq_mul] at hc
    have h0 : φ 0 = f x := by simp [φ]
    have ht_eq : φ t = f (x + t • (y - x)) := rfl
    rw [h0, ht_eq, div_le_iff₀ ht0]
    linarith
  have htend : Filter.Tendsto (fun t : ℝ => (φ t - φ 0) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ (gradient f x) (y - x))) := by
    have := hφ_deriv.tendsto_slope_zero_right
    simpa [smul_eq_mul, inv_mul_eq_div, φ] using this
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (φ t - φ 0) / t ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hslope_le t ht.1 ht.2.le
  have hres : inner ℝ (gradient f x) (y - x) ≤ f y - f x :=
    le_of_tendsto htend hev
  linarith

private lemma alpha_le_beta_of_pos {N : ℕ} {α β : ℝ} {f : Euc N → ℝ}
    (hN : 0 < N) (hstr : IsStronglyConvex α f) (hs : IsSmooth β f) : α ≤ β := by
  let e : Euc N := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hup := smooth_quad_upper hs 0 e
  have hlo := hstr.2 0 e
  have hdiff : (α / 2) * ‖e - 0‖ ^ 2 ≤ (β / 2) * ‖e - 0‖ ^ 2 := by linarith
  simp only [sub_zero, he, one_pow, mul_one] at hdiff
  linarith

private lemma hasGradientAt_add {N : ℕ} {f g : Euc N → ℝ} {f' g' x : Euc N}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z => f z + g z) (f' + g') x := by
  have h := hf.hasFDerivAt.add hg.hasFDerivAt
  refine h.congr_fderiv ?_
  ext v; simp [innerSL_apply_apply, inner_add_left]

private lemma hasGradientAt_sub {N : ℕ} {f g : Euc N → ℝ} {f' g' x : Euc N}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z => f z - g z) (f' - g') x := by
  have h := hf.hasFDerivAt.sub hg.hasFDerivAt
  refine h.congr_fderiv ?_
  ext v; simp [innerSL_apply_apply, inner_sub_left]

private lemma hasGradientAt_inner_const {N : ℕ} (v x : Euc N) :
    HasGradientAt (fun w : Euc N => inner ℝ v w) v x := by
  exact (innerSL ℝ v).hasFDerivAt (x := x)

private lemma hasGradientAt_half_norm_sq {N : ℕ} (α : ℝ) (u x : Euc N) :
    HasGradientAt (fun w : Euc N => (α / 2) * ‖w - u‖ ^ 2) (α • (x - u)) x := by
  have hsub : HasFDerivAt (fun w : Euc N => w - u) (ContinuousLinearMap.id ℝ (Euc N)) x :=
    (hasFDerivAt_id x).sub_const u
  have hinner : HasFDerivAt (fun w : Euc N => inner ℝ (w - u) (w - u))
      ((2 : ℝ) • innerSL ℝ (x - u)) x := by
    have h1 := hsub.inner ℝ hsub
    refine h1.congr_fderiv ?_
    ext v
    simp only [two_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, ContinuousLinearMap.add_apply,
      innerSL_apply_apply]
    rw [real_inner_comm v (x - u)]
  have hsq : HasFDerivAt (fun w : Euc N => ‖w - u‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - u)) x := by
    have hfeq : (fun w : Euc N => ‖w - u‖ ^ 2) = (fun w : Euc N => inner ℝ (w - u) (w - u)) := by
      ext w; exact (real_inner_self_eq_norm_sq (w - u)).symm
    rwa [hfeq]
  have hmul := hsq.const_mul (α / 2)
  refine hmul.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left]
  ring

private lemma grad_avgObj {n N : ℕ} {f : Fin n → Euc N → ℝ}
    (hd : ∀ i, Differentiable ℝ (f i)) (x : Euc N) :
    gradient (avgObj f) x = avgVec (fun i => gradient (f i) x) := by
  have hsum : HasGradientAt (fun z => ∑ i : Fin n, f i z)
      (∑ i : Fin n, gradient (f i) x) x := by
    have hfd : HasFDerivAt (fun z => ∑ i : Fin n, f i z)
        (∑ i : Fin n, innerSL ℝ (gradient (f i) x)) x :=
      HasFDerivAt.fun_sum fun i _ => (hd i x).hasGradientAt.hasFDerivAt
    refine hfd.congr_fderiv ?_
    ext v
    simp [sum_apply, innerSL_apply_apply, sum_inner]
  have havg : HasGradientAt (avgObj f)
      ((1 / (n : ℝ)) • ∑ i : Fin n, gradient (f i) x) x := by
    have hfd := hsum.hasFDerivAt.const_mul (1 / (n : ℝ))
    refine hfd.congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply, real_inner_smul_left]
  exact havg.gradient

private lemma isSmooth_avgObj {n N : ℕ} {β : ℝ} {f : Fin n → Euc N → ℝ}
    (hn : 0 < n) (hs : ∀ i, IsSmooth β (f i)) : IsSmooth β (avgObj f) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · unfold avgObj
    exact (Differentiable.fun_sum fun i _ => (hs i).1).const_mul (1 / (n : ℝ))
  · intro x y
    rw [grad_avgObj (fun i => (hs i).1) x, grad_avgObj (fun i => (hs i).1) y]
    unfold avgVec
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    calc (1 / (n : ℝ)) * ‖∑ i : Fin n, (gradient (f i) x - gradient (f i) y)‖
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ‖gradient (f i) x - gradient (f i) y‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (β * ‖x - y‖) := by
          gcongr with i
          exact (hs i).2 x y
      _ = β * ‖x - y‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]
          field_simp

private lemma isStronglyConvex_avgObj {n N : ℕ} {α : ℝ} {f : Fin n → Euc N → ℝ}
    (hn : 0 < n) (hstr : ∀ i, IsStronglyConvex α (f i)) :
    IsStronglyConvex α (avgObj f) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · unfold avgObj
    exact (Differentiable.fun_sum fun i _ => (hstr i).1).const_mul (1 / (n : ℝ))
  · intro x y
    rw [grad_avgObj (fun i => (hstr i).1) x]
    unfold avgObj avgVec
    have hsum : ∑ i : Fin n, f i y ≥
        ∑ i : Fin n, (f i x + inner ℝ (gradient (f i) x) (y - x) + (α / 2) * ‖y - x‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => (hstr i).2 x y
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hinn : inner ℝ ((1 / (n : ℝ)) • ∑ i : Fin n, gradient (f i) x) (y - x) =
        (1 / (n : ℝ)) * ∑ i : Fin n, inner ℝ (gradient (f i) x) (y - x) := by
      rw [real_inner_smul_left, sum_inner]
    rw [hinn]
    have hmul : (1 / (n : ℝ)) * ∑ i : Fin n, f i y ≥
        (1 / (n : ℝ)) * (∑ i : Fin n, f i x +
          ∑ i : Fin n, inner ℝ (gradient (f i) x) (y - x) +
          (n : ℝ) * ((α / 2) * ‖y - x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hcancel : (1 / (n : ℝ)) * ((n : ℝ) * ((α / 2) * ‖y - x‖ ^ 2)) =
        (α / 2) * ‖y - x‖ ^ 2 := by field_simp
    linarith

private lemma convexOn_avgObj {n N : ℕ} {f : Fin n → Euc N → ℝ}
    (hn : 0 < n) (hcvx : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (avgObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold avgObj
  have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤
      ∑ i : Fin n, (a * f i x + b * f i y) :=
    Finset.sum_le_sum fun i _ => by
      simpa [smul_eq_mul] using (hcvx i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  simp only [smul_eq_mul]
  calc (1 / (n : ℝ)) * ∑ i : Fin n, f i (a • x + b • y)
      ≤ (1 / (n : ℝ)) * (a * ∑ i : Fin n, f i x + b * ∑ i : Fin n, f i y) :=
        mul_le_mul_of_nonneg_left hsum hpos
    _ = a * ((1 / (n : ℝ)) * ∑ i : Fin n, f i x) +
        b * ((1 / (n : ℝ)) * ∑ i : Fin n, f i y) := by ring

private lemma cocoercive_of_convex_smooth {N : ℕ} {L : ℝ} {g : Euc N → ℝ}
    (hL : 0 < L) (hcvx : ConvexOn ℝ Set.univ g) (hs : IsSmooth L g) (x y : Euc N) :
    inner ℝ (gradient g x - gradient g y) (x - y) ≥
      (1 / L) * ‖gradient g x - gradient g y‖ ^ 2 := by
  have hbound : ∀ u v : Euc N,
      g u - g v - inner ℝ (gradient g v) (u - v) ≥
        (1 / (2 * L)) * ‖gradient g u - gradient g v‖ ^ 2 := by
    intro u v
    set h : Euc N → ℝ := fun z => g z - inner ℝ (gradient g v) z
    have hh_grad : ∀ z : Euc N, gradient h z = gradient g z - gradient g v := by
      intro z
      have h1 : HasGradientAt g (gradient g z) z := (hs.1 z).hasGradientAt
      have h2 : HasGradientAt (fun w : Euc N => inner ℝ (gradient g v) w) (gradient g v) z :=
        hasGradientAt_inner_const (gradient g v) z
      have hsub : HasGradientAt h (gradient g z - gradient g v) z := hasGradientAt_sub h1 h2
      exact hsub.gradient
    have hh_smooth : IsSmooth L h := by
      refine ⟨hs.1.sub (innerSL ℝ (gradient g v)).differentiable, fun a b => ?_⟩
      rw [hh_grad a, hh_grad b]
      have : (gradient g a - gradient g v) - (gradient g b - gradient g v) =
          gradient g a - gradient g b := by abel
      rw [this]
      exact hs.2 a b
    have hh_min : ∀ z : Euc N, h v ≤ h z := by
      intro z
      have hc := convex_grad_lower hs.1 hcvx v z
      simp only [h]
      rw [inner_sub_right] at hc
      linarith
    have hstep := smooth_quad_upper hh_smooth u (u - (1 / L) • gradient h u)
    have hsub : u - (1 / L) • gradient h u - u = -((1 / L) • gradient h u) := by abel
    rw [hsub] at hstep
    have h1 : inner ℝ (gradient h u) (-((1 / L) • gradient h u)) =
        -(1 / L) * ‖gradient h u‖ ^ 2 := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have h2 : ‖-((1 / L) • gradient h u)‖ ^ 2 = (1 / L) ^ 2 * ‖gradient h u‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L), mul_pow]
    rw [h1, h2] at hstep
    have h3 : h v ≤ h u - (1 / (2 * L)) * ‖gradient h u‖ ^ 2 := by
      have hsimp : -(1 / L) * ‖gradient h u‖ ^ 2 + (L / 2) * ((1 / L) ^ 2 * ‖gradient h u‖ ^ 2) =
          -(1 / (2 * L)) * ‖gradient h u‖ ^ 2 := by field_simp; ring
      linarith [hh_min (u - (1 / L) • gradient h u)]
    rw [hh_grad u] at h3
    simp only [h] at h3
    rw [inner_sub_right]
    linarith
  have h1 := hbound x y
  have h2 := hbound y x
  have heq : ‖gradient g y - gradient g x‖ = ‖gradient g x - gradient g y‖ := norm_sub_rev _ _
  rw [heq] at h2
  have hadd := add_le_add h1 h2
  have hsub_inn : inner ℝ (gradient g y) (y - x) = -inner ℝ (gradient g y) (x - y) := by
    rw [← inner_neg_right]; congr 1; abel
  have : inner ℝ (gradient g x - gradient g y) (x - y) =
      inner ℝ (gradient g x) (x - y) - inner ℝ (gradient g y) (x - y) := inner_sub_left _ _ _
  have h12 : 1 / (2 * L) + 1 / (2 * L) = 1 / L := by field_simp; ring
  have hrhs : (1 / (2 * L)) * ‖gradient g x - gradient g y‖ ^ 2 +
      (1 / (2 * L)) * ‖gradient g x - gradient g y‖ ^ 2 =
      (1 / L) * ‖gradient g x - gradient g y‖ ^ 2 := by rw [← add_mul, h12]
  have hlhs : (g x - g y - inner ℝ (gradient g y) (x - y)) +
      (g y - g x - inner ℝ (gradient g x) (y - x)) =
      inner ℝ (gradient g x - gradient g y) (x - y) := by
    have hs1 : inner ℝ (gradient g x) (y - x) = -inner ℝ (gradient g x) (x - y) := by
      rw [← inner_neg_right]; congr 1; abel
    rw [hs1, inner_sub_left]; ring
  linarith

-- Proof of Lemma 11 (lem:appendix_bubeck)
theorem prove_claim_11 : claim_11 := by
  intro N α β hα hβ f hstr hsmooth
  have hmain : ∀ x y : Euc N,
      inner ℝ (gradient f x - gradient f y) (x - y) ≥
        (α * β / (α + β)) * ‖x - y‖ ^ 2 +
        (1 / (α + β)) * ‖gradient f x - gradient f y‖ ^ 2 := by
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · have hN : 0 < N := by
        by_contra h0
        push_neg at h0
        have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
        subst hN0
        exact hxy (Subsingleton.elim x y)
      have hαβ : α ≤ β := alpha_le_beta_of_pos hN hstr hsmooth
      set g : Euc N → ℝ := fun z => f z - (α / 2) * ‖z‖ ^ 2
      have hnorm_grad : ∀ z : Euc N,
          HasGradientAt (fun w : Euc N => (α / 2) * ‖w‖ ^ 2) (α • z) z := by
        intro z
        simpa [sub_zero] using hasGradientAt_half_norm_sq α 0 z
      have hg_grad : ∀ z : Euc N, gradient g z = gradient f z - α • z := by
        intro z
        exact (hasGradientAt_sub (hstr.1 z).hasGradientAt (hnorm_grad z)).gradient
      have hg_diff : Differentiable ℝ g :=
        hstr.1.sub (fun z => (hnorm_grad z).differentiableAt)
      have hg_grad_lo : ∀ a b : Euc N, g b ≥ g a + inner ℝ (gradient g a) (b - a) := by
        intro a b
        have h1 := hstr.2 a b
        rw [hg_grad a]
        simp only [g]
        rw [inner_sub_left, real_inner_smul_left]
        have hnorm_id : ‖b‖ ^ 2 = ‖a‖ ^ 2 + 2 * inner ℝ a (b - a) + ‖b - a‖ ^ 2 := by
          have : b = a + (b - a) := by abel
          conv_lhs => rw [this]
          rw [norm_add_sq_real]
        have hmul_id : (α / 2) * ‖b‖ ^ 2 = (α / 2) * ‖a‖ ^ 2 + α * inner ℝ a (b - a) +
            (α / 2) * ‖b - a‖ ^ 2 := by rw [hnorm_id]; ring
        linarith
      have hg_cvx : ConvexOn ℝ Set.univ g := by
        refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
        set c : Euc N := s • a + t • b
        have h1 := hg_grad_lo c a
        have h2 := hg_grad_lo c b
        have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 hs)
          (mul_le_mul_of_nonneg_left h2 ht)
        have hzero : s * inner ℝ (gradient g c) (a - c) + t * inner ℝ (gradient g c) (b - c) = 0 := by
          rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
          have : s • (a - c) + t • (b - c) = 0 := by
            simp only [c, smul_sub]
            calc (s • a - s • (s • a + t • b)) + (t • b - t • (s • a + t • b))
                = (s • a + t • b) - (s • (s • a + t • b) + t • (s • a + t • b)) := by abel
              _ = (s • a + t • b) - (s + t) • (s • a + t • b) := by rw [add_smul]
              _ = 0 := by rw [hst, one_smul, sub_self]
          rw [this, inner_zero_right]
        simp only [smul_eq_mul]
        have hsc : s * g c + t * g c = g c := by rw [← add_mul, hst, one_mul]
        linarith
      have hg_mono : ∀ a b : Euc N, inner ℝ (gradient g a - gradient g b) (a - b) ≥ 0 := by
        intro a b
        have h1 := hg_grad_lo a b
        have h2 := hg_grad_lo b a
        have hsub : inner ℝ (gradient g a) (a - b) = -inner ℝ (gradient g a) (b - a) := by
          rw [← inner_neg_right]; congr 1; abel
        rw [inner_sub_left, hsub]
        linarith
      have hg_smooth : IsSmooth (β - α) g := by
        refine ⟨hg_diff, fun a b => ?_⟩
        -- Use Baillon-Haddad via f being β-smooth: ‖∇g(a)-∇g(b)‖² = ‖∇f(a)-∇f(b)‖² - 2α⟨∇f(a)-∇f(b),a-b⟩ + α²‖a-b‖²
        -- Easier: prove ⟨∇g(a)-∇g(b), a-b⟩ ≥ 0 and ‖∇f(a)-∇f(b)‖ ≤ β‖a-b‖ implies co-coercivity directly
        have hf_lip := hsmooth.2 a b
        rw [hg_grad a, hg_grad b]
        have hdg : (gradient f a - α • a) - (gradient f b - α • b) =
            (gradient f a - gradient f b) - α • (a - b) := by rw [smul_sub]; abel
        rw [hdg]
        by_cases heq : α = β
        · subst heq
          -- For α = β, f(z) - (α/2)‖z‖² is convex and 0-smooth? Wait: show g has constant gradient!
          have hf_up := smooth_quad_upper hsmooth a b
          have hf_lo := hstr.2 a b
          have hg_eq : ∀ z : Euc N, g z = g a + inner ℝ (gradient g a) (z - a) := by
            intro z
            have hup := smooth_quad_upper hsmooth a z
            have hlo := hstr.2 a z
            rw [hg_grad a]; simp only [g]
            rw [inner_sub_left, real_inner_smul_left]
            have hnorm_id : ‖z‖ ^ 2 = ‖a‖ ^ 2 + 2 * inner ℝ a (z - a) + ‖z - a‖ ^ 2 := by
              conv_lhs => rw [show z = a + (z - a) by abel]
              rw [norm_add_sq_real]
            have hmul_id : (α / 2) * ‖z‖ ^ 2 = (α / 2) * ‖a‖ ^ 2 + α * inner ℝ a (z - a) +
                (α / 2) * ‖z - a‖ ^ 2 := by rw [hnorm_id]; ring
            linarith
          have hgz : ∀ z : Euc N, gradient g z = gradient g a := by
            intro z
            have h1 : HasGradientAt (fun w => g a + inner ℝ (gradient g a) (w - a))
                (gradient g a) z := by
              have hlin : HasGradientAt (fun w : Euc N => inner ℝ (gradient g a) (w - a))
                  (gradient g a) z := by
                have ha := (hasGradientAt_inner_const (gradient g a) z).sub_const
                  (inner ℝ (gradient g a) a)
                have hfeq : (fun w : Euc N => inner ℝ (gradient g a) (w - a)) =
                    (fun w : Euc N => inner ℝ (gradient g a) w - inner ℝ (gradient g a) a) := by
                  ext w; exact inner_sub_right _ _ _
                change HasFDerivAt _ _ z
                rw [hfeq]; exact ha
              have hc : HasGradientAt (fun w : Euc N => g a + inner ℝ (gradient g a) (w - a))
                  (gradient g a) z := hlin.hasFDerivAt.const_add (g a)
              exact hc
            have hfeq : g = fun w => g a + inner ℝ (gradient g a) (w - a) := funext hg_eq
            have h1' : HasGradientAt g (gradient g a) z := by rwa [← hfeq] at h1
            exact h1'.gradient
          have : gradient g b = gradient g a := hgz b
          rw [hg_grad a, hg_grad b] at this
          have h0 : (gradient f a - gradient f b) - α • (a - b) = 0 := by
            have := sub_eq_zero.mpr this.symm
            rw [show (gradient f a - α • a) - (gradient f b - α • b) =
                (gradient f a - gradient f b) - α • (a - b) by rw [smul_sub]; abel] at this
            exact this
          simp [h0]
        · have hL : 0 < β - α := sub_pos.mpr (lt_of_le_of_ne hαβ heq)
          -- To get Lipschitzness of ∇g with constant β - α from f being β-smooth and α-str-cvx:
          -- Use symmetric duality: for any u, v, φ(u) = (β/2)‖u‖² - f(u) is convex!
          have hφ_grad_lo : ∀ u v : Euc N,
              ((β / 2) * ‖v‖ ^ 2 - f v) ≥
                ((β / 2) * ‖u‖ ^ 2 - f u) + inner ℝ (β • u - gradient f u) (v - u) := by
            intro u v
            have hup := smooth_quad_upper hsmooth u v
            rw [inner_sub_left, real_inner_smul_left]
            have hnorm_id : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u (v - u) + ‖v - u‖ ^ 2 := by
              conv_lhs => rw [show v = u + (v - u) by abel]
              rw [norm_add_sq_real]
            have hmul_id : (β / 2) * ‖v‖ ^ 2 = (β / 2) * ‖u‖ ^ 2 + β * inner ℝ u (v - u) +
                (β / 2) * ‖v - u‖ ^ 2 := by rw [hnorm_id]; ring
            linarith
          have hψ_bound : ∀ u v : Euc N,
              g v ≤ g u + inner ℝ (gradient g u) (v - u) + ((β - α) / 2) * ‖v - u‖ ^ 2 := by
            intro u v
            have h1 := hφ_grad_lo u v
            rw [inner_sub_left, real_inner_smul_left] at h1
            rw [hg_grad u]; simp only [g]
            rw [inner_sub_left, real_inner_smul_left]
            have hnorm_id : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u (v - u) + ‖v - u‖ ^ 2 := by
              conv_lhs => rw [show v = u + (v - u) by abel]
              rw [norm_add_sq_real]
            have hmul_id : ((β - α) / 2) * ‖v - u‖ ^ 2 =
                (β / 2) * ‖v‖ ^ 2 - (β / 2) * ‖u‖ ^ 2 - β * inner ℝ u (v - u) -
                ((α / 2) * ‖v‖ ^ 2 - (α / 2) * ‖u‖ ^ 2 - α * inner ℝ u (v - u)) := by
              rw [hnorm_id]; ring
            linarith
          -- Standard: convex + quadratic upper bound with L => ∇g is L-Lipschitz!
          have hco : inner ℝ (gradient g a - gradient g b) (a - b) ≥
              (1 / (β - α)) * ‖gradient g a - gradient g b‖ ^ 2 := by
            have hstep : ∀ u v : Euc N,
                g u - g v - inner ℝ (gradient g v) (u - v) ≥
                  (1 / (2 * (β - α))) * ‖gradient g u - gradient g v‖ ^ 2 := by
              intro u v
              set h : Euc N → ℝ := fun z => g z - inner ℝ (gradient g v) z
              have hh_grad : ∀ z : Euc N, gradient h z = gradient g z - gradient g v := by
                intro z
                have h1 := (hg_diff z).hasGradientAt
                have h2 : HasGradientAt (fun w : Euc N => inner ℝ (gradient g v) w)
                    (gradient g v) z :=
                  hasGradientAt_inner_const (gradient g v) z
                have hsub : HasGradientAt h (gradient g z - gradient g v) z := hasGradientAt_sub h1 h2
                exact hsub.gradient
              have hh_min : ∀ z : Euc N, h v ≤ h z := by
                intro z
                have := hg_grad_lo v z
                simp only [h]; rw [inner_sub_right] at this; linarith
              have hh_up : h (u - (1 / (β - α)) • gradient h u) ≤
                  h u + inner ℝ (gradient h u) (-((1 / (β - α)) • gradient h u)) +
                    ((β - α) / 2) * ‖-((1 / (β - α)) • gradient h u)‖ ^ 2 := by
                have := hψ_bound u (u - (1 / (β - α)) • gradient h u)
                have hdiff_eq : u - (1 / (β - α)) • gradient h u - u =
                    -((1 / (β - α)) • gradient h u) := by abel
                rw [hdiff_eq] at this
                simp only [h, hh_grad u, inner_sub_left, inner_sub_right, inner_neg_right] at this ⊢
                linarith
              have h1 : inner ℝ (gradient h u) (-((1 / (β - α)) • gradient h u)) =
                  -(1 / (β - α)) * ‖gradient h u‖ ^ 2 := by
                rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
              have h2 : ‖-((1 / (β - α)) • gradient h u)‖ ^ 2 =
                  (1 / (β - α)) ^ 2 * ‖gradient h u‖ ^ 2 := by
                rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (β - α)),
                  mul_pow]
              rw [h1, h2] at hh_up
              have h3 := hh_min (u - (1 / (β - α)) • gradient h u)
              have hsimp : -(1 / (β - α)) * ‖gradient h u‖ ^ 2 +
                  ((β - α) / 2) * ((1 / (β - α)) ^ 2 * ‖gradient h u‖ ^ 2) =
                  -(1 / (2 * (β - α))) * ‖gradient h u‖ ^ 2 := by field_simp; ring
              rw [hh_grad u] at h3 hsimp hh_up
              simp only [h] at h3
              rw [inner_sub_right]
              linarith [h3, hsimp, hh_up]
            have ha := hstep a b
            have hb := hstep b a
            rw [norm_sub_rev] at hb
            have hsub_inn : inner ℝ (gradient g a) (b - a) = -inner ℝ (gradient g a) (a - b) := by
              rw [← inner_neg_right]; congr 1; abel
            have h12 : 1 / (2 * (β - α)) + 1 / (2 * (β - α)) = 1 / (β - α) := by field_simp; ring
            have hrhs : (1 / (2 * (β - α))) * ‖gradient g a - gradient g b‖ ^ 2 +
                (1 / (2 * (β - α))) * ‖gradient g a - gradient g b‖ ^ 2 =
                (1 / (β - α)) * ‖gradient g a - gradient g b‖ ^ 2 := by rw [← add_mul, h12]
            rw [inner_sub_left]
            linarith
          have hcs := real_inner_le_norm (gradient g a - gradient g b) (a - b)
          have hsq : (1 / (β - α)) * ‖gradient g a - gradient g b‖ ^ 2 ≤
              ‖gradient g a - gradient g b‖ * ‖a - b‖ := hco.trans hcs
          rw [hg_grad a, hg_grad b] at hsq
          rw [show (gradient f a - α • a) - (gradient f b - α • b) =
              (gradient f a - gradient f b) - α • (a - b) by rw [smul_sub]; abel] at hsq
          by_cases hdz : ‖(gradient f a - gradient f b) - α • (a - b)‖ = 0
          · rw [hdz]; positivity
          · have hdp : 0 < ‖(gradient f a - gradient f b) - α • (a - b)‖ :=
              lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdz)
            have hdiv : (1 / (β - α)) * ‖(gradient f a - gradient f b) - α • (a - b)‖ ≤
                ‖a - b‖ := by
              nlinarith
            have := mul_le_mul_of_nonneg_left hdiv hL.le
            have hcancel : (β - α) * ((1 / (β - α)) *
                ‖(gradient f a - gradient f b) - α • (a - b)‖) =
                ‖(gradient f a - gradient f b) - α • (a - b)‖ := by field_simp
            linarith
      by_cases heq : α = β
      · subst heq
        have h0 := hg_smooth.2 x y
        simp only [sub_self, zero_mul] at h0
        have hgrad_eq : gradient g x - gradient g y = 0 :=
          norm_le_zero_iff.mp h0
        rw [hg_grad x, hg_grad y] at hgrad_eq
        have hf_eq : gradient f x - gradient f y = α • (x - y) := by
          have : (gradient f x - gradient f y) - α • (x - y) = 0 := by
            rw [← hgrad_eq, smul_sub]; abel
          exact sub_eq_zero.mp this
        rw [hf_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_of_nonneg hα.le, mul_pow]
        have : (α * α / (α + α)) * ‖x - y‖ ^ 2 + (1 / (α + α)) * (α ^ 2 * ‖x - y‖ ^ 2) =
            α * ‖x - y‖ ^ 2 := by field_simp
        linarith
      · have hL : 0 < β - α := sub_pos.mpr (lt_of_le_of_ne hαβ heq)
        have hco := cocoercive_of_convex_smooth hL hg_cvx hg_smooth x y
        rw [hg_grad x, hg_grad y] at hco
        have hdg : (gradient f x - α • x) - (gradient f y - α • y) =
            (gradient f x - gradient f y) - α • (x - y) := by rw [smul_sub]; abel
        rw [hdg, norm_sub_sq_real, inner_sub_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_of_nonneg hα.le, mul_pow] at hco
        have hmul := mul_le_mul_of_nonneg_left hco hL.le
        have hcancel : (β - α) * ((1 / (β - α)) *
            (‖gradient f x - gradient f y‖ ^ 2 -
              2 * (α * inner ℝ (gradient f x - gradient f y) (x - y)) +
              α ^ 2 * ‖x - y‖ ^ 2)) =
            ‖gradient f x - gradient f y‖ ^ 2 -
              2 * (α * inner ℝ (gradient f x - gradient f y) (x - y)) +
              α ^ 2 * ‖x - y‖ ^ 2 := by field_simp
        rw [hcancel] at hmul
        have hsum_pos : 0 < α + β := by linarith
        have hkey : (α + β) * inner ℝ (gradient f x - gradient f y) (x - y) ≥
            α * β * ‖x - y‖ ^ 2 + ‖gradient f x - gradient f y‖ ^ 2 := by linarith
        have hdiv := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 1 / (α + β))
        have hL_eq : (1 / (α + β)) * ((α + β) * inner ℝ (gradient f x - gradient f y) (x - y)) =
            inner ℝ (gradient f x - gradient f y) (x - y) := by field_simp
        have hR_eq : (1 / (α + β)) * (α * β * ‖x - y‖ ^ 2 + ‖gradient f x - gradient f y‖ ^ 2) =
            (α * β / (α + β)) * ‖x - y‖ ^ 2 + (1 / (α + β)) * ‖gradient f x - gradient f y‖ ^ 2 := by
          field_simp
        linarith
  refine ⟨hmain, ?_⟩
  intro xStar hmin x
  have hgz : gradient f xStar = 0 := grad_zero_of_isMinOn hstr.1 hmin
  have h := hmain x xStar
  rw [hgz, sub_zero] at h
  exact h

-- Proof of Lemma 10 (lem:str_cvx_decent_err)
theorem prove_claim_10 : claim_10 := by
  intro N α β η hα hβ hη0 hη1 f xStar hstr hsmooth hmin x
  have hlam_nonneg : 0 ≤ lamConst α β η := le_trans (abs_nonneg _) (le_max_left _ _)
  by_cases hN : N = 0
  · subst hN
    have hz : x - η • gradient f x - xStar = 0 := Subsingleton.elim _ _
    have hxz : x - xStar = 0 := Subsingleton.elim _ _
    simp [hz, hxz]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hαβ : α ≤ β := alpha_le_beta_of_pos hNpos hstr hsmooth
    have hsq : ‖x - η • gradient f x - xStar‖ ^ 2 ≤ (lamConst α β η * ‖x - xStar‖) ^ 2 := by
      have hexp : ‖x - η • gradient f x - xStar‖ ^ 2 =
          ‖x - xStar‖ ^ 2 - 2 * η * inner ℝ (gradient f x) (x - xStar) +
            η ^ 2 * ‖gradient f x‖ ^ 2 := by
        rw [show x - η • gradient f x - xStar = (x - xStar) - η • gradient f x by abel,
          norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg hη0.le, mul_pow, real_inner_comm (x - xStar) (gradient f x)]
        ring
      rw [hexp, mul_pow]
      by_cases hcase : η ≤ 2 / (α + β)
      · set β' : ℝ := 2 / η - α
        have hβ'ge : β ≤ β' := by
          have : η * (α + β) ≤ 2 := by
            have := mul_le_mul_of_nonneg_right hcase (by linarith : 0 ≤ α + β)
            field_simp at this; linarith
          have h2 : α + β ≤ 2 / η := by
            rw [le_div_iff₀ hη0]; linarith
          linarith
        have hβ'pos : 0 < β' := lt_of_lt_of_le hβ hβ'ge
        have hsm' : IsSmooth β' f :=
          ⟨hsmooth.1, fun a b => (hsmooth.2 a b).trans
            (mul_le_mul_of_nonneg_right hβ'ge (norm_nonneg _))⟩
        have hbub := (prove_claim_11 N α β' hα hβ'pos f hstr hsm').2 xStar hmin x
        have hsum_eq : α + β' = 2 / η := by simp [β']
        have hcoeff1 : 1 - 2 * η * (α * β' / (α + β')) = (1 - α * η) ^ 2 := by
          rw [hsum_eq]; dsimp only [β']; field_simp; ring
        have hcoeff2 : η ^ 2 - 2 * η * (1 / (α + β')) = 0 := by
          rw [hsum_eq]; field_simp; ring
        have hle1 : ‖x - xStar‖ ^ 2 - 2 * η * inner ℝ (gradient f x) (x - xStar) +
            η ^ 2 * ‖gradient f x‖ ^ 2 ≤ (1 - α * η) ^ 2 * ‖x - xStar‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hbub (by linarith : 0 ≤ 2 * η)
          have hrew : ‖x - xStar‖ ^ 2 -
              2 * η * (α * β' / (α + β') * ‖x - xStar‖ ^ 2 +
                1 / (α + β') * ‖gradient f x‖ ^ 2) +
              η ^ 2 * ‖gradient f x‖ ^ 2 =
              (1 - 2 * η * (α * β' / (α + β'))) * ‖x - xStar‖ ^ 2 +
              (η ^ 2 - 2 * η * (1 / (α + β'))) * ‖gradient f x‖ ^ 2 := by ring
          rw [hcoeff1, hcoeff2] at hrew
          linarith
        have hlam_sq : (1 - α * η) ^ 2 ≤ (lamConst α β η) ^ 2 := by
          rw [← sq_abs (1 - α * η)]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
        exact hle1.trans (mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _))
      · push_neg at hcase
        set α' : ℝ := 2 / η - β
        have hα'pos : 0 < α' := by
          have : β * η < 2 := by
            have := mul_lt_mul_of_pos_right hη1 hβ
            field_simp at this; linarith
          have h2 : β < 2 / η := by rw [lt_div_iff₀ hη0]; linarith
          linarith
        have hα'le : α' ≤ α := by
          have : 2 < η * (α + β) := by
            have := mul_lt_mul_of_pos_right hcase (by linarith : 0 < α + β)
            field_simp at this; linarith
          have h2 : 2 / η < α + β := by rw [div_lt_iff₀ hη0]; linarith
          linarith
        have hstr' : IsStronglyConvex α' f :=
          ⟨hstr.1, fun a b => by
            have := hstr.2 a b
            nlinarith [sq_nonneg ‖b - a‖]⟩
        have hbub := (prove_claim_11 N α' β hα'pos hβ f hstr' hsmooth).2 xStar hmin x
        have hsum_eq : α' + β = 2 / η := by simp [α']
        have hcoeff1 : 1 - 2 * η * (α' * β / (α' + β)) = (1 - β * η) ^ 2 := by
          rw [hsum_eq]; dsimp only [α']; field_simp; ring
        have hcoeff2 : η ^ 2 - 2 * η * (1 / (α' + β)) = 0 := by
          rw [hsum_eq]; field_simp; ring
        have hle1 : ‖x - xStar‖ ^ 2 - 2 * η * inner ℝ (gradient f x) (x - xStar) +
            η ^ 2 * ‖gradient f x‖ ^ 2 ≤ (1 - β * η) ^ 2 * ‖x - xStar‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hbub (by linarith : 0 ≤ 2 * η)
          have hrew : ‖x - xStar‖ ^ 2 -
              2 * η * (α' * β / (α' + β) * ‖x - xStar‖ ^ 2 +
                1 / (α' + β) * ‖gradient f x‖ ^ 2) +
              η ^ 2 * ‖gradient f x‖ ^ 2 =
              (1 - 2 * η * (α' * β / (α' + β))) * ‖x - xStar‖ ^ 2 +
              (η ^ 2 - 2 * η * (1 / (α' + β))) * ‖gradient f x‖ ^ 2 := by ring
          rw [hcoeff1, hcoeff2] at hrew
          linarith
        have hlam_sq : (1 - β * η) ^ 2 ≤ (lamConst α β η) ^ 2 := by
          rw [← sq_abs (1 - β * η)]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
        exact hle1.trans (mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _))
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hlam_nonneg (norm_nonneg _))
      (by simpa [sq] using hsq)

-- ============================================================================
-- Section B: Consensus Matrix, Spectral Norm, and Lazy Metropolis Bound
-- ============================================================================

private lemma consensus_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConsensusMatrix G W) (i j : Fin n) : 0 ≤ W i j := by
  by_cases h1 : G.Adj i j
  · exact (hW.1 i j).1 h1 |>.le
  · by_cases h2 : i = j
    · exact (hW.1 i j).2.1 h2 |>.le
    · rw [(hW.1 i j).2.2 ⟨h1, h2⟩]

private lemma vecNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

private lemma vecNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobNorm_nonneg {n N : ℕ} (X : Fin n → Euc N) : 0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

private lemma frobNormSq_nonneg {n N : ℕ} (X : Fin n → Euc N) : 0 ≤ frobNormSq X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma vecNorm_sq {n : ℕ} (v : Fin n → ℝ) : (vecNorm v) ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

private lemma frobNorm_sq {n N : ℕ} (X : Fin n → Euc N) : (frobNorm X) ^ 2 = frobNormSq X :=
  Real.sq_sqrt (frobNormSq_nonneg X)

private lemma norm_row_le_frobNorm {n N : ℕ} (X : Fin n → Euc N) (i : Fin n) :
    ‖X i‖ ≤ frobNorm X := by
  have hsq : ‖X i‖ ^ 2 ≤ frobNormSq X :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖X j‖) (Finset.mem_univ i)
  calc ‖X i‖ = Real.sqrt (‖X i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (frobNormSq X) := Real.sqrt_le_sqrt hsq

private lemma frobNorm_const_eq {n N : ℕ} (v : Euc N) :
    frobNorm (fun _ : Fin n => v) = Real.sqrt (n : ℝ) * ‖v‖ := by
  unfold frobNorm frobNormSq
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg v)]

private lemma frobNormSq_const_eq {n N : ℕ} (v : Euc N) :
    frobNormSq (fun _ : Fin n => v) = (n : ℝ) * ‖v‖ ^ 2 := by
  unfold frobNormSq
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma frobNorm_add_le {n N : ℕ} (X Y : Fin n → Euc N) :
    frobNorm (fun i => X i + Y i) ≤ frobNorm X + frobNorm Y := by
  have hsq : frobNormSq (fun i => X i + Y i) ≤ (frobNorm X + frobNorm Y) ^ 2 := by
    have h1 : frobNormSq (fun i => X i + Y i) ≤
        ∑ i : Fin n, (‖X i‖ + ‖Y i‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have h2 : ∑ i : Fin n, (‖X i‖ + ‖Y i‖) ^ 2 =
        frobNormSq X + 2 * ∑ i : Fin n, ‖X i‖ * ‖Y i‖ + frobNormSq Y := by
      unfold frobNormSq
      have : ∀ i : Fin n, (‖X i‖ + ‖Y i‖) ^ 2 = ‖X i‖ ^ 2 + 2 * (‖X i‖ * ‖Y i‖) + ‖Y i‖ ^ 2 :=
        fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs : (∑ i : Fin n, ‖X i‖ * ‖Y i‖) ^ 2 ≤ frobNormSq X * frobNormSq Y :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖X i‖) (fun i => ‖Y i‖)
    have hcs' : ∑ i : Fin n, ‖X i‖ * ‖Y i‖ ≤ frobNorm X * frobNorm Y := by
      calc ∑ i : Fin n, ‖X i‖ * ‖Y i‖
          ≤ Real.sqrt ((∑ i : Fin n, ‖X i‖ * ‖Y i‖) ^ 2) := by
            rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        _ ≤ Real.sqrt (frobNormSq X * frobNormSq Y) := Real.sqrt_le_sqrt hcs
        _ = frobNorm X * frobNorm Y := Real.sqrt_mul (frobNormSq_nonneg X) _
    rw [add_sq, frobNorm_sq, frobNorm_sq]
    linarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))] at h

private lemma frobNorm_sub_le {n N : ℕ} (X Y : Fin n → Euc N) :
    frobNorm (fun i => X i - Y i) ≤ frobNorm X + frobNorm Y := by
  have heq : frobNorm (fun i => -Y i) = frobNorm Y := by
    simp [frobNorm, frobNormSq]
  simpa [sub_eq_add_neg, heq] using frobNorm_add_le X (fun i => -Y i)

private lemma frobNorm_smul {n N : ℕ} (c : ℝ) (X : Fin n → Euc N) :
    frobNorm (fun i => c • X i) = |c| * frobNorm X := by
  unfold frobNorm frobNormSq
  have : ∑ i : Fin n, ‖c • X i‖ ^ 2 = c ^ 2 * ∑ i : Fin n, ‖X i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma frobNorm_zero {n N : ℕ} : frobNorm (fun _ : Fin n => (0 : Euc N)) = 0 := by
  simp [frobNorm, frobNormSq]

private lemma doubly_stoch_var_id {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ j, ∑ i, W i j = 1) (hrow : ∀ i, ∑ j, W i j = 1) (v : Fin n → ℝ) :
    vecNormSq v - vecNormSq (fun i => ∑ j, W i j * v j) =
      (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        W i j * W i k * (v j - v k) ^ 2 := by
  unfold vecNormSq
  have h1 : ∑ j : Fin n, (v j) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, W i j * (v j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol j, one_mul]
  rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hexp : ∑ j : Fin n, ∑ k : Fin n, W i j * W i k * (v j - v k) ^ 2 =
      2 * (∑ j : Fin n, W i j * (v j) ^ 2 - (∑ j : Fin n, W i j * v j) ^ 2) := by
    have hpt : ∀ j k : Fin n, W i j * W i k * (v j - v k) ^ 2 =
        W i j * (v j) ^ 2 * W i k + W i j * (W i k * (v k) ^ 2) -
          2 * (W i j * v j * (W i k * v k)) := fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hrow i, mul_one, one_mul]
    ring
  linarith

private lemma doubly_stoch_l2_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, ∑ i, W i j = 1) (hrow : ∀ i, ∑ j, W i j = 1)
    (v : Fin n → ℝ) :
    vecNormSq (fun i => ∑ j, W i j * v j) ≤ vecNormSq v := by
  have h := doubly_stoch_var_id hcol hrow v
  have hpos : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      W i j * W i k * (v j - v k) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (hnn i j) (hnn i k)) (sq_nonneg _))
  linarith

private lemma frobNorm_mul_le {n N : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, ∑ i, W i j = 1) (hrow : ∀ i, ∑ j, W i j = 1)
    (X : Fin n → Euc N) :
    frobNorm (fun i => ∑ j, W i j • X j) ≤ frobNorm X := by
  have hsq : frobNormSq (fun i => ∑ j, W i j • X j) ≤ frobNormSq X := by
    unfold frobNormSq
    have hlhs : ∀ Y : Fin n → Euc N, ∑ i : Fin n, ‖Y i‖ ^ 2 =
        ∑ d : Fin N, ∑ i : Fin n, (Y i d) ^ 2 := by
      intro Y
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact EuclideanSpace.norm_sq_eq (Y i) |>.trans
        (Finset.sum_congr rfl fun d _ => by simp [Real.norm_eq_abs, sq_abs])
    rw [hlhs, hlhs]
    refine Finset.sum_le_sum fun d _ => ?_
    have hcoord : ∀ i : Fin n, (∑ j : Fin n, W i j • X j) d = ∑ j : Fin n, W i j * X j d := by
      intro i; simp [Finset.sum_apply]
    simp_rw [hcoord]
    exact doubly_stoch_l2_le hnn hcol hrow (fun j => X j d)
  exact Real.sqrt_le_sqrt hsq

private lemma frobNorm_sub_mul_le_two {n N : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, ∑ i, W i j = 1) (hrow : ∀ i, ∑ j, W i j = 1)
    (X : Fin n → Euc N) :
    frobNorm (fun i => (∑ j, W i j • X j) - X i) ≤ 2 * frobNorm X := by
  have h1 := frobNorm_sub_le (fun i => ∑ j, W i j • X j) X
  have h2 := frobNorm_mul_le hnn hcol hrow X
  linarith

private lemma matDiffAvg_sub_avg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hrow : ∀ i, ∑ j, W i j = 1) (v : Fin n → ℝ) (i : Fin n) :
    matDiffAvg W (fun j => v j - (1 / (n : ℝ)) * ∑ k, v k) i = matDiffAvg W v i := by
  have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp only [matDiffAvg]
  have h1 : ∑ j : Fin n, W i j * (v j - (1 / (n : ℝ)) * ∑ k, v k) =
      (∑ j : Fin n, W i j * v j) - (1 / (n : ℝ)) * ∑ k, v k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow i, one_mul]
  have h2 : (1 / (n : ℝ)) * ∑ j : Fin n, (v j - (1 / (n : ℝ)) * ∑ k, v k) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp; ring
  rw [h1, h2, sub_zero]

private lemma matDiffAvg_mul_bdd {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hnn : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, ∑ i, W i j = 1)
    (hrow : ∀ i, ∑ j, W i j = 1) (v : Fin n → ℝ) :
    vecNorm (matDiffAvg W v) ≤ vecNorm v := by
  have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsq : vecNormSq (matDiffAvg W v) ≤ vecNormSq v := by
    set w : Fin n → ℝ := fun i => ∑ j, W i j * v j
    set vbar : ℝ := (1 / (n : ℝ)) * ∑ j, v j
    have hwsum : (1 / (n : ℝ)) * ∑ i, w i = vbar := by
      simp only [w, vbar]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hcol j, one_mul]
    have hpyth : vecNormSq (fun i => w i - vbar) = vecNormSq w - (n : ℝ) * vbar ^ 2 := by
      unfold vecNormSq
      have : ∀ i : Fin n, (w i - vbar) ^ 2 = (w i) ^ 2 - 2 * vbar * w i + vbar ^ 2 :=
        fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsw : ∑ i, w i = (n : ℝ) * vbar := by
        rw [← hwsum]; field_simp
      rw [hsw]; ring
    have hw := doubly_stoch_l2_le hnn hcol hrow v
    have hdef : matDiffAvg W v = fun i => w i - vbar := rfl
    rw [hdef, hpyth]
    nlinarith [sq_nonneg vbar]
  exact Real.sqrt_le_sqrt hsq

private lemma spectralNormDiff_bddAbove {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hnn : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, ∑ i, W i j = 1)
    (hrow : ∀ i, ∑ j, W i j = 1) :
    BddAbove {r : ℝ | ∃ v : Fin n → ℝ, vecNorm v = 1 ∧ r = vecNorm (matDiffAvg W v)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  calc vecNorm (matDiffAvg W v) ≤ vecNorm v := matDiffAvg_mul_bdd hn hnn hcol hrow v
    _ = 1 := hv

private lemma vecNorm_matDiffAvg_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hnn : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, ∑ i, W i j = 1)
    (hrow : ∀ i, ∑ j, W i j = 1) (v : Fin n → ℝ) :
    vecNorm (matDiffAvg W v) ≤ spectralNormDiff W * vecNorm v := by
  have hbdd := spectralNormDiff_bddAbove hn hnn hcol hrow
  by_cases hv : vecNorm v = 0
  · have hzero : ∀ j, v j = 0 := by
      intro j
      have hsq : vecNormSq v = 0 := by
        have := congr_arg (· ^ 2) hv; rw [vecNorm_sq, zero_pow (by norm_num)] at this; exact this
      have hle := Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
      have hj : (v j) ^ 2 = 0 := le_antisymm (hle.trans_eq hsq) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hj
    have hmz : matDiffAvg W v = 0 := by
      ext i; simp [matDiffAvg, hzero]
    rw [hmz, hv, mul_zero]; simp [vecNorm, vecNormSq]
  · have hvpos : 0 < vecNorm v := lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm hv)
    set u : Fin n → ℝ := fun j => v j / vecNorm v
    have hu_norm : vecNorm u = 1 := by
      unfold vecNorm vecNormSq u
      have : ∑ j : Fin n, (v j / vecNorm v) ^ 2 = vecNormSq v / (vecNorm v) ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]; rfl
      rw [this, vecNorm_sq, div_self (by
        intro h0; exact hv (by unfold vecNorm; rw [h0, Real.sqrt_zero]))]
      exact Real.sqrt_one
    have hscale : vecNorm (matDiffAvg W u) = vecNorm (matDiffAvg W v) / vecNorm v := by
      have hm : ∀ i, matDiffAvg W u i = matDiffAvg W v i / vecNorm v := by
        intro i; simp only [matDiffAvg, u]
        have h1 : ∑ j, W i j * (v j / vecNorm v) = (∑ j, W i j * v j) / vecNorm v := by
          simp_rw [mul_div_assoc', ← Finset.sum_div]
        have h2 : (1 / (n : ℝ)) * ∑ j, v j / vecNorm v =
            ((1 / (n : ℝ)) * ∑ j, v j) / vecNorm v := by
          rw [← Finset.sum_div]; ring
        rw [h1, h2, sub_div]
      unfold vecNorm vecNormSq
      simp_rw [hm, div_pow, ← Finset.sum_div]
      rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hvpos.le]
      rfl
    have hle : vecNorm (matDiffAvg W u) ≤ spectralNormDiff W :=
      le_csSup hbdd ⟨u, hu_norm, rfl⟩
    rw [hscale, div_le_iff₀ hvpos] at hle
    exact hle

private lemma spectralNormDiff_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hnn : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, ∑ i, W i j = 1)
    (hrow : ∀ i, ∑ j, W i j = 1) : 0 ≤ spectralNormDiff W := by
  let e : Fin n → ℝ := fun i => if i = ⟨0, hn⟩ then 1 else 0
  have he : vecNorm e = 1 := by
    unfold vecNorm vecNormSq e
    simp
  have hle : vecNorm (matDiffAvg W e) ≤ spectralNormDiff W :=
    le_csSup (spectralNormDiff_bddAbove hn hnn hcol hrow) ⟨e, he, rfl⟩
  exact (vecNorm_nonneg _).trans hle

private lemma frobNorm_consensus_contract {n N : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hnn : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, ∑ i, W i j = 1)
    (hrow : ∀ i, ∑ j, W i j = 1) (X : Fin n → Euc N) :
    frobNorm (fun i => (∑ j, W i j • X j) - avgVec X) ≤
      spectralNormDiff W * frobNorm (fun i => X i - avgVec X) := by
  have hσnn := spectralNormDiff_nonneg hn hnn hcol hrow
  have hsq : frobNormSq (fun i => (∑ j, W i j • X j) - avgVec X) ≤
      (spectralNormDiff W) ^ 2 * frobNormSq (fun i => X i - avgVec X) := by
    have hlhs : ∀ Y : Fin n → Euc N, frobNormSq Y =
        ∑ d : Fin N, vecNormSq (fun i => Y i d) := by
      intro Y
      unfold frobNormSq vecNormSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (EuclideanSpace.norm_sq_eq (Y i)).trans
        (Finset.sum_congr rfl fun d _ => by simp [Real.norm_eq_abs, sq_abs])
    rw [hlhs, hlhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    have hcoord : ∀ i : Fin n, ((∑ j, W i j • X j) - avgVec X) d =
        matDiffAvg W (fun j => X j d - avgVec X d) i := by
      intro i
      have hcoord_avg : (avgVec X).ofLp d = (1 / (n : ℝ)) * ∑ j : Fin n, (X j).ofLp d := by
        simp [avgVec, Finset.sum_apply]
      rw [hcoord_avg, matDiffAvg_sub_avg hn hrow (fun j => (X j).ofLp d) i]
      simp [matDiffAvg, avgVec, Finset.sum_apply]
    have hvn : vecNorm (matDiffAvg W (fun j => X j d - avgVec X d)) ≤
        spectralNormDiff W * vecNorm (fun j => X j d - avgVec X d) :=
      vecNorm_matDiffAvg_le hn hnn hcol hrow _
    have hcsq : (vecNorm (matDiffAvg W (fun j => X j d - avgVec X d))) ^ 2 ≤
        (spectralNormDiff W * vecNorm (fun j => X j d - avgVec X d)) ^ 2 :=
      pow_le_pow_left₀ (vecNorm_nonneg _) hvn 2
    rw [vecNorm_sq, mul_pow, vecNorm_sq] at hcsq
    have hfun : (fun i => ((∑ j, W i j • X j) - avgVec X) d) =
        matDiffAvg W (fun j => X j d - avgVec X d) := funext hcoord
    rw [hfun]
    simpa [Pi.sub_apply] using hcsq
  calc frobNorm (fun i => (∑ j, W i j • X j) - avgVec X)
      = Real.sqrt (frobNormSq (fun i => (∑ j, W i j • X j) - avgVec X)) := rfl
    _ ≤ Real.sqrt ((spectralNormDiff W) ^ 2 * frobNormSq (fun i => X i - avgVec X)) :=
        Real.sqrt_le_sqrt hsq
    _ = spectralNormDiff W * frobNorm (fun i => X i - avgVec X) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσnn]; rfl

private lemma spectralNormDiff_lt_one {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hconn : G.Connected) (hW : IsConsensusMatrix G W) :
    spectralNormDiff W < 1 := by
  have hnn := consensus_nonneg hW
  have hcol := hW.2.1
  have hrow := hW.2.2
  have hlt_pt : ∀ v : Fin n → ℝ, vecNorm v = 1 → vecNorm (matDiffAvg W v) < 1 := by
    intro v hv
    have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    set vbar : ℝ := (1 / (n : ℝ)) * ∑ j, v j
    set u : Fin n → ℝ := fun j => v j - vbar
    have husum : ∑ j, u j = 0 := by
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, vbar]
      field_simp; ring
    have hu_le : vecNormSq u ≤ 1 := by
      have hpyth : vecNormSq u = vecNormSq v - (n : ℝ) * vbar ^ 2 := by
        unfold vecNormSq u
        have : ∀ j : Fin n, (v j - vbar) ^ 2 = (v j) ^ 2 - 2 * vbar * v j + vbar ^ 2 :=
          fun _ => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : ∑ j, v j = (n : ℝ) * vbar := by simp only [vbar]; field_simp
        rw [this]; ring
      have hvsq : vecNormSq v = 1 := by
        have := congr_arg (· ^ 2) hv; rw [vecNorm_sq, one_pow] at this; exact this
      nlinarith [sq_nonneg vbar]
    have hmeq : matDiffAvg W v = fun i => ∑ j, W i j * u j := by
      ext i
      have h1 := matDiffAvg_sub_avg hn hrow v i
      have h1 := matDiffAvg_sub_avg hn hrow v i
      rw [← h1]
      dsimp only [matDiffAvg, u, vbar]
      rw [show (1 / (n : ℝ)) * ∑ j : Fin n, (v j - 1 / (n : ℝ) * ∑ k : Fin n, v k) = 0 by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp; ring]
      ring
    have hvar := doubly_stoch_var_id hcol hrow u
    rw [hmeq]
    by_cases huz : vecNormSq u = 0
    · have hle := doubly_stoch_l2_le hnn hcol hrow u
      have h0 : vecNormSq (fun i => ∑ j, W i j * u j) = 0 :=
        le_antisymm (hle.trans_eq huz) (vecNormSq_nonneg _)
      simp [vecNorm, h0]
    · have hupos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm huz)
      have hstrict : 0 < ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          W i j * W i k * (u j - u k) ^ 2 := by
        by_contra hnot
        push_neg at hnot
        have hzero : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            W i j * W i k * (u j - u k) ^ 2 = 0 :=
          le_antisymm hnot (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            Finset.sum_nonneg fun k _ =>
              mul_nonneg (mul_nonneg (hnn i j) (hnn i k)) (sq_nonneg _))
        have hall0 : ∀ i j k : Fin n, W i j * W i k * (u j - u k) ^ 2 = 0 := by
          intro i j k
          have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
            Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
              mul_nonneg (mul_nonneg (hnn a b) (hnn a c)) (sq_nonneg _))).mp hzero i (Finset.mem_univ _)
          have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
            Finset.sum_nonneg fun c _ =>
              mul_nonneg (mul_nonneg (hnn i b) (hnn i c)) (sq_nonneg _))).mp hi j (Finset.mem_univ _)
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
            mul_nonneg (mul_nonneg (hnn i j) (hnn i c)) (sq_nonneg _))).mp hj k (Finset.mem_univ _)
        have hadj_eq : ∀ i j : Fin n, G.Adj i j → u i = u j := by
          intro i j hij
          have h1 := hall0 i i j
          have hwi : 0 < W i i := (hW.1 i i).2.1 rfl
          have hwj : 0 < W i j := (hW.1 i j).1 hij
          have hsq0 : (u i - u j) ^ 2 = 0 := by
            rcases mul_eq_zero.mp h1 with h | h
            · exfalso; exact (mul_pos hwi hwj).ne' h
            · exact h
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        have hconst : ∀ i j : Fin n, u i = u j := by
          intro i j
          obtain ⟨p⟩ := hconn.preconnected i j
          induction p with
          | nil => rfl
          | cons hab _ ih => exact (hadj_eq _ _ hab).trans ih
        have hu0 : ∀ i : Fin n, u i = 0 := by
          intro i
          have hsum_eq : ∑ j : Fin n, u j = (n : ℝ) * u i := by
            calc ∑ j : Fin n, u j = ∑ _j : Fin n, u i :=
                  Finset.sum_congr rfl fun j _ => hconst j i
              _ = (n : ℝ) * u i := by simp [Finset.sum_const, nsmul_eq_mul]
          rw [husum] at hsum_eq
          exact (mul_eq_zero.mp hsum_eq.symm).resolve_left hpos
        have : vecNormSq u = 0 := by simp [vecNormSq, hu0]
        linarith
      have hsq_lt : vecNormSq (fun i => ∑ j, W i j * u j) < 1 := by linarith
      calc vecNorm (fun i => ∑ j, W i j * u j)
          = Real.sqrt (vecNormSq (fun i => ∑ j, W i j * u j)) := rfl
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (vecNormSq_nonneg _) hsq_lt
        _ = 1 := Real.sqrt_one
  -- Compactness of the unit sphere gives attainment of sSup
  set S : Set (Fin n → ℝ) := {v | vecNorm v = 1}
  have hS_ne : S.Nonempty := ⟨fun i => if i = ⟨0, hn⟩ then 1 else 0, by simp [S, vecNorm, vecNormSq]⟩
  have hS_comp : IsCompact S := by
    have hcont : Continuous (fun v : Fin n → ℝ => vecNorm v) := by
      unfold vecNorm vecNormSq
      fun_prop
    have hclosed : IsClosed S := isClosed_eq hcont continuous_const
    have hbdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have hsq : (v i) ^ 2 ≤ 1 := by
        have h1 : vecNormSq v = 1 := by
          have := congr_arg (· ^ 2) hv; rw [vecNorm_sq, one_pow] at this; exact this
        exact (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)).trans_eq h1
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (v i), abs_nonneg (v i)]
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hcont_f : Continuous (fun v : Fin n → ℝ => vecNorm (matDiffAvg W v)) := by
    unfold vecNorm vecNormSq matDiffAvg
    fun_prop
  obtain ⟨vMax, hvMax_mem, hvMax_ge⟩ := hS_comp.exists_isMaxOn hS_ne hcont_f.continuousOn
  have hsup_le : spectralNormDiff W ≤ vecNorm (matDiffAvg W vMax) := by
    refine csSup_le ⟨vecNorm (matDiffAvg W vMax), vMax, hvMax_mem, rfl⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    exact hvMax_ge hv
  exact hsup_le.trans_lt (hlt_pt vMax hvMax_mem)

-- Lazy Metropolis properties and self-contained O(1/n^2) spectral gap (stronger than 1/(71 n^2))
private lemma lazyMetropolis_symm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    lazyMetropolis G i j = lazyMetropolis G j i := by
  classical
  simp only [lazyMetropolis, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases hadj : G.Adj i j
    · have hadj' : G.Adj j i := hadj.symm
      simp [hadj, hadj', max_comm]
    · have hadj' : ¬ G.Adj j i := fun h => hadj h.symm
      simp [hadj, hadj']

private lemma lazyMetropolis_diag_ge_half {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    (1 / 2 : ℝ) ≤ lazyMetropolis G i i := by
  classical
  simp only [lazyMetropolis, Matrix.of_apply, ↓reduceIte]
  set N_i := Finset.univ.filter (G.Adj i)
  set d_i := N_i.card
  by_cases hd : d_i = 0
  · have : N_i = ∅ := Finset.card_eq_zero.mp hd
    simp [this]; norm_num
  · have hdpos : (0 : ℝ) < (d_i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hsum_le : ∑ q ∈ N_i, (1 : ℝ) / (2 * (max d_i (Finset.univ.filter (G.Adj q)).card : ℝ)) ≤
        ∑ _q ∈ N_i, (1 : ℝ) / (2 * (d_i : ℝ)) := by
      refine Finset.sum_le_sum fun q _ => ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      gcongr
      exact_mod_cast le_max_left d_i _
    have hval : ∑ _q ∈ N_i, (1 : ℝ) / (2 * (d_i : ℝ)) = 1 / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (d_i : ℝ) * (1 / (2 * (d_i : ℝ))) = 1 / 2
      field_simp
    linarith

private lemma lazyMetropolis_isConsensus {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsConsensusMatrix G (lazyMetropolis G) := by
  classical
  have hrow : ∀ i : Fin n, ∑ j : Fin n, lazyMetropolis G i j = 1 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [lazyMetropolis, Matrix.of_apply, ↓reduceIte]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        (if i = j then 1 - ∑ q ∈ Finset.univ.filter (G.Adj i),
            (1 : ℝ) / (2 * (max (Finset.univ.filter (G.Adj i)).card
              (Finset.univ.filter (G.Adj q)).card : ℝ))
         else if G.Adj i j then
            (1 : ℝ) / (2 * (max (Finset.univ.filter (G.Adj i)).card
              (Finset.univ.filter (G.Adj j)).card : ℝ))
         else 0) =
        ∑ q ∈ Finset.univ.filter (G.Adj i),
          (1 : ℝ) / (2 * (max (Finset.univ.filter (G.Adj i)).card
            (Finset.univ.filter (G.Adj q)).card : ℝ)) := by
      have heq1 : ∑ j ∈ Finset.univ.erase i,
          (if i = j then 1 - ∑ q ∈ Finset.univ.filter (G.Adj i),
              (1 : ℝ) / (2 * (max (Finset.univ.filter (G.Adj i)).card
                (Finset.univ.filter (G.Adj q)).card : ℝ))
           else if G.Adj i j then
              (1 : ℝ) / (2 * (max (Finset.univ.filter (G.Adj i)).card
                (Finset.univ.filter (G.Adj j)).card : ℝ))
           else 0) =
          ∑ j ∈ Finset.univ.erase i,
            (if G.Adj i j then
              (1 : ℝ) / (2 * (max (Finset.univ.filter (G.Adj i)).card
                (Finset.univ.filter (G.Adj j)).card : ℝ))
             else 0) :=
        Finset.sum_congr rfl fun j hj => by
          rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      rw [heq1, ← Finset.sum_filter]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
    rw [hrest]; ring
  refine ⟨?_, ?_, hrow⟩
  · intro i j
    refine ⟨?_, ?_, ?_⟩
    · intro hij
      have hne : i ≠ j := G.ne_of_adj hij
      simp only [lazyMetropolis, Matrix.of_apply, hne, ↓reduceIte, hij]
      have hdi : 0 < (Finset.univ.filter (G.Adj i)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      have hm : (0 : ℝ) < (max (Finset.univ.filter (G.Adj i)).card
          (Finset.univ.filter (G.Adj j)).card : ℝ) := by
        exact_mod_cast lt_of_lt_of_le hdi (le_max_left _ _)
      positivity
    · intro hij; subst hij
      linarith [lazyMetropolis_diag_ge_half G i]
    · rintro ⟨hnadj, hne⟩
      simp [lazyMetropolis, Matrix.of_apply, hne, hnadj]
  · intro j
    calc ∑ i : Fin n, lazyMetropolis G i j
        = ∑ i : Fin n, lazyMetropolis G j i :=
          Finset.sum_congr rfl fun i _ => lazyMetropolis_symm G i j
      _ = 1 := hrow j

private lemma sg_dist_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h1 : G.Reachable u v) (h2 : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
  calc G.dist u w ≤ (p.append q).length := G.dist_le (p.append q)
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = G.dist u v + G.dist v w := by rw [hp, hq]

private lemma sg_walk_slice {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : ∀ i : ℕ,
    (∃ q : G.Walk a (p.getVert i), q.length ≤ i) ∧
    (∃ r : G.Walk (p.getVert i) b, r.length = p.length - i) ∧
    (∀ j : ℕ, i ≤ j → ∃ s : G.Walk (p.getVert i) (p.getVert j), s.length ≤ j - i) := by
  induction p with
  | nil =>
    intro i
    exact ⟨⟨.nil, Nat.zero_le _⟩, ⟨.nil, by simp⟩, fun _ _ => ⟨.nil, Nat.zero_le _⟩⟩
  | @cons u v w huv q ih =>
    intro i
    cases i with
    | zero =>
      refine ⟨⟨.nil, le_rfl⟩, ⟨.cons huv q, rfl⟩, fun j _ => ?_⟩
      cases j with
      | zero => exact ⟨.nil, le_rfl⟩
      | succ j =>
        obtain ⟨⟨qj, hqj⟩, _, _⟩ := ih j
        exact ⟨.cons huv qj, Nat.succ_le_succ hqj⟩
    | succ i =>
      obtain ⟨⟨q1, hq1⟩, ⟨r1, hr1⟩, hs1⟩ := ih i
      refine ⟨⟨.cons huv q1, Nat.succ_le_succ hq1⟩, ⟨r1, by simpa using hr1⟩, fun j hij => ?_⟩
      cases j with
      | zero => omega
      | succ j =>
        obtain ⟨s1, hs1'⟩ := hs1 j (Nat.le_of_succ_le_succ hij)
        exact ⟨s1, by simpa using hs1'⟩

private lemma lazyMetropolis_spectral_gap {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) :
    spectralNormDiff (lazyMetropolis G) < 1 - 1 / (71 * (n : ℝ) ^ 2) := by
  classical
  set W := lazyMetropolis G
  have hW : IsConsensusMatrix G W := lazyMetropolis_isConsensus G
  have hnn := consensus_nonneg hW
  have hcol := hW.2.1
  have hrow := hW.2.2
  have hsym : ∀ i j, W i j = W j i := lazyMetropolis_symm G
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  -- For n = 1, σ = 0 < 70/71
  by_cases h1 : n = 1
  · subst h1
    have h0 : spectralNormDiff W ≤ 0 := by
      refine csSup_le ⟨0, fun _ => 1, by simp [vecNorm, vecNormSq], by
        have hm : matDiffAvg W (fun _ => 1) = 0 := by
          ext i; have := hrow i; rw [Fin.sum_univ_one] at this
          simp [matDiffAvg, Fin.sum_univ_one, this]
        simp [hm, vecNorm, vecNormSq]⟩ ?_
      rintro r ⟨v, _, rfl⟩
      have hm : matDiffAvg W v = 0 := by
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have := hrow 0; rw [Fin.sum_univ_one] at this
        simp [matDiffAvg, Fin.sum_univ_one, this]
      simp [hm, vecNorm, vecNormSq]
    norm_num at *
    linarith
  -- For n ≥ 2, prove Rayleigh quotient xᵀ(I - W)x ≥ 1/(12 n²) and xᵀWx ≥ 0 for x ⊥ 1
  have hn2 : 2 ≤ n := by omega
  set c : ℝ := 1 - 1 / (12 * (n : ℝ) ^ 2)
  have hc_lt : c < 1 - 1 / (71 * (n : ℝ) ^ 2) := by
    have : 1 / (71 * (n : ℝ) ^ 2) < 1 / (12 * (n : ℝ) ^ 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    linarith
  have hc_nonneg : 0 ≤ c := by
    have : 1 / (12 * (n : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  -- Step 1: ‖(W - (1/n)11ᵀ) v‖ ≤ c * ‖v‖ for all v (using PSD of W and spectral gap 1/(12n²))
  have hbound : ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
      (1 / (12 * (n : ℝ) ^ 2)) * vecNormSq x ≤
        ∑ i, x i * (x i - ∑ j, W i j * x j) := by
    intro x hxsum
    by_cases hxz : vecNormSq x = 0
    · simp only [hxz, mul_zero]
      have hx0 : ∀ i, x i = 0 := fun i =>
        sq_eq_zero_iff.mp (le_antisymm
          ((Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans_eq hxz)
          (sq_nonneg _))
      simp [hx0]
    · have hxpos : 0 < vecNormSq x := lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm hxz)
      -- Pick a maximizing x and b minimizing x
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image Finset.univ x hne
      obtain ⟨b, _, hb_min⟩ := Finset.exists_min_image Finset.univ x hne
      have ha_nn : 0 ≤ x a := by
        by_contra hlt; push_neg at hlt
        have : ∑ i : Fin n, x i < 0 :=
          Finset.sum_neg (fun i _ => lt_of_le_of_lt (ha_max i (Finset.mem_univ _)) hlt) hne
        linarith
      have hb_np : x b ≤ 0 := by
        by_contra hgt; push_neg at hgt
        have : 0 < ∑ i : Fin n, x i :=
          Finset.sum_pos (fun i _ => lt_of_lt_of_le hgt (hb_min i (Finset.mem_univ _))) hne
        linarith
      have hmax_sq : ∃ m : Fin n, vecNormSq x / (n : ℝ) ≤ (x m) ^ 2 := by
        obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i => (x i) ^ 2) hne
        refine ⟨m, ?_⟩
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
        calc vecNormSq x = ∑ i : Fin n, (x i) ^ 2 := rfl
          _ ≤ ∑ _i : Fin n, (x m) ^ 2 := Finset.sum_le_sum fun i _ => hm i (Finset.mem_univ _)
          _ = (x m) ^ 2 * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      obtain ⟨m, hm⟩ := hmax_sq
      have hspread_ge : |x m| ≤ x a - x b := by
        by_cases hxm : 0 ≤ x m
        · rw [abs_of_nonneg hxm]
          linarith [ha_max m (Finset.mem_univ _)]
        · push_neg at hxm
          rw [abs_of_neg hxm]
          linarith [hb_min m (Finset.mem_univ _)]
      have hspread_sq : vecNormSq x / (n : ℝ) ≤ (x a - x b) ^ 2 := by
        calc vecNormSq x / (n : ℝ) ≤ (x m) ^ 2 := hm
          _ = |x m| ^ 2 := (sq_abs _).symm
          _ ≤ (x a - x b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hspread_ge 2
      -- Shortest path from a to b using G.dist
      have hreach : G.Reachable a b := hconn.preconnected a b
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      set L := p.length
      -- Vertices v_k = p.getVert k for k ≤ L satisfy G.dist (v_i) (v_j) = |i - j|
      have hdist_sub : ∀ i j : ℕ, i ≤ j → j ≤ L → G.dist (p.getVert i) (p.getVert j) = j - i := by
        intro i j hij hjL
        obtain ⟨⟨pi, hpi⟩, _, hsi⟩ := sg_walk_slice p i
        obtain ⟨pij, hpij⟩ := hsi j hij
        obtain ⟨_, ⟨pj, hpj⟩, _⟩ := sg_walk_slice p j
        have hle1 : G.dist (p.getVert i) (p.getVert j) ≤ j - i := (G.dist_le pij).trans hpij
        have htri1 : G.dist a (p.getVert i) ≤ i := (G.dist_le pi).trans hpi
        have htri2 : G.dist (p.getVert j) b ≤ L - j := (G.dist_le pj).trans hpj.le
        have htot := (sg_dist_triangle ⟨pi⟩ ⟨pij.append pj⟩).trans
          (Nat.add_le_add_left (sg_dist_triangle ⟨pij⟩ ⟨pj⟩) _)
        rw [← hp] at htot
        omega
      -- Each vertex w ∈ V is adjacent to at most 3 vertices on the shortest path
      have hdeg_sum : ∑ k ∈ Finset.range (L + 1),
          (Finset.univ.filter (G.Adj (p.getVert k))).card ≤ 3 * n := by
        have hswap : ∑ k ∈ Finset.range (L + 1),
            (Finset.univ.filter (G.Adj (p.getVert k))).card =
            ∑ w : Fin n, ((Finset.range (L + 1)).filter (fun k => G.Adj w (p.getVert k))).card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun k _ => ?_
          by_cases h : G.Adj (p.getVert k) w
          · simp [h, h.symm]
          · simp [h, show ¬ G.Adj w (p.getVert k) from fun h' => h h'.symm]
        rw [hswap]
        calc ∑ w : Fin n, ((Finset.range (L + 1)).filter (fun k => G.Adj w (p.getVert k))).card
            ≤ ∑ _w : Fin n, 3 := by
              refine Finset.sum_le_sum fun w _ => ?_
              set S_w := (Finset.range (L + 1)).filter (fun k => G.Adj w (p.getVert k))
              by_cases hne_w : S_w.Nonempty
              · set k0 := S_w.min' hne_w
                have hk0_mem : k0 ∈ S_w := Finset.min'_mem S_w hne_w
                have hsub : S_w ⊆ Finset.Ico k0 (k0 + 3) := by
                  intro k hk
                  have hk_ge : k0 ≤ k := Finset.min'_le S_w k hk
                  have h0_lt : k0 ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk0_mem).1)
                  have hk_lt : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
                  have ha0 : G.Adj (p.getVert k0) w := (Finset.mem_filter.mp hk0_mem).2.symm
                  have hak : G.Adj w (p.getVert k) := (Finset.mem_filter.mp hk).2
                  have hdist2 : G.dist (p.getVert k0) (p.getVert k) ≤ 2 := by
                    have := sg_dist_triangle ha0.reachable hak.reachable
                    have d1 : G.dist (p.getVert k0) w ≤ 1 := G.dist_le (SimpleGraph.Walk.cons ha0 .nil)
                    have d2 : G.dist w (p.getVert k) ≤ 1 := G.dist_le (SimpleGraph.Walk.cons hak .nil)
                    omega
                  rw [hdist_sub k0 k hk_ge hk_lt] at hdist2
                  exact Finset.mem_Ico.mpr ⟨hk_ge, by omega⟩
                calc S_w.card ≤ (Finset.Ico k0 (k0 + 3)).card := Finset.card_le_card hsub
                  _ = 3 := by simp
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne_w]; simp
          _ = 3 * n := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      -- Resistance sum along the path: ∑_{k<L} 1/w_k ≤ 12 n
      set deg : Fin n → ℕ := fun u => (Finset.univ.filter (G.Adj u)).card
      set wEdge : ℕ → ℝ := fun k => W (p.getVert k) (p.getVert (k + 1))
      have hadj_step : ∀ k ∈ Finset.range L, G.Adj (p.getVert k) (p.getVert (k + 1)) :=
        fun k hk => p.adj_getVert_succ (Finset.mem_range.mp hk)
      have hwEdge_pos : ∀ k ∈ Finset.range L, 0 < wEdge k :=
        fun k hk => (hW.1 _ _).1 (hadj_step k hk)
      have hres_sum : ∑ k ∈ Finset.range L, (1 : ℝ) / wEdge k ≤ 12 * (n : ℝ) := by
        have hterm : ∀ k ∈ Finset.range L,
            (1 : ℝ) / wEdge k ≤ 2 * ((deg (p.getVert k) : ℝ) + (deg (p.getVert (k + 1)) : ℝ)) := by
          intro k hk
          have hadj := hadj_step k hk
          have hne_k := G.ne_of_adj hadj
          have hwval : wEdge k =
              (1 : ℝ) / (2 * (max (deg (p.getVert k)) (deg (p.getVert (k + 1))) : ℝ)) := by
            simp [wEdge, W, lazyMetropolis, hne_k, hadj, deg]
          rw [hwval, one_div_one_div]
          have hmax : (max (deg (p.getVert k)) (deg (p.getVert (k + 1))) : ℝ) ≤
              (deg (p.getVert k) : ℝ) + (deg (p.getVert (k + 1)) : ℝ) := by
            exact_mod_cast (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
          linarith
        calc ∑ k ∈ Finset.range L, (1 : ℝ) / wEdge k
            ≤ ∑ k ∈ Finset.range L,
                2 * ((deg (p.getVert k) : ℝ) + (deg (p.getVert (k + 1)) : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = 2 * ((∑ k ∈ Finset.range L, (deg (p.getVert k) : ℝ)) +
                (∑ k ∈ Finset.range L, (deg (p.getVert (k + 1)) : ℝ))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ 2 * ((∑ k ∈ Finset.range (L + 1), (deg (p.getVert k) : ℝ)) +
                (∑ k ∈ Finset.range (L + 1), (deg (p.getVert k) : ℝ))) := by
              have h1 : ∑ k ∈ Finset.range L, (deg (p.getVert k) : ℝ) ≤
                  ∑ k ∈ Finset.range (L + 1), (deg (p.getVert k) : ℝ) := by
                rw [Finset.sum_range_succ]; linarith [Nat.cast_nonneg (α := ℝ) (deg (p.getVert L))]
              have h2 : ∑ k ∈ Finset.range L, (deg (p.getVert (k + 1)) : ℝ) ≤
                  ∑ k ∈ Finset.range (L + 1), (deg (p.getVert k) : ℝ) := by
                rw [Finset.sum_range_succ']; linarith [Nat.cast_nonneg (α := ℝ) (deg (p.getVert 0))]
              linarith
          _ = 4 * ∑ k ∈ Finset.range (L + 1), (deg (p.getVert k) : ℝ) := by ring
          _ ≤ 4 * (3 * (n : ℝ)) := by
              gcongr; exact_mod_cast hdeg_sum
          _ = 12 * (n : ℝ) := by ring
      -- Dirichlet form lower bound along the distinct edges of the shortest path
      have hdir_eq : ∑ i : Fin n, x i * (x i - ∑ j, W i j * x j) =
          (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2 := by
        have h1 : ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2 =
            ∑ i : Fin n, (x i) ^ 2 - 2 * ∑ i : Fin n, ∑ j : Fin n, W i j * x i * x j +
              ∑ j : Fin n, (x j) ^ 2 := by
          have hpt : ∀ i j : Fin n, W i j * (x i - x j) ^ 2 =
              W i j * (x i) ^ 2 - 2 * (W i j * x i * x j) + W i j * (x j) ^ 2 :=
            fun _ _ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have ha1 : ∑ i : Fin n, ∑ j : Fin n, W i j * (x i) ^ 2 = ∑ i : Fin n, (x i) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hrow i, one_mul]
          have ha2 : ∑ i : Fin n, ∑ j : Fin n, W i j * (x j) ^ 2 = ∑ j : Fin n, (x j) ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hcol j, one_mul]
          rw [ha1, ha2]
        rw [h1]
        have hlhs : ∑ i : Fin n, x i * (x i - ∑ j, W i j * x j) =
            ∑ i : Fin n, (x i) ^ 2 - ∑ i : Fin n, ∑ j : Fin n, W i j * x i * x j := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => by ring
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hvert_inj : ∀ i j : ℕ, i ≤ L → j ≤ L → p.getVert i = p.getVert j → i = j := by
        intro i j hi hj heq
        rcases le_total i j with hij | hji
        · have := hdist_sub i j hij hj; rw [heq, SimpleGraph.dist_self] at this; omega
        · have := hdist_sub j i hji hi; rw [heq, SimpleGraph.dist_self] at this; omega
      have hdir_ge_path : ∑ k ∈ Finset.range L,
            wEdge k * (x (p.getVert k) - x (p.getVert (k + 1))) ^ 2 ≤
          ∑ i : Fin n, x i * (x i - ∑ j, W i j * x j) := by
        rw [hdir_eq]
        set gPair : Fin n × Fin n → ℝ := fun q => W q.1 q.2 * (x q.1 - x q.2) ^ 2
        set fwd : Finset (Fin n × Fin n) :=
          (Finset.range L).image (fun k => (p.getVert k, p.getVert (k + 1)))
        set bwd : Finset (Fin n × Fin n) :=
          (Finset.range L).image (fun k => (p.getVert (k + 1), p.getVert k))
        have hdisj : Disjoint fwd bwd := by
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          obtain ⟨k1, hk1, hk1eq⟩ := Finset.mem_image.mp hq1
          obtain ⟨k2, hk2, hk2eq⟩ := Finset.mem_image.mp hq2
          have h1L : k1 < L := Finset.mem_range.mp hk1
          have h2L : k2 < L := Finset.mem_range.mp hk2
          have heq1 : p.getVert k1 = p.getVert (k2 + 1) := congr_arg Prod.fst (hk1eq.trans hk2eq.symm)
          have heq2 : p.getVert (k1 + 1) = p.getVert k2 := congr_arg Prod.snd (hk1eq.trans hk2eq.symm)
          have := hvert_inj k1 (k2 + 1) (by omega) (by omega) heq1
          have := hvert_inj (k1 + 1) k2 (by omega) (by omega) heq2
          omega
        have hinj_f : Set.InjOn (fun k : ℕ => (p.getVert k, p.getVert (k + 1)))
            ↑(Finset.range L) := by
          intro k1 hk1 k2 hk2 heq
          exact hvert_inj k1 k2 (Nat.le_of_lt (Finset.mem_range.mp hk1))
            (Nat.le_of_lt (Finset.mem_range.mp hk2)) (congr_arg Prod.fst heq)
        have hinj_b : Set.InjOn (fun k : ℕ => (p.getVert (k + 1), p.getVert k))
            ↑(Finset.range L) := by
          intro k1 hk1 k2 hk2 heq
          exact hvert_inj k1 k2 (Nat.le_of_lt (Finset.mem_range.mp hk1))
            (Nat.le_of_lt (Finset.mem_range.mp hk2)) (congr_arg Prod.snd heq)
        have hsum_f : ∑ q ∈ fwd, gPair q =
            ∑ k ∈ Finset.range L, wEdge k * (x (p.getVert k) - x (p.getVert (k + 1))) ^ 2 :=
          Finset.sum_image hinj_f
        have hsum_b : ∑ q ∈ bwd, gPair q =
            ∑ k ∈ Finset.range L, wEdge k * (x (p.getVert k) - x (p.getVert (k + 1))) ^ 2 := by
          rw [Finset.sum_image hinj_b]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [gPair, wEdge, hsym (p.getVert (k + 1)) (p.getVert k)]
          ring
        have hsum_tot : ∑ q ∈ fwd ∪ bwd, gPair q ≤ ∑ i : Fin n, ∑ j : Fin n, gPair (i, j) := by
          rw [← Fintype.sum_prod_type']
          exact Finset.sum_le_univ_sum_of_nonneg fun q => mul_nonneg (hnn q.1 q.2) (sq_nonneg _)
        rw [Finset.sum_union hdisj, hsum_f, hsum_b] at hsum_tot
        linarith
      -- Cauchy-Schwarz along the path
      have htel : x a - x b = ∑ k ∈ Finset.range L, (x (p.getVert k) - x (p.getVert (k + 1))) := by
        have h1 := Finset.sum_range_sub (fun k => x (p.getVert k)) L
        have ha0 : p.getVert 0 = a := SimpleGraph.Walk.getVert_zero p
        have hbL : p.getVert L = b := SimpleGraph.Walk.getVert_length p
        rw [ha0, hbL] at h1
        have h2 : ∑ k ∈ Finset.range L, (x (p.getVert k) - x (p.getVert (k + 1))) =
            -(∑ k ∈ Finset.range L, (x (p.getVert (k + 1)) - x (p.getVert k))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        linarith
      have hcs : (x a - x b) ^ 2 ≤
          (∑ k ∈ Finset.range L, (1 : ℝ) / wEdge k) *
          (∑ k ∈ Finset.range L, wEdge k * (x (p.getVert k) - x (p.getVert (k + 1))) ^ 2) := by
        rw [htel]
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L)
          (fun k => 1 / Real.sqrt (wEdge k))
          (fun k => Real.sqrt (wEdge k) * (x (p.getVert k) - x (p.getVert (k + 1))))
        have hl : ∑ k ∈ Finset.range L, (1 / Real.sqrt (wEdge k)) *
            (Real.sqrt (wEdge k) * (x (p.getVert k) - x (p.getVert (k + 1)))) =
            ∑ k ∈ Finset.range L, (x (p.getVert k) - x (p.getVert (k + 1))) :=
          Finset.sum_congr rfl fun k hk => by
            have hsne : Real.sqrt (wEdge k) ≠ 0 := (Real.sqrt_pos.mpr (hwEdge_pos k hk)).ne'
            field_simp
        have hr1 : ∑ k ∈ Finset.range L, (1 / Real.sqrt (wEdge k)) ^ 2 =
            ∑ k ∈ Finset.range L, (1 : ℝ) / wEdge k :=
          Finset.sum_congr rfl fun k hk => by
            rw [div_pow, one_pow, Real.sq_sqrt (hwEdge_pos k hk).le]
        have hr2 : ∑ k ∈ Finset.range L,
            (Real.sqrt (wEdge k) * (x (p.getVert k) - x (p.getVert (k + 1)))) ^ 2 =
            ∑ k ∈ Finset.range L, wEdge k * (x (p.getVert k) - x (p.getVert (k + 1))) ^ 2 :=
          Finset.sum_congr rfl fun k hk => by
            rw [mul_pow, Real.sq_sqrt (hwEdge_pos k hk).le]
        rw [hl, hr1, hr2] at h
        exact h
      have hcomb : vecNormSq x / (n : ℝ) ≤
          (12 * (n : ℝ)) * ∑ i : Fin n, x i * (x i - ∑ j, W i j * x j) := by
        calc vecNormSq x / (n : ℝ) ≤ (x a - x b) ^ 2 := hspread_sq
          _ ≤ (∑ k ∈ Finset.range L, (1 : ℝ) / wEdge k) *
              (∑ k ∈ Finset.range L, wEdge k * (x (p.getVert k) - x (p.getVert (k + 1))) ^ 2) := hcs
          _ ≤ (12 * (n : ℝ)) * ∑ i : Fin n, x i * (x i - ∑ j, W i j * x j) :=
              mul_le_mul hres_sum hdir_ge_path
                (Finset.sum_nonneg fun k hk => mul_nonneg (hwEdge_pos k hk).le (sq_nonneg _))
                (by positivity)
      have hdiv := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / (12 * (n : ℝ)))
      have hl : (1 / (12 * (n : ℝ))) * (vecNormSq x / (n : ℝ)) =
          (1 / (12 * (n : ℝ) ^ 2)) * vecNormSq x := by field_simp
      have hr : (1 / (12 * (n : ℝ))) *
          ((12 * (n : ℝ)) * ∑ i : Fin n, x i * (x i - ∑ j, W i j * x j)) =
          ∑ i : Fin n, x i * (x i - ∑ j, W i j * x j) := by field_simp
      linarith
  -- Step 2: W is symmetric PSD with W ≤ c I on 1^⊥ => ‖W x‖ ≤ c ‖x‖ on 1^⊥
  have hpsd : ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, x i * ∑ j : Fin n, W i j * x j := by
    intro x
    have hid : ∑ i : Fin n, x i * ∑ j : Fin n, W i j * x j =
        ∑ i : Fin n, (2 * W i i - 1) * (x i) ^ 2 +
        (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
          (if i = j then (0 : ℝ) else W i j) * (x i + x j) ^ 2 := by
      have hpart : ∀ i : Fin n, ∑ j : Fin n,
          (if i = j then (0 : ℝ) else W i j) * (x i + x j) ^ 2 =
          (1 - W i i) * (x i) ^ 2 + 2 * (x i * (∑ j : Fin n, W i j * x j) - W i i * (x i) ^ 2) +
          ∑ j : Fin n, (if i = j then (0 : ℝ) else W i j) * (x j) ^ 2 := by
        intro i
        have h1 : ∀ j : Fin n, (if i = j then (0 : ℝ) else W i j) * (x i + x j) ^ 2 =
            (if i = j then (0 : ℝ) else W i j) * (x i) ^ 2 +
            2 * (if i = j then (0 : ℝ) else W i j) * x i * x j +
            (if i = j then (0 : ℝ) else W i j) * (x j) ^ 2 := fun _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hs1 : ∑ j : Fin n, (if i = j then (0 : ℝ) else W i j) = 1 - W i i := by
          have := Finset.add_sum_erase Finset.univ (fun j => W i j) (Finset.mem_univ i)
          rw [hrow i] at this
          rw [← Finset.add_sum_erase Finset.univ (fun j => if i = j then (0 : ℝ) else W i j)
            (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          have heq : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else W i j) =
              ∑ j ∈ Finset.univ.erase i, W i j :=
            Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
          linarith
        have hs2 : ∑ j : Fin n, 2 * (if i = j then (0 : ℝ) else W i j) * x i * x j =
            2 * (x i * (∑ j : Fin n, W i j * x j) - W i i * (x i) ^ 2) := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun j => 2 * (if i = j then (0 : ℝ) else W i j) * x i * x j) (Finset.mem_univ i)]
          simp only [↓reduceIte, mul_zero, zero_mul, zero_add]
          rw [← Finset.add_sum_erase Finset.univ (fun j => W i j * x j) (Finset.mem_univ i)]
          have heq : ∑ j ∈ Finset.univ.erase i,
              2 * (if i = j then (0 : ℝ) else W i j) * x i * x j =
              2 * x i * ∑ j ∈ Finset.univ.erase i, W i j * x j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j hj => by
              rw [if_neg (Finset.ne_of_mem_erase hj).symm]; ring
          rw [heq]; ring
        rw [hs1, hs2]
      have hlhs_p : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else W i j) * (x i + x j) ^ 2 =
          ∑ i : Fin n, (1 - W i i) * (x i) ^ 2 +
            2 * (∑ i : Fin n, x i * ∑ j : Fin n, W i j * x j - ∑ i : Fin n, W i i * (x i) ^ 2) +
            ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else W i j) * (x j) ^ 2 := by
        calc ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else W i j) * (x i + x j) ^ 2
            = ∑ i : Fin n, ((1 - W i i) * (x i) ^ 2 +
                2 * (x i * (∑ j : Fin n, W i j * x j) - W i i * (x i) ^ 2) +
                ∑ j : Fin n, (if i = j then (0 : ℝ) else W i j) * (x j) ^ 2) :=
              Finset.sum_congr rfl fun i _ => hpart i
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                Finset.sum_sub_distrib]
      rw [hlhs_p]
      have hswap : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else W i j) * (x j) ^ 2 =
          ∑ j : Fin n, (1 - W j j) * (x j) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        have := Finset.add_sum_erase Finset.univ (fun i => W i j) (Finset.mem_univ j)
        rw [hcol j] at this
        rw [← Finset.add_sum_erase Finset.univ (fun i => if i = j then (0 : ℝ) else W i j)
          (Finset.mem_univ j)]
        simp only [↓reduceIte, zero_add]
        have heq : ∑ i ∈ Finset.univ.erase j, (if i = j then (0 : ℝ) else W i j) =
            ∑ i ∈ Finset.univ.erase j, W i j :=
          Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
        linarith
      rw [hswap]
      have : ∑ i : Fin n, (2 * W i i - 1) * (x i) ^ 2 +
          (1 / 2) * (∑ i : Fin n, (1 - W i i) * (x i) ^ 2 +
            2 * (∑ i : Fin n, x i * ∑ j : Fin n, W i j * x j - ∑ i : Fin n, W i i * (x i) ^ 2) +
            ∑ j : Fin n, (1 - W j j) * (x j) ^ 2) =
          ∑ i : Fin n, x i * ∑ j : Fin n, W i j * x j := by
        have hsum_combine : ∑ i : Fin n, (2 * W i i - 1) * (x i) ^ 2 +
            ∑ i : Fin n, (1 - W i i) * (x i) ^ 2 - ∑ i : Fin n, W i i * (x i) ^ 2 = 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun i _ => by ring
        linarith
      linarith
    rw [hid]
    refine add_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (by linarith [lazyMetropolis_diag_ge_half G i]) (sq_nonneg _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (by split_ifs <;> [exact le_rfl; exact hnn i j]) (sq_nonneg _)))
  -- For any symmetric PSD matrix W with xᵀWx ≤ c ‖x‖² on 1^⊥, ‖Wx‖ ≤ c ‖x‖ on 1^⊥
  -- Proof via Cauchy-Schwarz for the PSD bilinear form ⟨a, b⟩_W = aᵀ W b!
  have hnorm_on_perp : ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
      vecNormSq (fun i => ∑ j, W i j * x j) ≤ c ^ 2 * vecNormSq x := by
    intro x hxsum
    set y : Fin n → ℝ := fun i => ∑ j, W i j * x j
    have hysum : ∑ i, y i = 0 := by
      simp only [y]
      rw [Finset.sum_comm]
      calc ∑ j, ∑ i, W i j * x j = ∑ j, (∑ i, W i j) * x j :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ j, x j := Finset.sum_congr rfl fun j _ => by rw [hcol j, one_mul]
        _ = 0 := hxsum
    have hbil_sym : ∀ a b : Fin n → ℝ,
        ∑ i, a i * ∑ j, W i j * b j = ∑ i, b i * ∑ j, W i j * a j := by
      intro a b
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hsym i j]; ring
    have hquad_le : ∀ z : Fin n → ℝ, ∑ i, z i = 0 →
        ∑ i, z i * ∑ j, W i j * z j ≤ c * vecNormSq z := by
      intro z hz
      have hb := hbound z hz
      have hsplit : ∑ i, z i * (z i - ∑ j, W i j * z j) =
          vecNormSq z - ∑ i, z i * ∑ j, W i j * z j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit] at hb
      linarith
    -- PSD Cauchy-Schwarz: (xᵀ W y)² ≤ (xᵀ W x) * (yᵀ W y)
    have hcs_w : (∑ i, x i * ∑ j, W i j * y j) ^ 2 ≤
        (∑ i, x i * ∑ j, W i j * x j) * (∑ i, y i * ∑ j, W i j * y j) := by
      set A := ∑ i, y i * ∑ j, W i j * y j
      set B := ∑ i, x i * ∑ j, W i j * y j
      set C := ∑ i, x i * ∑ j, W i j * x j
      have hAnn : 0 ≤ A := hpsd y
      have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
        intro t
        have h0 := hpsd (fun i => x i + t * y i)
        have hexp : ∑ i, (x i + t * y i) * ∑ j, W i j * (x j + t * y j) =
            A * t ^ 2 + 2 * B * t + C := by
          have hinner : ∀ i, ∑ j, W i j * (x j + t * y j) =
              (∑ j, W i j * x j) + t * ∑ j, W i j * y j := by
            intro i
            calc ∑ j, W i j * (x j + t * y j)
                = ∑ j, (W i j * x j + t * (W i j * y j)) :=
                  Finset.sum_congr rfl fun j _ => by ring
              _ = (∑ j, W i j * x j) + t * ∑ j, W i j * y j := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp_rw [hinner]
          have hpt : ∀ i, (x i + t * y i) * ((∑ j, W i j * x j) + t * ∑ j, W i j * y j) =
              t ^ 2 * (y i * ∑ j, W i j * y j) + t * (x i * ∑ j, W i j * y j) +
              t * (y i * ∑ j, W i j * x j) + x i * ∑ j, W i j * x j := fun _ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hbil_sym y x]; ring
        linarith
      by_cases hA0 : A = 0
      · have hB0 : B = 0 := by
          by_contra hBne
          have := hquad (-(C + 1) / (2 * B))
          rw [hA0] at this
          have hsimp : 0 * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
            field_simp; ring
          linarith
        simp [hA0, hB0]
      · have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
        have := hquad (-B / A)
        have hmul := mul_le_mul_of_nonneg_left this hApos.le
        have hsimp : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
          field_simp; ring
        linarith
    have hxy_eq : ∑ i, x i * ∑ j, W i j * y j = vecNormSq y := by
      rw [hbil_sym x y]
      exact Finset.sum_congr rfl fun i _ => by simp only [y]; ring
    rw [hxy_eq] at hcs_w
    have hx_le := hquad_le x hxsum
    have hy_le := hquad_le y hysum
    have hsq_le : (vecNormSq y) ^ 2 ≤ (c * vecNormSq x) * (c * vecNormSq y) :=
      hcs_w.trans (mul_le_mul hx_le hy_le (hpsd y) (mul_nonneg hc_nonneg (vecNormSq_nonneg x)))
    by_cases hy0 : vecNormSq y = 0
    · rw [hy0]; exact mul_nonneg (sq_nonneg c) (vecNormSq_nonneg x)
    · have hypos : 0 < vecNormSq y := lt_of_le_of_ne (vecNormSq_nonneg y) (Ne.symm hy0)
      nlinarith
  -- Step 3: Conclude spectralNormDiff W ≤ c < 1 - 1/(71 n²)
  have hsup_le : spectralNormDiff W ≤ c := by
    refine csSup_le ⟨0, fun _ => 1 / Real.sqrt (n : ℝ), by
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      unfold vecNorm vecNormSq
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow, one_pow, Real.sq_sqrt hpos.le, mul_one_div_cancel hpos.ne', Real.sqrt_one], by
      have hm : matDiffAvg W (fun _ => 1 / Real.sqrt (n : ℝ)) = 0 := by
        ext i; dsimp only [matDiffAvg]
        rw [← Finset.sum_mul, hrow i, one_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        rw [← mul_assoc, one_div_mul_cancel hpos, one_mul, sub_self, Pi.zero_apply]
      rw [hm]; simp [vecNorm, vecNormSq]⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    set vbar : ℝ := (1 / (n : ℝ)) * ∑ j, v j
    set u : Fin n → ℝ := fun j => v j - vbar
    have husum : ∑ j, u j = 0 := by
      have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, vbar]
      field_simp; ring
    have hmeq : matDiffAvg W v = fun i => ∑ j, W i j * u j := by
      ext i
      have h1 := matDiffAvg_sub_avg hn hrow v i
      rw [← h1]
      dsimp only [matDiffAvg, u, vbar]
      rw [show (1 / (n : ℝ)) * ∑ j : Fin n, (v j - 1 / (n : ℝ) * ∑ k : Fin n, v k) = 0 by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp; ring]
      ring
    have hu_le : vecNormSq u ≤ 1 := by
      have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hpyth : vecNormSq u = vecNormSq v - (n : ℝ) * vbar ^ 2 := by
        unfold vecNormSq u
        have : ∀ j, (v j - vbar) ^ 2 = (v j) ^ 2 - 2 * vbar * v j + vbar ^ 2 := fun _ => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : ∑ j, v j = (n : ℝ) * vbar := by simp only [vbar]; field_simp
        rw [this]; ring
      have hvsq : vecNormSq v = 1 := by
        have := congr_arg (· ^ 2) hv; rw [vecNorm_sq, one_pow] at this; exact this
      nlinarith [sq_nonneg vbar]
    rw [hmeq]
    have hsq := (hnorm_on_perp u husum).trans
      (mul_le_mul_of_nonneg_left hu_le (sq_nonneg c))
    calc vecNorm (fun i => ∑ j, W i j * u j)
        = Real.sqrt (vecNormSq (fun i => ∑ j, W i j * u j)) := rfl
      _ ≤ Real.sqrt (c ^ 2 * 1) := Real.sqrt_le_sqrt hsq
      _ = c := by rw [mul_one, Real.sqrt_sq hc_nonneg]
  exact hsup_le.trans_lt hc_lt

-- ============================================================================
-- Section C: Algorithm Basics (Lemma 7, Lemma 8, Proposition 9)
-- ============================================================================

-- Proof of Lemma 7 (lem:ave)
theorem prove_claim_7 : claim_7 := by
  intro n N hn W hcol η f x0
  have hbar_step : ∀ (Y : Fin n → Euc N), avgVec (fun i => ∑ j, W i j • Y j) = avgVec Y := by
    intro Y
    unfold avgVec
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, hcol j, one_smul]
  have hs_step : ∀ t : ℕ,
      sBar f W η x0 (t + 1) = sBar f W η x0 t + gAvg f W η x0 (t + 1) - gAvg f W η x0 t := by
    intro t
    unfold sBar gAvg avgVec
    change (1 / (n : ℝ)) • ∑ i : Fin n,
        ((∑ j : Fin n, W i j • sSeq f W η x0 t j) +
          gradMat f (xSeq f W η x0 (t + 1)) i - gradMat f (xSeq f W η x0 t) i) = _
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add]
    have h1 := hbar_step (sSeq f W η x0 t)
    unfold avgVec at h1
    rw [h1]
  have hs_eq : ∀ t : ℕ, sBar f W η x0 t = gAvg f W η x0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [hs_step t, ih]
      abel
  have hx_step : ∀ t : ℕ, xBar f W η x0 (t + 1) = xBar f W η x0 t - η • sBar f W η x0 t := by
    intro t
    unfold xBar sBar avgVec
    change (1 / (n : ℝ)) • ∑ i : Fin n,
        ((∑ j : Fin n, W i j • xSeq f W η x0 t j) - η • sSeq f W η x0 t i) = _
    simp_rw [Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
    have h1 := hbar_step (xSeq f W η x0 t)
    unfold avgVec at h1
    rw [h1, smul_comm]
  intro t
  refine ⟨⟨hs_step t, ?_⟩, ⟨hx_step t, ?_⟩⟩
  · rw [hs_eq t]; abel
  · rw [hs_eq t]

-- Proof of Lemma 8 (lem:ineq_useful)
theorem prove_claim_8 : claim_8 := by
  intro n N hn W β η hβ f hsmooth x0
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hpos
  have havg_lip : ∀ (X Y : Fin n → Euc N),
      ‖avgVec (gradMat f X) - avgVec (gradMat f Y)‖ ≤
        β * (1 / Real.sqrt (n : ℝ)) * frobNorm (fun i => X i - Y i) := by
    intro X Y
    unfold avgVec gradMat
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    have h1 : ‖∑ i : Fin n, (gradient (f i) (X i) - gradient (f i) (Y i))‖ ≤
        ∑ i : Fin n, β * ‖X i - Y i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hsmooth i).2 (X i) (Y i))
    have hcs : (∑ i : Fin n, ‖X i - Y i‖) ^ 2 ≤ (n : ℝ) * frobNormSq (fun i => X i - Y i) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => ‖X i - Y i‖)
      simpa [Finset.sum_const, nsmul_eq_mul, frobNormSq] using h
    have h2 : ∑ i : Fin n, ‖X i - Y i‖ ≤ Real.sqrt (n : ℝ) * frobNorm (fun i => X i - Y i) := by
      calc ∑ i : Fin n, ‖X i - Y i‖
          = Real.sqrt ((∑ i : Fin n, ‖X i - Y i‖) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
        _ ≤ Real.sqrt ((n : ℝ) * frobNormSq (fun i => X i - Y i)) := Real.sqrt_le_sqrt hcs
        _ = Real.sqrt (n : ℝ) * frobNorm (fun i => X i - Y i) :=
            Real.sqrt_mul (Nat.cast_nonneg n) _
    calc (1 / (n : ℝ)) * ‖∑ i : Fin n, (gradient (f i) (X i) - gradient (f i) (Y i))‖
        ≤ (1 / (n : ℝ)) * (β * ∑ i : Fin n, ‖X i - Y i‖) := by
          rw [Finset.mul_sum]; gcongr
      _ ≤ (1 / (n : ℝ)) * (β * (Real.sqrt (n : ℝ) * frobNorm (fun i => X i - Y i))) := by gcongr
      _ = β * (1 / Real.sqrt (n : ℝ)) * frobNorm (fun i => X i - Y i) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hpos.le
          have hne : Real.sqrt (n : ℝ) ≠ 0 := hsq_pos.ne'
          field_simp
          rw [sq, hsq]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    have hsq : frobNormSq (fun i => gradMat f (xSeq f W η x0 t) i -
        gradMat f (xSeq f W η x0 (t - 1)) i) ≤
        β ^ 2 * frobNormSq (fun i => xSeq f W η x0 t i - xSeq f W η x0 (t - 1) i) := by
      unfold frobNormSq gradMat
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := (hsmooth i).2 (xSeq f W η x0 t i) (xSeq f W η x0 (t - 1) i)
      have := pow_le_pow_left₀ (norm_nonneg _) h 2
      rwa [mul_pow] at this
    calc frobNorm _ = Real.sqrt (frobNormSq _) := rfl
      _ ≤ Real.sqrt (β ^ 2 * frobNormSq _) := Real.sqrt_le_sqrt hsq
      _ = β * frobNorm _ := by rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]; rfl
  · intro t _
    exact havg_lip (xSeq f W η x0 t) (xSeq f W η x0 (t - 1))
  · intro t
    unfold gAvg hGrad
    rw [grad_avgObj (fun i => (hsmooth i).1) (xBar f W η x0 t)]
    exact havg_lip (xSeq f W η x0 t) (fun _ => xBar f W η x0 t)

-- Shared one-step inequalities for both Theorem 1, Theorem 3, and Proposition 9
private lemma step_s_err_bound {n N : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {β η : ℝ} {f : Fin n → Euc N → ℝ} {x0 : Fin n → Euc N}
    (hn : 0 < n) (hW : IsConsensusMatrix G W) (hβ : 0 ≤ β) (hsmooth : ∀ i, IsSmooth β (f i))
    (k : ℕ) :
    frobNorm (fun i => sSeq f W η x0 (k + 1) i - gAvg f W η x0 (k + 1)) ≤
      spectralNormDiff W * frobNorm (fun i => sSeq f W η x0 k i - gAvg f W η x0 k) +
      β * frobNorm (fun i => xSeq f W η x0 (k + 1) i - xSeq f W η x0 k i) := by
  have hnn := consensus_nonneg hW
  have hcol := hW.2.1
  have hrow := hW.2.2
  have hs_eq : sBar f W η x0 k = gAvg f W η x0 k := by
    have := (prove_claim_7 n N hn W hcol η f x0 k).1
    have hprev : sBar f W η x0 k = gAvg f W η x0 k := by
      cases k with
      | zero => rfl
      | succ m =>
        have hm := (prove_claim_7 n N hn W hcol η f x0 m).1
        exact hm.1.trans hm.2
    exact hprev
  set Δg : Fin n → Euc N := fun i =>
    gradMat f (xSeq f W η x0 (k + 1)) i - gradMat f (xSeq f W η x0 k) i
  have havgΔg : avgVec Δg = gAvg f W η x0 (k + 1) - gAvg f W η x0 k := by
    unfold Δg avgVec gAvg
    simp_rw [Finset.sum_sub_distrib, smul_sub]
    rfl
  have hsplit : (fun i => sSeq f W η x0 (k + 1) i - gAvg f W η x0 (k + 1)) =
      (fun i => ((∑ j, W i j • sSeq f W η x0 k j) - gAvg f W η x0 k) + (Δg i - avgVec Δg)) := by
    funext i
    rw [havgΔg]
    change (∑ j, W i j • sSeq f W η x0 k j) + gradMat f (xSeq f W η x0 (k + 1)) i -
        gradMat f (xSeq f W η x0 k) i - gAvg f W η x0 (k + 1) = _
    simp only [Δg]; abel
  rw [hsplit]
  have h1 := frobNorm_add_le
    (fun i => (∑ j, W i j • sSeq f W η x0 k j) - gAvg f W η x0 k)
    (fun i => Δg i - avgVec Δg)
  have h2 : frobNorm (fun i => (∑ j, W i j • sSeq f W η x0 k j) - gAvg f W η x0 k) ≤
      spectralNormDiff W * frobNorm (fun i => sSeq f W η x0 k i - gAvg f W η x0 k) := by
    have := frobNorm_consensus_contract hn hnn hcol hrow (sSeq f W η x0 k)
    change frobNorm (fun i => (∑ j, W i j • sSeq f W η x0 k j) - sBar f W η x0 k) ≤
      spectralNormDiff W * frobNorm (fun i => sSeq f W η x0 k i - sBar f W η x0 k) at this
    rwa [hs_eq] at this
  have hvar : frobNorm (fun i => Δg i - avgVec Δg) ≤ frobNorm Δg := by
    have hsq : frobNormSq (fun i => Δg i - avgVec Δg) ≤ frobNormSq Δg := by
      unfold frobNormSq
      have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hsumΔ : ∑ i : Fin n, Δg i = (n : ℝ) • avgVec Δg := by
        unfold avgVec; rw [smul_smul]; field_simp; simp
      have hexp : ∑ i : Fin n, ‖Δg i - avgVec Δg‖ ^ 2 =
          ∑ i : Fin n, ‖Δg i‖ ^ 2 - (n : ℝ) * ‖avgVec Δg‖ ^ 2 := by
        have : ∀ i : Fin n, ‖Δg i - avgVec Δg‖ ^ 2 =
            ‖Δg i‖ ^ 2 - 2 * inner ℝ (Δg i) (avgVec Δg) + ‖avgVec Δg‖ ^ 2 :=
          fun i => norm_sub_sq_real (Δg i) (avgVec Δg)
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← sum_inner, hsumΔ, real_inner_smul_left, real_inner_self_eq_norm_sq,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hexp]; nlinarith [sq_nonneg ‖avgVec Δg‖]
    exact Real.sqrt_le_sqrt hsq
  have hlip : frobNorm Δg ≤ β * frobNorm (fun i => xSeq f W η x0 (k + 1) i - xSeq f W η x0 k i) :=
    (prove_claim_8 n N hn W β η hβ f hsmooth x0).1 (k + 1) (Nat.succ_pos k)
  linarith

private lemma step_x_err_bound {n N : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {f : Fin n → Euc N → ℝ} {x0 : Fin n → Euc N}
    (hn : 0 < n) (hW : IsConsensusMatrix G W) (hη : 0 ≤ η) (k : ℕ) :
    frobNorm (fun i => xSeq f W η x0 (k + 1) i - xBar f W η x0 (k + 1)) ≤
      spectralNormDiff W * frobNorm (fun i => xSeq f W η x0 k i - xBar f W η x0 k) +
      η * frobNorm (fun i => sSeq f W η x0 k i - gAvg f W η x0 k) := by
  have hnn := consensus_nonneg hW
  have hcol := hW.2.1
  have hrow := hW.2.2
  have hxbar := (prove_claim_7 n N hn W hcol η f x0 k).2
  have hsplit : (fun i => xSeq f W η x0 (k + 1) i - xBar f W η x0 (k + 1)) =
      (fun i => ((∑ j, W i j • xSeq f W η x0 k j) - xBar f W η x0 k) -
        η • (sSeq f W η x0 k i - gAvg f W η x0 k)) := by
    funext i
    rw [hxbar.1, hxbar.2]
    change (∑ j, W i j • xSeq f W η x0 k j) - η • sSeq f W η x0 k i -
        (xBar f W η x0 k - η • gAvg f W η x0 k) = _
    rw [smul_sub]; abel
  rw [hsplit]
  have h1 := frobNorm_sub_le
    (fun i => (∑ j, W i j • xSeq f W η x0 k j) - xBar f W η x0 k)
    (fun i => η • (sSeq f W η x0 k i - gAvg f W η x0 k))
  have h2 := frobNorm_consensus_contract hn hnn hcol hrow (xSeq f W η x0 k)
  change frobNorm (fun i => (∑ j, W i j • xSeq f W η x0 k j) - xBar f W η x0 k) ≤
      spectralNormDiff W * frobNorm (fun i => xSeq f W η x0 k i - xBar f W η x0 k) at h2
  have h3 : frobNorm (fun i => η • (sSeq f W η x0 k i - gAvg f W η x0 k)) =
      η * frobNorm (fun i => sSeq f W η x0 k i - gAvg f W η x0 k) := by
    rw [frobNorm_smul, abs_of_nonneg hη]
  linarith

private lemma step_x_diff_bound {n N : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {f : Fin n → Euc N → ℝ} {x0 : Fin n → Euc N}
    (hW : IsConsensusMatrix G W) (hη : 0 ≤ η) (k : ℕ) :
    frobNorm (fun i => xSeq f W η x0 (k + 1) i - xSeq f W η x0 k i) ≤
      2 * frobNorm (fun i => xSeq f W η x0 k i - xBar f W η x0 k) +
      η * frobNorm (fun i => sSeq f W η x0 k i - gAvg f W η x0 k) +
      η * Real.sqrt (n : ℝ) * ‖gAvg f W η x0 k‖ := by
  have hnn := consensus_nonneg hW
  have hcol := hW.2.1
  have hrow := hW.2.2
  have hsplit : (fun i => xSeq f W η x0 (k + 1) i - xSeq f W η x0 k i) =
      (fun i => ((∑ j, W i j • (xSeq f W η x0 k j - xBar f W η x0 k)) -
          (xSeq f W η x0 k i - xBar f W η x0 k)) -
        η • ((sSeq f W η x0 k i - gAvg f W η x0 k) + gAvg f W η x0 k)) := by
    funext i
    have hconst : ∑ j, W i j • (xSeq f W η x0 k j - xBar f W η x0 k) =
        (∑ j, W i j • xSeq f W η x0 k j) - xBar f W η x0 k := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow i, one_smul]
    rw [hconst]
    change (∑ j, W i j • xSeq f W η x0 k j) - η • sSeq f W η x0 k i - xSeq f W η x0 k i = _
    rw [sub_add_cancel]; abel
  rw [hsplit]
  have h1 := frobNorm_sub_le
    (fun i => (∑ j, W i j • (xSeq f W η x0 k j - xBar f W η x0 k)) -
        (xSeq f W η x0 k i - xBar f W η x0 k))
    (fun i => η • ((sSeq f W η x0 k i - gAvg f W η x0 k) + gAvg f W η x0 k))
  have h2 := frobNorm_sub_mul_le_two hnn hcol hrow (fun i => xSeq f W η x0 k i - xBar f W η x0 k)
  have h3 : frobNorm (fun i => η • ((sSeq f W η x0 k i - gAvg f W η x0 k) + gAvg f W η x0 k)) ≤
      η * (frobNorm (fun i => sSeq f W η x0 k i - gAvg f W η x0 k) +
        Real.sqrt (n : ℝ) * ‖gAvg f W η x0 k‖) := by
    rw [frobNorm_smul, abs_of_nonneg hη]
    gcongr
    calc frobNorm (fun i => (sSeq f W η x0 k i - gAvg f W η x0 k) + gAvg f W η x0 k)
        ≤ frobNorm (fun i => sSeq f W η x0 k i - gAvg f W η x0 k) +
          frobNorm (fun _ => gAvg f W η x0 k) := frobNorm_add_le _ _
      _ = frobNorm (fun i => sSeq f W η x0 k i - gAvg f W η x0 k) +
          Real.sqrt (n : ℝ) * ‖gAvg f W η x0 k‖ := by rw [frobNorm_const_eq]
  linarith

private lemma linear_conv_conv {a : ℕ → ℝ} {r κ C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hC : 0 ≤ C)
    (hstep : ∀ t : ℕ, a (t + 1) ≤ r * a t + C * κ ^ t) (ha0 : 0 ≤ a 0) :
    DecaysLinearly a := by
  set m : ℝ := max r κ
  have hm_pos : 0 < m := lt_of_lt_of_le hκ0 (le_max_right _ _)
  have hm_lt : m < 1 := max_lt hr1 hκ1
  set γ : ℝ := (m + 1) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hγ_lt : γ < 1 := by dsimp only [γ]; linarith
  have hgap : 0 < γ - m := by dsimp only [γ]; linarith
  have hm_div_lt : m / γ < 1 := (div_lt_one hγ_pos).mpr (by linarith)
  have hrec : ∀ t : ℕ, a t ≤ (a 0 + C / m) * ((t : ℝ) + 1) * m ^ t := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one, pow_zero]
      linarith [div_nonneg hC hm_pos.le]
    | succ t ih =>
      have h1 := hstep t
      have hrm : r ≤ m := le_max_left _ _
      have hκm : κ ≤ m := le_max_right _ _
      have hpow_le : κ ^ t ≤ m ^ t := pow_le_pow_left₀ hκ0.le hκm t
      have ha_nn_bound : 0 ≤ (a 0 + C / m) * ((t : ℝ) + 1) * m ^ t :=
        mul_nonneg (mul_nonneg (add_nonneg ha0 (div_nonneg hC hm_pos.le)) (by positivity))
          (pow_nonneg hm_pos.le t)
      have h2 : r * a t ≤ m * ((a 0 + C / m) * ((t : ℝ) + 1) * m ^ t) := by
        calc r * a t ≤ r * ((a 0 + C / m) * ((t : ℝ) + 1) * m ^ t) :=
              mul_le_mul_of_nonneg_left ih hr0
          _ ≤ m * ((a 0 + C / m) * ((t : ℝ) + 1) * m ^ t) :=
              mul_le_mul_of_nonneg_right hrm ha_nn_bound
      have h3 : C * κ ^ t ≤ (C / m) * m ^ (t + 1) := by
        rw [pow_succ, show (C / m) * (m ^ t * m) = C * m ^ t by field_simp]
        exact mul_le_mul_of_nonneg_left hpow_le hC
      have h4 : m * ((a 0 + C / m) * ((t : ℝ) + 1) * m ^ t) =
          (a 0 + C / m) * ((t : ℝ) + 1) * m ^ (t + 1) := by rw [pow_succ]; ring
      rw [Nat.cast_succ]
      have h5 : (a 0 + C / m) * ((t : ℝ) + 1) * m ^ (t + 1) + (C / m) * m ^ (t + 1) ≤
          (a 0 + C / m) * ((t : ℝ) + 1 + 1) * m ^ (t + 1) := by
        have hpm : 0 ≤ m ^ (t + 1) := pow_nonneg hm_pos.le _
        nlinarith
      linarith
  -- Bound (t + 1) * (m / γ)^t ≤ M using exp(u) ≥ u
  have hpow_lin : ∀ t : ℕ, ((t : ℝ) + 1) * (m / γ) ^ t ≤ 1 + 1 / (γ / m - 1) := by
    intro t
    have hq : 1 < γ / m := (one_lt_div hm_pos).mpr (by linarith)
    have hδ : 0 < γ / m - 1 := by linarith
    have hbern : 1 + (t : ℝ) * (γ / m - 1) ≤ (γ / m) ^ t := by
      have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ γ / m - 1) t
      rwa [add_sub_cancel] at h
    have hinv : (m / γ) ^ t = ((γ / m) ^ t)⁻¹ := by rw [← inv_pow, inv_div]
    rw [hinv, mul_inv_le_iff₀ (pow_pos (div_pos hγ_pos hm_pos) t)]
    have h1 : (t : ℝ) = (t : ℝ) * (γ / m - 1) * (1 / (γ / m - 1)) := by field_simp
    have h2 : 0 ≤ (t : ℝ) * (γ / m - 1) := mul_nonneg (Nat.cast_nonneg t) hδ.le
    calc (t : ℝ) + 1 = 1 + (t : ℝ) * (γ / m - 1) * (1 / (γ / m - 1)) := by linarith
      _ ≤ (1 + 1 / (γ / m - 1)) * (1 + (t : ℝ) * (γ / m - 1)) := by
          nlinarith [one_div_pos.mpr hδ]
      _ ≤ (1 + 1 / (γ / m - 1)) * (γ / m) ^ t :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
  set M : ℝ := 1 + 1 / (γ / m - 1)
  have hMpos : 0 < M := by
    have : 0 < γ / m - 1 := by rw [sub_pos, one_lt_div hm_pos]; linarith
    positivity
  refine ⟨(a 0 + C / m + 1) * M, by positivity, γ, hγ_pos, hγ_lt, fun t => ?_⟩
  have hsplit : m ^ t = (m / γ) ^ t * γ ^ t := by
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hγ_pos t).ne']
  calc a t ≤ (a 0 + C / m) * ((t : ℝ) + 1) * m ^ t := hrec t
    _ = (a 0 + C / m) * (((t : ℝ) + 1) * (m / γ) ^ t) * γ ^ t := by rw [hsplit]; ring
    _ ≤ (a 0 + C / m + 1) * M * γ ^ t := by
        have h1 := mul_le_mul (by linarith : a 0 + C / m ≤ a 0 + C / m + 1) (hpow_lin t)
          (by positivity) (by linarith [div_nonneg hC hm_pos.le])
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hγ_pos.le t)

-- Conditional proof of Proposition 9 when the unstated condition η < 2 / β holds
private lemma prop9_of_lt_two_div_beta :
    ∀ (n N : ℕ) (_hn : 0 < n) (G : SimpleGraph (Fin n)) (_hconn : G.Connected)
      (W : Matrix (Fin n) (Fin n) ℝ) (_hW : IsConsensusMatrix G W)
      (α β η : ℝ) (_hα : 0 < α) (_hβ : 0 < β) (_hη0 : 0 < η) (_hη1 : η < 2 / β)
      (f : Fin n → Euc N → ℝ)
      (_hsmooth : ∀ i, IsSmooth β (f i))
      (_hstr : ∀ i, IsStronglyConvex α (f i))
      (x0 : Fin n → Euc N) (xStar : Euc N) (_hmin : IsMinOn (avgObj f) Set.univ xStar),
      (DecaysLinearly (fun t => frobNorm (fun i => sSeq f W η x0 t i - gAvg f W η x0 t)) →
        DecaysLinearly (fun t => frobNorm (fun i => xSeq f W η x0 t i - xStar))) ∧
      (DecaysLinearly (fun t => frobNorm (fun i => xSeq f W η x0 t i - xStar)) →
        DecaysLinearly (fun t => frobNorm (fun i => sSeq f W η x0 t i - gAvg f W η x0 t))) := by
  intro n N hn G hconn W hW α β η hα hβ hη0 hη1 f hsmooth hstr x0 xStar hmin
  have hσ0 := spectralNormDiff_nonneg hn (consensus_nonneg hW) hW.2.1 hW.2.2
  have hσ1 := spectralNormDiff_lt_one hn hconn hW
  have hfavg_sm := isSmooth_avgObj hn hsmooth
  have hfavg_str := isStronglyConvex_avgObj hn hstr
  by_cases hN0 : N = 0
  · subst hN0
    have hz : ∀ (a : ℕ → ℝ), (∀ t, a t = 0) → DecaysLinearly a := fun a ha =>
      ⟨1, by norm_num, 1 / 2, by norm_num, by norm_num, fun t => by rw [ha t]; positivity⟩
    refine ⟨fun _ => hz _ (fun t => by simp [frobNorm, frobNormSq, Subsingleton.elim _ (0 : Euc 0)]),
            fun _ => hz _ (fun t => by simp [frobNorm, frobNormSq, Subsingleton.elim _ (0 : Euc 0)])⟩
  have hαβ : α ≤ β := alpha_le_beta_of_pos (Nat.pos_of_ne_zero hN0) hfavg_str hfavg_sm
  constructor
  · rintro ⟨C1, hC1, κ1, hκ10, hκ11, hs_bd⟩
    have hx_dec : DecaysLinearly (fun t => frobNorm (fun i => xSeq f W η x0 t i - xBar f W η x0 t)) :=
      linear_conv_conv hσ0 hσ1 hκ10 hκ11 (mul_nonneg hη0.le hC1.le)
        (fun t => (step_x_err_bound hn hW hη0.le t).trans (by
          have := mul_le_mul_of_nonneg_left (hs_bd t) hη0.le
          linarith))
        (frobNorm_nonneg _)
    obtain ⟨C2, hC2, κ2, hκ20, hκ21, hx_bd⟩ := hx_dec
    have hlam_lt : lamConst α β η < 1 := by
      unfold lamConst
      refine max_lt ?_ ?_
      · rw [abs_lt]
        constructor
        · have : α * η < 2 := by
            have := mul_lt_mul_of_pos_left hη1 hβ
            have hsimp : β * (2 / β) = 2 := by field_simp
            nlinarith
          linarith
        · nlinarith
      · rw [abs_lt]
        have : β * η < 2 := by
          have := mul_lt_mul_of_pos_left hη1 hβ
          have hsimp : β * (2 / β) = 2 := by field_simp
          linarith
        constructor <;> nlinarith
    have hlam0 : 0 ≤ lamConst α β η := le_trans (abs_nonneg _) (le_max_left _ _)
    have hxb_step : ∀ t : ℕ, ‖xBar f W η x0 (t + 1) - xStar‖ ≤
        lamConst α β η * ‖xBar f W η x0 t - xStar‖ +
          (η * β / Real.sqrt (n : ℝ) * C2) * κ2 ^ t := by
      intro t
      have hxb := (prove_claim_7 n N hn W hW.2.1 η f x0 t).2
      have h1 : xBar f W η x0 (t + 1) - xStar =
          (xBar f W η x0 t - η • hGrad f W η x0 t - xStar) -
          η • (gAvg f W η x0 t - hGrad f W η x0 t) := by
        rw [hxb.1, hxb.2, smul_sub]; abel
      rw [h1]
      have h2 := norm_sub_le (xBar f W η x0 t - η • hGrad f W η x0 t - xStar)
        (η • (gAvg f W η x0 t - hGrad f W η x0 t))
      have h3 := prove_claim_10 N α β η hα hβ hη0 hη1 (avgObj f) xStar hfavg_str hfavg_sm hmin
        (xBar f W η x0 t)
      have h4 : ‖η • (gAvg f W η x0 t - hGrad f W η x0 t)‖ ≤
          η * (β * (1 / Real.sqrt (n : ℝ)) * C2 * κ2 ^ t) := by
        rw [norm_smul, Real.norm_of_nonneg hη0.le]
        have hg := (prove_claim_8 n N hn W β η hβ.le f hsmooth x0).2.2 t
        have hxb' := mul_le_mul_of_nonneg_left (hx_bd t) (by positivity : 0 ≤ β * (1 / Real.sqrt (n : ℝ)))
        gcongr; linarith
      have : η * (β * (1 / Real.sqrt (n : ℝ)) * C2 * κ2 ^ t) =
          (η * β / Real.sqrt (n : ℝ) * C2) * κ2 ^ t := by ring
      have h4' : ‖η • (gAvg f W η x0 t - hGrad f W η x0 t)‖ ≤
          (η * β / Real.sqrt (n : ℝ) * C2) * κ2 ^ t := h4.trans_eq this
      exact h2.trans (add_le_add h3 h4')
    have hxb_dec : DecaysLinearly (fun t => ‖xBar f W η x0 t - xStar‖) :=
      linear_conv_conv hlam0 hlam_lt hκ20 hκ21 (by positivity) hxb_step (norm_nonneg _)
    obtain ⟨C3, hC3, κ3, hκ30, hκ31, hxb_bd⟩ := hxb_dec
    refine ⟨C2 + Real.sqrt (n : ℝ) * C3, by positivity, max κ2 κ3,
      lt_of_lt_of_le hκ20 (le_max_left _ _), max_lt hκ21 hκ31, fun t => ?_⟩
    calc frobNorm (fun i => xSeq f W η x0 t i - xStar)
        = frobNorm (fun i => (xSeq f W η x0 t i - xBar f W η x0 t) +
            (xBar f W η x0 t - xStar)) := by congr 1; ext i; abel
      _ ≤ frobNorm (fun i => xSeq f W η x0 t i - xBar f W η x0 t) +
          frobNorm (fun _ => xBar f W η x0 t - xStar) := frobNorm_add_le _ _
      _ = frobNorm (fun i => xSeq f W η x0 t i - xBar f W η x0 t) +
          Real.sqrt (n : ℝ) * ‖xBar f W η x0 t - xStar‖ := by rw [frobNorm_const_eq]
      _ ≤ C2 * κ2 ^ t + Real.sqrt (n : ℝ) * (C3 * κ3 ^ t) := by
          have := hx_bd t; have := hxb_bd t; gcongr
      _ ≤ C2 * (max κ2 κ3) ^ t + Real.sqrt (n : ℝ) * (C3 * (max κ2 κ3) ^ t) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (C2 + Real.sqrt (n : ℝ) * C3) * (max κ2 κ3) ^ t := by ring
  · rintro ⟨C3, hC3, κ3, hκ30, hκ31, hx_bd⟩
    refine linear_conv_conv hσ0 hσ1 hκ30 hκ31 (by positivity : 0 ≤ β * C3 * (1 + 1 / κ3))
      (fun t => ?_) (frobNorm_nonneg _)
    have hs := step_s_err_bound (η := η) (x0 := x0) hn hW hβ.le hsmooth t
    have hdiff : frobNorm (fun i => xSeq f W η x0 (t + 1) i - xSeq f W η x0 t i) ≤
        C3 * (1 + 1 / κ3) * κ3 ^ t := by
      calc frobNorm (fun i => xSeq f W η x0 (t + 1) i - xSeq f W η x0 t i)
          = frobNorm (fun i => (xSeq f W η x0 (t + 1) i - xStar) -
              (xSeq f W η x0 t i - xStar)) := by congr 1; ext i; abel
        _ ≤ frobNorm (fun i => xSeq f W η x0 (t + 1) i - xStar) +
            frobNorm (fun i => xSeq f W η x0 t i - xStar) := frobNorm_sub_le _ _
        _ ≤ C3 * κ3 ^ (t + 1) + C3 * κ3 ^ t := add_le_add (hx_bd (t + 1)) (hx_bd t)
        _ ≤ C3 * (1 / κ3) * κ3 ^ t + C3 * κ3 ^ t := by
            have : κ3 ^ (t + 1) ≤ (1 / κ3) * κ3 ^ t := by
              rw [pow_succ]
              have : κ3 ≤ 1 / κ3 := by
                rw [le_div_iff₀ hκ30]; nlinarith
              calc κ3 ^ t * κ3 = κ3 * κ3 ^ t := by ring
                _ ≤ (1 / κ3) * κ3 ^ t := mul_le_mul_of_nonneg_right this (pow_nonneg hκ30.le t)
            linarith [mul_le_mul_of_nonneg_left this hC3.le]
        _ = C3 * (1 + 1 / κ3) * κ3 ^ t := by ring
    have hmul := mul_le_mul_of_nonneg_left hdiff hβ.le
    linarith

-- Refutation of Proposition 9 (prop:circular) as printed without η < 2 / β
-- Counterexample: n = 2, N = 1, G = K_2, W = [[2/3, 1/3], [1/3, 2/3]] (σ = 1/3),
-- f_1(x) = f_2(x) = (1/2) ‖x‖^2 (α = β = 1), η = 2, x_1(0) = x_2(0) = 1, x* = 0.
-- Then x_i(t) = s_i(t) = g(t) = (-1)^t, so ‖s(t) - 1 g(t)‖ = 0 while ‖x(t) - 1 x*‖ = √2.
theorem refute_claim_9 : ¬ claim_9 := by
  intro hclaim
  let G : SimpleGraph (Fin 2) := ⊤
  have hconn : G.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (show G.Adj u v from h)
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then (2 : ℝ) / 3 else 1 / 3
  have hW : IsConsensusMatrix G W := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [G, W] <;> norm_num
    · intro j
      fin_cases j <;> simp [W, Fin.sum_univ_two] <;> norm_num
    · intro i
      fin_cases i <;> simp [W, Fin.sum_univ_two] <;> norm_num
  let f : Fin 2 → Euc 1 → ℝ := fun _ x => ((1 : ℝ) / 2) * ‖x - 0‖ ^ 2
  have hfgrad : ∀ (i : Fin 2) (x : Euc 1), gradient (f i) x = x := by
    intro i x
    have hg := hasGradientAt_half_norm_sq (1 : ℝ) (0 : Euc 1) x
    simpa [f] using hg.gradient
  have hsmooth : ∀ i : Fin 2, IsSmooth 1 (f i) := by
    intro i
    refine ⟨fun x => (hasGradientAt_half_norm_sq (1 : ℝ) (0 : Euc 1) x).differentiableAt, ?_⟩
    intro x y
    rw [hfgrad i x, hfgrad i y, one_mul]
  have hstr : ∀ i : Fin 2, IsStronglyConvex 1 (f i) := by
    intro i
    refine ⟨(hsmooth i).1, fun x y => ?_⟩
    rw [hfgrad i x]
    dsimp only [f]
    rw [sub_zero, sub_zero]
    have hid : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ 2 := by
      conv_lhs => rw [show y = x + (y - x) by abel]
      rw [norm_add_sq_real]
    linarith
  let e : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  let x0 : Fin 2 → Euc 1 := fun _ => e
  have hmin : IsMinOn (avgObj f) Set.univ (0 : Euc 1) := by
    intro x _
    change avgObj f 0 ≤ avgObj f x
    simp only [avgObj, f, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      Finset.sum_const_zero]
    positivity
  have hrow_const : ∀ (i : Fin 2) (u : Euc 1), (∑ j : Fin 2, W i j • u) = u := by
    intro i u
    rw [← Finset.sum_smul, hW.2.2 i, one_smul]
  have hseq : ∀ t : ℕ, algoSeq f W 2 x0 t =
      (fun _ => ((-1 : ℝ) ^ t) • e, fun _ => ((-1 : ℝ) ^ t) • e) := by
    intro t
    induction t with
    | zero =>
      simp only [algoSeq, pow_zero, one_smul]
      refine Prod.ext rfl ?_
      funext i
      exact hfgrad i e
    | succ t ih =>
      simp only [algoSeq, ih, algoStep]
      have hx_pt : ∀ i : Fin 2, (∑ j : Fin 2, W i j • ((-1 : ℝ) ^ t) • e) -
          (2 : ℝ) • ((-1 : ℝ) ^ t) • e = ((-1 : ℝ) ^ (t + 1)) • e := by
        intro i
        rw [hrow_const i]
        ext k
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [pow_succ]; ring
      refine Prod.ext (funext hx_pt) (funext fun i => ?_)
      dsimp only
      rw [hx_pt i, hrow_const i, hfgrad i, hfgrad i]
      ext k
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [pow_succ]; ring
  have hs_zero : ∀ t : ℕ,
      frobNorm (fun i => sSeq f W 2 x0 t i - gAvg f W 2 x0 t) = 0 := by
    intro t
    have hst : sSeq f W 2 x0 t = fun _ => ((-1 : ℝ) ^ t) • e := by
      simp only [sSeq, hseq t]
    have hxt : xSeq f W 2 x0 t = fun _ => ((-1 : ℝ) ^ t) • e := by
      simp only [xSeq, hseq t]
    have hg : gAvg f W 2 x0 t = ((-1 : ℝ) ^ t) • e := by
      unfold gAvg avgVec gradMat
      rw [hxt]
      have heq : (fun i : Fin 2 => gradient (f i) (((-1 : ℝ) ^ t) • e)) =
          fun _ => ((-1 : ℝ) ^ t) • e := by
        funext i; exact hfgrad i _
      rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    rw [hst, hg]
    simp [frobNorm, frobNormSq]
  have hs_lin : DecaysLinearly (fun t => frobNorm (fun i => sSeq f W 2 x0 t i - gAvg f W 2 x0 t)) :=
    ⟨1, by norm_num, 1 / 2, by norm_num, by norm_num, fun t => (hs_zero t).trans_le (by positivity)⟩
  have hx_lin := (hclaim 2 1 (by norm_num) G hconn W hW 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) f hsmooth hstr x0 0 hmin).1 hs_lin
  obtain ⟨C, _, κ, hκ0, hκ1, hx_bd⟩ := hx_lin
  have hx_const : ∀ t : ℕ,
      frobNorm (fun i => xSeq f W 2 x0 t i - (0 : Euc 1)) = Real.sqrt 2 := by
    intro t
    have hxt : xSeq f W 2 x0 t = fun _ => ((-1 : ℝ) ^ t) • e := by
      simp only [xSeq, hseq t]
    rw [hxt]
    unfold frobNorm frobNormSq
    simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, he_norm, Fin.sum_univ_two]
    norm_num
  have htend : Filter.Tendsto (fun t : ℕ => C * κ ^ t) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0.le hκ1).const_mul C
  have hle0 : Real.sqrt 2 ≤ 0 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds (x := Real.sqrt 2)) htend
      (Filter.Eventually.of_forall fun t : ℕ => (hx_const t).symm.trans_le (hx_bd t))
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

-- ============================================================================
-- Section D: 3x3 Matrix G(eta) Spectral Radius, Lemma 2, and Theorem 1
-- ============================================================================

private def gPoly (σ α β η ζ : ℝ) : ℝ :=
  ((ζ - σ - β * η) * (ζ - σ) - η * β * (η * β + 2)) * (ζ - lamConst α β η) - η ^ 3 * β ^ 3

private lemma gMat_char_eq (σ α β η ζ : ℝ)
    (h1 : ζ > σ) (h2 : ζ > lamConst α β η)
    (hη : 0 < η) (hβ : 0 < β) (hp : gPoly σ α β η ζ = 0) :
    let w : Fin 3 → ℝ := fun i =>
      match i with
      | 0 => (ζ - σ) * (ζ - lamConst α β η) / (η ^ 2 * β)
      | 1 => (ζ - lamConst α β η) / (η * β)
      | 2 => 1
    (∀ i, 0 < w i) ∧ (gMat σ α β η).mulVec w = ζ • w := by
  set lam := lamConst α β η
  set w : Fin 3 → ℝ := fun i =>
    match i with
    | 0 => (ζ - σ) * (ζ - lam) / (η ^ 2 * β)
    | 1 => (ζ - lam) / (η * β)
    | 2 => 1
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · dsimp [w]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    · dsimp [w]; exact div_pos (by linarith) (by positivity)
    · dsimp [w]; norm_num
  · ext i
    fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gMat, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, w, lam]
      dsimp only [gPoly] at hp
      field_simp
      try linarith

private lemma gMat_specRad_exists {σ α β η : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hη : 0 < η) :
    ∃ r : ℝ,
      max σ (lamConst α β η) < r ∧
      gPoly σ α β η r = 0 ∧
      (∀ μ : ℝ, r < μ → 0 < gPoly σ α β η μ) ∧
      specRad3 (gMat σ α β η) = r ∧
      ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ (gMat σ α β η).mulVec w = r • w := by
  set lam := lamConst α β η
  have hlam0 : 0 ≤ lam := le_trans (abs_nonneg _) (le_max_left _ _)
  set m := max σ lam
  set p := gPoly σ α β η
  have hp_cont : Continuous p := by
    unfold p gPoly
    fun_prop
  have hp_neg_at_m : p m < 0 := by
    unfold p gPoly
    by_cases h : σ ≤ lam
    · have hm : m = lam := max_eq_right h
      rw [hm]
      change ((lam - σ - β * η) * (lam - σ) - η * β * (η * β + 2)) * (lam - lam) - η ^ 3 * β ^ 3 < 0
      rw [sub_self, mul_zero, zero_sub]
      nlinarith [pow_pos hη 3, pow_pos hβ 3]
    · push_neg at h
      have hm : m = σ := max_eq_left h.le
      rw [hm]
      have hηβ_pos : 0 < η * β := mul_pos hη hβ
      have hf : (σ - σ - β * η) * (σ - σ) - η * β * (η * β + 2) < 0 := by nlinarith
      have hpos : 0 < σ - lam := sub_pos.mpr h
      nlinarith [pow_pos hη 3, pow_pos hβ 3]
  -- Quadratic factor p_0(ζ) = (ζ - σ - βη)(ζ - σ) - ηβ(ηβ + 2)
  set p0 : ℝ → ℝ := fun ζ => (ζ - σ - β * η) * (ζ - σ) - η * β * (η * β + 2)
  set r0 : ℝ := σ + (β * η + Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2
  have hdisc_pos : 0 < 5 * β ^ 2 * η ^ 2 + 8 * β * η := by positivity
  have hr0_gt : σ + β * η / 2 < r0 := by
    simp only [r0]; linarith [Real.sqrt_pos.mpr hdisc_pos]
  have hp0_r0 : p0 r0 = 0 := by
    have hsq : (Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) ^ 2 = 5 * β ^ 2 * η ^ 2 + 8 * β * η :=
      Real.sq_sqrt hdisc_pos.le
    dsimp only [p0, r0]; nlinarith
  have hp0_pos : ∀ ζ : ℝ, r0 < ζ → 0 < p0 ζ := by
    intro ζ hζ
    have hsq : (Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) ^ 2 = 5 * β ^ 2 * η ^ 2 + 8 * β * η :=
      Real.sq_sqrt hdisc_pos.le
    have : p0 ζ = (ζ - r0) * (ζ - (σ + (β * η - Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2)) := by
      dsimp only [p0, r0]; nlinarith
    rw [this]
    refine mul_pos (by linarith) ?_
    dsimp only [r0] at hζ
    linarith [Real.sqrt_pos.mpr hdisc_pos]
  set M := max m r0
  have hp_at_M : p M < 0 := by
    dsimp only [p]
    by_cases h1 : r0 ≤ m
    · have : M = m := max_eq_left h1; rw [this]; exact hp_neg_at_m
    · push_neg at h1
      have : M = r0 := max_eq_right h1.le
      rw [this]
      change p0 r0 * (r0 - lam) - η ^ 3 * β ^ 3 < 0
      rw [hp0_r0, zero_mul, zero_sub]
      nlinarith [pow_pos hη 3, pow_pos hβ 3]
  -- On [M, +∞), p(ζ) = p0(ζ)*(ζ - lam) - η³β³ is strictly increasing!
  have hp_strict : StrictMonoOn p (Set.Ici M) := by
    intro a ha b hb hab
    have hMa : M ≤ a := ha
    have hra : r0 ≤ a := (le_max_right m r0).trans hMa
    have hma : m ≤ a := (le_max_left m r0).trans hMa
    have hla : lam ≤ a := (le_max_right σ lam).trans hma
    have hp0_a : 0 ≤ p0 a := by
      by_cases h : a = r0
      · subst h; rw [hp0_r0]
      · exact (hp0_pos a (lt_of_le_of_ne hra (Ne.symm h))).le
    have hp0_lt : p0 a < p0 b := by
      dsimp only [p0]
      have hσa : σ ≤ a := (le_max_left σ lam).trans hma
      have h2 : 2 * a - 2 * σ - β * η > 0 := by
        have : σ + β * η / 2 < a := hr0_gt.trans_le hra
        linarith
      nlinarith
    change p0 a * (a - lam) - η ^ 3 * β ^ 3 < p0 b * (b - lam) - η ^ 3 * β ^ 3
    have hp0_b : 0 < p0 b := hp0_a.trans_lt hp0_lt
    have hsub_lt : a - lam < b - lam := by linarith
    have hsub_nn : 0 ≤ a - lam := by linarith
    nlinarith
  -- Find R > M with p(R) > 0
  have hbig : ∃ R : ℝ, M < R ∧ 0 < p R := by
    set R := M + 1 + η * β + η ^ 2 * β ^ 2 + η ^ 3 * β ^ 3
    have hMR : M < R := by simp only [R]; linarith [mul_pos hη hβ, mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos hβ), mul_pos (pow_pos hη 3) (pow_pos hβ 3)]
    refine ⟨R, hMR, ?_⟩
    have hrR : r0 < R := (le_max_right m r0).trans_lt hMR
    have hlR : lam < R := (le_max_right σ lam).trans_lt ((le_max_left m r0).trans_lt hMR)
    have h1 : 1 ≤ R - lam := by
      have : lam ≤ M := (le_max_right σ lam).trans (le_max_left m r0)
      simp only [R]; linarith [mul_pos hη hβ, mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos hβ), mul_pos (pow_pos hη 3) (pow_pos hβ 3)]
    have h2 : R - r0 ≥ η ^ 3 * β ^ 3 := by
      have : r0 ≤ M := le_max_right m r0
      simp only [R]; linarith [mul_pos hη hβ, mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos hβ)]
    have hp0big : p0 R > η ^ 3 * β ^ 3 := by
      have hsq : (Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) ^ 2 = 5 * β ^ 2 * η ^ 2 + 8 * β * η :=
        Real.sq_sqrt hdisc_pos.le
      have hRσ : R - σ ≥ 1 + η * β + η ^ 2 * β ^ 2 + η ^ 3 * β ^ 3 := by
        have : σ ≤ M := (le_max_left σ lam).trans (le_max_left m r0)
        simp only [R]; linarith
      have : R - σ - β * η ≥ 1 + η ^ 2 * β ^ 2 + η ^ 3 * β ^ 3 := by linarith
      dsimp only [p0]
      nlinarith [mul_pos hη hβ, sq_nonneg (η * β), pow_nonneg (mul_pos hη hβ).le 3,
        pow_nonneg (mul_pos hη hβ).le 4]
    change p0 R * (R - lam) - η ^ 3 * β ^ 3 > 0
    have hp0_nn : 0 ≤ p0 R := le_trans (by positivity) hp0big.le
    have hmul : p0 R * 1 ≤ p0 R * (R - lam) := mul_le_mul_of_nonneg_left h1 hp0_nn
    linarith
  obtain ⟨R, hMR, hpR⟩ := hbig
  have hivt := intermediate_value_Icc hMR.le hp_cont.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (p M) (p R) := ⟨hp_at_M.le, hpR.le⟩
  obtain ⟨r, ⟨hrM, hrR⟩, hpr⟩ := hivt h0_mem
  have hr_gt_m : m < r := by
    have : M < r := lt_of_le_of_ne hrM (fun heq => by rw [← heq] at hpr; linarith)
    exact (le_max_left m r0).trans_lt this
  have hp_pos_gt : ∀ μ : ℝ, r < μ → 0 < p μ := fun μ hμ => by
    rw [← hpr]
    exact hp_strict hrM (hrM.trans hμ.le) hμ
  -- Construct strictly positive eigenvector w with G w = r w
  obtain ⟨hw_pos, hGw⟩ := gMat_char_eq σ α β η r
    ((le_max_left σ lam).trans_lt hr_gt_m) ((le_max_right σ lam).trans_lt hr_gt_m)
    hη hβ hpr
  -- Show specRad3 (gMat σ α β η) = r via Collatz-Wielandt with w
  set w : Fin 3 → ℝ := fun i =>
    match i with
    | 0 => (r - σ) * (r - lam) / (η ^ 2 * β)
    | 1 => (r - lam) / (η * β)
    | 2 => 1
  have hr_pos : 0 < r := lt_of_le_of_lt (hσ.trans (le_max_left σ lam)) hr_gt_m
  have hG_nn : ∀ i j : Fin 3, 0 ≤ gMat σ α β η i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [gMat, Matrix.of_apply] <;> positivity
  have hspec_le : ∀ μ : ℂ, ∀ v : Fin 3 → ℂ, v ≠ 0 →
      ((gMat σ α β η).map Complex.ofReal).mulVec v = μ • v → ‖μ‖ ≤ r := by
    intro μ v hv heig
    have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ _⟩
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖ / w i) hne
    set t := ‖v i0‖ / w i0
    have ht_pos : 0 < t := by
      by_contra hnot
      push_neg at hnot
      have ht0 : t = 0 := le_antisymm hnot (div_nonneg (norm_nonneg _) (hw_pos i0).le)
      apply hv; ext i
      have hi : ‖v i‖ / w i ≤ 0 := (hi0_max i (Finset.mem_univ _)).trans_eq ht0
      have hv0 : ‖v i‖ ≤ 0 := (div_le_iff₀ (hw_pos i)).mp hi |>.trans_eq (zero_mul _)
      exact norm_le_zero_iff.mp hv0
    have hrow_i0 := congr_fun heig i0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow_i0
    have hnorm_eq : ‖μ‖ * ‖v i0‖ =
        ‖∑ j : Fin 3, (gMat σ α β η i0 j : ℂ) * v j‖ := by
      rw [← norm_mul, ← hrow_i0]
    have hnorm_le : ‖∑ j : Fin 3, (gMat σ α β η i0 j : ℂ) * v j‖ ≤ t * (r * w i0) := by
      calc ‖∑ j : Fin 3, (gMat σ α β η i0 j : ℂ) * v j‖
          ≤ ∑ j : Fin 3, ‖(gMat σ α β η i0 j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin 3, gMat σ α β η i0 j * ‖v j‖ :=
            Finset.sum_congr rfl fun j _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG_nn i0 j)]
        _ ≤ ∑ j : Fin 3, gMat σ α β η i0 j * (t * w j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              ((div_le_iff₀ (hw_pos j)).mp (hi0_max j (Finset.mem_univ _))) (hG_nn i0 j)
        _ = t * ∑ j : Fin 3, gMat σ α β η i0 j * w j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = t * (r * w i0) := by
            have := congr_fun hGw i0
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
            rw [this]
    have hvi0 : ‖v i0‖ = t * w i0 := by
      dsimp only [t]; field_simp [(hw_pos i0).ne']
    rw [hvi0] at hnorm_eq
    have htw_pos : 0 < t * w i0 := mul_pos ht_pos (hw_pos i0)
    nlinarith
  have hr_mem : r ∈ {s : ℝ | ∃ μ : ℂ, ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
      ((gMat σ α β η).map Complex.ofReal).mulVec v = μ • v ∧ s = ‖μ‖} := by
    refine ⟨(r : ℂ), fun i => (w i : ℂ), ?_, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 2
      simp [w] at this
    · ext i
      have hi := congr_fun hGw i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      exact_mod_cast hi
    · rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hspec_eq : specRad3 (gMat σ α β η) = r := by
    refine le_antisymm ?_ (le_csSup ⟨r, ?_⟩ hr_mem)
    · refine csSup_le ⟨r, hr_mem⟩ ?_
      rintro s ⟨μ, v, hv, heig, rfl⟩
      exact hspec_le μ v hv heig
    · rintro s ⟨μ, v, hv, heig, rfl⟩
      exact hspec_le μ v hv heig
  exact ⟨r, hr_gt_m, hpr, hp_pos_gt, hspec_eq, w, hw_pos, hGw⟩

-- Proof of Lemma 2 (lem:step_size)
theorem prove_claim_2 : claim_2 := by
  intro σ α β hσ0 hσ1 hα hαβ
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hbound : ∀ η : ℝ, 0 < η → η < 1 / β →
      specRad3 (gMat σ α β η) ≤
        max (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α)) := by
    intro η hη0 hη1
    have hηβ : η * β < 1 := by
      have := mul_lt_mul_of_pos_right hη1 hβ; field_simp at this; linarith
    have hlam : lamConst α β η = 1 - α * η := by
      unfold lamConst
      have h1 : 0 ≤ 1 - β * η := by linarith
      have h2 : 1 - β * η ≤ 1 - α * η := by nlinarith
      rw [abs_of_nonneg (h1.trans h2), abs_of_nonneg h1]
      exact max_eq_left h2
    obtain ⟨r, _, hpr, hp_pos_gt, hspec_eq, _⟩ := gMat_specRad_exists (α := α) hσ0 hβ hη0
    rw [hspec_eq]
    set ζStar := max (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))
    by_contra hgt
    push_neg at hgt
    -- It suffices to show 0 ≤ gPoly σ α β η ζStar!
    -- Wait: we know gPoly is ≥ 0 at ζStar and strictly increasing on [ζStar, ∞)
    have hp0_ge : ((ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2)) ≥
        (ζStar - σ - 3 * Real.sqrt (η * β)) ^ 2 := by
      have hsqrt_pos : 0 < Real.sqrt (η * β) := Real.sqrt_pos.mpr (mul_pos hη0 hβ)
      have hsq : (Real.sqrt (η * β)) ^ 2 = η * β := Real.sq_sqrt (mul_pos hη0 hβ).le
      have hroot : β * η + Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η) ≤ 6 * Real.sqrt (η * β) := by
        have h1 : β * η ≤ Real.sqrt (η * β) := by nlinarith
        have h2 : Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η) ≤ 5 * Real.sqrt (η * β) := by
          calc Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)
              ≤ Real.sqrt (25 * (η * β)) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 5 * Real.sqrt (η * β) := by
                rw [show (25 : ℝ) * (η * β) = 5 ^ 2 * (η * β) by ring,
                  Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        linarith
      have hratio : 1 ≤ Real.sqrt (β / α) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        simpa using (one_le_div hα).mpr hαβ
      have hζ_gt : σ + 3 * Real.sqrt (η * β) < ζStar := by
        have := le_max_right (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))
        nlinarith
      set d := 3 * Real.sqrt (η * β)
      have hdisc_pos : 0 ≤ 5 * β ^ 2 * η ^ 2 + 8 * β * η := by positivity
      have hs1 : Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η) ^ 2 = 5 * β ^ 2 * η ^ 2 + 8 * β * η :=
        Real.sq_sqrt hdisc_pos
      have hfac : ∀ z : ℝ, (z - σ - β * η) * (z - σ) - η * β * (η * β + 2) =
          (z - (σ + (β * η + Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2)) *
          (z - (σ + (β * η - Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2)) := by
        intro z; nlinarith
      rw [hfac ζStar]
      have hf1 : ζStar - σ - d ≤
          ζStar - (σ + (β * η + Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2) := by
        dsimp only [d]; linarith
      have hf2 : ζStar - σ - d ≤
          ζStar - (σ + (β * η - Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2) := by
        have hnn_s : 0 ≤ Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η) := Real.sqrt_nonneg _
        dsimp only [d]; linarith
      nlinarith
    have hdiff_ge : 2 * Real.sqrt (η * β) * Real.sqrt (β / α) ≤
        ζStar - σ - 3 * Real.sqrt (η * β) := by
      have h1 := le_max_right (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))
      have hratio : 1 ≤ Real.sqrt (β / α) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        simpa using (one_le_div hα).mpr hαβ
      nlinarith [Real.sqrt_nonneg (η * β)]
    have hlam_diff : α * η / 2 ≤ ζStar - lamConst α β η := by
      rw [hlam]
      have := le_max_left (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))
      linarith
    have hsq_ge : 4 * η * β ^ 2 / α ≤ (ζStar - σ - 3 * Real.sqrt (η * β)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hdiff_ge 2
      have h2 : (2 * Real.sqrt (η * β) * Real.sqrt (β / α)) ^ 2 = 4 * η * β ^ 2 / α := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hη0 hβ).le, Real.sq_sqrt (by positivity)]
        field_simp; ring
      linarith
    have hpoly_nn : 0 ≤ gPoly σ α β η ζStar := by
      unfold gPoly
      have hp0_star : 4 * η * β ^ 2 / α ≤
          (ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2) :=
        hsq_ge.trans hp0_ge
      have hprod : 2 * η ^ 2 * β ^ 2 ≤
          ((ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2)) *
          (ζStar - lamConst α β η) := by
        calc 2 * η ^ 2 * β ^ 2 = (4 * η * β ^ 2 / α) * (α * η / 2) := by field_simp; ring
          _ ≤ ((ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2)) *
              (ζStar - lamConst α β η) :=
              mul_le_mul hp0_star hlam_diff (by positivity) (le_trans (by positivity) hp0_star)
      have hη3 : η ^ 3 * β ^ 3 ≤ 2 * η ^ 2 * β ^ 2 := by nlinarith [sq_nonneg (η * β)]
      linarith
    -- Since gPoly is strictly increasing on [ζStar, ∞) and ≥ 0 at ζStar, gPoly(r) > 0, contradiction!
    have hinc : gPoly σ α β η ζStar < gPoly σ α β η r := by
      have hratio : 1 ≤ Real.sqrt (β / α) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        simpa using (one_le_div hα).mpr hαβ
      have hζ_gt : σ + 3 * Real.sqrt (η * β) < ζStar := by
        have := le_max_right (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))
        nlinarith [Real.sqrt_pos.mpr (mul_pos hη0 hβ)]
      have hsqrt_pos : 0 < Real.sqrt (η * β) := Real.sqrt_pos.mpr (mul_pos hη0 hβ)
      have hsq_ηβ : Real.sqrt (η * β) ^ 2 = η * β := Real.sq_sqrt (mul_pos hη0 hβ).le
      have hp0_star_pos : 0 < (ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2) :=
        lt_of_lt_of_le (by positivity) (hsq_ge.trans hp0_ge)
      have hp0_inc : (ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2) <
          (r - σ - β * η) * (r - σ) - η * β * (η * β + 2) := by
        have : β * η ≤ Real.sqrt (η * β) := by nlinarith
        nlinarith
      have hprod_inc : ((ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2)) *
            (ζStar - lamConst α β η) <
          ((r - σ - β * η) * (r - σ) - η * β * (η * β + 2)) * (r - lamConst α β η) :=
        mul_lt_mul hp0_inc (by linarith : ζStar - lamConst α β η ≤ r - lamConst α β η)
          (lt_of_lt_of_le (by positivity) hlam_diff)
          (lt_trans hp0_star_pos hp0_inc).le
      dsimp only [gPoly]
      linarith only [hprod_inc]
    linarith
  refine ⟨hbound, ?_⟩
  set η0 := (α / β ^ 2) * ((1 - σ) / 6) ^ 2
  have hη0_pos : 0 < η0 := by positivity
  have hη0_lt : η0 < 1 / β := by
    have : η0 * β < 1 := by
      dsimp only [η0]
      have h1 : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
      have h2 : ((1 - σ) / 6) ^ 2 < 1 := by nlinarith
      have : (α / β ^ 2) * ((1 - σ) / 6) ^ 2 * β = (α / β) * ((1 - σ) / 6) ^ 2 := by
        field_simp
      rw [this]; nlinarith
    rw [lt_div_iff₀ hβ]; exact this
  have h1 := hbound η0 hη0_pos hη0_lt
  have hterm1 : 1 - α * η0 / 2 = 1 - (1 / 2) * ((α / β) * ((1 - σ) / 6)) ^ 2 := by
    dsimp only [η0]; field_simp
  have hterm2 : σ + 5 * Real.sqrt (η0 * β) * Real.sqrt (β / α) = σ + 5 * ((1 - σ) / 6) := by
    have : Real.sqrt (η0 * β) * Real.sqrt (β / α) = (1 - σ) / 6 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hsimp : η0 * β * (β / α) = ((1 - σ) / 6) ^ 2 := by
        dsimp only [η0]; field_simp
      rw [hsimp, Real.sqrt_sq (by linarith)]
    linarith
  rw [hterm1, hterm2] at h1
  have hmax_eq : max (1 - (1 / 2) * ((α / β) * ((1 - σ) / 6)) ^ 2) (σ + 5 * ((1 - σ) / 6)) =
      1 - (1 / 2) * ((α / β) * ((1 - σ) / 6)) ^ 2 := by
    refine max_eq_left ?_
    have hαβ1 : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
    have hsq1 : ((α / β) * ((1 - σ) / 6)) ^ 2 ≤ ((1 - σ) / 6) ^ 2 := by
      have : (α / β) * ((1 - σ) / 6) ≤ (1 - σ) / 6 := by nlinarith
      exact pow_le_pow_left₀ (by positivity) this 2
    nlinarith
  rw [hmax_eq] at h1
  exact ⟨h1, by
    have : 0 < (1 / 2 : ℝ) * ((α / β) * ((1 - σ) / 6)) ^ 2 := by positivity
    linarith⟩

-- Proof of Theorem 1 (thm:str_cvx)
theorem prove_claim_1 : claim_1 := by
  intro n N hn G hconn W hW α β η hα hβ hη f hsmooth hstr x0 xStar hmin σ r hr
  have hσ0 := spectralNormDiff_nonneg hn (consensus_nonneg hW) hW.2.1 hW.2.2
  obtain ⟨r0, hr_gt_m, _, _, hspec_eq, w, hw_pos, hGw⟩ :=
    gMat_specRad_exists (σ := σ) (α := α) hσ0 hβ hη
  have hr_lt : r0 < 1 := by
    have : r = r0 := hspec_eq
    linarith
  have hr_pos : 0 < r0 := lt_of_le_of_lt (hσ0.trans (le_max_left _ _)) hr_gt_m
  have hlam_lt : lamConst α β η < 1 := (le_max_right σ _).trans_lt (hr_gt_m.trans hr_lt)
  have hη_lt : η < 2 / β := by
    have h1 : |1 - β * η| < 1 := (le_max_right _ _).trans_lt hlam_lt
    rw [abs_lt] at h1
    rw [lt_div_iff₀ hβ]; linarith
  have hfavg_sm := isSmooth_avgObj hn hsmooth
  have hfavg_str := isStronglyConvex_avgObj hn hstr
  have hgz : gradient (avgObj f) xStar = 0 := grad_zero_of_isMinOn hfavg_sm.1 hmin
  -- Define the 3-component error vector z(k)
  set z : ℕ → Fin 3 → ℝ := fun k i =>
    match i with
    | 0 => frobNorm (fun j => sSeq f W η x0 k j - gAvg f W η x0 k)
    | 1 => frobNorm (fun j => xSeq f W η x0 k j - xBar f W η x0 k)
    | 2 => Real.sqrt (n : ℝ) * ‖xBar f W η x0 k - xStar‖
  have hz_nn : ∀ k i, 0 ≤ z k i := by
    intro k i; fin_cases i
    · exact frobNorm_nonneg _
    · exact frobNorm_nonneg _
    · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  -- One-step matrix inequality z(k+1) ≤ G(η) z(k)
  have hstep : ∀ k : ℕ, ∀ i : Fin 3, z (k + 1) i ≤ (gMat σ α β η).mulVec (z k) i := by
    intro k i
    have hs1 := step_s_err_bound (η := η) (x0 := x0) hn hW hβ.le hsmooth k
    have hx1 := step_x_err_bound (f := f) (η := η) (x0 := x0) hn hW hη.le k
    have hxd := step_x_diff_bound (f := f) (η := η) (x0 := x0) hW hη.le k
    have hg_h : ‖gAvg f W η x0 k - hGrad f W η x0 k‖ ≤
        β * (1 / Real.sqrt (n : ℝ)) * frobNorm (fun j => xSeq f W η x0 k j - xBar f W η x0 k) :=
      (prove_claim_8 n N hn W β η hβ.le f hsmooth x0).2.2 k
    have h_norm : ‖hGrad f W η x0 k‖ ≤ β * ‖xBar f W η x0 k - xStar‖ := by
      unfold hGrad
      have := hfavg_sm.2 (xBar f W η x0 k) xStar
      rwa [hgz, sub_zero] at this
    have hg_norm : Real.sqrt (n : ℝ) * ‖gAvg f W η x0 k‖ ≤
        β * frobNorm (fun j => xSeq f W η x0 k j - xBar f W η x0 k) +
        β * (Real.sqrt (n : ℝ) * ‖xBar f W η x0 k - xStar‖) := by
      have htri : ‖gAvg f W η x0 k‖ ≤
          ‖gAvg f W η x0 k - hGrad f W η x0 k‖ + ‖hGrad f W η x0 k‖ := by
        simpa [sub_add_cancel] using norm_add_le (gAvg f W η x0 k - hGrad f W η x0 k) (hGrad f W η x0 k)
      have hsq_pos : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have h1 : Real.sqrt (n : ℝ) * ‖gAvg f W η x0 k - hGrad f W η x0 k‖ ≤
          β * frobNorm (fun j => xSeq f W η x0 k j - xBar f W η x0 k) := by
        have := mul_le_mul_of_nonneg_left hg_h (Real.sqrt_nonneg (n : ℝ))
        have hsimp : Real.sqrt (n : ℝ) * (β * (1 / Real.sqrt (n : ℝ)) *
            frobNorm (fun j => xSeq f W η x0 k j - xBar f W η x0 k)) =
            β * frobNorm (fun j => xSeq f W η x0 k j - xBar f W η x0 k) := by field_simp
        linarith
      have h2 := mul_le_mul_of_nonneg_left h_norm (Real.sqrt_nonneg (n : ℝ))
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gMat, Matrix.of_apply, z]
      have hxd' := mul_le_mul_of_nonneg_left hxd hβ.le
      have hgn' := mul_le_mul_of_nonneg_left hg_norm (mul_nonneg hβ.le hη.le)
      linarith
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gMat, Matrix.of_apply, z]
      linarith
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gMat, Matrix.of_apply, z]
      have hxb := (prove_claim_7 n N hn W hW.2.1 η f x0 k).2
      have hsplit : xBar f W η x0 (k + 1) - xStar =
          (xBar f W η x0 k - η • hGrad f W η x0 k - xStar) -
          η • (gAvg f W η x0 k - hGrad f W η x0 k) := by
        rw [hxb.1, hxb.2, smul_sub]; abel
      have h1 : ‖xBar f W η x0 (k + 1) - xStar‖ ≤
          lamConst α β η * ‖xBar f W η x0 k - xStar‖ +
          η * ‖gAvg f W η x0 k - hGrad f W η x0 k‖ := by
        rw [hsplit]
        have hEqG : hGrad f W η x0 k = gradient (avgObj f) (xBar f W η x0 k) := rfl
        have hgd : ‖xBar f W η x0 k - η • hGrad f W η x0 k - xStar‖ ≤
            lamConst α β η * ‖xBar f W η x0 k - xStar‖ := by
          rw [hEqG]
          exact prove_claim_10 N α β η hα hβ hη hη_lt (avgObj f) xStar hfavg_str hfavg_sm hmin
            (xBar f W η x0 k)
        have ht := norm_sub_le (xBar f W η x0 k - η • hGrad f W η x0 k - xStar)
          (η • (gAvg f W η x0 k - hGrad f W η x0 k))
        have hsm : ‖η • (gAvg f W η x0 k - hGrad f W η x0 k)‖ =
            η * ‖gAvg f W η x0 k - hGrad f W η x0 k‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη.le]
        exact ht.trans (add_le_add hgd hsm.le)
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n : ℝ))
      have hsq_pos : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have hgh' : Real.sqrt (n : ℝ) * (η * ‖gAvg f W η x0 k - hGrad f W η x0 k‖) ≤
          η * β * frobNorm (fun j => xSeq f W η x0 k j - xBar f W η x0 k) := by
        have := mul_le_mul_of_nonneg_left hg_h (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hη.le)
        have hsimp : Real.sqrt (n : ℝ) * η * (β * (1 / Real.sqrt (n : ℝ)) *
            frobNorm (fun j => xSeq f W η x0 k j - xBar f W η x0 k)) =
            η * β * frobNorm (fun j => xSeq f W η x0 k j - xBar f W η x0 k) := by field_simp
        linarith
      linarith
  -- Bound z(k) ≤ C0 * r^k * w by induction using G w = r w and w > 0!
  set C0 : ℝ := 1 + max (z 0 0 / w 0) (max (z 0 1 / w 1) (z 0 2 / w 2))
  have hC0_pos : 0 < C0 := by
    have : 0 ≤ z 0 0 / w 0 := div_nonneg (hz_nn 0 0) (hw_pos 0).le
    have := le_max_left (z 0 0 / w 0) (max (z 0 1 / w 1) (z 0 2 / w 2))
    linarith
  have hG_nn : ∀ i j : Fin 3, 0 ≤ gMat σ α β η i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [gMat, Matrix.of_apply] <;>
      first | exact le_trans (abs_nonneg _) (le_max_left _ _) | positivity
  have hz_le : ∀ k : ℕ, ∀ i : Fin 3, z k i ≤ C0 * r0 ^ k * w i := by
    intro k
    induction k with
    | zero =>
      intro i
      simp only [pow_zero, mul_one]
      have hratio : z 0 i / w i ≤ C0 := by
        fin_cases i
        · change z 0 0 / w 0 ≤ C0
          linarith [le_max_left (z 0 0 / w 0) (max (z 0 1 / w 1) (z 0 2 / w 2))]
        · change z 0 1 / w 1 ≤ C0
          linarith [(le_max_left (z 0 1 / w 1) (z 0 2 / w 2)).trans
            (le_max_right (z 0 0 / w 0) _)]
        · change z 0 2 / w 2 ≤ C0
          linarith [(le_max_right (z 0 1 / w 1) (z 0 2 / w 2)).trans
            (le_max_right (z 0 0 / w 0) _)]
      exact (div_le_iff₀ (hw_pos i)).mp hratio
    | succ k ih =>
      intro i
      calc z (k + 1) i ≤ (gMat σ α β η).mulVec (z k) i := hstep k i
        _ = ∑ j : Fin 3, gMat σ α β η i j * z k j := rfl
        _ ≤ ∑ j : Fin 3, gMat σ α β η i j * (C0 * r0 ^ k * w j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hG_nn i j)
        _ = C0 * r0 ^ k * ∑ j : Fin 3, gMat σ α β η i j * w j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = C0 * r0 ^ k * (r0 * w i) := by
            have := congr_fun hGw i
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
            rw [this]
        _ = C0 * r0 ^ (k + 1) * w i := by rw [pow_succ]; ring
  have hreq : r = r0 := hspec_eq
  rw [hreq]
  intro i
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hxb_bd : ∀ t, ‖xBar f W η x0 t - xStar‖ ≤ (C0 * w 2 / Real.sqrt (n : ℝ)) * r0 ^ t := by
    intro t
    have h := hz_le t 2
    change Real.sqrt (n : ℝ) * ‖xBar f W η x0 t - xStar‖ ≤ C0 * r0 ^ t * w 2 at h
    rw [show (C0 * w 2 / Real.sqrt (n : ℝ)) * r0 ^ t = (C0 * r0 ^ t * w 2) / Real.sqrt (n : ℝ) by ring]
    exact (le_div_iff₀ hsq_pos).mpr (by linarith)
  have hx_bd : ∀ t, ‖xSeq f W η x0 t i - xBar f W η x0 t‖ ≤ (C0 * w 1) * r0 ^ t := fun t =>
    (norm_row_le_frobNorm (fun j => xSeq f W η x0 t j - xBar f W η x0 t) i).trans
      (by simpa [z, mul_comm, mul_left_comm, mul_assoc] using hz_le t 1)
  have hs_bd : ∀ t, ‖sSeq f W η x0 t i - gAvg f W η x0 t‖ ≤ (C0 * w 0) * r0 ^ t := fun t =>
    (norm_row_le_frobNorm (fun j => sSeq f W η x0 t j - gAvg f W η x0 t) i).trans
      (by simpa [z, mul_comm, mul_left_comm, mul_assoc] using hz_le t 0)
  refine ⟨⟨C0 * w 2 / Real.sqrt (n : ℝ), div_pos (mul_pos hC0_pos (hw_pos 2)) hsq_pos, hxb_bd⟩,
          ⟨C0 * w 1, mul_pos hC0_pos (hw_pos 1), hx_bd⟩,
          ⟨C0 * w 0, mul_pos hC0_pos (hw_pos 0), hs_bd⟩, ?_⟩
  set Cx : ℝ := C0 * w 1
  set Cb : ℝ := C0 * w 2 / Real.sqrt (n : ℝ)
  refine ⟨β * Cb ^ 2 + β * Cx ^ 2, add_pos (mul_pos hβ (sq_pos_of_pos (div_pos (mul_pos hC0_pos (hw_pos 2)) hsq_pos))) (mul_pos hβ (sq_pos_of_pos (mul_pos hC0_pos (hw_pos 1)))), fun t => ?_⟩
  have hf1 : avgObj f (xBar f W η x0 t) - avgObj f xStar ≤
      (β / 2) * ‖xBar f W η x0 t - xStar‖ ^ 2 := by
    have h := smooth_quad_upper hfavg_sm xStar (xBar f W η x0 t)
    rw [hgz, inner_zero_left, add_zero] at h
    linarith
  have hf2 : avgObj f (xSeq f W η x0 t i) - avgObj f (xBar f W η x0 t) ≤
      (β / 2) * ‖xBar f W η x0 t - xStar‖ ^ 2 + β * ‖xSeq f W η x0 t i - xBar f W η x0 t‖ ^ 2 := by
    have h := smooth_quad_upper hfavg_sm (xBar f W η x0 t) (xSeq f W η x0 t i)
    have hcs := real_inner_le_norm (gradient (avgObj f) (xBar f W η x0 t))
      (xSeq f W η x0 t i - xBar f W η x0 t)
    have hgn : ‖gradient (avgObj f) (xBar f W η x0 t)‖ ≤ β * ‖xBar f W η x0 t - xStar‖ := by
      have := hfavg_sm.2 (xBar f W η x0 t) xStar
      rwa [hgz, sub_zero] at this
    have ham : ‖gradient (avgObj f) (xBar f W η x0 t)‖ * ‖xSeq f W η x0 t i - xBar f W η x0 t‖ ≤
        (1 / (2 * β)) * ‖gradient (avgObj f) (xBar f W η x0 t)‖ ^ 2 +
        (β / 2) * ‖xSeq f W η x0 t i - xBar f W η x0 t‖ ^ 2 := by
      have : 0 ≤ (‖gradient (avgObj f) (xBar f W η x0 t)‖ -
          β * ‖xSeq f W η x0 t i - xBar f W η x0 t‖) ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / (2 * β))
      have hsimp : (1 / (2 * β)) * ((‖gradient (avgObj f) (xBar f W η x0 t)‖ -
          β * ‖xSeq f W η x0 t i - xBar f W η x0 t‖) ^ 2) =
          (1 / (2 * β)) * ‖gradient (avgObj f) (xBar f W η x0 t)‖ ^ 2 -
          ‖gradient (avgObj f) (xBar f W η x0 t)‖ * ‖xSeq f W η x0 t i - xBar f W η x0 t‖ +
          (β / 2) * ‖xSeq f W η x0 t i - xBar f W η x0 t‖ ^ 2 := by field_simp; ring
      linarith
    have hgsq : (1 / (2 * β)) * ‖gradient (avgObj f) (xBar f W η x0 t)‖ ^ 2 ≤
        (β / 2) * ‖xBar f W η x0 t - xStar‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hgn 2
      rw [mul_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * β))
      have hsimp : (1 / (2 * β)) * (β ^ 2 * ‖xBar f W η x0 t - xStar‖ ^ 2) =
          (β / 2) * ‖xBar f W η x0 t - xStar‖ ^ 2 := by field_simp
      linarith
    linarith
  have hsq_b : ‖xBar f W η x0 t - xStar‖ ^ 2 ≤ Cb ^ 2 * (r0 ^ 2) ^ t := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hxb_bd t) 2
    rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul] at this
    exact this
  have hsq_x : ‖xSeq f W η x0 t i - xBar f W η x0 t‖ ^ 2 ≤ Cx ^ 2 * (r0 ^ 2) ^ t := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hx_bd t) 2
    rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul] at this
    exact this
  change avgObj f (xSeq f W η x0 t i) - avgObj f xStar ≤ (β * Cb ^ 2 + β * Cx ^ 2) * (r0 ^ 2) ^ t
  nlinarith only [hf1, hf2, hsq_b, hsq_x, hβ]

-- ============================================================================
-- Section E: Non-Strongly Convex Analysis (Theorem 3, Corollary 4, Corollary 5)
-- ============================================================================

-- 4-line sharp convolution L2 bound: ∑_{k=0}^t (∑_{l=0}^k θ^{k-l} b_l)² ≤ (1/(1-θ)²) ∑_{l=0}^t b_l²
private lemma conv_l2_bound {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (b : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1),
        (∑ l ∈ Finset.range (k + 1), θ ^ (k - l) * b l) ^ 2 ≤
      (1 / (1 - θ) ^ 2) * ∑ l ∈ Finset.range (t + 1), (b l) ^ 2 := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), θ ^ j ≤ 1 / (1 - θ) := by
    intro m
    have h := geom_sum_eq (ne_of_lt hθ1) (m + 1)
    rw [h]
    have hnum : 1 - θ ^ (m + 1) ≤ 1 := by linarith [pow_nonneg hθ0 (m + 1)]
    have heq : (θ ^ (m + 1) - 1) / (θ - 1) = (1 - θ ^ (m + 1)) / (1 - θ) := by
      have : θ - 1 ≠ 0 := by linarith
      have : 1 - θ ≠ 0 := by linarith
      field_simp; ring
    rw [heq]
    exact div_le_div_of_nonneg_right hnum h1θ.le
  have hcs_k : ∀ k : ℕ,
      (∑ l ∈ Finset.range (k + 1), θ ^ (k - l) * b l) ^ 2 ≤
        (1 / (1 - θ)) * ∑ l ∈ Finset.range (k + 1), θ ^ (k - l) * (b l) ^ 2 := by
    intro k
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
      (fun l => Real.sqrt (θ ^ (k - l)))
      (fun l => Real.sqrt (θ ^ (k - l)) * b l)
    have hl : ∑ l ∈ Finset.range (k + 1),
        Real.sqrt (θ ^ (k - l)) * (Real.sqrt (θ ^ (k - l)) * b l) =
        ∑ l ∈ Finset.range (k + 1), θ ^ (k - l) * b l :=
      Finset.sum_congr rfl fun l _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hθ0 _)]
    have hr1 : ∑ l ∈ Finset.range (k + 1), (Real.sqrt (θ ^ (k - l))) ^ 2 =
        ∑ l ∈ Finset.range (k + 1), θ ^ (k - l) :=
      Finset.sum_congr rfl fun l _ => Real.sq_sqrt (pow_nonneg hθ0 _)
    have hr2 : ∑ l ∈ Finset.range (k + 1), (Real.sqrt (θ ^ (k - l)) * b l) ^ 2 =
        ∑ l ∈ Finset.range (k + 1), θ ^ (k - l) * (b l) ^ 2 :=
      Finset.sum_congr rfl fun l _ => by
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hθ0 _)]
    rw [hl, hr1, hr2] at h
    have hrev : ∑ l ∈ Finset.range (k + 1), θ ^ (k - l) =
        ∑ j ∈ Finset.range (k + 1), θ ^ j := by
      refine Finset.sum_bij (fun l _ => k - l) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_range] at hl ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hgeom k)
      (Finset.sum_nonneg fun l _ => mul_nonneg (pow_nonneg hθ0 _) (sq_nonneg _)))
  calc ∑ k ∈ Finset.range (t + 1),
        (∑ l ∈ Finset.range (k + 1), θ ^ (k - l) * b l) ^ 2
      ≤ ∑ k ∈ Finset.range (t + 1),
          (1 / (1 - θ)) * ∑ l ∈ Finset.range (k + 1), θ ^ (k - l) * (b l) ^ 2 :=
        Finset.sum_le_sum fun k _ => hcs_k k
    _ = (1 / (1 - θ)) *
          ∑ k ∈ Finset.range (t + 1), ∑ l ∈ Finset.range (k + 1), θ ^ (k - l) * (b l) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / (1 - θ)) *
          ∑ l ∈ Finset.range (t + 1), (b l) ^ 2 *
            ∑ k ∈ Finset.Ico l (t + 1), θ ^ (k - l) := by
        congr 1
        have h1 : ∀ k ∈ Finset.range (t + 1),
            ∑ l ∈ Finset.range (k + 1), θ ^ (k - l) * (b l) ^ 2 =
            ∑ l ∈ Finset.range (t + 1), (if l ≤ k then θ ^ (k - l) * (b l) ^ 2 else 0) := by
          intro k hk
          rw [← Finset.sum_filter]
          congr 1; ext l
          simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢
          omega
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hflt : (Finset.range (t + 1)).filter (fun k => l ≤ k) = Finset.Ico l (t + 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hflt]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (1 / (1 - θ)) * ∑ l ∈ Finset.range (t + 1), (b l) ^ 2 * (1 / (1 - θ)) := by
        gcongr with l hl
        have hshift : ∑ k ∈ Finset.Ico l (t + 1), θ ^ (k - l) =
            ∑ j ∈ Finset.range (t - l + 1), θ ^ j := by
          refine Finset.sum_bij (fun k _ => k - l) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            have hl' : l < t + 1 := Finset.mem_range.mp hl
            exact ⟨l + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hshift]
        exact hgeom (t - l)
    _ = (1 / (1 - θ) ^ 2) * ∑ l ∈ Finset.range (t + 1), (b l) ^ 2 := by
        rw [← Finset.sum_mul]
        field_simp

-- Helper for Theorem 3: consensus error L2 sum bound via 2x2 diagonalization
private lemma nsc_sum_v_sq {n N : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsConsensusMatrix G W) {β η : ℝ} (hβ : 0 < β)
    (hη0 : 0 < η) {f : Fin n → Euc N → ℝ} (hsmooth : ∀ i, IsSmooth β (f i))
    (x0 : Fin n → Euc N) (hη : η ≤ (1 - spectralNormDiff W) ^ 2 / (160 * β)) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (frobNorm (fun i => xSeq f W η x0 k i - xBar f W η x0 k)) ^ 2 ≤
      (3 / (1 - (1 + spectralNormDiff W) / 2) ^ 2) *
        (((1 / β) * frobNorm (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0) +
          2 * frobNorm (fun i => xSeq f W η x0 0 i - xBar f W η x0 0)) ^ 2 +
         (η * Real.sqrt (n : ℝ)) ^ 2 * ∑ l ∈ Finset.range t, ‖gAvg f W η x0 l‖ ^ 2) := by
  have hσ0 := spectralNormDiff_nonneg hn (consensus_nonneg hW) hW.2.1 hW.2.2
  have hσ1 := spectralNormDiff_lt_one hn hconn hW
  set σ : ℝ := spectralNormDiff W
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hηβ_le : η * β ≤ (1 - σ) ^ 2 / 160 := by
    have := mul_le_mul_of_nonneg_right hη hβ.le
    have hsimp : (1 - σ) ^ 2 / (160 * β) * β = (1 - σ) ^ 2 / 160 := by field_simp
    linarith
  have hηβ_lt1 : η * β < 1 := by nlinarith
  set θ : ℝ := (1 + σ) / 2
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith only [hσ0]
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith only [hσ1]
  set A1 : ℝ := (1 / β) * frobNorm (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0) +
      2 * frobNorm (fun i => xSeq f W η x0 0 i - xBar f W η x0 0)
  set A2 : ℝ := η * Real.sqrt (n : ℝ)
  have hA1_nn : 0 ≤ A1 := add_nonneg (mul_nonneg (by positivity) (frobNorm_nonneg _))
    (mul_nonneg (by norm_num) (frobNorm_nonneg _))
  have hA2_nn : 0 ≤ A2 := by positivity
  set Δ : ℝ := Real.sqrt (η ^ 2 * β ^ 2 + 8 * η * β)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hΔ_sq : Δ ^ 2 = η ^ 2 * β ^ 2 + 8 * η * β := Real.sq_sqrt (by positivity)
  set θ1 : ℝ := (2 * σ + η * β - Δ) / 2
  set θ2 : ℝ := (2 * σ + η * β + Δ) / 2
  have hθ2_le : θ2 ≤ θ := by
    have hΔ_le : Δ ≤ 3 * Real.sqrt (η * β) := by
      calc Δ = Real.sqrt (η ^ 2 * β ^ 2 + 8 * η * β) := rfl
        _ ≤ Real.sqrt (9 * (η * β)) := Real.sqrt_le_sqrt (by nlinarith only [hηβ_lt1, mul_pos hη0 hβ])
        _ = 3 * Real.sqrt (η * β) := by
            rw [show (9 : ℝ) * (η * β) = 3 ^ 2 * (η * β) by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq_le : Real.sqrt (η * β) ≤ (1 - σ) / 10 := by
      rw [Real.sqrt_le_left (by linarith only [h1σ])]
      nlinarith only [hηβ_le, h1σ]
    have hηβ_lin : η * β ≤ (1 - σ) / 10 := by
      nlinarith only [hηβ_le, h1σ, hσ0]
    dsimp only [θ2, θ]; linarith only [hΔ_le, hsq_le, hηβ_lin, h1σ]
  have hθ1_ge : -θ ≤ θ1 := by
    have hΔ_le : Δ ≤ 1 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have h1σ_le1 : 1 - σ ≤ 1 := by linarith only [hσ0]
      have hηβ_small : η * β ≤ 1 / 160 := by
        have hsq : (1 - σ) ^ 2 ≤ 1 := by nlinarith only [h1σ, h1σ_le1]
        linarith only [hηβ_le, hsq]
      nlinarith only [hηβ_small, mul_pos hη0 hβ]
    dsimp only [θ1, θ]; linarith only [hΔ_le, hσ0, mul_pos hη0 hβ]
  set u : ℕ → ℝ := fun k => frobNorm (fun i => sSeq f W η x0 k i - gAvg f W η x0 k)
  set v : ℕ → ℝ := fun k => frobNorm (fun i => xSeq f W η x0 k i - xBar f W η x0 k)
  set gn : ℕ → ℝ := fun k => ‖gAvg f W η x0 k‖
  let recUV : ℕ → ℝ × ℝ := Nat.rec (u 0, v 0) fun k p =>
    ((σ + β * η) * p.1 + 2 * β * p.2 + η * β * Real.sqrt (n : ℝ) * gn k,
     η * p.1 + σ * p.2)
  have hle_UV : ∀ k : ℕ, u k ≤ (recUV k).1 ∧ v k ≤ (recUV k).2 := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
      have hs1 := step_s_err_bound (η := η) (x0 := x0) hn hW hβ.le hsmooth k
      have hx1 := step_x_err_bound (f := f) (η := η) (x0 := x0) hn hW hη0.le k
      have hxd := step_x_diff_bound (f := f) (η := η) (x0 := x0) hW hη0.le k
      change u (k + 1) ≤ _ ∧ v (k + 1) ≤ _
      dsimp only [recUV]
      refine ⟨?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left hxd hβ.le
        have h2 := mul_le_mul_of_nonneg_left ih.1 (by positivity : 0 ≤ σ + β * η)
        have h3 := mul_le_mul_of_nonneg_left ih.2 (by positivity : 0 ≤ 2 * β)
        change u (k + 1) ≤ σ * u k + β * _ at hs1
        change v (k + 1) ≤ σ * v k + η * u k at hx1
        change _ ≤ 2 * v k + η * u k + η * Real.sqrt (n : ℝ) * gn k at hxd
        linarith
      · have h2 := mul_le_mul_of_nonneg_left ih.1 hη0.le
        have h3 := mul_le_mul_of_nonneg_left ih.2 hσ0
        change v (k + 1) ≤ σ * v k + η * u k at hx1
        linarith
  set c1 : ℝ := (η * β - Δ) / (2 * η)
  set c2 : ℝ := (η * β + Δ) / (2 * η)
  have hc_diff : c2 - c1 = Δ / η := by simp [c1, c2]; field_simp; ring
  have hc1_eig : (σ + β * η) * c1 + 2 * β = θ1 * c1 ∧ η * c1 + σ = θ1 := by
    constructor
    · dsimp only [c1, θ1]; field_simp; nlinarith [hΔ_sq]
    · dsimp only [c1, θ1]; field_simp; ring
  have hc2_eig : (σ + β * η) * c2 + 2 * β = θ2 * c2 ∧ η * c2 + σ = θ2 := by
    constructor
    · dsimp only [c2, θ2]; field_simp; nlinarith [hΔ_sq]
    · dsimp only [c2, θ2]; field_simp; ring
  set αs : ℕ → ℝ := fun k => ((recUV k).2 * c2 - (recUV k).1) * (η / Δ)
  set βs : ℕ → ℝ := fun k => ((recUV k).1 - (recUV k).2 * c1) * (η / Δ)
  have hUV_eq : ∀ k : ℕ, (recUV k).2 = αs k + βs k := by
    intro k; dsimp only [αs, βs]; field_simp; simp only [c1, c2]; field_simp; ring
  have hα_step : ∀ k : ℕ, αs (k + 1) = θ1 * αs k - (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) * gn k := by
    intro k; conv_lhs => dsimp only [αs, recUV]
    have e1 := hc1_eig.1; have e2 := hc1_eig.2
    have f1 := hc2_eig.1; have f2 := hc2_eig.2
    have hrec1 : (recUV k).1 = αs k * c1 + βs k * c2 := by
      dsimp only [αs, βs]; field_simp; simp only [c1, c2]; field_simp; ring
    have hrec2 : (recUV k).2 = αs k + βs k := hUV_eq k
    rw [hrec1, hrec2]
    have hlhs1 : (η * (αs k * c1 + βs k * c2) + σ * (αs k + βs k)) * c2 -
        ((σ + β * η) * (αs k * c1 + βs k * c2) + 2 * β * (αs k + βs k)) =
        αs k * (θ1 * c2 - θ1 * c1) := by
      calc (η * (αs k * c1 + βs k * c2) + σ * (αs k + βs k)) * c2 -
            ((σ + β * η) * (αs k * c1 + βs k * c2) + 2 * β * (αs k + βs k))
          = αs k * (η * c1 + σ) * c2 + βs k * (η * c2 + σ) * c2 -
            (αs k * ((σ + β * η) * c1 + 2 * β) + βs k * ((σ + β * η) * c2 + 2 * β)) := by ring
        _ = αs k * θ1 * c2 + βs k * θ2 * c2 - (αs k * (θ1 * c1) + βs k * (θ2 * c2)) := by
            rw [e1, e2, f1, f2]
        _ = αs k * (θ1 * c2 - θ1 * c1) := by ring
    have hc2c1 : (θ1 * c2 - θ1 * c1) * (η / Δ) = θ1 := by
      have : θ1 * c2 - θ1 * c1 = θ1 * (c2 - c1) := by ring
      rw [this, hc_diff]; field_simp
    calc ((η * (αs k * c1 + βs k * c2) + σ * (αs k + βs k)) * c2 -
          ((σ + β * η) * (αs k * c1 + βs k * c2) + 2 * β * (αs k + βs k) +
            η * β * Real.sqrt (n : ℝ) * gn k)) * (η / Δ)
        = ((η * (αs k * c1 + βs k * c2) + σ * (αs k + βs k)) * c2 -
            ((σ + β * η) * (αs k * c1 + βs k * c2) + 2 * β * (αs k + βs k))) * (η / Δ) -
          (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) * gn k := by ring
      _ = αs k * ((θ1 * c2 - θ1 * c1) * (η / Δ)) -
          (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) * gn k := by rw [hlhs1]; ring
      _ = θ1 * αs k - (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) * gn k := by rw [hc2c1]; ring
  have hβ_step : ∀ k : ℕ, βs (k + 1) = θ2 * βs k + (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) * gn k := by
    intro k; conv_lhs => dsimp only [βs, recUV]
    have e1 := hc1_eig.1; have e2 := hc1_eig.2
    have f1 := hc2_eig.1; have f2 := hc2_eig.2
    have hrec1 : (recUV k).1 = αs k * c1 + βs k * c2 := by
      dsimp only [αs, βs]; field_simp; simp only [c1, c2]; field_simp; ring
    have hrec2 : (recUV k).2 = αs k + βs k := hUV_eq k
    rw [hrec1, hrec2]
    have hlhs1 : ((σ + β * η) * (αs k * c1 + βs k * c2) + 2 * β * (αs k + βs k)) -
        (η * (αs k * c1 + βs k * c2) + σ * (αs k + βs k)) * c1 =
        βs k * (θ2 * c2 - θ2 * c1) := by
      calc ((σ + β * η) * (αs k * c1 + βs k * c2) + 2 * β * (αs k + βs k)) -
            (η * (αs k * c1 + βs k * c2) + σ * (αs k + βs k)) * c1
          = αs k * ((σ + β * η) * c1 + 2 * β) + βs k * ((σ + β * η) * c2 + 2 * β) -
            (αs k * (η * c1 + σ) * c1 + βs k * (η * c2 + σ) * c1) := by ring
        _ = αs k * (θ1 * c1) + βs k * (θ2 * c2) - (αs k * θ1 * c1 + βs k * θ2 * c1) := by
            rw [e1, e2, f1, f2]
        _ = βs k * (θ2 * c2 - θ2 * c1) := by ring
    have hc2c1 : (θ2 * c2 - θ2 * c1) * (η / Δ) = θ2 := by
      have : θ2 * c2 - θ2 * c1 = θ2 * (c2 - c1) := by ring
      rw [this, hc_diff]; field_simp
    calc (((σ + β * η) * (αs k * c1 + βs k * c2) + 2 * β * (αs k + βs k) +
            η * β * Real.sqrt (n : ℝ) * gn k) -
          (η * (αs k * c1 + βs k * c2) + σ * (αs k + βs k)) * c1) * (η / Δ)
        = (((σ + β * η) * (αs k * c1 + βs k * c2) + 2 * β * (αs k + βs k)) -
            (η * (αs k * c1 + βs k * c2) + σ * (αs k + βs k)) * c1) * (η / Δ) +
          (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) * gn k := by ring
      _ = βs k * ((θ2 * c2 - θ2 * c1) * (η / Δ)) +
          (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) * gn k := by rw [hlhs1]; ring
      _ = θ2 * βs k + (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) * gn k := by rw [hc2c1]; ring
  have hα_closed : ∀ k : ℕ,
      αs k = θ1 ^ k * αs 0 -
        (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) *
          ∑ l ∈ Finset.range k, θ1 ^ (k - 1 - l) * gn l := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hα_step k, ih, Finset.sum_range_succ]
      simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, one_mul]
      have hsum : θ1 * ∑ l ∈ Finset.range k, θ1 ^ (k - 1 - l) * gn l =
          ∑ l ∈ Finset.range k, θ1 ^ (k - l) * gn l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlt : l < k := Finset.mem_range.mp hl
        rw [show k - l = (k - 1 - l) + 1 by omega, pow_succ]; ring
      rw [pow_succ]
      linear_combination -(η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) * hsum
  have hβ_closed : ∀ k : ℕ,
      βs k = θ2 ^ k * βs 0 +
        (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) *
          ∑ l ∈ Finset.range k, θ2 ^ (k - 1 - l) * gn l := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hβ_step k, ih, Finset.sum_range_succ]
      simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, one_mul]
      have hsum : θ2 * ∑ l ∈ Finset.range k, θ2 ^ (k - 1 - l) * gn l =
          ∑ l ∈ Finset.range k, θ2 ^ (k - l) * gn l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlt : l < k := Finset.mem_range.mp hl
        rw [show k - l = (k - 1 - l) + 1 by omega, pow_succ]; ring
      rw [pow_succ]
      linear_combination (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) * hsum
  have hθ1_abs : |θ1| ≤ θ := abs_le.mpr ⟨hθ1_ge, by dsimp only [θ1, θ2] at hθ2_le ⊢; linarith only [hθ2_le, hΔ_pos]⟩
  have hθ2_abs : |θ2| ≤ θ := abs_le.mpr ⟨by dsimp only [θ1, θ2] at hθ1_ge ⊢; linarith only [hθ1_ge, hΔ_pos], hθ2_le⟩
  have hcon_err : ∀ k : ℕ,
      v k ≤ A1 * θ ^ k + A2 * ∑ l ∈ Finset.range k, θ ^ (k - 1 - l) * gn l := by
    intro k
    have hv_le := (hle_UV k).2
    rw [hUV_eq k, hα_closed k, hβ_closed k] at hv_le
    have hinit : θ1 ^ k * αs 0 + θ2 ^ k * βs 0 ≤ A1 * θ ^ k := by
      have hcoeff_u : (θ2 ^ k - θ1 ^ k) * (η / Δ) * u 0 ≤ (1 / β) * u 0 * θ ^ k := by
        have h1 : θ2 ^ k - θ1 ^ k ≤ 2 * θ ^ k := by
          have ha1 : |θ1 ^ k| ≤ θ ^ k := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hθ1_abs k
          have ha2 : |θ2 ^ k| ≤ θ ^ k := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hθ2_abs k
          linarith only [(abs_le.mp ha1).1, (abs_le.mp ha2).2]
        have h2 : 2 * (η / Δ) ≤ 1 / β := by
          have hΔ_ge : 2 * Real.sqrt (η * β) ≤ Δ := by
            rw [Real.le_sqrt (by positivity) (by positivity)]
            have h2sq : (2 * Real.sqrt (η * β)) ^ 2 = 4 * (η * β) := by
              rw [mul_pow, Real.sq_sqrt (mul_pos hη0 hβ).le]; ring
            nlinarith only [h2sq, sq_nonneg (η * β), mul_pos hη0 hβ]
          have hstep1 : 2 * (η / Δ) ≤ η / Real.sqrt (η * β) := by
            rw [show 2 * (η / Δ) = η / (Δ / 2) by field_simp]
            exact div_le_div_of_nonneg_left hη0.le (Real.sqrt_pos.mpr (mul_pos hη0 hβ)) (by linarith only [hΔ_ge])
          have h3 : η / Real.sqrt (η * β) ≤ 1 / β := by
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hη0 hβ)) hβ]
            have hsq : Real.sqrt (η * β) ^ 2 = η * β := Real.sq_sqrt (mul_pos hη0 hβ).le
            nlinarith only [hsq, hηβ_lt1, Real.sqrt_nonneg (η * β), hη0, hβ]
          exact hstep1.trans h3
        have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hprod
          (frobNorm_nonneg (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0))
        linarith only [hmul]
      have hcoeff_v : (θ1 ^ k * (c2 * (η / Δ)) + θ2 ^ k * (-c1 * (η / Δ))) * v 0 ≤
          2 * v 0 * θ ^ k := by
        have hw1 : 0 ≤ c2 * (η / Δ) := by dsimp only [c2]; positivity
        have hw2 : 0 ≤ -c1 * (η / Δ) := by
          have hle : η * β ≤ Δ := by
            rw [Real.le_sqrt (by positivity) (by positivity)]
            nlinarith only [hηβ_lt1, mul_pos hη0 hβ]
          have hc1_np : 0 ≤ -c1 := by
            dsimp only [c1]
            rw [show -((η * β - Δ) / (2 * η)) = (Δ - η * β) / (2 * η) by ring]
            exact div_nonneg (sub_nonneg.mpr hle) (by positivity)
          exact mul_nonneg hc1_np (by positivity)
        have hsum_w : c2 * (η / Δ) + (-c1 * (η / Δ)) = 1 := by
          rw [show c2 * (η / Δ) + (-c1 * (η / Δ)) = (c2 - c1) * (η / Δ) by ring, hc_diff]
          field_simp
        have ha1 : θ1 ^ k ≤ θ ^ k := (abs_le.mp (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hθ1_abs k)).2
        have ha2 : θ2 ^ k ≤ θ ^ k := (abs_le.mp (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hθ2_abs k)).2
        have h1 : θ1 ^ k * (c2 * (η / Δ)) + θ2 ^ k * (-c1 * (η / Δ)) ≤ θ ^ k := by
          have hm1 := mul_le_mul_of_nonneg_right ha1 hw1
          have hm2 := mul_le_mul_of_nonneg_right ha2 hw2
          calc θ1 ^ k * (c2 * (η / Δ)) + θ2 ^ k * (-c1 * (η / Δ))
              ≤ θ ^ k * (c2 * (η / Δ)) + θ ^ k * (-c1 * (η / Δ)) := add_le_add hm1 hm2
            _ = θ ^ k * (c2 * (η / Δ) + (-c1 * (η / Δ))) := by ring
            _ = θ ^ k := by rw [hsum_w, mul_one]
        have h2 : θ ^ k ≤ 2 * θ ^ k := by linarith [pow_nonneg hθ0.le k]
        calc (θ1 ^ k * (c2 * (η / Δ)) + θ2 ^ k * (-c1 * (η / Δ))) * v 0
            ≤ (2 * θ ^ k) * v 0 := mul_le_mul_of_nonneg_right (h1.trans h2) (frobNorm_nonneg _)
          _ = 2 * v 0 * θ ^ k := by ring
      have hrew : θ1 ^ k * αs 0 + θ2 ^ k * βs 0 =
          (θ2 ^ k - θ1 ^ k) * (η / Δ) * u 0 +
          (θ1 ^ k * (c2 * (η / Δ)) + θ2 ^ k * (-c1 * (η / Δ))) * v 0 := by
        have hrec0 : recUV 0 = (u 0, v 0) := rfl
        dsimp only [αs, βs]; rw [hrec0]; ring
      rw [hrew]
      dsimp only [A1]; linarith
    have hsum_bd : (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) *
        ∑ l ∈ Finset.range k, (θ2 ^ (k - 1 - l) - θ1 ^ (k - 1 - l)) * gn l ≤
        A2 * ∑ l ∈ Finset.range k, θ ^ (k - 1 - l) * gn l := by
      have hterm : ∀ l ∈ Finset.range k,
          (θ2 ^ (k - 1 - l) - θ1 ^ (k - 1 - l)) * gn l ≤ 2 * θ ^ (k - 1 - l) * gn l := by
        intro l _
        have ha1 : |θ1 ^ (k - 1 - l)| ≤ θ ^ (k - 1 - l) := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hθ1_abs _
        have ha2 : |θ2 ^ (k - 1 - l)| ≤ θ ^ (k - 1 - l) := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hθ2_abs _
        exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp ha1).1, (abs_le.mp ha2).2])
          (norm_nonneg _)
      have h1 : ∑ l ∈ Finset.range k, (θ2 ^ (k - 1 - l) - θ1 ^ (k - 1 - l)) * gn l ≤
          2 * ∑ l ∈ Finset.range k, θ ^ (k - 1 - l) * gn l := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun l hl => by simpa [mul_assoc] using hterm l hl
      have h2 : 2 * (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) ≤ A2 := by
        have hΔ_ge : 2 * Real.sqrt (η * β) ≤ Δ := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          rw [mul_pow, Real.sq_sqrt (mul_pos hη0 hβ).le]
          nlinarith only [sq_nonneg (η * β), mul_pos hη0 hβ]
        have h3 : η * β ≤ Real.sqrt (η * β) := by
          nlinarith only [Real.sq_sqrt (mul_pos hη0 hβ).le, hηβ_lt1, Real.sqrt_nonneg (η * β)]
        have h4 : 2 * (η * β) ≤ Δ := by linarith only [hΔ_ge, h3]
        dsimp only [A2]
        have : 2 * (η ^ 2 * β * Real.sqrt (n : ℝ)) ≤ η * Real.sqrt (n : ℝ) * Δ := by
          calc 2 * (η ^ 2 * β * Real.sqrt (n : ℝ))
              = (η * Real.sqrt (n : ℝ)) * (2 * (η * β)) := by ring
            _ ≤ (η * Real.sqrt (n : ℝ)) * Δ := mul_le_mul_of_nonneg_left h4 (by positivity)
        have h_eq : 2 * (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) =
            2 * (η ^ 2 * β * Real.sqrt (n : ℝ)) / Δ := by ring
        rw [h_eq]
        exact (div_le_iff₀ hΔ_pos).mpr this
      have hgn_sum_nn : 0 ≤ ∑ l ∈ Finset.range k, θ ^ (k - 1 - l) * gn l :=
        Finset.sum_nonneg fun l _ => mul_nonneg (pow_nonneg hθ0.le _) (norm_nonneg _)
      calc (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) *
            ∑ l ∈ Finset.range k, (θ2 ^ (k - 1 - l) - θ1 ^ (k - 1 - l)) * gn l
          ≤ (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) *
              (2 * ∑ l ∈ Finset.range k, θ ^ (k - 1 - l) * gn l) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ)) *
              ∑ l ∈ Finset.range k, θ ^ (k - 1 - l) * gn l := by ring
        _ ≤ A2 * ∑ l ∈ Finset.range k, θ ^ (k - 1 - l) * gn l :=
            mul_le_mul_of_nonneg_right h2 hgn_sum_nn
    have hsub_eq : (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) *
        ∑ l ∈ Finset.range k, θ2 ^ (k - 1 - l) * gn l -
        (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) *
        ∑ l ∈ Finset.range k, θ1 ^ (k - 1 - l) * gn l =
        (η ^ 2 * β * Real.sqrt (n : ℝ) / Δ) *
        ∑ l ∈ Finset.range k, (θ2 ^ (k - 1 - l) - θ1 ^ (k - 1 - l)) * gn l := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun l _ => by ring
    linarith
  set b : ℕ → ℝ := fun m => match m with | 0 => A1 | l + 1 => A2 * gn l
  have hvk_le : ∀ k : ℕ, v k ≤ ∑ m ∈ Finset.range (k + 1), θ ^ (k - m) * b m := by
    intro k
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, b]
    have hshift : ∑ l ∈ Finset.range k, θ ^ (k - (l + 1)) * (A2 * gn l) =
        A2 * ∑ l ∈ Finset.range k, θ ^ (k - 1 - l) * gn l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show k - (l + 1) = k - 1 - l by omega]; ring
    rw [hshift]
    linarith [hcon_err k]
  have hsum1 : ∑ k ∈ Finset.range (t + 1), (v k) ^ 2 ≤
      ∑ k ∈ Finset.range (t + 1), (∑ m ∈ Finset.range (k + 1), θ ^ (k - m) * b m) ^ 2 :=
    Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (frobNorm_nonneg _) (hvk_le k) 2
  have hconv := conv_l2_bound hθ0.le hθ1 b t
  have hb_sq : ∑ m ∈ Finset.range (t + 1), (b m) ^ 2 =
      A1 ^ 2 + A2 ^ 2 * ∑ l ∈ Finset.range t, (gn l) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp only [b, mul_pow, ← Finset.mul_sum]
    ring
  rw [hb_sq] at hconv
  have h13 : (1 / (1 - θ) ^ 2) ≤ 3 / (1 - θ) ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  calc ∑ k ∈ Finset.range (t + 1), (v k) ^ 2
      ≤ (1 / (1 - θ) ^ 2) * (A1 ^ 2 + A2 ^ 2 * ∑ l ∈ Finset.range t, (gn l) ^ 2) :=
        hsum1.trans hconv
    _ ≤ (3 / (1 - θ) ^ 2) * (A1 ^ 2 + A2 ^ 2 * ∑ l ∈ Finset.range t, (gn l) ^ 2) :=
        mul_le_mul_of_nonneg_right h13 (by positivity)

-- Helper for Theorem 3: descent telescoping bound (eq:nsc:sum_f_x_i_2)
private lemma nsc_sum_fx {n N : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsConsensusMatrix G W) {β η : ℝ} (hβ : 0 < β)
    (hη0 : 0 < η) {f : Fin n → Euc N → ℝ} (hcvx : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i, IsSmooth β (f i)) (x0 : Fin n → Euc N) (xStar : Euc N)
    (hη : η ≤ (1 - spectralNormDiff W) ^ 2 / (160 * β)) (t : ℕ) :
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range (t + 1),
      (avgObj f (xSeq f W η x0 (k + 1) i) - avgObj f xStar) ≤
      ‖xBar f W η x0 0 - xStar‖ ^ 2 / (2 * η) +
      9 * β * ((1 / β) * frobNorm (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0) +
        2 * frobNorm (fun i => xSeq f W η x0 0 i - xBar f W η x0 0)) ^ 2 /
        ((n : ℝ) * (1 - (1 + spectralNormDiff W) / 2) ^ 2) +
      (10 * β * η ^ 2 / (1 - (1 + spectralNormDiff W) / 2) ^ 2 - η / 2) *
        ∑ k ∈ Finset.range (t + 1), ‖gAvg f W η x0 k‖ ^ 2 := by
  have hσ0 := spectralNormDiff_nonneg hn (consensus_nonneg hW) hW.2.1 hW.2.2
  have hσ1 := spectralNormDiff_lt_one hn hconn hW
  set σ : ℝ := spectralNormDiff W
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set θ : ℝ := (1 + σ) / 2
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith only [hσ0]
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith only [hσ1]
  set A1 : ℝ := (1 / β) * frobNorm (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0) +
      2 * frobNorm (fun i => xSeq f W η x0 0 i - xBar f W η x0 0)
  set A2 : ℝ := η * Real.sqrt (n : ℝ)
  set v : ℕ → ℝ := fun k => frobNorm (fun i => xSeq f W η x0 k i - xBar f W η x0 k)
  set gn : ℕ → ℝ := fun k => ‖gAvg f W η x0 k‖
  set r0 : ℝ := ‖xBar f W η x0 0 - xStar‖ ^ 2
  have hsum_v_sq : ∀ s : ℕ,
      ∑ k ∈ Finset.range (s + 1), (v k) ^ 2 ≤
        (3 / (1 - θ) ^ 2) * (A1 ^ 2 + A2 ^ 2 * ∑ l ∈ Finset.range s, (gn l) ^ 2) :=
    nsc_sum_v_sq hn hconn hW hβ hη0 hsmooth x0 hη
  set fHat : ℕ → ℝ := fun k =>
    (1 / (n : ℝ)) * ∑ i : Fin n,
      (f i (xSeq f W η x0 k i) +
        inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (xBar f W η x0 k - xSeq f W η x0 k i))
  have horacle_lo : ∀ (k : ℕ) (ω : Euc N),
      avgObj f ω ≥ fHat k + inner ℝ (gAvg f W η x0 k) (ω - xBar f W η x0 k) := by
    intro k ω
    unfold avgObj gAvg avgVec gradMat
    have hsum : ∑ i : Fin n, f i ω ≥
        ∑ i : Fin n, (f i (xSeq f W η x0 k i) +
          inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xSeq f W η x0 k i)) :=
      Finset.sum_le_sum fun i _ => convex_grad_lower (hsmooth i).1 (hcvx i) _ _
    have hsplit : ∀ i : Fin n,
        inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xSeq f W η x0 k i) =
        inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (xBar f W η x0 k - xSeq f W η x0 k i) +
        inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xBar f W η x0 k) := by
      intro i
      rw [← inner_add_right]; congr 1; abel
    simp_rw [hsplit, Finset.sum_add_distrib] at hsum
    have hinn : inner ℝ ((1 / (n : ℝ)) • ∑ i : Fin n, gradient (f i) (xSeq f W η x0 k i))
        (ω - xBar f W η x0 k) =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xBar f W η x0 k) := by
      rw [real_inner_smul_left, sum_inner]
    rw [hinn]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    dsimp only [fHat]
    rw [Finset.sum_add_distrib] at *
    linarith
  have horacle_hi : ∀ (k : ℕ) (ω : Euc N),
      avgObj f ω ≤ fHat k + inner ℝ (gAvg f W η x0 k) (ω - xBar f W η x0 k) +
        β * ‖ω - xBar f W η x0 k‖ ^ 2 + (β / (n : ℝ)) * (v k) ^ 2 := by
    intro k ω
    unfold avgObj gAvg avgVec gradMat
    have hsum : ∑ i : Fin n, f i ω ≤
        ∑ i : Fin n, (f i (xSeq f W η x0 k i) +
          inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xSeq f W η x0 k i) +
          (β / 2) * ‖ω - xSeq f W η x0 k i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => smooth_quad_upper (hsmooth i) _ _
    have hquad : ∀ i : Fin n, ‖ω - xSeq f W η x0 k i‖ ^ 2 ≤
        2 * ‖ω - xBar f W η x0 k‖ ^ 2 + 2 * ‖xSeq f W η x0 k i - xBar f W η x0 k‖ ^ 2 := by
      intro i
      have h1 : ‖ω - xSeq f W η x0 k i‖ ≤
          ‖ω - xBar f W η x0 k‖ + ‖xSeq f W η x0 k i - xBar f W η x0 k‖ := by
        calc ‖ω - xSeq f W η x0 k i‖
            = ‖(ω - xBar f W η x0 k) - (xSeq f W η x0 k i - xBar f W η x0 k)‖ := by
              congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      set A := ‖ω - xBar f W η x0 k‖
      set B := ‖xSeq f W η x0 k i - xBar f W η x0 k‖
      have h2 : ‖ω - xSeq f W η x0 k i‖ ^ 2 ≤ (A + B) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
        have hsq := sq_nonneg (A - B)
        nlinarith only [hsq]
      exact h2.trans h3
    have hsum2 : ∑ i : Fin n, (β / 2) * ‖ω - xSeq f W η x0 k i‖ ^ 2 ≤
        (n : ℝ) * (β * ‖ω - xBar f W η x0 k‖ ^ 2) + β * (v k) ^ 2 := by
      calc ∑ i : Fin n, (β / 2) * ‖ω - xSeq f W η x0 k i‖ ^ 2
          ≤ ∑ i : Fin n, (β * ‖ω - xBar f W η x0 k‖ ^ 2 +
              β * ‖xSeq f W η x0 k i - xBar f W η x0 k‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left (hquad i) (by positivity : 0 ≤ β / 2)]
        _ = (n : ℝ) * (β * ‖ω - xBar f W η x0 k‖ ^ 2) + β * (v k) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
            dsimp only [v]
            rw [frobNorm_sq]
            rfl
    have hsplit : ∀ i : Fin n,
        inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xSeq f W η x0 k i) =
        inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (xBar f W η x0 k - xSeq f W η x0 k i) +
        inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xBar f W η x0 k) := by
      intro i; rw [← inner_add_right]; congr 1; abel
    have hs1 : ∑ i : Fin n, (f i (xSeq f W η x0 k i) +
          inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xSeq f W η x0 k i) +
          (β / 2) * ‖ω - xSeq f W η x0 k i‖ ^ 2) =
        ∑ i : Fin n, (f i (xSeq f W η x0 k i) +
          inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (xBar f W η x0 k - xSeq f W η x0 k i)) +
        ∑ i : Fin n, inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xBar f W η x0 k) +
        ∑ i : Fin n, (β / 2) * ‖ω - xSeq f W η x0 k i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hsplit i]; ring
    have hinn : inner ℝ ((1 / (n : ℝ)) • ∑ i : Fin n, gradient (f i) (xSeq f W η x0 k i))
        (ω - xBar f W η x0 k) =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xBar f W η x0 k) := by
      rw [real_inner_smul_left, sum_inner]
    rw [hinn]
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hsum, hs1, hsum2] : ∑ i : Fin n, f i ω ≤
      ∑ i : Fin n, (f i (xSeq f W η x0 k i) +
        inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (xBar f W η x0 k - xSeq f W η x0 k i)) +
      ∑ i : Fin n, inner ℝ (gradient (f i) (xSeq f W η x0 k i)) (ω - xBar f W η x0 k) +
      ((n : ℝ) * (β * ‖ω - xBar f W η x0 k‖ ^ 2) + β * (v k) ^ 2))
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hc1 : (1 / (n : ℝ)) * ((n : ℝ) * (β * ‖ω - xBar f W η x0 k‖ ^ 2)) =
        β * ‖ω - xBar f W η x0 k‖ ^ 2 := by field_simp
    have hc2 : (1 / (n : ℝ)) * (β * (v k) ^ 2) = (β / (n : ℝ)) * (v k) ^ 2 := by ring
    dsimp only [fHat]
    linarith
  have hstep_r : ∀ k : ℕ,
      avgObj f (xBar f W η x0 (k + 1)) - avgObj f xStar ≤
        (‖xBar f W η x0 k - xStar‖ ^ 2 - ‖xBar f W η x0 (k + 1) - xStar‖ ^ 2) / (2 * η) +
        (β / (n : ℝ)) * (v k) ^ 2 + (η ^ 2 * β - η / 2) * (gn k) ^ 2 := by
    intro k
    have hxb := (prove_claim_7 n N hn W hW.2.1 η f x0 k).2
    have hstep_eq : xBar f W η x0 (k + 1) - xBar f W η x0 k = -(η • gAvg f W η x0 k) := by
      rw [hxb.1, hxb.2]; abel
    have hpyth : ‖xBar f W η x0 k - xStar‖ ^ 2 =
        ‖xBar f W η x0 (k + 1) - xStar‖ ^ 2 +
        2 * η * inner ℝ (gAvg f W η x0 k) (xBar f W η x0 (k + 1) - xStar) +
        η ^ 2 * (gn k) ^ 2 := by
      have hrew : xBar f W η x0 k - xStar =
          (xBar f W η x0 (k + 1) - xStar) + η • gAvg f W η x0 k := by
        rw [hxb.1, hxb.2]; abel
      rw [hrew, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hη0.le, mul_pow, real_inner_comm]
      simp only [gn]; ring
    have hlo := horacle_lo k xStar
    have hhi := horacle_hi k (xBar f W η x0 (k + 1))
    rw [hstep_eq, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hη0.le, mul_pow] at hhi
    have hsplit : inner ℝ (gAvg f W η x0 k) (xBar f W η x0 (k + 1) - xStar) =
        inner ℝ (gAvg f W η x0 k) (xBar f W η x0 k - xStar) -
        η * inner ℝ (gAvg f W η x0 k) (gAvg f W η x0 k) := by
      rw [show xBar f W η x0 (k + 1) - xStar =
          (xBar f W η x0 k - xStar) - η • gAvg f W η x0 k by rw [hxb.1, hxb.2]; abel,
        inner_sub_right, real_inner_smul_right]
    have hlo' : inner ℝ (gAvg f W η x0 k) (xBar f W η x0 k - xStar) ≥ fHat k - avgObj f xStar := by
      have : inner ℝ (gAvg f W η x0 k) (xStar - xBar f W η x0 k) =
          -inner ℝ (gAvg f W η x0 k) (xBar f W η x0 k - xStar) := by
        rw [← inner_neg_right]; congr 1; abel
      linarith
    have hhi' : -η * inner ℝ (gAvg f W η x0 k) (gAvg f W η x0 k) ≥
        avgObj f (xBar f W η x0 (k + 1)) - fHat k - β * η ^ 2 * (gn k) ^ 2 -
          (β / (n : ℝ)) * (v k) ^ 2 := by
      simp only [gn] at hhi ⊢; linarith
    have hmain : 2 * η * (avgObj f (xBar f W η x0 (k + 1)) - avgObj f xStar) ≤
        ‖xBar f W η x0 k - xStar‖ ^ 2 - ‖xBar f W η x0 (k + 1) - xStar‖ ^ 2 +
        2 * η * ((β / (n : ℝ)) * (v k) ^ 2 + (η ^ 2 * β - η / 2) * (gn k) ^ 2) := by
      have : η * inner ℝ (gAvg f W η x0 k) (gAvg f W η x0 k) = η * (gn k) ^ 2 := by
        simp only [gn, real_inner_self_eq_norm_sq]
      nlinarith
    have := div_le_div_of_nonneg_right hmain (by positivity : 0 ≤ 2 * η)
    have hl : 2 * η * (avgObj f (xBar f W η x0 (k + 1)) - avgObj f xStar) / (2 * η) =
        avgObj f (xBar f W η x0 (k + 1)) - avgObj f xStar := by field_simp
    have hr : (‖xBar f W η x0 k - xStar‖ ^ 2 - ‖xBar f W η x0 (k + 1) - xStar‖ ^ 2 +
        2 * η * ((β / (n : ℝ)) * (v k) ^ 2 + (η ^ 2 * β - η / 2) * (gn k) ^ 2)) / (2 * η) =
        (‖xBar f W η x0 k - xStar‖ ^ 2 - ‖xBar f W η x0 (k + 1) - xStar‖ ^ 2) / (2 * η) +
        (β / (n : ℝ)) * (v k) ^ 2 + (η ^ 2 * β - η / 2) * (gn k) ^ 2 := by field_simp; ring
    linarith
  have hsum_bar : ∑ k ∈ Finset.range (t + 1),
      (avgObj f (xBar f W η x0 (k + 1)) - avgObj f xStar) ≤
      r0 / (2 * η) + (β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 1), (v k) ^ 2 +
      (η ^ 2 * β - η / 2) * ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 := by
    calc ∑ k ∈ Finset.range (t + 1), (avgObj f (xBar f W η x0 (k + 1)) - avgObj f xStar)
        ≤ ∑ k ∈ Finset.range (t + 1),
            ((‖xBar f W η x0 k - xStar‖ ^ 2 - ‖xBar f W η x0 (k + 1) - xStar‖ ^ 2) / (2 * η) +
              (β / (n : ℝ)) * (v k) ^ 2 + (η ^ 2 * β - η / 2) * (gn k) ^ 2) :=
          Finset.sum_le_sum fun k _ => hstep_r k
      _ = (∑ k ∈ Finset.range (t + 1),
            (‖xBar f W η x0 k - xStar‖ ^ 2 - ‖xBar f W η x0 (k + 1) - xStar‖ ^ 2)) / (2 * η) +
          (β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 1), (v k) ^ 2 +
          (η ^ 2 * β - η / 2) * ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ r0 / (2 * η) + (β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 1), (v k) ^ 2 +
          (η ^ 2 * β - η / 2) * ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 := by
          have htel : ∑ k ∈ Finset.range (t + 1),
              (‖xBar f W η x0 k - xStar‖ ^ 2 - ‖xBar f W η x0 (k + 1) - xStar‖ ^ 2) =
              r0 - ‖xBar f W η x0 (t + 1) - xStar‖ ^ 2 := by
            have h1 := Finset.sum_range_sub (fun k => ‖xBar f W η x0 k - xStar‖ ^ 2) (t + 1)
            have h2 : ∑ k ∈ Finset.range (t + 1),
                (‖xBar f W η x0 k - xStar‖ ^ 2 - ‖xBar f W η x0 (k + 1) - xStar‖ ^ 2) =
                -(∑ k ∈ Finset.range (t + 1),
                  (‖xBar f W η x0 (k + 1) - xStar‖ ^ 2 - ‖xBar f W η x0 k - xStar‖ ^ 2)) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
            dsimp only [r0]; linarith
          rw [htel]
          have : (r0 - ‖xBar f W η x0 (t + 1) - xStar‖ ^ 2) / (2 * η) ≤ r0 / (2 * η) :=
            div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖xBar f W η x0 (t + 1) - xStar‖])
              (by positivity)
          linarith
  have havg_xi : ∀ k : ℕ,
      (1 / (n : ℝ)) * ∑ i : Fin n, avgObj f (xSeq f W η x0 k i) ≤
        avgObj f (xBar f W η x0 k) + (2 * β / (n : ℝ)) * (v k) ^ 2 := by
    intro k
    have hhat_le : fHat k ≤ avgObj f (xBar f W η x0 k) := by
      simpa using horacle_lo k (xBar f W η x0 k)
    have hxi_le : ∀ i : Fin n, avgObj f (xSeq f W η x0 k i) ≤
        avgObj f (xBar f W η x0 k) +
        inner ℝ (gAvg f W η x0 k) (xSeq f W η x0 k i - xBar f W η x0 k) +
        β * ‖xSeq f W η x0 k i - xBar f W η x0 k‖ ^ 2 + (β / (n : ℝ)) * (v k) ^ 2 :=
      fun i => (horacle_hi k (xSeq f W η x0 k i)).trans (by linarith)
    have hsum_zero : ∑ i : Fin n, (xSeq f W η x0 k i - xBar f W η x0 k) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      unfold xBar avgVec
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hnpos.ne', one_smul, sub_self]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hxi_le i
    simp_rw [Finset.sum_add_distrib, ← inner_sum, hsum_zero, inner_zero_right, add_zero,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hsq_eq : ∑ i : Fin n, ‖xSeq f W η x0 k i - xBar f W η x0 k‖ ^ 2 = (v k) ^ 2 := by
      dsimp only [v]; rw [frobNorm_sq]; rfl
    rw [hsq_eq] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hsimp : (1 / (n : ℝ)) * ((n : ℝ) * avgObj f (xBar f W η x0 k) +
        β * (v k) ^ 2 + (n : ℝ) * ((β / (n : ℝ)) * (v k) ^ 2)) =
        avgObj f (xBar f W η x0 k) + (2 * β / (n : ℝ)) * (v k) ^ 2 := by field_simp; ring
    linarith
  have hsum_xi_k : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range (t + 1),
      (avgObj f (xSeq f W η x0 (k + 1) i) - avgObj f xStar) ≤
      ∑ k ∈ Finset.range (t + 1), (avgObj f (xBar f W η x0 (k + 1)) - avgObj f xStar) +
      (2 * β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 2), (v k) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ k ∈ Finset.range (t + 1), (1 / (n : ℝ)) *
            ∑ i : Fin n, (avgObj f (xSeq f W η x0 (k + 1) i) - avgObj f xStar)
        ≤ ∑ k ∈ Finset.range (t + 1),
            ((avgObj f (xBar f W η x0 (k + 1)) - avgObj f xStar) +
              (2 * β / (n : ℝ)) * (v (k + 1)) ^ 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have h1 := havg_xi (k + 1)
          have h2 : (1 / (n : ℝ)) * ((n : ℝ) * avgObj f xStar) = avgObj f xStar := by field_simp
          linarith
      _ = ∑ k ∈ Finset.range (t + 1), (avgObj f (xBar f W η x0 (k + 1)) - avgObj f xStar) +
          (2 * β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 1), (v (k + 1)) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range (t + 1), (avgObj f (xBar f W η x0 (k + 1)) - avgObj f xStar) +
          (2 * β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 2), (v k) ^ 2 := by
          have hle_sum : ∑ k ∈ Finset.range (t + 1), (v (k + 1)) ^ 2 ≤
              ∑ k ∈ Finset.range (t + 2), (v k) ^ 2 := by
            conv_rhs => rw [show t + 2 = (t + 1) + 1 by omega, Finset.sum_range_succ']
            linarith only [sq_nonneg (v 0)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_sum (by positivity))
  have hvk_le_ext : ∑ k ∈ Finset.range (t + 1), (v k) ^ 2 ≤
      ∑ k ∈ Finset.range (t + 2), (v k) ^ 2 := by
    conv_rhs => rw [show t + 2 = (t + 1) + 1 by omega, Finset.sum_range_succ]
    linarith only [sq_nonneg (v (t + 1))]
  have hv_bd := hsum_v_sq (t + 1)
  have h1θ_le1 : (1 - θ) ^ 2 ≤ 1 := by nlinarith only [hθ0, hθ1]
  have hcoeff_v : (3 * β / (n : ℝ)) * ((3 / (1 - θ) ^ 2) * A2 ^ 2) + (η ^ 2 * β - η / 2) ≤
      10 * β * η ^ 2 / (1 - θ) ^ 2 - η / 2 := by
    have hA2_eq : A2 ^ 2 = η ^ 2 * (n : ℝ) := by
      dsimp only [A2]; rw [mul_pow, Real.sq_sqrt hnpos.le]
    rw [hA2_eq]
    have h1 : (3 * β / (n : ℝ)) * ((3 / (1 - θ) ^ 2) * (η ^ 2 * (n : ℝ))) =
        9 * β * η ^ 2 / (1 - θ) ^ 2 := by field_simp; ring
    have h2 : η ^ 2 * β ≤ β * η ^ 2 / (1 - θ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hθ1))]
      calc η ^ 2 * β * (1 - θ) ^ 2 = (β * η ^ 2) * (1 - θ) ^ 2 := by ring
        _ ≤ (β * η ^ 2) * 1 := mul_le_mul_of_nonneg_left h1θ_le1 (by positivity)
        _ = β * η ^ 2 := mul_one _
    have h91 : 9 * β * η ^ 2 / (1 - θ) ^ 2 + β * η ^ 2 / (1 - θ) ^ 2 =
        10 * β * η ^ 2 / (1 - θ) ^ 2 := by ring
    linarith only [h1, h2, h91]
  have hA1_eq : (3 * β / (n : ℝ)) * ((3 / (1 - θ) ^ 2) * A1 ^ 2) =
      9 * β * A1 ^ 2 / ((n : ℝ) * (1 - θ) ^ 2) := by field_simp; ring
  have hcomb1 : (β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 1), (v k) ^ 2 +
      (2 * β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 2), (v k) ^ 2 ≤
      (3 * β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 2), (v k) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvk_le_ext (by positivity : 0 ≤ β / (n : ℝ))
    have h123 : (β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 2), (v k) ^ 2 +
        (2 * β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 2), (v k) ^ 2 =
        (3 * β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 2), (v k) ^ 2 := by ring
    linarith only [h1, h123]
  have hcomb2 : (3 * β / (n : ℝ)) * ∑ k ∈ Finset.range (t + 2), (v k) ^ 2 ≤
      (3 * β / (n : ℝ)) * ((3 / (1 - θ) ^ 2) *
        (A1 ^ 2 + A2 ^ 2 * ∑ l ∈ Finset.range (t + 1), (gn l) ^ 2)) :=
    mul_le_mul_of_nonneg_left hv_bd (by positivity)
  have hgn_nn : 0 ≤ ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul_g := mul_le_mul_of_nonneg_right hcoeff_v hgn_nn
  linarith

-- Proof of Theorem 3 (thm:nsc)
theorem prove_claim_3 : claim_3 := by
  intro n N hn G hconn W hW β η hβ hη0 f hcvx hsmooth x0 xStar hmin σ hη
  have hσ0 := spectralNormDiff_nonneg hn (consensus_nonneg hW) hW.2.1 hW.2.2
  have hσ1 := spectralNormDiff_lt_one hn hconn hW
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hηβ_le : η * β ≤ (1 - σ) ^ 2 / 160 := by
    have := mul_le_mul_of_nonneg_right hη hβ.le
    have hsimp : (1 - σ) ^ 2 / (160 * β) * β = (1 - σ) ^ 2 / 160 := by field_simp
    linarith
  have hηβ_lt1 : η * β < 1 := by nlinarith
  set θ : ℝ := (1 + σ) / 2
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith only [hσ0]
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith only [hσ1]
  have h1θ : 1 - θ = (1 - σ) / 2 := by dsimp only [θ]; ring
  set A1 : ℝ := (1 / β) * frobNorm (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0) +
      2 * frobNorm (fun i => xSeq f W η x0 0 i - xBar f W η x0 0)
  set A2 : ℝ := η * Real.sqrt (n : ℝ)
  set v : ℕ → ℝ := fun k => frobNorm (fun i => xSeq f W η x0 k i - xBar f W η x0 k)
  set gn : ℕ → ℝ := fun k => ‖gAvg f W η x0 k‖
  set r0 : ℝ := ‖xBar f W η x0 0 - xStar‖ ^ 2
  have hsum_v_sq : ∀ t : ℕ,
      ∑ k ∈ Finset.range (t + 1), (v k) ^ 2 ≤
        (3 / (1 - θ) ^ 2) * (A1 ^ 2 + A2 ^ 2 * ∑ l ∈ Finset.range t, (gn l) ^ 2) :=
    nsc_sum_v_sq hn hconn hW hβ hη0 hsmooth x0 hη
  have hsum_fx : ∀ t : ℕ,
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range (t + 1),
        (avgObj f (xSeq f W η x0 (k + 1) i) - avgObj f xStar) ≤
        r0 / (2 * η) + 9 * β * A1 ^ 2 / ((n : ℝ) * (1 - θ) ^ 2) +
        (10 * β * η ^ 2 / (1 - θ) ^ 2 - η / 2) * ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 :=
    nsc_sum_fx hn hconn hW hβ hη0 hcvx hsmooth x0 xStar hη
  have hstep_neg : 10 * β * η ^ 2 / (1 - θ) ^ 2 - η / 2 ≤ -(1 / 4) * η := by
    have : 10 * β * η ^ 2 / (1 - θ) ^ 2 = η * (40 * η * β / (1 - σ) ^ 2) := by
      rw [h1θ]; field_simp; ring
    rw [this]
    have : 40 * η * β / (1 - σ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos h1σ)]; linarith
    nlinarith
  have hA1_rewrite : 9 * β * A1 ^ 2 / ((n : ℝ) * (1 - θ) ^ 2) =
      (36 * β / (1 - σ) ^ 2) *
        ((1 / (β * Real.sqrt (n : ℝ))) * frobNorm (fun i => sSeq f W η x0 0 i - gAvg f W η x0 0) +
         (2 / Real.sqrt (n : ℝ)) * frobNorm (fun i => xSeq f W η x0 0 i - xBar f W η x0 0)) ^ 2 := by
    rw [h1θ]
    have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
    have hne_s : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
    dsimp only [A1]
    field_simp
    nlinarith [hsq_n]
  constructor
  · -- Part (a)
    intro t
    have hcvx_avg := convexOn_avgObj hn hcvx
    have hjensen : ∀ i : Fin n,
        avgObj f (xHat f W η x0 t i) ≤
          (1 / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (t + 1), avgObj f (xSeq f W η x0 (k + 1) i) := by
      intro i
      unfold xHat
      have h1 := hcvx_avg.map_sum_le
        (t := Finset.range (t + 1))
        (w := fun _ => (1 / ((t : ℝ) + 1) : ℝ))
        (p := fun k => xSeq f W η x0 (k + 1) i)
        (fun _ _ => by positivity)
        (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp)
        (fun _ _ => Set.mem_univ _)
      simpa only [Finset.smul_sum, smul_eq_mul, ← Finset.mul_sum] using h1
    have h1 := hsum_fx t
    have hgn_nn : 0 ≤ ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : (10 * β * η ^ 2 / (1 - θ) ^ 2 - η / 2) * ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hstep_neg.trans (by linarith)) hgn_nn
    have h3 : (1 / (n : ℝ)) * ∑ i : Fin n, (avgObj f (xHat f W η x0 t i) - avgObj f xStar) ≤
        (1 / ((t : ℝ) + 1)) * ((1 / (n : ℝ)) * ∑ i : Fin n,
          ∑ k ∈ Finset.range (t + 1), (avgObj f (xSeq f W η x0 (k + 1) i) - avgObj f xStar)) := by
      have hsum_j : ∑ i : Fin n, (avgObj f (xHat f W η x0 t i) - avgObj f xStar) ≤
          ∑ i : Fin n, (1 / ((t : ℝ) + 1)) *
            ∑ k ∈ Finset.range (t + 1), (avgObj f (xSeq f W η x0 (k + 1) i) - avgObj f xStar) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        have hcancel : (1 / ((t : ℝ) + 1)) * (((t : ℝ) + 1) * avgObj f xStar) = avgObj f xStar := by
          field_simp
        have hmul_j : (1 / ((t : ℝ) + 1)) * (∑ k ∈ Finset.range (t + 1),
              avgObj f (xSeq f W η x0 (k + 1) i) - ((t : ℝ) + 1) * avgObj f xStar) =
            (1 / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (t + 1),
              avgObj f (xSeq f W η x0 (k + 1) i) - avgObj f xStar := by
          rw [mul_sub, hcancel]
        linarith only [hjensen i, hmul_j]
      rw [← Finset.mul_sum] at hsum_j
      have hmul := mul_le_mul_of_nonneg_left hsum_j (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      linarith
    have h4 := mul_le_mul_of_nonneg_left (by linarith :
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range (t + 1),
        (avgObj f (xSeq f W η x0 (k + 1) i) - avgObj f xStar) ≤
        r0 / (2 * η) + 9 * β * A1 ^ 2 / ((n : ℝ) * (1 - θ) ^ 2))
      (by positivity : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1))
    rw [hA1_rewrite] at h4
    exact h3.trans h4
  · -- Part (b)
    intro t ht
    have hnn_lhs : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range (t + 1),
        (avgObj f (xSeq f W η x0 (k + 1) i) - avgObj f xStar) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hmin (Set.mem_univ _)))
    have hsum_gn : ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 ≤
        (r0 / (2 * η) + 9 * β * A1 ^ 2 / ((n : ℝ) * (1 - θ) ^ 2)) * (4 / η) := by
      have h1 := hsum_fx t
      have hgn_nn : 0 ≤ ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 := mul_le_mul_of_nonneg_right hstep_neg hgn_nn
      have h3 : (1 / 4) * η * ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 ≤
          r0 / (2 * η) + 9 * β * A1 ^ 2 / ((n : ℝ) * (1 - θ) ^ 2) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 / η)
      have hl : (4 / η) * ((1 / 4) * η * ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2) =
          ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 := by field_simp
      rw [hl, mul_comm] at h4
      exact h4
    have hsum_v_bd : ∑ k ∈ Finset.range (t + 1), (v k) ^ 2 ≤
        (1740 / (1 - σ) ^ 4) * A1 ^ 2 +
        (24 / (1 - σ) ^ 2) * frobNormSq (fun _ : Fin n => xBar f W η x0 0 - xStar) := by
      have hv1 := hsum_v_sq t
      have hgn_sub : ∑ l ∈ Finset.range t, (gn l) ^ 2 ≤ ∑ l ∈ Finset.range (t + 1), (gn l) ^ 2 := by
        rw [Finset.sum_range_succ]; linarith [sq_nonneg (gn t)]
      have h2 := hv1.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgn_sub.trans hsum_gn) (sq_nonneg A2)))
        (by positivity))
      have hA2_eq : A2 ^ 2 = η ^ 2 * (n : ℝ) := by
        dsimp only [A2]; rw [mul_pow, Real.sq_sqrt hnpos.le]
      have hnr0 : (n : ℝ) * r0 = frobNormSq (fun _ : Fin n => xBar f W η x0 0 - xStar) := by
        rw [frobNormSq_const_eq]
      rw [hA2_eq, h1θ] at h2
      have hsimp : (3 / ((1 - σ) / 2) ^ 2) * (A1 ^ 2 + η ^ 2 * (n : ℝ) *
          ((r0 / (2 * η) + 9 * β * A1 ^ 2 / ((n : ℝ) * ((1 - σ) / 2) ^ 2)) * (4 / η))) =
          (12 / (1 - σ) ^ 2 + 1728 * (η * β) / (1 - σ) ^ 4) * A1 ^ 2 +
          (24 / (1 - σ) ^ 2) * ((n : ℝ) * r0) := by
        field_simp; ring
      rw [hsimp, hnr0] at h2
      have hcoeff : 12 / (1 - σ) ^ 2 + 1728 * (η * β) / (1 - σ) ^ 4 ≤ 1740 / (1 - σ) ^ 4 := by
        have h1σ_le1 : 1 - σ ≤ 1 := by linarith only [hσ0]
        have hpow_le : (1 - σ) ^ 4 ≤ (1 - σ) ^ 2 := by
          calc (1 - σ) ^ 4 = (1 - σ) ^ 2 * (1 - σ) ^ 2 := by ring
            _ ≤ 1 * (1 - σ) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [h1σ, h1σ_le1]) (sq_nonneg _)
            _ = (1 - σ) ^ 2 := one_mul _
        have h1 : 12 / (1 - σ) ^ 2 ≤ 12 / (1 - σ) ^ 4 :=
          div_le_div_of_nonneg_left (by norm_num) (pow_pos h1σ 4) hpow_le
        have h2' : 1728 * (η * β) / (1 - σ) ^ 4 ≤ 1728 / (1 - σ) ^ 4 :=
          div_le_div_of_nonneg_right (by linarith only [hηβ_lt1]) (pow_pos h1σ 4).le
        have hsum1740 : 12 / (1 - σ) ^ 4 + 1728 / (1 - σ) ^ 4 = 1740 / (1 - σ) ^ 4 := by ring
        linarith only [h1, h2', hsum1740]
      exact h2.trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg A1)) le_rfl)
    set m := (Finset.range (t + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩ (fun k => (v k) ^ 2)
    have ht_mul : (t : ℝ) * m ≤ ∑ k ∈ Finset.range (t + 1), (v k) ^ 2 := by
      calc (t : ℝ) * m ≤ ((t : ℝ) + 1) * m := by
            have hm_nn : 0 ≤ m := (Finset.le_inf'_iff _ _).mpr fun k _ => sq_nonneg (v k)
            linarith
        _ = ∑ _k ∈ Finset.range (t + 1), m := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (t + 1), (v k) ^ 2 :=
            Finset.sum_le_sum fun k hk => Finset.inf'_le _ hk
    have hdiv := mul_le_mul_of_nonneg_left (ht_mul.trans hsum_v_bd)
      (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hcancel : (1 / (t : ℝ)) * ((t : ℝ) * m) = m := by field_simp
    have hfv : ∀ k, (v k) ^ 2 = frobNormSq (fun i => xSeq f W η x0 k i - xBar f W η x0 k) :=
      fun k => frobNorm_sq _
    simp_rw [← hfv]
    linarith

-- Proof of Corollary 4 (cor:nsc)
theorem prove_claim_4 : claim_4 := by
  intro n N hn G hconn W hW β η hβ hη0 f hcvx hsmooth x0 xStar hmin σ hη t i
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h3 := (prove_claim_3 n N hn G hconn W hW β η hβ hη0 f hcvx hsmooth x0 xStar hmin hη).1 t
  have hsingle : avgObj f (xHat f W η x0 t i) - avgObj f xStar ≤
      ∑ j : Fin n, (avgObj f (xHat f W η x0 t j) - avgObj f xStar) :=
    Finset.single_le_sum (f := fun j => avgObj f (xHat f W η x0 t j) - avgObj f xStar)
      (fun j _ => sub_nonneg.mpr (hmin (Set.mem_univ _))) (Finset.mem_univ i)
  have hmul := mul_le_mul_of_nonneg_left h3 hpos.le
  have hl : (n : ℝ) * ((1 / (n : ℝ)) *
      ∑ j : Fin n, (avgObj f (xHat f W η x0 t j) - avgObj f xStar)) =
      ∑ j : Fin n, (avgObj f (xHat f W η x0 t j) - avgObj f xStar) := by field_simp
  have hr : (n : ℝ) * ((1 / ((t : ℝ) + 1)) *
      (‖xBar f W η x0 0 - xStar‖ ^ 2 / (2 * η) +
       (36 * β / (1 - spectralNormDiff W) ^ 2) *
         ((1 / (β * Real.sqrt (n : ℝ))) *
            frobNorm (fun j => sSeq f W η x0 0 j - gAvg f W η x0 0) +
          (2 / Real.sqrt (n : ℝ)) *
            frobNorm (fun j => xSeq f W η x0 0 j - xBar f W η x0 0)) ^ 2)) =
      (1 / ((t : ℝ) + 1)) *
        (frobNormSq (fun _ : Fin n => xBar f W η x0 0 - xStar) / (2 * η) +
         (36 * β / (1 - spectralNormDiff W) ^ 2) *
           ((1 / β) * frobNorm (fun j => sSeq f W η x0 0 j - gAvg f W η x0 0) +
            2 * frobNorm (fun j => xSeq f W η x0 0 j - xBar f W η x0 0)) ^ 2) := by
    have hfac : ((1 / (β * Real.sqrt (n : ℝ))) *
          frobNorm (fun j => sSeq f W η x0 0 j - gAvg f W η x0 0) +
        (2 / Real.sqrt (n : ℝ)) *
          frobNorm (fun j => xSeq f W η x0 0 j - xBar f W η x0 0)) ^ 2 =
        (1 / (n : ℝ)) *
          ((1 / β) * frobNorm (fun j => sSeq f W η x0 0 j - gAvg f W η x0 0) +
           2 * frobNorm (fun j => xSeq f W η x0 0 j - xBar f W η x0 0)) ^ 2 := by
      have h1 : (1 / (β * Real.sqrt (n : ℝ))) *
            frobNorm (fun j => sSeq f W η x0 0 j - gAvg f W η x0 0) +
          (2 / Real.sqrt (n : ℝ)) *
            frobNorm (fun j => xSeq f W η x0 0 j - xBar f W η x0 0) =
          (1 / Real.sqrt (n : ℝ)) *
            ((1 / β) * frobNorm (fun j => sSeq f W η x0 0 j - gAvg f W η x0 0) +
             2 * frobNorm (fun j => xSeq f W η x0 0 j - xBar f W η x0 0)) := by ring
      rw [h1, mul_pow, div_pow, one_pow, Real.sq_sqrt hpos.le]
    rw [frobNormSq_const_eq, hfac]
    have hn0 : (n : ℝ) ≠ 0 := hpos.ne'
    field_simp [hn0]
  linarith

-- Proof of Corollary 5 (unlabeled lazy Metropolis corollary)
theorem prove_claim_5 : claim_5 := by
  intro n N hn G hconn U hU W σ
  have hW : IsConsensusMatrix G W := lazyMetropolis_isConsensus G
  have hσ0 := spectralNormDiff_nonneg hn (consensus_nonneg hW) hW.2.1 hW.2.2
  have hgap_n := lazyMetropolis_spectral_gap hn G hconn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hUpos : 0 < U := lt_of_lt_of_le hnpos hU
  have hgap_U : σ < 1 - 1 / (71 * U ^ 2) := by
    have hle : 1 / (71 * U ^ 2) ≤ 1 / (71 * (n : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  have h1σ_gt : 1 / (71 * U ^ 2) < 1 - σ := by linarith
  constructor
  · intro α β hN hα hβ f hsmooth hstr x0 xStar hmin η r
    have hαβ : α ≤ β := alpha_le_beta_of_pos hN (hstr ⟨0, hn⟩) (hsmooth ⟨0, hn⟩)
    have hη_pos : 0 < η := by positivity
    have hη_lt : η < 1 / β := by
      rw [lt_div_iff₀ hβ]
      have h1 : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
      have hU1 : 1 ≤ U := (Nat.one_le_cast.mpr hn).trans hU
      have h2 : (1 / (426 * U ^ 2)) ^ 2 < 1 := by
        have hlt : 1 / (426 * U ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
        nlinarith only [hlt, div_pos (by norm_num : (0:ℝ) < 1) (show 0 < 426 * U ^ 2 by positivity)]
      have h3 : η * β = (α / β) * (1 / (426 * U ^ 2)) ^ 2 := by dsimp only [η]; field_simp
      rw [h3]; nlinarith only [h1, h2, div_pos hα hβ]
    have hσ1 : σ < 1 := spectralNormDiff_lt_one hn hconn hW
    have hlem2 := (prove_claim_2 σ α β hσ0 hσ1 hα hαβ).1 η hη_pos hη_lt
    have ht1 : 1 - α * η / 2 = 1 - (1 / 2) * ((α / β) * (1 / (426 * U ^ 2))) ^ 2 := by
      dsimp only [η]; field_simp
    have ht2 : σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α) <
        1 - (1 / 2) * ((α / β) * (1 / (426 * U ^ 2))) ^ 2 := by
      have hsq : Real.sqrt (η * β) * Real.sqrt (β / α) = 1 / (426 * U ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        have : η * β * (β / α) = (1 / (426 * U ^ 2)) ^ 2 := by dsimp only [η]; field_simp
        rw [this, Real.sqrt_sq (by positivity)]
      rw [mul_assoc, hsq]
      have h6 : 6 / (426 * U ^ 2) = 1 / (71 * U ^ 2) := by field_simp; ring
      have hαβ1 : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
      have hU1 : 1 ≤ U := (Nat.one_le_cast.mpr hn).trans hU
      have hsmall : (1 / 2 : ℝ) * ((α / β) * (1 / (426 * U ^ 2))) ^ 2 ≤ 1 / (426 * U ^ 2) := by
        have h1 : (α / β) * (1 / (426 * U ^ 2)) ≤ 1 * (1 / (426 * U ^ 2)) :=
          mul_le_mul_of_nonneg_right hαβ1 (by positivity)
        rw [one_mul] at h1
        have h2 : ((α / β) * (1 / (426 * U ^ 2))) ^ 2 ≤ (1 / (426 * U ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have h3 : 1 / (426 * U ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        have h4 : (1 / (426 * U ^ 2)) ^ 2 ≤ 1 / (426 * U ^ 2) := by
          calc (1 / (426 * U ^ 2)) ^ 2 = (1 / (426 * U ^ 2)) * (1 / (426 * U ^ 2)) := sq _
            _ ≤ 1 * (1 / (426 * U ^ 2)) := mul_le_mul_of_nonneg_right h3 (by positivity)
            _ = 1 / (426 * U ^ 2) := one_mul _
        linarith only [h2, h4, show (0 : ℝ) ≤ 1 / (426 * U ^ 2) by positivity]
      have h56 : 5 * (1 / (426 * U ^ 2)) + 1 / (426 * U ^ 2) = 1 / (71 * U ^ 2) := by
        rw [← h6]; ring
      linarith only [hgap_U, h56, hsmall]
    have hr_le : specRad3 (gMat σ α β η) ≤ 1 - (1 / 2) * ((α / β) * (1 / (426 * U ^ 2))) ^ 2 := by
      refine hlem2.trans (max_le ?_ ht2.le)
      linarith
    have hr_lt1 : specRad3 (gMat σ α β η) < 1 := by
      have : 0 < (1 / 2 : ℝ) * ((α / β) * (1 / (426 * U ^ 2))) ^ 2 := by positivity
      linarith
    exact ⟨hr_le, prove_claim_1 n N hn G hconn W hW α β η hα hβ hη_pos f hsmooth hstr x0 xStar hmin hr_lt1⟩
  · intro β η hβ hη0 hη f hcvx hsmooth x0 xStar hmin
    have hη_le : η ≤ (1 - σ) ^ 2 / (160 * β) := by
      have hsq : (1 / (71 * U ^ 2)) ^ 2 ≤ (1 - σ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1σ_gt.le 2
      have h1 : 1 / (160 * β * (71 * U ^ 2) ^ 2) = (1 / (71 * U ^ 2)) ^ 2 / (160 * β) := by
        field_simp
      rw [h1] at hη
      exact hη.trans (div_le_div_of_nonneg_right hsq (by positivity))
    have h3 := prove_claim_3 n N hn G hconn W hW β η hβ hη0 f hcvx hsmooth x0 xStar hmin hη_le
    have h4 := prove_claim_4 n N hn G hconn W hW β η hβ hη0 f hcvx hsmooth x0 xStar hmin hη_le
    exact ⟨h3.1, h3.2, h4⟩

-- ============================================================================
-- Section F: Impossibility Result (Theorem 6)
-- ============================================================================

private lemma quad_hasGrad {N : ℕ} (α : ℝ) (u y x : Euc N) :
    HasGradientAt (fun z => (α / 2) * ‖z - u‖ ^ 2 + inner ℝ y (z - u)) (α • (x - u) + y) x := by
  have h1 := hasGradientAt_half_norm_sq α u x
  have h2 : HasGradientAt (fun z : Euc N => inner ℝ y (z - u)) y x := by
    have hfd : HasFDerivAt (fun z : Euc N => inner ℝ y z - inner ℝ y u) (innerSL ℝ y) x :=
      ((innerSL ℝ y).hasFDerivAt (x := x)).sub_const (inner ℝ y u)
    have hfeq : (fun z : Euc N => inner ℝ y (z - u)) =
        (fun z : Euc N => inner ℝ y z - inner ℝ y u) := by
      ext z; exact inner_sub_right y z u
    change HasFDerivAt _ _ x
    rwa [hfeq]
  exact hasGradientAt_add h1 h2

private lemma quad_isSmooth {N : ℕ} {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (u y : Euc N) :
    IsSmooth β (fun x => (α / 2) * ‖x - u‖ ^ 2 + inner ℝ y (x - u)) := by
  refine ⟨fun x => (quad_hasGrad α u y x).differentiableAt, fun a b => ?_⟩
  rw [(quad_hasGrad α u y a).gradient, (quad_hasGrad α u y b).gradient]
  have heq : (α • (a - u) + y) - (α • (b - u) + y) = α • (a - b) := by
    rw [smul_sub, smul_sub, smul_sub]; abel
  rw [heq, norm_smul, Real.norm_of_nonneg hα.le]
  exact mul_le_mul_of_nonneg_right hαβ (norm_nonneg _)

private lemma quad_isStronglyConvex {N : ℕ} {α : ℝ} (hα : 0 < α) (u y : Euc N) :
    IsStronglyConvex α (fun x => (α / 2) * ‖x - u‖ ^ 2 + inner ℝ y (x - u)) := by
  refine ⟨(quad_isSmooth hα le_rfl u y).1, fun x z => ?_⟩
  rw [(quad_hasGrad α u y x).gradient, inner_add_left, real_inner_smul_left]
  have hid : ‖z - u‖ ^ 2 = ‖x - u‖ ^ 2 + 2 * inner ℝ (x - u) (z - x) + ‖z - x‖ ^ 2 := by
    conv_lhs => rw [show z - u = (x - u) + (z - x) by abel]
    rw [norm_add_sq_real]
  have hmul_id : (α / 2) * ‖z - u‖ ^ 2 = (α / 2) * ‖x - u‖ ^ 2 + α * inner ℝ (x - u) (z - x) +
      (α / 2) * ‖z - x‖ ^ 2 := by rw [hid]; ring
  have hlin : inner ℝ y (z - u) = inner ℝ y (x - u) + inner ℝ y (z - x) := by
    rw [← inner_add_right]; congr 1; abel
  linarith

private lemma quad_grad {N : ℕ} {α : ℝ} (hα : 0 < α) (u y x : Euc N) :
    gradient (fun z => (α / 2) * ‖z - u‖ ^ 2 + inner ℝ y (z - u)) x = α • (x - u) + y :=
  (quad_hasGrad α u y x).gradient

-- Proof of Theorem 6 (thm:impossible)
theorem prove_claim_6 : claim_6 := by
  intro N α β L hα hαβ H F η ηStar hH hFcont hFlip hηlim hconv
  by_cases hN : N = 0
  · subst hN
    set f0 : Euc 0 → ℝ := fun x => (α / 2) * ‖x - 0‖ ^ 2 + inner ℝ 0 (x - 0)
    refine ⟨f0, f0, 0, 0, 0, quad_isStronglyConvex hα 0 0, quad_isSmooth hα hαβ 0 0,
      quad_isStronglyConvex hα 0 0, quad_isSmooth hα hαβ 0 0,
      fun x _ => by simp [f0]; positivity, fun δ _ _ T => ⟨T, le_rfl, ?_, ?_⟩⟩ <;>
    · have hz1 : ∀ v : Euc 0, v = 0 := fun v => Subsingleton.elim v 0
      simp [hz1]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    set Ft : Euc N × Euc N → Euc N := fun p => F (H (p.1, p.1), p.2)
    have hFt_cont : Continuous Ft :=
      hFcont.comp ((hH.comp (continuous_fst.prodMk continuous_fst)).prodMk continuous_snd)
    -- Step 1: Show ηStar = 0
    have hη_zero : ηStar = 0 := by
      by_contra hne
      have hfix : ∀ u v : Euc N, Ft (u, v) = u := by
        intro u v
        set y : Euc N := (ηStar)⁻¹ • v
        set f1 : Euc N → ℝ := fun x => (α / 2) * ‖x - u‖ ^ 2 + inner ℝ y (x - u)
        set f2 : Euc N → ℝ := fun x => (α / 2) * ‖x - u‖ ^ 2 + inner ℝ (-y) (x - u)
        have hmin : IsMinOn (fun x => f1 x + f2 x) Set.univ u := by
          intro x _
          change f1 u + f2 u ≤ f1 x + f2 x
          simp only [f1, f2, inner_neg_left, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
            mul_zero, inner_zero_right, add_zero, neg_zero]
          have : (α / 2) * ‖x - u‖ ^ 2 + inner ℝ y (x - u) +
              ((α / 2) * ‖x - u‖ ^ 2 + -inner ℝ y (x - u)) = α * ‖x - u‖ ^ 2 := by ring
          rw [this]; positivity
        have hc := hconv f1 f2 u u u (quad_isStronglyConvex hα u y) (quad_isSmooth hα hαβ u y)
          (quad_isStronglyConvex hα u (-y)) (quad_isSmooth hα hαβ u (-y)) hmin
        have harg : Filter.Tendsto
            (fun t => (H (impSeq H F η f1 f2 u u t), η (t + 1) • gradient f1 (impSeq H F η f1 f2 u u t).1))
            Filter.atTop (nhds (H (u, u), ηStar • gradient f1 u)) := by
          have hp := hc.1.prodMk_nhds hc.2
          have h1 := hH.continuousAt.tendsto.comp hp
          have hηs : Filter.Tendsto (fun t => η (t + 1)) Filter.atTop (nhds ηStar) :=
            hηlim.comp (Filter.tendsto_add_atTop_nat 1)
          have hgc : Continuous (gradient f1) := by
            have : gradient f1 = fun x => α • (x - u) + y := funext (quad_grad hα u y)
            rw [this]; fun_prop
          exact h1.prodMk_nhds (hηs.smul (hgc.continuousAt.tendsto.comp hc.1))
        have hlhs : Filter.Tendsto (fun t => (impSeq H F η f1 f2 u u (t + 1)).1)
            Filter.atTop (nhds (F (H (u, u), ηStar • gradient f1 u))) :=
          hFcont.continuousAt.tendsto.comp harg
        have hlhs' : Filter.Tendsto (fun t => (impSeq H F η f1 f2 u u (t + 1)).1)
            Filter.atTop (nhds u) := hc.1.comp (Filter.tendsto_add_atTop_nat 1)
        have heq := tendsto_nhds_unique hlhs' hlhs
        have hgu : gradient f1 u = y := by rw [quad_grad hα u y u, sub_self, smul_zero, zero_add]
        rw [hgu] at heq
        have hsv : ηStar • y = v := by simp [y, smul_smul, hne]
        rw [hsv] at heq
        exact heq.symm
      -- Contradiction on f1 = f2 = (α/2)‖x‖², starting at e₁ ≠ 0
      set e : Euc N := EuclideanSpace.single ⟨0, hNpos⟩ (1 : ℝ)
      have he_ne : e ≠ 0 := by
        intro h0
        have := congr_arg norm h0
        simp [e] at this
      set f0 : Euc N → ℝ := fun x => (α / 2) * ‖x - 0‖ ^ 2 + inner ℝ 0 (x - 0)
      have hconst : ∀ t : ℕ, impSeq H F η f0 f0 e e t = (e, e) := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          simp only [impSeq, ih]
          exact Prod.ext (hfix e _) (hfix e _)
      have hmin0 : IsMinOn (fun x => f0 x + f0 x) Set.univ 0 := by
        intro x _
        change f0 0 + f0 0 ≤ f0 x + f0 x
        simp only [f0, sub_zero, inner_zero_left, add_zero, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        positivity
      have hc0 := (hconv f0 f0 e e 0 (quad_isStronglyConvex hα 0 0) (quad_isSmooth hα hαβ 0 0)
        (quad_isStronglyConvex hα 0 0) (quad_isSmooth hα hαβ 0 0) hmin0).1
      have hce : Filter.Tendsto (fun t => (impSeq H F η f0 f0 e e t).1) Filter.atTop (nhds e) := by
        simp_rw [hconst]; exact tendsto_const_nhds
      exact he_ne (tendsto_nhds_unique hce hc0)
    -- Step 2: Symmetry when f1 = f2 and x10 = x20
    have hsym : ∀ (f : Euc N → ℝ) (x0 : Euc N) (t : ℕ),
        (impSeq H F η f f x0 x0 t).1 = (impSeq H F η f f x0 x0 t).2 := by
      intro f x0 t
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [impSeq, ih]
    -- Step 3: Show Ft (u, 0) = u for all u
    have hfix0 : ∀ u : Euc N, Ft (u, 0) = u := by
      intro u
      set fu : Euc N → ℝ := fun x => (α / 2) * ‖x - u‖ ^ 2 + inner ℝ 0 (x - u)
      have hminu : IsMinOn (fun x => fu x + fu x) Set.univ u := by
        intro x _
        change fu u + fu u ≤ fu x + fu x
        simp only [fu, inner_zero_left, add_zero, sub_self, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        positivity
      have hc := (hconv fu fu u u u (quad_isStronglyConvex hα u 0) (quad_isSmooth hα hαβ u 0)
        (quad_isStronglyConvex hα u 0) (quad_isSmooth hα hαβ u 0) hminu).1
      have harg : Filter.Tendsto
          (fun t => ((impSeq H F η fu fu u u t).1,
            η (t + 1) • gradient fu (impSeq H F η fu fu u u t).1))
          Filter.atTop (nhds (u, 0)) := by
        have hηs : Filter.Tendsto (fun t => η (t + 1)) Filter.atTop (nhds 0) := by
          have := hηlim.comp (Filter.tendsto_add_atTop_nat 1)
          rw [hη_zero] at this
          exact this
        have hgc : Continuous (gradient fu) := by
          have : gradient fu = fun x => α • (x - u) + 0 := funext (quad_grad hα u 0)
          rw [this]; fun_prop
        have hsm := hηs.smul (hgc.continuousAt.tendsto.comp hc)
        simpa [zero_smul] using hc.prodMk_nhds hsm
      have hl1 : Filter.Tendsto (fun t => (impSeq H F η fu fu u u (t + 1)).1)
          Filter.atTop (nhds (Ft (u, 0))) := by
        have hseq_eq : (fun t => (impSeq H F η fu fu u u (t + 1)).1) =
            (fun t => Ft ((impSeq H F η fu fu u u t).1,
              η (t + 1) • gradient fu (impSeq H F η fu fu u u t).1)) := by
          ext t; simp only [impSeq, Ft, ← hsym fu u t]
        rw [hseq_eq]
        exact hFt_cont.continuousAt.tendsto.comp harg
      have hl2 : Filter.Tendsto (fun t => (impSeq H F η fu fu u u (t + 1)).1)
          Filter.atTop (nhds u) := hc.comp (Filter.tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique hl1 hl2
    -- Step 4: Conclude on f0(x) = (α/2)‖x‖², x10 = x20 = e₁
    set f0 : Euc N → ℝ := fun x => (α / 2) * ‖x - 0‖ ^ 2 + inner ℝ 0 (x - 0)
    set e : Euc N := EuclideanSpace.single ⟨0, hNpos⟩ (1 : ℝ)
    have hmin0 : IsMinOn (fun x => f0 x + f0 x) Set.univ 0 := by
      intro x _
      change f0 0 + f0 0 ≤ f0 x + f0 x
      simp only [f0, sub_zero, inner_zero_left, add_zero, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      positivity
    refine ⟨f0, f0, e, e, 0, quad_isStronglyConvex hα 0 0, quad_isSmooth hα hαβ 0 0,
      quad_isStronglyConvex hα 0 0, quad_isSmooth hα hαβ 0 0, hmin0, ?_⟩
    intro δ _ hδ1 T
    have htend : Filter.Tendsto (fun t => |η (t + 1)| * (L : ℝ) * β) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t => |η (t + 1)|) Filter.atTop (nhds 0) := by
        simpa [hη_zero] using (hηlim.comp (Filter.tendsto_add_atTop_nat 1)).abs
      simpa using (h1.mul_const (L : ℝ)).mul_const β
    have hev : ∀ᶠ t in Filter.atTop, |η (t + 1)| * (L : ℝ) * β < 1 - δ :=
      htend.eventually (gt_mem_nhds (sub_pos.mpr hδ1))
    obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hev
    set t := max T T0
    refine ⟨t, le_max_left T T0, ?_, ?_⟩
    all_goals
      set x := (impSeq H F η f0 f0 e e t).1
      have hstep_eq : (impSeq H F η f0 f0 e e (t + 1)).1 =
          Ft (x, η (t + 1) • gradient f0 x) := by
        dsimp only [impSeq, Ft]
        rw [← hsym f0 e t]
      have hstep_eq2 : (impSeq H F η f0 f0 e e (t + 1)).2 =
          (impSeq H F η f0 f0 e e (t + 1)).1 := (hsym f0 e (t + 1)).symm
      try rw [hstep_eq2]
      try rw [← hsym f0 e t]
      rw [hstep_eq, sub_zero, sub_zero]
      have htri : ‖Ft (x, 0)‖ ≤ ‖Ft (x, η (t + 1) • gradient f0 x)‖ +
          ‖Ft (x, η (t + 1) • gradient f0 x) - Ft (x, 0)‖ := by
        have h := norm_add_le (Ft (x, η (t + 1) • gradient f0 x))
          (Ft (x, 0) - Ft (x, η (t + 1) • gradient f0 x))
        rw [add_sub_cancel, norm_sub_rev] at h
        exact h
      have hlip : ‖Ft (x, η (t + 1) • gradient f0 x) - Ft (x, 0)‖ ≤
          (L : ℝ) * ‖η (t + 1) • gradient f0 x‖ := by
        have h := (hFlip (H (x, x))).dist_le_mul (η (t + 1) • gradient f0 x) 0
        simpa [Ft, dist_eq_norm] using h
      rw [hfix0 x] at htri hlip
      have hgn : ‖gradient f0 x‖ ≤ β * ‖x‖ := by
        have hsm := (quad_isSmooth hα hαβ 0 0).2 x 0
        have hg0 : gradient f0 0 = 0 := by rw [quad_grad hα 0 0 0]; simp
        rw [hg0, sub_zero, sub_zero] at hsm
        exact hsm
      have hsmn : ‖η (t + 1) • gradient f0 x‖ = |η (t + 1)| * ‖gradient f0 x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have hbd := hT0 t (le_max_right T T0)
      have hprod : (L : ℝ) * ‖η (t + 1) • gradient f0 x‖ ≤
          |η (t + 1)| * (L : ℝ) * β * ‖x‖ := by
        rw [hsmn]
        have := mul_le_mul_of_nonneg_left hgn (mul_nonneg (abs_nonneg (η (t + 1))) L.coe_nonneg)
        linarith
      have h1 : ‖x‖ - |η (t + 1)| * (L : ℝ) * β * ‖x‖ ≤ ‖Ft (x, η (t + 1) • gradient f0 x)‖ := by
        linarith only [htri, hlip, hprod]
      have h2 : δ * ‖x‖ ≤ (1 - |η (t + 1)| * (L : ℝ) * β) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [hbd]) (norm_nonneg x)
      linarith only [h1, h2]

end Audit.A8353
