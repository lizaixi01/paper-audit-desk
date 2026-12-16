import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4456

/-- Confidence radius used in phase i after n previous pulls. -/
noncomputable def faZoomRadius (i n : ℕ) : ℝ := Real.sqrt (8 * (i : ℝ) / (2 + (n : ℝ)))

/-- Supremum of the expected rewards. -/
noncomputable def faMeanSup {X : Type*} (μ : X → ℝ) : ℝ := sSup (Set.range μ)

/-- Shortfall from the supremal expected reward. -/
noncomputable def faShortfall {X : Type*} (μ : X → ℝ) (v : X) : ℝ := faMeanSup μ - μ v

/-- A point x is covered by the open balls whose radii are supplied by r. -/
def faCoveredBy {X : Type*} [MetricSpace X] (A : Set X) (r : X → ℝ) (x : X) : Prop :=
  ∃ v ∈ A, dist x v < r v

/-- The zooming index with exploration bonus twice the confidence radius. -/
def faIndex {X : Type*} (avg r : X → ℝ) (v : X) : ℝ := avg v + 2 * r v

/-- Data and transition laws of one phase of the zooming algorithm, with arbitrary
tie breaking and arbitrary realized reward samples. Time t is the state before round t;
the active set is recorded after the activation step of that round. -/
structure ZoomingPhaseRun (X : Type) [MetricSpace X] (μ : X → ℝ) (i : ℕ) where
  active : ℕ → Set X
  played : ℕ → X
  reward : ℕ → ℝ
  draws : ℕ → X → ℕ
  avg : ℕ → X → ℝ
  reward_range : ∀ s, s < 2 ^ i → reward s ∈ Set.Icc (0 : ℝ) 1
  draws_zero : ∀ v, draws 0 v = 0
  avg_zero : ∀ v, avg 0 v = 0
  initial_nonempty : ∃ v, v ∈ active 0
  initial_at_most_one : ∀ v w, v ∈ active 0 → w ∈ active 0 → v = w
  active_monotone : ∀ s, s < 2 ^ i → active s ⊆ active (s + 1)
  fresh_next : ∀ s, s < 2 ^ i → ∀ v, v ∈ active (s + 1) → v ∉ active s →
    ¬ faCoveredBy (active s) (fun u => faZoomRadius i (draws (s + 1) u)) v
  activation_next : ∀ s, s < 2 ^ i →
    (∃ x : X, ¬ faCoveredBy (active s) (fun u => faZoomRadius i (draws (s + 1) u)) x) →
    ∃ v, v ∈ active (s + 1) ∧ v ∉ active s
  at_most_one_new : ∀ s, s < 2 ^ i → ∀ v w, v ∈ active (s + 1) → v ∉ active s →
    w ∈ active (s + 1) → w ∉ active s → v = w
  played_active : ∀ s, s < 2 ^ i → played s ∈ active s
  played_max_index : ∀ s, s < 2 ^ i → ∀ v ∈ active s,
    faIndex (avg s) (fun u => faZoomRadius i (draws s u)) v ≤ 
      faIndex (avg s) (fun u => faZoomRadius i (draws s u)) (played s)
  draws_played : ∀ s, s < 2 ^ i → draws (s + 1) (played s) = draws s (played s) + 1
  draws_other : ∀ s, s < 2 ^ i → ∀ v, v ≠ played s → draws (s + 1) v = draws s v
  avg_played : ∀ s, s < 2 ^ i →
    avg (s + 1) (played s) = (avg s (played s) * (draws s (played s) : ℝ) + reward s) /
      ((draws s (played s) : ℝ) + 1)
  avg_other : ∀ s, s < 2 ^ i → ∀ v, v ≠ played s → avg (s + 1) v = avg s v

/-- Definition 3.1 of a clean phase. -/
def CleanPhase {X : Type} [MetricSpace X] (μ : X → ℝ) (i : ℕ)
    (run : ZoomingPhaseRun X μ i) : Prop :=
  ∀ t, t ≤ 2 ^ i → ∀ v, 0 < run.draws t v →
    |run.avg t v - μ v| ≤ faZoomRadius i (run.draws t v)

/-- Lemma 3.2 (lm:bound-active), including the big-O consequence with a single
absolute positive constant. -/
def claim_5 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (X : Type) [MetricSpace X] [Nonempty X] (μ : X → ℝ) (i : ℕ),
      1 ≤ i → (∀ v, μ v ∈ Set.Icc (0 : ℝ) 1) →
      ∀ run : ZoomingPhaseRun X μ i, CleanPhase μ i run →
      (∀ t, t ≤ 2 ^ i → ∀ v, faShortfall μ v ≤ 4 * faZoomRadius i (run.draws t v)) ∧
      (∀ t, t ≤ 2 ^ i → ∀ v,
        (faShortfall μ v) ^ 2 * (run.draws t v : ℝ) ≤ K * (i : ℝ))

/-- Corollary 3.3 (cor:sparsity), for any two printed active strategies (including u = v). -/
def claim_6 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X] (μ : X → ℝ) (i : ℕ),
    1 ≤ i → (∀ v, μ v ∈ Set.Icc (0 : ℝ) 1) →
    ∀ run : ZoomingPhaseRun X μ i, CleanPhase μ i run →
      ∀ t, t ≤ 2 ^ i → ∀ u v, u ∈ run.active t → v ∈ run.active t →
        dist u v > (1 / 4 : ℝ) * min (faShortfall μ u) (faShortfall μ v)

/-- Covering by finitely many open balls with radius r and cardinal bound c r^(-d). -/
def CoveringAtMost (Y : Type) [MetricSpace Y] (d : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → ∃ centers : Finset Y,
    (∀ x : Y, ∃ y ∈ centers, dist x y < r) ∧
      ((centers.card : ℝ) ≤ c * r ^ (-d))

/-- Covering dimension: infimum of the power-law exponents. -/
noncomputable def CoveringDimension (Y : Type) [MetricSpace Y] : ℝ :=
  sInf {d : ℝ | CoveringAtMost Y d}

/-- Lemma 2.2 (lem:packing). -/
def claim_8 : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [Nonempty Y] (d b r0 : ℝ),
    CoveringDimension Y = d → b < d → 0 < r0 →
    ∃ r : ℝ, 0 < r ∧ r < r0 ∧
      ∃ n : ℕ, r ^ (-b) ≤ (n : ℝ) ∧
        ∃ centers : Fin n → Y,
          ∀ i j, i ≠ j → 2 * r ≤ dist (centers i) (centers j)

/-- The paper's min-covering dimension of a subset, using the induced metric. -/
noncomputable def faMinCov {X : Type} [MetricSpace X] (Y : Set X) : ℝ :=
  sInf {e : ℝ | ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧
    CoveringDimension {y : Y // y ∈ U} = e}

/-- The paper's max-min-covering dimension. -/
noncomputable def faMaxMinCov (X : Type) [MetricSpace X] : ℝ :=
  sSup {d : ℝ | ∃ Y : Set X, Y.Nonempty ∧ faMinCov Y = d}

/-- Definition 3.15, read literally: S is a total ordinal-indexed sequence,
properties (a), (b), and (c) are imposed at the displayed indices. -/
structure TransfiniteFatDecomposition (X : Type) [MetricSpace X] (d : ℝ) where
  beta : Ordinal
  S : Ordinal → Set X
  closed_S : ∀ η, η ≤ beta → IsClosed (S η)
  top_S : S 0 = Set.univ
  bottom_S : S beta = ∅
  decreasing_S : ∀ ν η, ν ≤ η → η ≤ beta → S η ⊆ S ν
  max_intersections : ∀ V : Set X, IsClosed V →
    ∃ ν : Ordinal, ν ≤ beta ∧ (V ∩ S ν).Nonempty ∧
      ∀ η : Ordinal, η ≤ beta → (V ∩ S η).Nonempty → η ≤ ν
  tail_cov : ∀ η : Ordinal, η ≤ beta → ∀ U : Set X, IsOpen U → S (η + 1) ⊆ U →
    CoveringDimension {x : X // x ∈ S η \ U} ≤ d

/-- Proposition 3.16 (prop:fatness-dim), with both printed edge cases retained. -/
def claim_14 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X],
    faMaxMinCov X = sInf {d : ℝ | ∃ D : TransfiniteFatDecomposition X d, True}

/-- Deterministic adaptive bandit policies: an action is selected from the past
pairs (action, realised reward), with the history listed chronologically. -/
def Policy (X : Type) : Type := List (X × ℝ) → X

instance faPolicyMeasurableSpace (X : Type) [MeasurableSpace X] :
    MeasurableSpace (Policy X) :=
  MeasurableSpace.pi

instance faHistoryMeasurableSpace (X : Type) [MeasurableSpace X] :
    MeasurableSpace (List (X × ℝ)) :=
  ⊤

/-- History generated by a deterministic policy against a table of reward samples. -/
def faTrace {X Ω : Type} (A : Policy X) (Y : ℕ → X → Ω → ℝ) (ω : Ω) : ℕ → List (X × ℝ)
  | 0 => []
  | s + 1 =>
      let h := faTrace A Y ω s
      h ++ [(A h, Y s (A h) ω)]

/-- Action taken by a deterministic policy at round s. -/
def faAction {X Ω : Type} (A : Policy X) (Y : ℕ → X → Ω → ℝ) (ω : Ω) (s : ℕ) : X :=
  A (faTrace A Y ω s)

/-- Realised cumulative reward during the first s rounds. -/
def faCumReward {X Ω : Type} (A : Policy X) (Y : ℕ → X → Ω → ℝ) (ω : Ω) (s : ℕ) : ℝ :=
  ∑ k ∈ Finset.range s, Y k (faAction A Y ω k) ω

/-- Expected regret against the supremal mean reward. -/
noncomputable def faRegret {X Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (μ : X → ℝ)
    (A : Policy X) (Y : ℕ → X → Ω → ℝ) (s : ℕ) : ℝ :=
  (s : ℝ) * faMeanSup μ - ∫ ω, faCumReward A Y ω s ∂P

/-- An environment consisting of independent [0,1]-valued reward samples with mean μ. -/
def faEnvironmentBound {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (μ : X → ℝ)
    (Y : ℕ → X → Ω → ℝ) : Prop :=
  (∀ t v, ∀ᵐ ω ∂P, Y t v ω ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ t v, (∫ ω, Y t v ω ∂P) = μ v) ∧
  ProbabilityTheory.iIndepFun (fun p : ℕ × X => Y p.1 p.2) P

/-- Expected regret of a probability law over deterministic policies. -/
noncomputable def faRandomRegret {X : Type} [MeasurableSpace X]
    (Law : MeasureTheory.Measure (Policy X)) {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (μ : X → ℝ) (Y : ℕ → X → Ω → ℝ) (s : ℕ) : ℝ :=
  ∫ A : Policy X, faRegret P μ A Y s ∂Law

/-- Validity of a randomized algorithm: a probability law over policies whose
induced expected regrets are Bochner integrable in every environment. -/
def faValidLaw (X : Type) [MeasurableSpace X] (Law : MeasureTheory.Measure (Policy X)) : Prop :=
  MeasureTheory.IsProbabilityMeasure Law ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure P →
    ∀ (μ : X → ℝ) (Y : ℕ → X → Ω → ℝ), faEnvironmentBound P μ Y →
      ∀ t : ℕ, MeasureTheory.Integrable (fun A : Policy X => faRegret P μ A Y t) Law

/-- Tilde-O with one polynomial-log ambiguity factor, for every t. -/
def faTildeBigO (f : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ t : ℕ,
    f t ≤ C * (t : ℝ) ^ γ * (Real.log ((t : ℝ) + 1)) ^ k

/-- Big-O with an instance-dependent constant, for every t. -/
def faBigOAll (f : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, f t ≤ C * (t : ℝ) ^ γ

/-- Uniform tilde-O guarantee for a deterministic policy on an admissible class of instances. -/
def faTildeGuaranteesWhere (X : Type) [MeasurableSpace X] (A : Policy X) (γ : ℝ)
    (Admissible : (X → ℝ) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure P →
    ∀ (μ : X → ℝ) (Y : ℕ → X → Ω → ℝ), faEnvironmentBound P μ Y → Admissible μ →
      faTildeBigO (fun t => faRegret P μ A Y t) γ

/-- Uniform Big-O guarantee for a deterministic policy on an admissible class of instances. -/
def faBigOGuaranteesWhere (X : Type) [MeasurableSpace X] (A : Policy X) (γ : ℝ)
    (Admissible : (X → ℝ) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure P →
    ∀ (μ : X → ℝ) (Y : ℕ → X → Ω → ℝ), faEnvironmentBound P μ Y → Admissible μ →
      faBigOAll (fun t => faRegret P μ A Y t) γ

/-- Uniform tilde-O guarantee for a randomized policy law. -/
def faLawTildeGuaranteesWhere (X : Type) [MeasurableSpace X]
    (Law : MeasureTheory.Measure (Policy X)) (γ : ℝ)
    (Admissible : (X → ℝ) → Prop) : Prop :=
  faValidLaw X Law ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure P →
    ∀ (μ : X → ℝ) (Y : ℕ → X → Ω → ℝ), faEnvironmentBound P μ Y → Admissible μ →
      faTildeBigO (fun t => faRandomRegret Law P μ Y t) γ

/-- Uniform Big-O guarantee for a randomized policy law. -/
def faLawBigOGuaranteesWhere (X : Type) [MeasurableSpace X]
    (Law : MeasureTheory.Measure (Policy X)) (γ : ℝ)
    (Admissible : (X → ℝ) → Prop) : Prop :=
  faValidLaw X Law ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure P →
    ∀ (μ : X → ℝ) (Y : ℕ → X → Ω → ℝ), faEnvironmentBound P μ Y → Admissible μ →
      faBigOAll (fun t => faRandomRegret Law P μ Y t) γ

/-- Per-instance regret dimension of a regret curve, exactly as the paper's infimum. -/
noncomputable def faInstanceRegretDim (R : ℕ → ℝ) : ℝ :=
  sInf {e : ℝ | 0 ≤ e ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t → R t ≤ (t : ℝ) ^ (1 - 1 / (e + 2))}

/-- Uniform bound on a deterministic policy's regret dimension over all bounded instances. -/
def faPolicyDimensionLE (X : Type) [MeasurableSpace X] (A : Policy X)
    (Admissible : (X → ℝ) → Prop) (e : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure P →
    ∀ (μ : X → ℝ) (Y : ℕ → X → Ω → ℝ), faEnvironmentBound P μ Y → Admissible μ →
      faInstanceRegretDim (fun t => faRegret P μ A Y t) ≤ e

/-- Uniform bound on the regret dimension of a randomized policy law. -/
def faLawDimensionLE (X : Type) [MeasurableSpace X]
    (Law : MeasureTheory.Measure (Policy X))
    (Admissible : (X → ℝ) → Prop) (e : ℝ) : Prop :=
  faValidLaw X Law ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure P →
    ∀ (μ : X → ℝ) (Y : ℕ → X → Ω → ℝ), faEnvironmentBound P μ Y → Admissible μ →
      faInstanceRegretDim (fun t => faRandomRegret Law P μ Y t) ≤ e

/-- Theorem 1.1: minimax rates on ([0,1], L_d), with the infeasible exponent lower bound. -/
def claim_1 : Prop :=
  ∀ d : ℝ, 1 ≤ d →
    let X := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}
    let γ := (d + 1) / (d + 2)
    let Admissible : (X → ℝ) → Prop := fun μ =>
      ∀ x y : X, |μ x - μ y| ≤ |(x : ℝ) - (y : ℝ)| ^ (1 / d)
    (∃ A : Policy X, Measurable A ∧ faTildeGuaranteesWhere X A γ Admissible) ∧
    (∀ γ' : ℝ, γ' < γ → ∀ Law : MeasureTheory.Measure (Policy X),
      faValidLaw X Law → ¬ faLawTildeGuaranteesWhere X Law γ' Admissible)

/-- Theorem 1.2: upper and lower rates in terms of MaxMinCOV. -/
def claim_2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X],
    let d := faMaxMinCov X
    let Admissible : (X → ℝ) → Prop := fun μ =>
      ∀ x y : X, |μ x - μ y| ≤ dist x y
    (∀ γ : ℝ, (d + 1) / (d + 2) < γ →
      ∃ A : Policy X, Measurable A ∧
        faBigOGuaranteesWhere X A γ Admissible) ∧
    (0 < d → ∀ γ : ℝ, γ < (d + 1) / (d + 2) →
      ∀ Law : MeasureTheory.Measure (Policy X), faValidLaw X Law →
        ¬ faLawBigOGuaranteesWhere X Law γ Admissible)

/-- Definition 3.8: finite d-fat decomposition of depth k.  The quotient spaces
below use the induced metric; [Fin k] represents indices 0,...,k-1. -/
structure FiniteFatDecomposition (X : Type) [MetricSpace X] (d : ℝ) where
  k : ℕ
  layer : ℕ → Set X
  closed_layer : ∀ i : ℕ, i ≤ k + 1 → IsClosed (layer i)
  top_layer : layer 0 = Set.univ
  bottom_layer : layer (k + 1) = ∅
  decreasing : ∀ i : ℕ, i ≤ k → layer (i + 1) ⊆ layer i
  leaf_dim : CoveringDimension {x : X // x ∈ layer k} ≤ d
  tail_dim : ∀ (i : Fin k) (U : Set X), IsOpen U → layer (i.val + 1) ⊆ U →
    CoveringDimension {x : X // x ∈ layer i.val ∧ x ∉ U} ≤ d

/-- Theorem 3.5: every randomized bandit algorithm has regret dimension at
least the max-min-covering dimension. -/
def claim_9 : Prop :=
  ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (d : ℝ),
    faMaxMinCov X = d →
    ∀ Law : MeasureTheory.Measure (Policy X), faValidLaw X Law →
      ∀ e : ℝ, e < d →
        ¬ faLawDimensionLE X Law (fun μ => ∀ x y : X, |μ x - μ y| ≤ dist x y) e

/-- Theorem 3.10: finite fat decomposition gives regret dimension arbitrarily
close above its exponent. -/
def claim_12 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (dstar d : ℝ),
    dstar < d → (∃ D : FiniteFatDecomposition X dstar, True) →
      ∃ A : Policy X, Measurable A ∧
        faPolicyDimensionLE X A (fun μ => ∀ x y : X, |μ x - μ y| ≤ dist x y) d

/-- Theorem 3.17: MaxMinCOV gives an algorithm with any larger regret dimension bound. -/
def claim_15 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (d : ℝ),
    faMaxMinCov X < d →
      ∃ A : Policy X, Measurable A ∧
        faPolicyDimensionLE X A (fun μ => ∀ x y : X, |μ x - μ y| ≤ dist x y) d

/-- The radius r(alpha,x) of Lemma 4.9. -/
noncomputable def faChernoffRadius (n : ℕ) (α x : ℝ) : ℝ :=
  α / (n : ℝ) + Real.sqrt (α * x / (n : ℝ))

/-- Lemma 4.9 (lm:my-chernoff), with Xi >= 0 and Xi <= 1 almost surely. -/
def claim_21 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω),
      MeasureTheory.IsProbabilityMeasure P →
      ∀ (Y : Fin n → Ω → ℝ) (μ : ℝ),
        (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) →
        ProbabilityTheory.iIndepFun Y P →
        (∀ i j, ProbabilityTheory.IdentDistrib (Y i) (Y j) P P) →
        (∫ ω, Y ⟨0, hn⟩ ω ∂P) = μ →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ α in Filter.atTop,
          P.real {ω | |((∑ i : Fin n, Y i ω) / (n : ℝ)) - μ| <
              faChernoffRadius n α ((∑ i : Fin n, Y i ω) / (n : ℝ)) ∧
            faChernoffRadius n α ((∑ i : Fin n, Y i ω) / (n : ℝ)) <
              3 * faChernoffRadius n α μ} > 1 - Real.exp (-c * α)

end Audit.A4456
