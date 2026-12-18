import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7304

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Job size sigma_j = t_j + p_j. -/
def obligSigma (t p : ι → ℝ) (j : ι) : ℝ := t j + p j

/-- m_j = max {t_j, p_j}. -/
def obligM (t p : ι → ℝ) (j : ι) : ℝ := max (t j) (p j)

/-- A job is imbalanced if m_j >= mu * min {t_j, p_j}. -/
def obligImbalanced (μ : ℝ) (t p : ι → ℝ) (j : ι) : Prop :=
  μ * min (t j) (p j) ≤ obligM t p j

/-- An arc jk is red if j is imbalanced, m_j >= t_k >= nu * m_j and p_k >= nu * t_k. -/
def obligRed (μ ν : ℝ) (t p : ι → ℝ) (j k : ι) : Prop :=
  obligImbalanced μ t p j ∧ t k ≤ obligM t p j ∧ ν * obligM t p j ≤ t k ∧ ν * t k ≤ p k

/-- The standing assumptions on the two parameters, as in Section 3.2. -/
def obligParam (μ ν : ℝ) : Prop :=
  1 < μ ∧ 0 < ν ∧ ν < 1 ∧ 1 / ν < μ ∧ 1 + 1 / μ ≤ ν + ν ^ 2

/-- Non-negative test and processing times. -/
def obligNonneg (t p : ι → ℝ) : Prop :=
  (∀ j, 0 ≤ t j) ∧ (∀ j, 0 ≤ p j)

/-- The general-position assumption used in Section 3: no two test times, processing
times or sizes coincide, and no test/processing/size value equals another kind of value. -/
def obligGenPos (t p : ι → ℝ) : Prop :=
  (∀ j k, t j = t k → j = k) ∧
  (∀ j k, p j = p k → j = k) ∧
  (∀ j k, obligSigma t p j = obligSigma t p k → j = k) ∧
  (∀ j k, t j ≠ p k) ∧
  (∀ j k, t j ≠ obligSigma t p k) ∧
  (∀ j k, p j ≠ obligSigma t p k)

/-- One operation of a two-job subsystem: the Bool tag selects the job (false = first,
true = second), the second Bool is true for the processing part.
The real component is its beta-SORT priority. -/
abbrev obligPrioOp := Bool × Bool × ℝ

/-- Merge two priority sequences while preserving the order inside each sequence,
which is exactly the order in which beta-SORT executes the operations of two jobs. -/
noncomputable def obligMerge : List obligPrioOp → List obligPrioOp → List obligPrioOp
  | [], l => l
  | l, [] => l
  | a :: as, b :: bs =>
      if a.2.2 ≤ b.2.2 then a :: obligMerge as (b :: bs) else b :: obligMerge (a :: as) bs
termination_by l₁ l₂ => l₁.length + l₂.length
decreasing_by
  simp_wf
  simp only [List.length_cons]
  omega

/-- The chain of operations of one job: its test (priority beta * t) then its
processing part (priority p). The Bool tag identifies the job in the two-job subsystem. -/
def obligChain (tag : Bool) (β t p : ℝ) : List obligPrioOp :=
  [(tag, false, β * t), (tag, true, p)]

/-- Execution order of the four operations of two jobs j and k under beta-SORT,
as pairs (job tag, is processing part). -/
noncomputable def obligPairOrder (β tj pj tk pk : ℝ) : List (Bool × Bool) :=
  (obligMerge (obligChain false β tj pj) (obligChain true β tk pk)).map (fun x => (x.1, x.2.1))

/-- Duration of an operation in the two-job subsystem. -/
def obligOpDur (tj pj tk pk : ℝ) : Bool × Bool → ℝ
  | (false, false) => tj
  | (false, true) => pj
  | (true, false) => tk
  | (true, true) => pk

/-- Total duration of the operations of one job executed strictly before the given
operation; the operation itself is identified by its position in the order. -/
def obligSumBefore (order : List (Bool × Bool)) (target : Bool × Bool)
    (jobTag : Bool) (dur : Bool × Bool → ℝ) : ℝ :=
  ((order.takeWhile (fun o => o ≠ target)).filter (fun o => o.1 = jobTag)).map dur |>.sum

/-- The delay that job j causes for job k in the 1-SORT schedule. -/
noncomputable def obligDelayOne (t p : ι → ℝ) (j k : ι) : ℝ :=
  let order := obligPairOrder 1 (t j) (p j) (t k) (p k)
  let dur := obligOpDur (t j) (p j) (t k) (p k)
  obligSumBefore order (true, true) false dur

/-- D(j,k): the delay that j and k cause for each other in the 1-SORT schedule. -/
noncomputable def obligD (t p : ι → ℝ) (j k : ι) : ℝ :=
  obligDelayOne t p j k + obligDelayOne t p k j

/-- D*(j,k) = min {sigma_j, sigma_k}, the pairwise delay in the optimal schedule. -/
def obligDStar (t p : ι → ℝ) (j k : ι) : ℝ :=
  min (obligSigma t p j) (obligSigma t p k)

/-- The delay ratio of an arc. -/
noncomputable def obligRho (t p : ι → ℝ) (j k : ι) : ℝ :=
  obligD t p j k / obligDStar t p j k

/-- The set V_I of imbalanced jobs. -/
noncomputable def obligVI (μ : ℝ) (t p : ι → ℝ) : Finset ι :=
  by classical exact Finset.univ.filter (fun j => obligImbalanced μ t p j)

/-- N^-(k): the vertices with an outgoing red arc to k. -/
noncomputable def obligNin (μ ν : ℝ) (t p : ι → ℝ) (k : ι) : Finset ι :=
  by classical exact Finset.univ.filter (fun j => obligRed μ ν t p j k)

/-- V_R: the vertices with at least one incoming red arc. -/
noncomputable def obligVR (μ ν : ℝ) (t p : ι → ℝ) : Finset ι :=
  by classical exact Finset.univ.filter (fun k => (obligNin μ ν t p k).Nonempty)

/-- P(k): the vertices of V_R that come before k in the order of increasing test
times and have a red arc from some vertex of N^-(k). -/
noncomputable def obligP (μ ν : ℝ) (t p : ι → ℝ) (k : ι) : Finset ι :=
  by
    classical
    exact Finset.univ.filter
      (fun r => t r < t k ∧ ∃ j ∈ obligNin μ ν t p k, obligRed μ ν t p j r)

/-- The set of unordered pairs of distinct vertices of a finite set. -/
def obligEdges (s : Finset ι) : Finset (Finset ι) := s.powersetCard 2

/-- The polynomial whose only real root is mu_0 in Corollary 3.2. -/
def obligPoly (x : ℝ) : ℝ := -2 - 8 * x - 13 * x ^ 2 - 11 * x ^ 3 - 4 * x ^ 4 + x ^ 5

/-- Maximum of a nonempty list of reals, starting from 0. -/
def obligMaxList (l : List ℝ) : ℝ := l.foldr max 0

/-- The ratio rho of Theorem 3.1. -/
noncomputable def obligRhoBound (μ ν : ℝ) : ℝ :=
  obligMaxList [
    (ν + ν ^ 2 + 2 + 2 / μ) / (ν + ν ^ 2 + 1 + 1 / μ),
    1 + 1 / (2 + ν),
    (4 / ν + 4 / (μ * ν) + ν + ν ^ 2 + 1) / (2 / ν + 2 / (μ * ν) + ν + ν ^ 2),
    (4 / ν + 4 / (ν * μ) + ν + 1 / (μ + 1)) / (2 / ν + 2 / (μ * ν) + ν),
    (4 + 5 / μ + ν) / (2 + 2 / μ + ν),
    1 + 1 / (ν + ν ^ 2),
    1 + 1 / (ν * (μ + 1)),
    (2 * μ + 1) / (μ + 1),
    1 + ν]

/-- Sum of completion times of 1-SORT, written with the pairwise delays (Eq. (3)). -/
noncomputable def obligAlg (t p : ι → ℝ) : ℝ :=
  (∑ j, obligSigma t p j) + ∑ j, ∑ k, (if j = k then 0 else obligD t p j k / 2)

/-- Optimal sum of completion times (Eq. (4)). -/
noncomputable def obligOpt (t p : ι → ℝ) : ℝ :=
  (∑ j, obligSigma t p j) + ∑ j, ∑ k, (if j = k then 0 else obligDStar t p j k / 2)

-- Lemma 3.3
def claim_3 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    obligNonneg t p → obligGenPos t p →
    ∀ μ ν : ℝ, obligParam μ ν → ∀ j k : α, obligRed μ ν t p j k →
      obligSigma t p j ≤ obligSigma t p k

-- Lemma 3.4
def claim_4 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    obligNonneg t p → obligGenPos t p →
    ∀ μ ν : ℝ, obligParam μ ν → ∀ j k : α, j ≠ k → ¬ obligRed μ ν t p j k →
      obligRho t p j k ≤ max ((2 * μ + 1) / (μ + 1)) (1 + ν)

-- Lemma 3.5
def claim_5 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    obligNonneg t p → obligGenPos t p →
    ∀ μ ν : ℝ, obligParam μ ν → ∀ k : α, (obligNin μ ν t p k).Nonempty →
      ∀ j1 j2 j : α, obligRed μ ν t p j1 k → obligRed μ ν t p j2 k →
        obligImbalanced μ t p j →
        obligM t p j1 ≤ obligM t p j → obligM t p j ≤ obligM t p j2 →
        obligRed μ ν t p j k

-- Lemma 3.6
def claim_6 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    obligNonneg t p → obligGenPos t p →
    ∀ μ ν : ℝ, obligParam μ ν → ∀ k : α, (obligNin μ ν t p k).Nonempty →
      ∀ r : α, r ∈ obligP μ ν t p k →
        (∀ j2 : α, j2 ∈ obligNin μ ν t p k → ∀ j1 : α, j1 ∈ obligNin μ ν t p k →
            j1 ∈ obligNin μ ν t p r → obligM t p j2 ≤ obligM t p j1 →
            j2 ∈ obligNin μ ν t p r) ∧
        (∀ x : α, x ∈ obligNin μ ν t p r →
            ∃ j : α, j ∈ obligNin μ ν t p k ∧ obligM t p x ≤ obligM t p j)

-- Lemma 3.7
def claim_7 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    obligNonneg t p → obligGenPos t p →
    ∀ μ ν : ℝ, obligParam μ ν → ∀ k i j : α, i ≠ j →
      obligRed μ ν t p i k → obligRed μ ν t p j k →
      t k ≤ obligDStar t p i j ∧ obligRho t p i j ≤ 1 + 1 / (μ * ν)

-- Lemma 3.8
def claim_8 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    obligNonneg t p → obligGenPos t p →
    ∀ μ ν : ℝ, obligParam μ ν → ∀ k j : α, j ∈ obligP μ ν t p k →
      (ν + ν ^ 2) * t k ≤ obligDStar t p j k ∧ obligRho t p j k ≤ 1 + 1 / (ν + ν ^ 2)

-- Lemma 3.11
def claim_11 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    obligNonneg t p → obligGenPos t p →
    ∀ μ ν : ℝ, obligParam μ ν → ∀ k j : α, obligRed μ ν t p j k →
      (∀ x : α, obligRed μ ν t p x k → x = j) →
      (obligSigma t p k + obligD t p j k) / (obligSigma t p k + obligDStar t p j k) ≤
        (ν + ν ^ 2 + 2 + 2 / μ) / (ν + ν ^ 2 + 1 + 1 / μ)

/-- The split of an arc that is used both as a blue and as a green arc into a
special green part and a special blue part, with the algorithm and optimal delays
assigned to each part. -/
structure obligSplit where
  dsG : ℝ
  dsB : ℝ
  dG : ℝ
  dB : ℝ

/-- A special blue arc in G_k: it is the blue part of the split of an arc ij that is
both blue (i, j in N^-(k)) and green, with the delay split proportionally.
The last hypothesis records that i and j have processing times at least t_k. -/
def obligSpecialBlue (μ ν : ℝ) (t p : ι → ℝ) (k i j : ι) (s : obligSplit) : Prop :=
  i ≠ j ∧
  obligRed μ ν t p i k ∧ obligRed μ ν t p j k ∧
  (∃ s0 : ι, obligRed μ ν t p s0 i ∧ obligRed μ ν t p s0 j) ∧
  t k ≤ min (p i) (p j) ∧
  s.dsG + s.dsB = obligDStar t p i j ∧
  s.dG + s.dB = obligD t p i j ∧
  min (t i) (t j) ≤ s.dsG ∧ min (p i) (p j) ≤ s.dsB ∧
  s.dG * obligDStar t p i j = s.dsG * obligD t p i j ∧
  s.dB * obligDStar t p i j = s.dsB * obligD t p i j

/-- A special green arc in G_k: it is the green part of the split of an arc rk with
r in P(k) that is both green and blue, with the delay split proportionally.
The last hypothesis records the inequality between the two test times. -/
def obligSpecialGreen (μ ν : ℝ) (t p : ι → ℝ) (k r : ι) (s : obligSplit) : Prop :=
  r ∈ obligP μ ν t p k ∧
  (∃ s0 : ι, obligRed μ ν t p s0 r ∧ obligRed μ ν t p s0 k) ∧
  ν * t k ≤ t r ∧
  s.dsG + s.dsB = obligDStar t p r k ∧
  s.dG + s.dB = obligD t p r k ∧
  min (t r) (t k) ≤ s.dsG ∧ min (p r) (p k) ≤ s.dsB ∧
  s.dG * obligDStar t p r k = s.dsG * obligD t p r k ∧
  s.dB * obligDStar t p r k = s.dsB * obligD t p r k

-- Lemma 3.9
def claim_9 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    obligNonneg t p → obligGenPos t p →
    ∀ μ ν : ℝ, obligParam μ ν → ∀ k i j : α, ∀ s : obligSplit,
      obligSpecialBlue μ ν t p k i j s →
      t k ≤ s.dsB ∧ s.dB / s.dsB ≤ 1 + 1 / (ν * (μ + 1))

-- Lemma 3.10
def claim_10 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    obligNonneg t p → obligGenPos t p →
    ∀ μ ν : ℝ, obligParam μ ν → ∀ k r : α, ∀ s : obligSplit,
      obligSpecialGreen μ ν t p k r s →
      ν * t k ≤ s.dsG ∧ s.dG / s.dsG ≤ 1 + 1 / (ν * (μ + 1))

-- Theorem 3.1
def claim_1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (t p : α → ℝ),
    obligNonneg t p → obligGenPos t p →
    ∀ μ ν : ℝ, obligParam μ ν →
      obligAlg t p ≤ obligRhoBound μ ν * obligOpt t p

-- Corollary 3.2
def claim_2 : Prop :=
  ∃ μ0 ν0 : ℝ,
    obligPoly μ0 = 0 ∧
    (∀ x : ℝ, obligPoly x = 0 → x = μ0) ∧
    ν0 = μ0 / (μ0 + 1) ∧
    obligParam μ0 ν0 ∧
    (∀ μ ν : ℝ, obligParam μ ν → obligRhoBound μ0 ν0 ≤ obligRhoBound μ ν) ∧
    obligRhoBound μ0 ν0 = (1 + 2 * μ0) / (1 + μ0) ∧
    obligRhoBound μ0 ν0 ≤ 1.86039

-- Section 4: uniform test times.

/-- Operations of a schedule: a job together with the flag true for its processing part. -/
abbrev obligOp (α : Type) := α × Bool

/-- The jobs whose test occurs among the first m operations of a schedule. -/
def obligTestedBefore {α : Type} [DecidableEq α] (s : List (obligOp α)) (m : ℕ) : Finset α :=
  ((s.take m).filterMap (fun o => if o.2 then none else some o.1)).toFinset

/-- A deterministic online algorithm: its next operation is determined by the operations
performed so far together with the processing times revealed by the tests so far. -/
def obligCausal {α : Type} [DecidableEq α] (A : (α → ℝ) → List (obligOp α)) : Prop :=
  ∀ (p q : α → ℝ) (m : ℕ),
    (A p).take m = (A q).take m →
    (∀ j ∈ obligTestedBefore (A p) m, p j = q j) →
    (A p).take (m + 1) = (A q).take (m + 1)

/-- A valid schedule contains every test and every processing part exactly once,
and the test of a job comes before its processing part. -/
def obligValidSchedule {α : Type} [Fintype α] [DecidableEq α] (s : List (obligOp α)) : Prop :=
  s.Perm (Finset.univ.toList.flatMap (fun j => [(j, false), (j, true)])) ∧
  ∀ j : α,
    s.findIdx (fun o => decide (o.1 = j ∧ o.2 = false)) <
      s.findIdx (fun o => decide (o.1 = j ∧ o.2 = true))

/-- Duration of an operation when the processing time is p. -/
def obligOpTime {α : Type} (p : α → ℝ) (o : obligOp α) : ℝ :=
  if o.2 then p o.1 else 1

/-- Sum of completion times of a schedule. -/
noncomputable def obligScheduleCost {α : Type} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (s : List (obligOp α)) : ℝ :=
  ∑ j : α,
    ((s.take (s.findIdx (fun o => decide (o.1 = j ∧ o.2 = true)) + 1)).map
      (obligOpTime p)).sum

/-- Accumulator for the sum of completion times: time is the current time, cost the
sum of the completion times of the processing operations seen so far. -/
def obligCostGo : List (Bool × ℝ) → ℝ → ℝ → ℝ
  | [], _, cost => cost
  | (isProc, dur) :: rest, time, cost =>
      obligCostGo rest (time + dur) (if isProc then cost + (time + dur) else cost)

/-- Sum of completion times of a tagged operation list (true = processing operation). -/
def obligSumC (d : List (Bool × ℝ)) : ℝ := obligCostGo d 0 0

/-- Optimal sum of completion times for uniform test times: SPT on the sizes 1 + p_j. -/
noncomputable def obligOptUniform {α : Type} [Fintype α] (p : α → ℝ) : ℝ :=
  obligSumC (((Finset.univ.toList.map p).mergeSort).flatMap (fun x => [(false, 1), (true, x)]))

/-- The durations executed by SIDLE for a given test order: each test takes one unit,
a short job is processed right after its test, the long processing parts are executed
after all tests in SPT order. -/
noncomputable def obligSidleDur {α : Type} [DecidableEq α]
    (y : ℝ) (p : α → ℝ) (order : List α) : List (Bool × ℝ) :=
  (order.flatMap (fun j => if p j ≤ y then [(false, 1), (true, p j)] else [(false, 1)])) ++
    (((order.filter (fun j => decide (y < p j))).map p).mergeSort.map (fun x => (true, x)))

/-- Sum of completion times of SIDLE for a given test order. -/
noncomputable def obligSidleCost {α : Type} [DecidableEq α]
    (y : ℝ) (p : α → ℝ) (order : List α) : ℝ :=
  obligSumC (obligSidleDur y p order)

-- Theorem 4.2
def claim_14 : Prop :=
  ∃ y0 : ℝ,
    2 * y0 ^ 3 - 9 * y0 ^ 2 + 10 * y0 - 2 = 0 ∧
    1 < y0 ∧ y0 < 2 ∧
    (∀ y : ℝ, 1 < y → y < 2 → 2 * y ^ 3 - 9 * y ^ 2 + 10 * y - 2 = 0 → y = y0) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] (p : α → ℝ) (order : List α),
      (∀ j, 0 ≤ p j) → order.Nodup → (∀ j, j ∈ order) →
      obligSidleCost y0 p order ≤
        (1 / 2 * (1 - y0 + y0 ^ 2 +
          Real.sqrt (9 - 2 * y0 - y0 ^ 2 - 2 * y0 ^ 3 + y0 ^ 4))) * obligOptUniform p) ∧
    (1 / 2 * (1 - y0 + y0 ^ 2 +
      Real.sqrt (9 - 2 * y0 - y0 ^ 2 - 2 * y0 ^ 3 + y0 ^ 4))) ≤ 1.585

-- Theorem 4.1
def claim_13 : Prop :=
  ∀ (A : (n : ℕ) → (Fin n → ℝ) → List (obligOp (Fin n))),
    (∀ n, obligCausal (A n)) →
    (∀ (n : ℕ) (p : Fin n → ℝ), obligValidSchedule (A n p)) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ), 0 < n ∧ ∃ p : Fin n → ℝ,
        (∀ j, 0 ≤ p j) ∧
        Real.sqrt 2 - ε ≤ obligScheduleCost p (A n p) / obligOptUniform p

end Audit.A7304
