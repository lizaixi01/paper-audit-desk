import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8991

open MeasureTheory Filter Topology

/-! Stochastic combinatorial semi-bandit B = (E, Theta, P) with ground set E = Fin L. -/

/-- The return f(A, w) = sum over e in A of w(e). -/
def ret {L : ℕ} (A : Finset (Fin L)) (w : Fin L → ℝ) : ℝ :=
  ∑ e ∈ A, w e

/-- K = max over A in Theta of |A|. -/
def maxCard {L : ℕ} (Θ : Finset (Finset (Fin L))) : ℕ :=
  Θ.sup Finset.card

/-- Standing assumptions of the setting: Theta is a non-empty set of feasible subsets,
P is a probability distribution on the unit cube [0,1]^E, and (w.l.o.g., Section 2.2)
each item is contained in at least one feasible solution. -/
def IsSemiBandit {L : ℕ} (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ)) : Prop :=
  Θ.Nonempty ∧ IsProbabilityMeasure P ∧ (∀ᵐ w ∂P, ∀ e, w e ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ e : Fin L, ∃ A ∈ Θ, e ∈ A

/-- Expected weights wbar = E_{w ~ P}[w]. -/
noncomputable def meanW {L : ℕ} (P : Measure (Fin L → ℝ)) (e : Fin L) : ℝ :=
  ∫ w, w e ∂P

/-- The optimal solution A* = argmax f(A, wbar), assumed unique (footnote 1). -/
def IsUniqueOpt {L : ℕ} (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ))
    (Astar : Finset (Fin L)) : Prop :=
  Astar ∈ Θ ∧ ∀ A ∈ Θ, A ≠ Astar → ret A (meanW P) < ret Astar (meanW P)

/-- The gap Delta_A = f(A*, wbar) - f(A, wbar). -/
noncomputable def gap {L : ℕ} (P : Measure (Fin L → ℝ)) (Astar A : Finset (Fin L)) : ℝ :=
  ret Astar (meanW P) - ret A (meanW P)

/-- An offline optimization oracle u ↦ argmax_{A in Theta} f(A, u) (any tie-breaking),
which is a measurable map. -/
def IsOracle {L : ℕ} (Θ : Finset (Finset (Fin L))) (orc : (Fin L → ℝ) → Finset (Fin L)) :
    Prop :=
  (∀ u, orc u ∈ Θ ∧ ∀ A ∈ Θ, ret A u ≤ ret (orc u) u) ∧
    ∀ A : Finset (Fin L), MeasurableSet (orc ⁻¹' {A})

/-- Confidence radius c_{t,s} = sqrt(1.5 log t / s). -/
noncomputable def confRad (t : ℝ) (s : ℕ) : ℝ :=
  Real.sqrt (1.5 * Real.log t / (s : ℝ))

/-- Internal state of CombUCB1 (Algorithms 1 and 2): estimates what, counters T,
and the set of items still unobserved by the initialization procedure Init. -/
structure UCBState (L : ℕ) where
  what : Fin L → ℝ
  cnt : Fin L → ℕ
  unobs : Finset (Fin L)

/-- Initial state: what = 0, u = 1 on all items; counters are 1 after Init. -/
def initState (L : ℕ) : UCBState L :=
  ⟨fun _ => 0, fun _ => 1, Finset.univ⟩

/-- Solution chosen at time t from the state after t - 1 steps: while some item is
unobserved, Init calls the oracle on the indicator u; afterwards CombUCB1 calls the oracle on
U_t(e) = what(e) + c_{t-1, T_{t-1}(e)}. -/
noncomputable def ucbChoose {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L)) (t : ℕ)
    (s : UCBState L) : Finset (Fin L) :=
  if s.unobs.Nonempty then orc (fun e => if e ∈ s.unobs then 1 else 0)
  else orc (fun e => s.what e + confRad ((t : ℝ) - 1) (s.cnt e))

/-- State update after choosing A and observing the weights w(e), e in A. -/
noncomputable def ucbUpdate {L : ℕ} (s : UCBState L) (A : Finset (Fin L)) (w : Fin L → ℝ) :
    UCBState L :=
  if s.unobs.Nonempty then
    ⟨fun e => if e ∈ A then w e else s.what e, s.cnt, s.unobs \ A⟩
  else
    ⟨fun e => if e ∈ A then ((s.cnt e : ℝ) * s.what e + w e) / ((s.cnt e : ℝ) + 1)
        else s.what e,
      fun e => if e ∈ A then s.cnt e + 1 else s.cnt e, s.unobs⟩

/-- State of CombUCB1 after k steps, for the weight sequence ws (ws t = w_t, t ≥ 1). -/
noncomputable def ucbSt {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (ws : ℕ → Fin L → ℝ) : ℕ → UCBState L
  | 0 => initState L
  | k + 1 => ucbUpdate (ucbSt orc ws k) (ucbChoose orc (k + 1) (ucbSt orc ws k)) (ws (k + 1))

/-- The solution A_t chosen at time t ≥ 1. -/
noncomputable def ucbAct {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (ws : ℕ → Fin L → ℝ) (t : ℕ) : Finset (Fin L) :=
  ucbChoose orc t (ucbSt orc ws (t - 1))

/-- The counter T_{t-1}(e). -/
noncomputable def ucbCnt {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (ws : ℕ → Fin L → ℝ) (t : ℕ) (e : Fin L) : ℕ :=
  (ucbSt orc ws (t - 1)).cnt e

/-- t ≥ t_0, i.e. time t is a non-initialization step of CombUCB1. -/
noncomputable def ucbMain {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (ws : ℕ → Fin L → ℝ) (t : ℕ) : Prop :=
  (ucbSt orc ws (t - 1)).unobs = ∅

/-- The weight sequence w_1, ..., w_n read off from v : Fin n → [0,1]^E (w_t = v (t - 1)). -/
def extW {L n : ℕ} (v : Fin n → Fin L → ℝ) (t : ℕ) : Fin L → ℝ :=
  if h : t - 1 < n then v ⟨t - 1, h⟩ else fun _ => 0

/-- Expected cumulative regret R(n) = E[sum_{t=1}^n (f(A*, w_t) - f(A_t, w_t))] of CombUCB1,
where w_1, ..., w_n are i.i.d. from P. -/
noncomputable def ucbRegret {L : ℕ} (P : Measure (Fin L → ℝ)) [IsProbabilityMeasure P]
    (orc : (Fin L → ℝ) → Finset (Fin L)) (Astar : Finset (Fin L)) (n : ℕ) : ℝ :=
  ∫ v, ∑ t ∈ Finset.Icc 1 n,
      (ret Astar (extW v t) - ret (ucbAct orc (extW v) t) (extW v t))
    ∂(Measure.pi fun _ : Fin n => P)

/-- The event F_t of (eq:suboptimality event):
Delta_{A_t} ≤ 2 sum_{e in A_t minus A*} c_{n, T_{t-1}(e)} and Delta_{A_t} > 0. -/
noncomputable def Fev {L : ℕ} (P : Measure (Fin L → ℝ)) (orc : (Fin L → ℝ) → Finset (Fin L))
    (Astar : Finset (Fin L)) (ws : ℕ → Fin L → ℝ) (n t : ℕ) : Prop :=
  gap P Astar (ucbAct orc ws t) ≤
      2 * ∑ e ∈ ucbAct orc ws t \ Astar, confRad (n : ℝ) (ucbCnt orc ws t e) ∧
    0 < gap P Astar (ucbAct orc ws t)

/-- Rhat(n) = sum_{t = t_0}^n Delta_{A_t} 1{F_t}. -/
noncomputable def Rhat {L : ℕ} (P : Measure (Fin L → ℝ)) (orc : (Fin L → ℝ) → Finset (Fin L))
    (Astar : Finset (Fin L)) (ws : ℕ → Fin L → ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ t ∈ Finset.Icc 1 n,
    if ucbMain orc ws t ∧ Fev P orc Astar ws n t then gap P Astar (ucbAct orc ws t) else 0

/-- The set S_t of items in A_t minus A* observed at most m times up to time t. -/
noncomputable def lowSet {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (Astar : Finset (Fin L)) (ws : ℕ → Fin L → ℝ) (t : ℕ) (m : ℝ) : Finset (Fin L) := by
  classical
  exact (ucbAct orc ws t \ Astar).filter (fun e => (ucbCnt orc ws t e : ℝ) ≤ m)

/-- Delta_{e,min}: minimum gap of a suboptimal solution containing item e
(under the standing assumptions this set of gaps is non-empty for every e not in A*). -/
noncomputable def minGap {L : ℕ} (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ))
    (Astar : Finset (Fin L)) (e : Fin L) : ℝ := by
  classical
  exact
    if h : ((Θ.filter (fun A => e ∈ A ∧ 0 < gap P Astar A)).image (gap P Astar)).Nonempty then
      ((Θ.filter (fun A => e ∈ A ∧ 0 < gap P Astar A)).image (gap P Astar)).min' h
    else 0

/-- Theorem 2. -/
def claim_1 : Prop :=
  ∀ (L : ℕ) (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ)) [IsProbabilityMeasure P]
    (Astar : Finset (Fin L)) (orc : (Fin L → ℝ) → Finset (Fin L)) (Δ : ℝ),
    IsSemiBandit Θ P → IsUniqueOpt Θ P Astar → IsOracle Θ orc →
    0 < Δ → (∀ A ∈ Θ, A ≠ Astar → gap P Astar A = Δ) →
    ∀ n : ℕ, ucbRegret P orc Astar n ≤
      ((maxCard Θ : ℝ) ^ ((4 : ℝ) / 3)) * (L : ℝ) * (48 / Δ) * Real.log n +
        (Real.pi ^ 2 / 3 + 1) * (maxCard Θ : ℝ) * (L : ℝ)

/-- Lemma 1. -/
def claim_2 : Prop :=
  ∀ (L : ℕ) (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ)) [IsProbabilityMeasure P]
    (Astar : Finset (Fin L)) (orc : (Fin L → ℝ) → Finset (Fin L)),
    IsSemiBandit Θ P → IsUniqueOpt Θ P Astar → IsOracle Θ orc →
    ∀ n : ℕ, ucbRegret P orc Astar n ≤
      (∫ v, Rhat P orc Astar (extW v) n ∂(Measure.pi fun _ : Fin n => P)) +
        (Real.pi ^ 2 / 3 + 1) * (maxCard Θ : ℝ) * (L : ℝ)

/-- Lemma 2 (event G_{2,t} written with the threshold alpha d^2/(sqrt alpha - 1)^2 * 6/Delta^2 * log n
multiplied out by (sqrt alpha - 1)^2, so that alpha = 1 gives the threshold +infinity). -/
def claim_3 : Prop :=
  ∀ (L : ℕ) (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ)) [IsProbabilityMeasure P]
    (Astar : Finset (Fin L)) (orc : (Fin L → ℝ) → Finset (Fin L)),
    IsSemiBandit Θ P → IsUniqueOpt Θ P Astar → IsOracle Θ orc →
    ∀ (ws : ℕ → Fin L → ℝ) (n t : ℕ) (α d : ℝ), 1 ≤ t → 1 ≤ α → 0 < d →
      Fev P orc Astar ws n t →
      let Δt := gap P Astar (ucbAct orc ws t)
      let S := lowSet orc Astar ws t
        (α * (maxCard Θ : ℝ) ^ 2 * (6 / Δt ^ 2) * Real.log n)
      d ≤ (S.card : ℝ) ∨
        ((S.card : ℝ) < d ∧ ∃ e ∈ ucbAct orc ws t \ Astar,
          (ucbCnt orc ws t e : ℝ) * (Real.sqrt α - 1) ^ 2 ≤
            α * d ^ 2 * (6 / Δt ^ 2) * Real.log n)

/-- Theorem 3. -/
def claim_4 : Prop :=
  ∀ (L : ℕ) (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ)) [IsProbabilityMeasure P]
    (Astar : Finset (Fin L)) (orc : (Fin L → ℝ) → Finset (Fin L)),
    IsSemiBandit Θ P → IsUniqueOpt Θ P Astar → IsOracle Θ orc →
    ∀ n : ℕ, ucbRegret P orc Astar n ≤
      (∑ e ∈ Finset.univ \ Astar,
        ((maxCard Θ : ℝ) ^ ((4 : ℝ) / 3)) * (96 / minGap Θ P Astar e) * Real.log n) +
        (Real.pi ^ 2 / 3 + 1) * (maxCard Θ : ℝ) * (L : ℝ)

/-- Sequences (alpha_i), (beta_i) as in (eq:condition 1), (eq:condition 2) together with
(eq:condition 3): 1 = beta_0 > beta_1 > ..., alpha_1 > alpha_2 > ..., both tending to 0, and
sqrt 6 * sum_{i ≥ 1} (beta_{i-1} - beta_i)/sqrt(alpha_i) ≤ 1 (the series converging). -/
def CascadeSeq (α β : ℕ → ℝ) : Prop :=
  β 0 = 1 ∧ StrictAnti β ∧ StrictAntiOn α (Set.Ici 1) ∧
    Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧
    Summable (fun i : ℕ => (β i - β (i + 1)) / Real.sqrt (α (i + 1))) ∧
    Real.sqrt 6 * ∑' i : ℕ, (β i - β (i + 1)) / Real.sqrt (α (i + 1)) ≤ 1

/-- Lemma 3: if F_t happens then G_{i,t} happens for some i ≥ 1, where
m_{i,t} = alpha_i K^2/Delta_{A_t}^2 log n and
G_{i,t} = (for all 1 ≤ j < i, |S_j| < beta_j K) and |S_i| ≥ beta_i K. -/
def claim_5 : Prop :=
  ∀ (L : ℕ) (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ)) [IsProbabilityMeasure P]
    (Astar : Finset (Fin L)) (orc : (Fin L → ℝ) → Finset (Fin L)) (α β : ℕ → ℝ),
    IsSemiBandit Θ P → IsUniqueOpt Θ P Astar → IsOracle Θ orc → CascadeSeq α β →
    ∀ (ws : ℕ → Fin L → ℝ) (n t : ℕ), 1 ≤ t → Fev P orc Astar ws n t →
      let K : ℝ := maxCard Θ
      let m : ℕ → ℝ := fun i =>
        α i * K ^ 2 / (gap P Astar (ucbAct orc ws t)) ^ 2 * Real.log n
      ∃ i : ℕ, 1 ≤ i ∧
        (∀ j : ℕ, 1 ≤ j → j < i → ((lowSet orc Astar ws t (m j)).card : ℝ) < β j * K) ∧
        β i * K ≤ ((lowSet orc Astar ws t (m i)).card : ℝ)

/-- Theorem 4. -/
def claim_6 : Prop :=
  ∀ (L : ℕ) (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ)) [IsProbabilityMeasure P]
    (Astar : Finset (Fin L)) (orc : (Fin L → ℝ) → Finset (Fin L)) (Δ : ℝ),
    IsSemiBandit Θ P → IsUniqueOpt Θ P Astar → IsOracle Θ orc →
    0 < Δ → (∀ A ∈ Θ, A ≠ Astar → gap P Astar A = Δ) →
    ∀ n : ℕ, ucbRegret P orc Astar n ≤
      (maxCard Θ : ℝ) * (L : ℝ) * (267 / Δ) * Real.log n +
        (Real.pi ^ 2 / 3 + 1) * (maxCard Θ : ℝ) * (L : ℝ)

/-- Theorem 5. -/
def claim_7 : Prop :=
  ∀ (L : ℕ) (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ)) [IsProbabilityMeasure P]
    (Astar : Finset (Fin L)) (orc : (Fin L → ℝ) → Finset (Fin L)),
    IsSemiBandit Θ P → IsUniqueOpt Θ P Astar → IsOracle Θ orc →
    ∀ n : ℕ, ucbRegret P orc Astar n ≤
      (∑ e ∈ Finset.univ \ Astar,
        (maxCard Θ : ℝ) * (534 / minGap Θ P Astar e) * Real.log n) +
        (Real.pi ^ 2 / 3 + 1) * (maxCard Θ : ℝ) * (L : ℝ)

/-- Theorem 6. -/
def claim_8 : Prop :=
  ∀ (L : ℕ) (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ)) [IsProbabilityMeasure P]
    (Astar : Finset (Fin L)) (orc : (Fin L → ℝ) → Finset (Fin L)),
    IsSemiBandit Θ P → IsUniqueOpt Θ P Astar → IsOracle Θ orc →
    ∀ n : ℕ, ucbRegret P orc Astar n ≤
      47 * Real.sqrt ((maxCard Θ : ℝ) * (L : ℝ) * (n : ℝ) * Real.log n) +
        (Real.pi ^ 2 / 3 + 1) * (maxCard Θ : ℝ) * (L : ℝ)

/-- Lemma 4 (Appendix B): with S_0 = A_t minus A*, S_i the items of A_t minus A* with
T_{t-1}(e) ≤ m_i (i ≥ 1), Sbar_i = (A_t minus A*) minus S_i, if |S_i| < beta_i K for all i > 0 then
sum_{i ≥ 1} |Sbar_i minus Sbar_{i-1}|/sqrt(m_i) < sum_{i ≥ 1} (beta_{i-1} - beta_i) K/sqrt(m_i).
The hypotheses Delta_{A_t} > 0 and n > 1 make m_i > 0, so that 1/sqrt(m_i) is defined. -/
def claim_9 : Prop :=
  ∀ (L : ℕ) (Θ : Finset (Finset (Fin L))) (P : Measure (Fin L → ℝ)) [IsProbabilityMeasure P]
    (Astar : Finset (Fin L)) (orc : (Fin L → ℝ) → Finset (Fin L)) (α β : ℕ → ℝ),
    IsSemiBandit Θ P → IsUniqueOpt Θ P Astar → IsOracle Θ orc → CascadeSeq α β →
    ∀ (ws : ℕ → Fin L → ℝ) (n t : ℕ), 1 ≤ t → 1 < n →
      0 < gap P Astar (ucbAct orc ws t) →
      let K : ℝ := maxCard Θ
      let m : ℕ → ℝ := fun i =>
        α i * K ^ 2 / (gap P Astar (ucbAct orc ws t)) ^ 2 * Real.log n
      let S : ℕ → Finset (Fin L) := fun i =>
        if i = 0 then ucbAct orc ws t \ Astar else lowSet orc Astar ws t (m i)
      let Sbar : ℕ → Finset (Fin L) := fun i => (ucbAct orc ws t \ Astar) \ S i
      (∀ i : ℕ, 0 < i → ((S i).card : ℝ) < β i * K) →
      ∑' i : ℕ, ((Sbar (i + 1) \ Sbar i).card : ℝ) / Real.sqrt (m (i + 1)) <
        ∑' i : ℕ, (β i - β (i + 1)) * K / Real.sqrt (m (i + 1))

/-! K-path semi-bandit problem (Section 6): L items, L/K paths of K items each, path j
consisting of items (j-1)K+1, ..., jK; weights of items in the same path are equal, weights of
different paths are independent, path 1 has Bernoulli mean 0.5 and the others 0.5 - Delta/K.
Since the items of a path share one weight, an algorithm choosing path j observes that path's
Bernoulli weight; a (randomized) algorithm is a policy mapping the history of
(chosen path, observed weight) pairs to a distribution over the paths. -/

/-- Bernoulli probability mass. -/
def bern (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- Path means: 0.5 for the first path (index 0), 0.5 - Delta/K for the others. -/
noncomputable def pathMean (K m : ℕ) (Δ : ℝ) (j : Fin m) : ℝ :=
  if j.val = 0 then 1 / 2 else 1 / 2 - Δ / K

/-- An (anytime, randomized) algorithm for the K-path problem with m paths. -/
structure PathPolicy (m : ℕ) where
  prob : (t : ℕ) → (Fin t → Fin m × Bool) → Fin m → ℝ
  nonneg : ∀ t h j, 0 ≤ prob t h j
  sum_one : ∀ t h, ∑ j, prob t h j = 1

/-- Joint probability over n steps of the chosen paths a and the path weights z
(path weights are independent Bernoulli with means μ). -/
noncomputable def pathJoint {m : ℕ} (μ : Fin m → ℝ) (π : PathPolicy m) (n : ℕ)
    (a : Fin n → Fin m) (z : Fin n → Fin m → Bool) : ℝ :=
  (∏ t : Fin n, ∏ j : Fin m, bern (μ j) (z t j)) *
    ∏ t : Fin n, π.prob t.val
      (fun s : Fin t.val =>
        (a ⟨s.val, lt_trans s.isLt t.isLt⟩, z ⟨s.val, lt_trans s.isLt t.isLt⟩
          (a ⟨s.val, lt_trans s.isLt t.isLt⟩)))
      (a t)

/-- Expected n-step regret E[sum_t (f(A*, w_t) - f(A_t, w_t))] on the K-path problem, where
A* is the first path and f(path j, w) = K * (weight of path j). -/
noncomputable def pathRegret {m : ℕ} (K : ℕ) (μ : Fin m → ℝ) (π : PathPolicy m) (n : ℕ) : ℝ :=
  ∑ a : Fin n → Fin m, ∑ z : Fin n → Fin m → Bool, pathJoint μ π n a z *
    ∑ t : Fin n, ((K : ℝ) * (∑ j : Fin m, if j.val = 0 ∧ z t j then (1 : ℝ) else 0) -
      (K : ℝ) * (if z t (a t) then (1 : ℝ) else 0))

/-- Expected number of times T_n(j) path j is chosen in n steps. -/
noncomputable def pathCount {m : ℕ} (μ : Fin m → ℝ) (π : PathPolicy m) (n : ℕ) (j : Fin m) :
    ℝ :=
  ∑ a : Fin n → Fin m, ∑ z : Fin n → Fin m → Bool, pathJoint μ π n a z *
    ((Finset.univ.filter (fun t : Fin n => a t = j)).card : ℝ)

/-- Consistency (on the K-path problems with arbitrary path means): for any means, any
suboptimal path j and any a > 0, E[T_n(j)] = o(n^a). -/
def IsConsistent {m : ℕ} (π : PathPolicy m) : Prop :=
  ∀ μ : Fin m → ℝ, (∀ j, μ j ∈ Set.Icc (0 : ℝ) 1) →
    ∀ j : Fin m, (∃ j', μ j < μ j') →
      ∀ a : ℝ, 0 < a →
        Tendsto (fun n : ℕ => pathCount μ π n j / (n : ℝ) ^ a) atTop (𝓝 0)

/-- Proposition 1 (liminf taken in the extended reals). -/
def claim_10 : Prop :=
  ∀ (L K : ℕ) (Δ : ℝ), 0 < K → 0 < L → K ∣ L → 0 < Δ / K → Δ / K < 1 / 2 →
    ∀ π : PathPolicy (L / K), IsConsistent π →
      ((((L : ℝ) - K) * K / (4 * Δ) : ℝ) : EReal) ≤
        Filter.liminf (fun n : ℕ =>
          ((pathRegret K (pathMean K (L / K) Δ) π n / Real.log n : ℝ) : EReal)) atTop

/-- Proposition 2. -/
def claim_11 : Prop :=
  ∀ (L K : ℕ), 0 < K → 0 < L → K ∣ L →
    ∀ n : ℕ, 0 < n →
      ∃ Δ : ℝ, 0 < Δ / K ∧ Δ / K < 1 / 2 ∧
        ∀ π : PathPolicy (L / K),
          (1 / 20 : ℝ) * min (Real.sqrt ((K : ℝ) * L * n)) ((K : ℝ) * n) ≤
            pathRegret K (pathMean K (L / K) Δ) π n

end Audit.A8991
