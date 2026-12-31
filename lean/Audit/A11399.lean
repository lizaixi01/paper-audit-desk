import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11399

open Finset


-- [REPAIR] Use the discrete prior of the paper. Arbitrary state types allow summable point masses of total one, including countably infinite support.
-- No Fintype assumption on item states is used.
structure Prior (E O : Type) where
  prob : (E → O) → ℝ
  nonneg : ∀ w, 0 ≤ prob w
  summable : Summable prob
  total : ∑' w, prob w = 1

structure Reward (E O : Type) where
  val : Finset E → (E → O) → ℝ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  nonneg : ∀ s w, 0 ≤ val s w
  le : ∀ s w, val s w ≤ bound

-- Keep the whole power set as in the paper, even for infinite state spaces.
structure PairObjective (E O : Type) where
  val : Set (E × O) → ℝ
  nonneg : ∀ s, 0 ≤ val s
  mono : Monotone val
  submod : ∀ s t, s ⊆ t → ∀ x ∉ t,
    val (insert x t) - val t ≤ val (insert x s) - val s

def deployments {E O : Type} (s : Finset E) (w : E → O) : Set (E × O) :=
  (fun i => (i, w i)) '' (↑s : Set E)

-- Monotonicity supplies the finite bound without any added integrability premise.
def utility {E O : Type} (F : PairObjective E O) : Reward E O where
  val := fun s w => F.val (deployments s w)
  bound := F.val Set.univ
  bound_nonneg := F.nonneg _
  nonneg := fun _ _ => F.nonneg _
  le := fun _ _ => F.mono (Set.subset_univ _)

def Agree {E O : Type}
    (s : Finset E) (w v : E → O) : Prop :=
  ∀ e ∈ s, w e = v e

def obs {E O : Type} [DecidableEq E]
    (s : Finset E) (w : E → O) : E → Option O :=
  fun e => if e ∈ s then some (w e) else none

def Stable {E O : Type}
    (s : (E → O) → Finset E) : Prop :=
  ∀ w v, Agree (s w) w v → s v = s w

-- [REPAIR] A missing choice stops. Arbitrary policy domains include downward-closed ones. Stopping or redrawing an observed item gives zero marginal gain.
-- Run stays constant after a missing choice.
abbrev Policy (E O : Type) := (E → Option O) → Option E

def addPick {E : Type} [DecidableEq E]
    (s : Finset E) (d : Option E) : Finset E :=
  match d with
  | none => s
  | some e => insert e s

def run {E O : Type} [DecidableEq E]
    (q : Policy E O) : ℕ → (E → O) → Finset E
  | 0, _ => ∅
  | i + 1, w => addPick (run q i w) (q (obs (run q i w) w))


def cell {E O : Type} [DecidableEq E] (s : Finset E) (w : E → O) : Set (E → O) :=
  {v | obs s v = obs s w}

noncomputable def mass {E O : Type} [DecidableEq E]
    (p : Prior E O) (s : Finset E) (w : E → O) : ℝ :=
  ∑' v : cell s w, p.prob v

noncomputable def gain {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O) (s : Finset E) (w : E → O) (d : Option E) : ℝ :=
  (∑' v : cell s w, p.prob v * (f.val (addPick s d) v - f.val s v)) / mass p s w

noncomputable def payoff {E O : Type} (p : Prior E O) (f : Reward E O)
    (s : (E → O) → Finset E) : ℝ :=
  ∑' w, p.prob w * f.val (s w) w

theorem run_obs_eq {E O : Type} [DecidableEq E]
    {s : Finset E} {w v : E → O} (h : Agree s w v) :
    obs s v = obs s w := by
  funext e
  by_cases he : e ∈ s
  · simp [obs, he, h e he]
  · simp [obs, he]

theorem run_stable {E O : Type} [DecidableEq E]
    (q : Policy E O) (i : ℕ) : Stable (run q i) := by
  induction i with
  | zero => intro w v h; rfl
  | succ i ih =>
    intro w v h
    have sub : run q i w ⊆ run q (i + 1) w := by
      rw [run]
      cases q (obs (run q i w) w) with
      | none => exact Finset.Subset.refl _
      | some e => exact Finset.subset_insert e _
    have h' : Agree (run q i w) w v := fun e he => h e (sub he)
    rw [run, run, ih w v h', run_obs_eq h']

theorem run_pick_stable {E O : Type} [DecidableEq E]
    (q : Policy E O) (i : ℕ) (w v : E → O)
    (h : Agree (run q i w) w v) :
    q (obs (run q i v) v) = q (obs (run q i w) w) := by
  rw [run_stable q i w v h, run_obs_eq h]

theorem merge_stable {E O : Type} [DecidableEq E]
    (q r : Policy E O) (i j : ℕ) :
    Stable (fun w => run q i w ∪ run r j w) := by
  intro w v h
  have hq : Agree (run q i w) w v := fun e he => h e (mem_union_left _ he)
  have hr : Agree (run r j w) w v := fun e he => h e (mem_union_right _ he)
  change run q i v ∪ run r j v = run q i w ∪ run r j w
  rw [run_stable q i w v hq, run_stable r j w v hr]

theorem pick_stable {E O : Type} [DecidableEq E]
    (q r : Policy E O) (i j : ℕ) (w v : E → O)
    (h : Agree (run q i w ∪ run r j w) w v) :
    r (obs (run r j v) v) = r (obs (run r j w) w) :=
  run_pick_stable r j w v fun e he => h e (mem_union_right _ he)

theorem run_budget {E O : Type} [DecidableEq E]
    (q : Policy E O) (i : ℕ) (w : E → O) :
    (run q i w).card ≤ i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run]
    cases q (obs (run q i w) w) with
    | none => exact Nat.le_succ_of_le ih
    | some e => exact (card_insert_le e _).trans (Nat.succ_le_succ ih)

theorem run_stationary {E O : Type} [DecidableEq E]
    (q : Policy E O) (i : ℕ) (w : E → O)
    (h : run q (i + 1) w = run q i w) (n : ℕ) :
    run q (i + n) w = run q i w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, run, ih]
    exact h


theorem cell_of_agree {E O : Type} [DecidableEq E] {s : Finset E} {w v : E → O}
    (h : Agree s w v) : cell s v = cell s w := by
  unfold cell
  rw [run_obs_eq h]

theorem fiber_agree_of_mem {E O : Type} [DecidableEq E] {s : Finset E} {w v : E → O}
    (h : v ∈ cell s w) : Agree s w v := by
  intro e he
  have heq := congrFun (show obs s v = obs s w from h) e
  simpa only [obs, ite_eq_left he, Option.some.injEq] using heq.symm

-- [REPAIR] Only positive-mass observations have a posterior. Any extension uses nested observed domains in the same world.
-- Such an extension has positive mass whenever the posterior is used.
def AdaptiveMono {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O) : Prop :=
  ∀ s w, 0 < mass p s w → ∀ e, 0 ≤ gain p f s w (some e)

def AdaptiveSubmod {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O) : Prop :=
  ∀ s t w, s ⊆ t → 0 < mass p s w → 0 < mass p t w →
    ∀ e ∉ t, gain p f t w (some e) ≤ gain p f s w (some e)

-- [REPAIR] The greedy requirement holds for almost every seed at every reachable pre-budget step. Exceptional null seeds do not change expectations. Stopping is greedy only when all available gains vanish.
-- The comparison policy need not be greedy.
def GreedyTo {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O)
    (a : ℝ) (q : Policy E O) (l : ℕ) : Prop :=
  ∀ i < l, ∀ w, 0 < mass p (run q i w) w → ∀ e ∉ run q i w,
    gain p f (run q i w) w (some e) ≤
      a * gain p f (run q i w) w (q (obs (run q i w) w))

theorem summable_pay {E O : Type} (p : Prior E O) (f : Reward E O)
    (s : (E → O) → Finset E) :
    Summable (fun w => p.prob w * f.val (s w) w) := by
  exact Summable.of_nonneg_of_le
    (fun w => mul_nonneg (p.nonneg w) (f.nonneg (s w) w))
    (fun w => mul_le_mul_of_nonneg_left (f.le (s w) w) (p.nonneg w))
    (p.summable.mul_right f.bound)

theorem payoff_nonneg {E O : Type} (p : Prior E O) (f : Reward E O)
    (s : (E → O) → Finset E) : 0 ≤ payoff p f s := by
  unfold payoff
  exact tsum_nonneg fun w => mul_nonneg (p.nonneg w) (f.nonneg (s w) w)

theorem payoff_le {E O : Type} (p : Prior E O) (f : Reward E O)
    (s : (E → O) → Finset E) : payoff p f s ≤ f.bound := by
  calc
    payoff p f s ≤ ∑' w, p.prob w * f.bound :=
      (summable_pay p f s).tsum_le_tsum
        (fun w => mul_le_mul_of_nonneg_left (f.le (s w) w) (p.nonneg w))
        (p.summable.mul_right f.bound)
    _ = f.bound := by rw [p.summable.tsum_mul_right, p.total, one_mul]

theorem reward_change_norm {E O : Type} (p : Prior E O) (f : Reward E O)
    (s t : Finset E) (v : E → O) :
    ‖p.prob v * (f.val t v - f.val s v)‖ ≤ p.prob v * f.bound := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nonneg v)]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg v)
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (f.nonneg s v)).trans (f.le t v),
     (sub_le_self _ (f.nonneg t v)).trans (f.le s v)⟩

theorem summable_inc {E O : Type} [DecidableEq E] (p : Prior E O) (f : Reward E O)
    (s : Finset E) (w : E → O) (d : Option E) :
    Summable (fun v : cell s w => p.prob v * (f.val (addPick s d) v - f.val s v)) := by
  have hp : Summable (fun v : cell s w => p.prob v) := p.summable.subtype (· ∈ cell s w)
  exact Summable.of_norm_bounded (hp.mul_right f.bound)
    (fun v => reward_change_norm p f s (addPick s d) v)

theorem gain_abs_le {E O : Type} [DecidableEq E] (p : Prior E O) (f : Reward E O)
    (s : Finset E) (w : E → O) (d : Option E) : |gain p f s w d| ≤ f.bound := by
  have hm : 0 ≤ mass p s w := tsum_nonneg (fun v : cell s w => p.nonneg v)
  unfold gain
  rcases hm.eq_or_lt with h | h
  · rw [← h, div_zero, abs_zero]
    exact (f.nonneg s w).trans (f.le s w)
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm f.bound, ← Real.norm_eq_abs]
  have hp : HasSum (fun v : cell s w => p.prob v) (mass p s w) :=
    (p.summable.subtype (· ∈ cell s w)).hasSum
  exact tsum_of_norm_bounded (hp.mul_right f.bound)
    (fun v => reward_change_norm p f s (addPick s d) v)

theorem summable_gain {E O : Type} [DecidableEq E] (p : Prior E O) (f : Reward E O)
    (s : (E → O) → Finset E) (d : (E → O) → Option E) :
    Summable (fun w => p.prob w * gain p f (s w) w (d w)) := by
  refine Summable.of_norm_bounded (p.summable.mul_right f.bound) ?_
  intro w
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nonneg w)]
  exact mul_le_mul_of_nonneg_left (gain_abs_le p f (s w) w (d w)) (p.nonneg w)

-- Two convergent sums agree if their restrictions to each nonempty fiber agree.
theorem fiber_total_eq {W I : Type} (idx : W → I) {A B : W → ℝ} {x y : ℝ}
    (hA : HasSum A x) (hB : HasSum B y)
    (he : ∀ w, (∑' v : idx ⁻¹' {idx w}, A v) = ∑' v : idx ⁻¹' {idx w}, B v) :
    x = y := by
  rw [← (hA.tsum_fiberwise idx).tsum_eq, ← (hB.tsum_fiberwise idx).tsum_eq]
  refine tsum_congr fun i => ?_
  by_cases hi : i ∈ Set.range idx
  · obtain ⟨w, rfl⟩ := hi
    exact he w
  · refine tsum_congr fun v => ?_
    exact False.elim (hi ⟨v, v.property⟩)

-- A stable observation map partitions worlds into precisely the consistency events.
theorem fiber_partition {E O : Type} [DecidableEq E]
    (s : (E → O) → Finset E) (hs : Stable s) (w : E → O) :
    (fun v => cell (s v) v) ⁻¹' {cell (s w) w} = cell (s w) w := by
  ext v
  change cell (s v) v = cell (s w) w ↔ v ∈ cell (s w) w
  constructor
  · intro hv
    rw [← hv]
    rfl
  · intro hv
    have h := fiber_agree_of_mem hv
    rw [hs w v h, cell_of_agree h]

theorem fiber_mass_gain {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O) (s : Finset E) (w : E → O) (d : Option E) :
    mass p s w * gain p f s w d =
      ∑' v : cell s w, p.prob v * (f.val (addPick s d) v - f.val s v) := by
  by_cases h : mass p s w = 0
  · rw [h, zero_mul]
    have hz : ∀ v : cell s w, p.prob v = 0 := by
      intro v
      refine le_antisymm ?_ (p.nonneg v)
      have hp : Summable (fun u : cell s w => p.prob u) :=
        p.summable.subtype (· ∈ cell s w)
      exact (hp.le_tsum v (fun u _ => p.nonneg u)).trans_eq h
    simp [hz]
  · exact mul_div_cancel₀ _ h

theorem observe_gain {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O) (s : (E → O) → Finset E)
    (d : (E → O) → Option E) (hs : Stable s)
    (hd : ∀ w v, Agree (s w) w v → d v = d w) :
    payoff p f (fun w => addPick (s w) (d w)) - payoff p f s =
      ∑' w, p.prob w * gain p f (s w) w (d w) := by
  refine fiber_total_eq (fun w => cell (s w) w)
    ((summable_pay p f (fun w => addPick (s w) (d w))).hasSum.sub
      (summable_pay p f s).hasSum) (summable_gain p f s d).hasSum ?_
  intro w
  rw [fiber_partition s hs w]
  calc
    _ = ∑' v : cell (s w) w, p.prob v * (f.val (addPick (s w) (d w)) v - f.val (s w) v) := by
      refine tsum_congr fun v => ?_
      have h := fiber_agree_of_mem v.property
      rw [hs w v h, hd w v h, mul_sub]
    _ = mass p (s w) w * gain p f (s w) w (d w) :=
      (fiber_mass_gain p f (s w) w (d w)).symm
    _ = _ := by
      unfold mass
      rw [← tsum_mul_right]
      refine tsum_congr fun v => ?_
      have h := fiber_agree_of_mem v.property
      rw [hs w v h, hd w v h]
      unfold gain mass
      rw [cell_of_agree h]

theorem reach_pos {E O : Type} [DecidableEq E]
    (p : Prior E O) (s : Finset E) (w : E → O) (hw : 0 < p.prob w) : 0 < mass p s w := by
  have hs : Summable (fun v : cell s w => p.prob v) := p.summable.subtype _
  exact hw.trans_le (hs.le_tsum ⟨w, rfl⟩ (fun v _ => p.nonneg v))

theorem pick_nonneg {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O)
    (hm : AdaptiveMono p f) (s : Finset E) (w : E → O)
    (hs : 0 < mass p s w) (d : Option E) : 0 ≤ gain p f s w d := by
  cases d with
  | none => simp [gain, addPick]
  | some e => exact hm s w hs e

-- Every following action has at most alpha times the greedy conditional gain.
-- This compares two posteriors. It does not compare the realized rewards.
theorem next_bound {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O)
    (hm : AdaptiveMono p f) (hd : AdaptiveSubmod p f)
    (a : ℝ) (ha : 1 ≤ a) (q : Policy E O) (l : ℕ) (hg : GreedyTo p f a q l)
    (i : ℕ) (hi : i < l) (w : E → O) (hw : 0 < p.prob w)
    (t : Finset E) (ht : run q i w ⊆ t) (d : Option E) :
    gain p f t w d ≤ a * gain p f (run q i w) w (q (obs (run q i w) w)) := by
  have hs := reach_pos p (run q i w) w hw
  have hzero := mul_nonneg (zero_le_one.trans ha)
    (pick_nonneg p f hm _ w hs (q (obs (run q i w) w)))
  cases d with
  | none => simpa only [show gain p f t w none = 0 by simp [gain, addPick]] using hzero
  | some e =>
    by_cases he : e ∈ t
    · have heq : gain p f t w (some e) = 0 := by
        simp [gain, addPick, insert_eq_of_mem he]
      rw [heq]
      exact hzero
    · exact (hd _ t w ht hs (reach_pos p t w hw) e he).trans
        (hg i hi w hs e (fun h => he (ht h)))

-- Run each policy on its own observations in the same world, then take the union.
noncomputable def combined {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O)
    (q r : Policy E O) (i j : ℕ) : ℝ :=
  payoff p f (fun w => run q i w ∪ run r j w)

theorem union_pick {E : Type} [DecidableEq E]
    (s t : Finset E) (d : Option E) :
    s ∪ addPick t d = addPick (s ∪ t) d := by
  cases d with
  | none => rfl
  | some e => exact Finset.union_insert e s t

theorem combined_step {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O)
    (q r : Policy E O) (i j : ℕ) :
    combined p f q r i (j + 1) - combined p f q r i j =
      ∑' w, p.prob w * gain p f (run q i w ∪ run r j w) w (r (obs (run r j w) w)) := by
  unfold combined
  simp only [run, union_pick]
  exact observe_gain p f (fun w => run q i w ∪ run r j w)
    (fun w => r (obs (run r j w) w)) (merge_stable q r i j) (pick_stable q r i j)

theorem combined_mono {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O)
    (hm : AdaptiveMono p f) (q r : Policy E O) (i j : ℕ) :
    payoff p f (run q i) ≤ combined p f q r i j := by
  induction j with
  | zero => simp [combined, run]
  | succ j ih =>
    refine ih.trans (sub_nonneg.mp ?_)
    rw [combined_step p f]
    refine tsum_nonneg fun w => ?_
    rcases (p.nonneg w).eq_or_lt with hw | hw
    · rw [← hw, zero_mul]
    · exact mul_nonneg hw.le (pick_nonneg p f hm _ w (reach_pos p _ w hw) _)

theorem combined_bound {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O)
    (hm : AdaptiveMono p f) (hd : AdaptiveSubmod p f)
    (a : ℝ) (ha : 1 ≤ a) (q r : Policy E O) (l : ℕ) (hg : GreedyTo p f a q l)
    (i : ℕ) (hi : i < l) (j : ℕ) :
    combined p f q r i (j + 1) - combined p f q r i j ≤
      a * (payoff p f (run q (i + 1)) - payoff p f (run q i)) := by
  have hstep : payoff p f (run q (i + 1)) - payoff p f (run q i) =
      ∑' w, p.prob w * gain p f (run q i w) w (q (obs (run q i w) w)) := by
    exact observe_gain p f (run q i) (fun w => q (obs (run q i w) w))
      (run_stable q i) (run_pick_stable q i)
  have hR := summable_gain p f (run q i) (fun w => q (obs (run q i w) w))
  have hL := summable_gain p f (fun w => run q i w ∪ run r j w)
    (fun w => r (obs (run r j w) w))
  rw [combined_step p f, hstep, ← hR.tsum_mul_left a]
  refine hL.tsum_le_tsum (fun w => ?_) (hR.mul_left a)
  rw [mul_left_comm a]
  rcases (p.nonneg w).eq_or_lt with hw | hw
  · rw [← hw, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (next_bound p f hm hd a ha q l hg i hi w hw _ (fun _ he => mem_union_left _ he) _)
      hw.le

theorem policy_step {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O)
    (hm : AdaptiveMono p f) (hd : AdaptiveSubmod p f)
    (a : ℝ) (ha : 1 ≤ a) (q r : Policy E O) (l : ℕ) (hg : GreedyTo p f a q l)
    (i : ℕ) (hi : i < l) (k : ℕ) :
    payoff p f (run r k) ≤ payoff p f (run q i) +
      a * (k : ℝ) * (payoff p f (run q (i + 1)) - payoff p f (run q i)) := by
  have hleft : payoff p f (run r k) ≤ combined p f q r i k := by
    have h := combined_mono p f hm r q k i
    simpa only [combined, Finset.union_comm] using h
  refine hleft.trans ?_
  clear hleft
  induction k with
  | zero => simp [combined, run]
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith only [ih, combined_bound p f hm hd a ha q r l hg i hi k]

-- No zero initial value is needed. The approximation includes zero utility.
theorem greedy_rate_bound (a : ℝ) (ha : 1 ≤ a) (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (g : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hz : 0 ≤ g 0)
    (hs : ∀ i, i < l → b ≤ g i + a * (k : ℝ) * (g (i + 1) - g i)) :
    (1 - Real.exp (-(l : ℝ) / (a * (k : ℝ)))) * b ≤ g l := by
  let d := a * (k : ℝ)
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le ha (by exact_mod_cast hk)
  have hdpos : 0 < d := zero_lt_one.trans_le hd
  let q := 1 - d⁻¹
  have hq : 0 ≤ q := sub_nonneg.mpr (inv_le_one_of_one_le₀ hd)
  have gap (i : ℕ) (hi : i ≤ l) : b - g i ≤ q ^ i * b := by
    induction i with
    | zero => rw [pow_zero, one_mul]; exact sub_le_self _ hz
    | succ i ih =>
      have hi' : i < l := hi
      have hstep : (b - g i) / d ≤ g (i + 1) - g i := by
        apply (div_le_iff₀ hdpos).mpr
        rw [mul_comm]
        exact sub_le_iff_le_add'.mpr (hs i hi')
      rw [div_eq_mul_inv] at hstep
      calc
        b - g (i + 1) ≤ q * (b - g i) := by dsimp [q]; linarith only [hstep]
        _ ≤ q * (q ^ i * b) := mul_le_mul_of_nonneg_left (ih hi'.le) hq
        _ = q ^ (i + 1) * b := by rw [pow_succ', mul_assoc]
  have hqexp : q < Real.exp (-d⁻¹) := by
    have hn := Real.add_one_lt_exp (neg_ne_zero.mpr (inv_ne_zero hdpos.ne'))
    simpa only [q, sub_eq_add_neg, add_comm] using hn
  have hpow : q ^ l < Real.exp (-(l : ℝ) / d) := by
    rw [show -(l : ℝ) / d = (l : ℝ) * (-d⁻¹) by rw [div_eq_mul_inv, neg_mul, mul_neg],
        Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hqexp hq hl.ne'
  have last := gap l le_rfl
  change (1 - Real.exp (-(l : ℝ) / d)) * b ≤ g l
  linarith only [last, mul_le_mul_of_nonneg_right hpow.le hb]

theorem greedy_equal_exp (k : ℕ) (hk : 0 < k) :
    Real.exp (-(k : ℝ) / ((1 : ℝ) * (k : ℝ))) = 1 / Real.exp 1 := by
  have hne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [one_mul, neg_div, div_self hne, Real.exp_neg, one_div]

theorem table_bound {E O : Type} [DecidableEq E]
    (p : Prior E O) (f : Reward E O) (hm : AdaptiveMono p f) (hd : AdaptiveSubmod p f)
    (a : ℝ) (ha : 1 ≤ a) (q r : Policy E O) (l k : ℕ) (hl : 0 < l) (hk : 0 < k)
    (hg : GreedyTo p f a q l) :
    (1 - Real.exp (-(l : ℝ) / (a * (k : ℝ)))) * payoff p f (run r k) ≤
      payoff p f (run q l) := by
  refine greedy_rate_bound a ha k l hk hl (fun i => payoff p f (run q i))
    (payoff p f (run r k)) (payoff_nonneg p f _) (payoff_nonneg p f _) ?_
  exact fun i hi => policy_step p f hm hd a ha q r l hg i hi k

-- Theorem 16. Each factor is the actual marginal of the prior.
noncomputable def outcomeMass {E O : Type} [DecidableEq E] [Fintype E]
    (p : Prior E O) (e : E) (o : O) : ℝ :=
  ∑' w : {v : E → O // v e = o}, p.prob w.val

def IndependentItems {E O : Type} [DecidableEq E] [Fintype E]
    (p : Prior E O) : Prop :=
  ∀ w, p.prob w = ∏ e, outcomeMass p e (w e)

theorem deployment_incr {E O : Type} [DecidableEq E] [Fintype E]
    (F : PairObjective E O) (s : Finset E) (e : E) (v : E → O) :
    0 ≤ (utility F).val (insert e s) v - (utility F).val s v := by
  apply sub_nonneg.mpr
  apply F.mono
  exact Set.image_mono (show (↑s : Set E) ⊆ ↑(insert e s) from
    fun _ h => Finset.mem_insert_of_mem h)

theorem deployment_mono {E O : Type} [DecidableEq E] [Fintype E]
    (p : Prior E O) (F : PairObjective E O) : AdaptiveMono p (utility F) := by
  intro s w hs e
  apply div_nonneg _ hs.le
  apply tsum_nonneg
  intro v
  exact mul_nonneg (p.nonneg v.val) (deployment_incr F s e v.val)

def replaceOutcome {E O : Type} [DecidableEq E] (e : E) (u v : E → O) : E → O :=
  fun i => if i = e then v i else u i

-- Although the two worlds may have disjoint observed extensions, the product
-- of their weights does not change when we exchange one coordinate.
theorem exchange_weight {E O : Type} [DecidableEq E] [Fintype E]
    (p : Prior E O) (hind : IndependentItems p) (e : E) (u v : E → O) :
    p.prob (replaceOutcome e u v) * p.prob (replaceOutcome e v u) =
      p.prob u * p.prob v := by
  unfold IndependentItems at hind
  rw [hind (replaceOutcome e u v), hind (replaceOutcome e v u), hind u, hind v,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases h : i = e
  · simp [replaceOutcome, h, mul_comm]
  · simp [replaceOutcome, h]

-- Compare unnormalized posterior gains by summing on a product of two events.
theorem exchange_sum_le {I J : Type} (x : I → ℝ) (y : J → ℝ) (a : I → ℝ) (b : J → ℝ)
    (hx : Summable x) (hy : Summable y) (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ j, 0 ≤ y j)
    (ha : Summable fun i => x i * a i) (hb : Summable fun j => y j * b j)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ j, 0 ≤ b j) (d : I × J ≃ I × J)
    (hw : ∀ z : I × J, x (d z).1 * y (d z).2 = x z.1 * y z.2)
    (hc : ∀ z : I × J, b z.2 ≤ a (d z).1) :
    (∑' j, y j * b j) * (∑' i, x i) ≤ (∑' i, x i * a i) * (∑' j, y j) := by
  let L (z : I × J) := x z.1 * (y z.2 * b z.2)
  let R (z : I × J) := (x z.1 * a z.1) * y z.2
  have hL : Summable L :=
    hx.mul_of_nonneg hb hx0 (fun j => mul_nonneg (hy0 j) (hb0 j))
  have hR : Summable R :=
    ha.mul_of_nonneg hy (fun i => mul_nonneg (hx0 i) (ha0 i)) hy0
  have hRd : Summable (R ∘ d) := d.summable_iff.mpr hR
  calc
    _ = ∑' z, L z := by rw [mul_comm]; exact hx.tsum_mul_tsum hb hL
    _ ≤ ∑' z, R (d z) := by
      refine hL.tsum_le_tsum (fun z => ?_) hRd
      change x z.1 * (y z.2 * b z.2) ≤ x (d z).1 * a (d z).1 * y (d z).2
      rw [← mul_assoc, mul_right_comm (x (d z).1), hw z]
      exact mul_le_mul_of_nonneg_left (hc z) (mul_nonneg (hx0 _) (hy0 _))
    _ = ∑' z, R z := d.tsum_eq R
    _ = _ := (ha.tsum_mul_tsum hy hR).symm

theorem replace_in_cell {E O : Type} [DecidableEq E] [Fintype E]
    {w u : E → O} (v : E → O) {s : Finset E} {e : E} (he : e ∉ s) (hu : u ∈ cell s w) :
    replaceOutcome e u v ∈ cell s w := by
  apply run_obs_eq
  intro i hi
  have hne : i ≠ e := fun hie => he (hie ▸ hi)
  simpa [replaceOutcome, hne] using fiber_agree_of_mem hu i hi

theorem cell_deployments {E O : Type} [DecidableEq E] [Fintype E]
    {w u v : E → O} {s t : Finset E}
    (hst : s ⊆ t) (hu : u ∈ cell s w) (hv : v ∈ cell t w) :
    deployments s u ⊆ deployments t v := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := hx
  have heq : v i = u i :=
    (fiber_agree_of_mem hv i (hst hi)).symm.trans (fiber_agree_of_mem hu i hi)
  exact ⟨i, hst hi, congrArg (Prod.mk i) heq⟩

theorem deployment_step {E O : Type} [DecidableEq E] [Fintype E]
    (F : PairObjective E O) {s t : Finset E} {w u v : E → O} {e : E}
    (hst : s ⊆ t) (he : e ∉ t) (hu : u ∈ cell s w) (hv : v ∈ cell t w) (heq : u e = v e) :
    (utility F).val (insert e t) v - (utility F).val t v ≤
      (utility F).val (insert e s) u - (utility F).val s u := by
  have hfresh : (e, v e) ∉ deployments t v := by
    intro hx
    obtain ⟨i, hi, hix⟩ := hx
    have hie : i = e := congrArg Prod.fst hix
    exact he (hie ▸ hi)
  have h := F.submod _ _ (cell_deployments hst hu hv) _ hfresh
  simpa only [utility, deployments, Finset.coe_insert, Set.image_insert_eq, heq] using h

-- A swap is its own inverse on the product of the two conditioning events.
theorem deployment_submod {E O : Type} [DecidableEq E] [Fintype E]
    (p : Prior E O) (hind : IndependentItems p) (F : PairObjective E O) :
    AdaptiveSubmod p (utility F) := by
  intro s t w hst hs ht e he
  have hes : e ∉ s := fun h => he (hst h)
  let swapOne (z : cell s w × cell t w) : cell s w × cell t w :=
    (⟨replaceOutcome e z.1.val z.2.val, replace_in_cell z.2.val hes z.1.property⟩,
     ⟨replaceOutcome e z.2.val z.1.val, replace_in_cell z.1.val he z.2.property⟩)
  have hswap : Function.Involutive swapOne := by
    intro z
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases h : i = e <;> simp [swapOne, replaceOutcome, h]
    · apply Subtype.ext
      funext i
      by_cases h : i = e <;> simp [swapOne, replaceOutcome, h]
  let d : cell s w × cell t w ≃ cell s w × cell t w := ⟨swapOne, swapOne, hswap, hswap⟩
  let inc (r : Finset E) (v : cell r w) :=
    (utility F).val (insert e r) v.val - (utility F).val r v.val
  unfold gain
  apply (div_le_div_iff₀ ht hs).mpr
  refine exchange_sum_le (fun u : cell s w => p.prob u.val) (fun v : cell t w => p.prob v.val)
    (inc s) (inc t) (p.summable.subtype _) (p.summable.subtype _)
    (fun u => p.nonneg u.val) (fun v => p.nonneg v.val)
    (summable_inc p (utility F) s w (some e)) (summable_inc p (utility F) t w (some e))
    (fun u => deployment_incr F s e u.val) (fun v => deployment_incr F t e v.val)
    d (fun z => exchange_weight p hind e z.1.val z.2.val) ?_
  intro z
  refine deployment_step F hst he (d z).1.property z.2.property ?_
  change replaceOutcome e z.1.val z.2.val e = z.2.val e
  simp [replaceOutcome]

open MeasureTheory

-- [REPAIR] The seed is independent of the realization. Action table entries may be correlated through the same seed. Each fresh pick changes the observation. Only selected-set events must be measurable.
-- No independence between entries of a single table is needed.
-- The atoms of the prior are summed before integrating over the seed.
structure RandomPolicy (E O σ : Type) [DecidableEq E] [MeasurableSpace σ] where
  table : σ → Policy E O
  measurable : ∀ (i : ℕ) (w : E → O) (s : Finset E),
    MeasurableSet {u | run (table u) i w = s}

noncomputable def avg {E O σ : Type} [DecidableEq E] [MeasurableSpace σ]
    (p : Prior E O) (f : Reward E O)
    (μ : Measure σ) (Q : RandomPolicy E O σ) (i : ℕ) : ℝ :=
  ∫ u, payoff p f (run (Q.table u) i) ∂μ

def RandomPolicy.fixed {E O : Type} [DecidableEq E]
    (σ : Type) [MeasurableSpace σ] (q : Policy E O) :
    RandomPolicy E O σ where
  table := fun _ => q
  measurable := by
    intro i w s
    by_cases h : run q i w = s <;> simp [h]

theorem avg_fixed {E O σ : Type} [DecidableEq E] [MeasurableSpace σ]
    (p : Prior E O) (f : Reward E O)
    (μ : Measure σ) [IsProbabilityMeasure μ] (q : Policy E O) (i : ℕ) :
    avg p f μ (RandomPolicy.fixed σ q) i = payoff p f (run q i) := by
  simp [avg, RandomPolicy.fixed]

theorem random_payoff_measurable {E O σ : Type} [DecidableEq E] [MeasurableSpace σ]
    [Fintype E] (p : Prior E O) (f : Reward E O)
    (Q : RandomPolicy E O σ) (i : ℕ) :
    Measurable (fun u => payoff p f (run (Q.table u) i)) := by
  let _ : Countable (Function.support p.prob) := p.summable.countable_support.to_subtype
  let g (w : E → O) (u : σ) := p.prob w * f.val (run (Q.table u) i w) w
  have he : (fun u => payoff p f (run (Q.table u) i)) =
      (fun u => ∑' w : Function.support p.prob, g w.val u) := by
    funext u
    symm
    refine tsum_subtype_eq_of_support_subset (f := fun w => g w u) ?_
    intro w hw
    change p.prob w ≠ 0
    intro hz
    apply hw
    simp [g, hz]
  rw [he]
  refine Measurable.tsum (f := fun w : Function.support p.prob => g w.val) ?_
  intro w
  let _ : MeasurableSpace (Finset E) := ⊤
  have hr : Measurable (fun u => run (Q.table u) i w.val) :=
    measurable_to_countable' (Q.measurable i w.val)
  have hv : Measurable (fun s : Finset E => f.val s w.val) :=
    fun _ _ => MeasurableSpace.measurableSet_top
  exact measurable_const.mul (hv.comp hr)

theorem random_payoff_integrable {E O σ : Type} [DecidableEq E] [MeasurableSpace σ]
    [Fintype E] (p : Prior E O) (f : Reward E O)
    (μ : Measure σ) [IsProbabilityMeasure μ] (Q : RandomPolicy E O σ) (i : ℕ) :
    Integrable (fun u => payoff p f (run (Q.table u) i)) μ := by
  refine (integrable_const f.bound).mono'
    (random_payoff_measurable p f Q i).aestronglyMeasurable ?_
  apply ae_of_all
  intro u
  rw [Real.norm_eq_abs, abs_of_nonneg (payoff_nonneg p f _)]
  exact payoff_le p f _

theorem avg_nonneg {E O σ : Type} [DecidableEq E] [MeasurableSpace σ]
    (p : Prior E O) (f : Reward E O)
    (μ : Measure σ) (Q : RandomPolicy E O σ) (i : ℕ) : 0 ≤ avg p f μ Q i :=
  integral_nonneg fun _ => payoff_nonneg p f _

theorem avg_compare {E O σ τ : Type} [DecidableEq E] [MeasurableSpace σ] [MeasurableSpace τ]
    [Fintype E] (p : Prior E O) (f : Reward E O)
    (μ : Measure σ) [IsProbabilityMeasure μ] (ν : Measure τ) [IsProbabilityMeasure ν]
    (Q : RandomPolicy E O σ) (R : RandomPolicy E O τ) (l k : ℕ) (c : ℝ)
    (h : ∀ᵐ u ∂μ, ∀ᵐ v ∂ν,
      c * payoff p f (run (R.table v) k) ≤ payoff p f (run (Q.table u) l)) :
    c * avg p f ν R k ≤ avg p f μ Q l := by
  have hu : ∀ᵐ u ∂μ, c * avg p f ν R k ≤ payoff p f (run (Q.table u) l) := by
    filter_upwards [h] with u huv
    have hb := integral_mono_ae ((random_payoff_integrable p f ν R k).const_mul c)
      (integrable_const (payoff p f (run (Q.table u) l))) huv
    simpa [avg, integral_const_mul] using hb
  have hs := integral_mono_ae (integrable_const (c * avg p f ν R k))
    (random_payoff_integrable p f μ Q l) hu
  simpa [avg] using hs

-- Theorem 16, thm:WINE, arXiv:1003.3967v5.
-- [REPAIR] The budget k is positive as it occurs in a denominator. Use alpha at least one as in Theorem 5, with exponent denominator alpha times k as in the one-step estimate.
-- This is the same product appearing in the standard adaptive bound.
-- The exponent is dimensionless.
-- [REPAIR] As in Definition 4, truncation counts distinct items. Redraws are compressed into the next fresh item or a permanent stop.
-- Thus a repeated old item does not consume an additional item of budget.
def claim_1 : Prop :=
  ∀ (I S σ τ : Type) [Fintype I] [DecidableEq I]
    [MeasurableSpace σ] [MeasurableSpace τ]
    (μ : Measure σ) [IsProbabilityMeasure μ] (ν : Measure τ) [IsProbabilityMeasure ν]
    (p : Prior I S) (F : PairObjective I S) (a : ℝ)
    (Q : RandomPolicy I S σ) (R : RandomPolicy I S τ) (l k : ℕ),
    IndependentItems p → 1 ≤ a → 0 < l → 0 < k →
    (∀ᵐ u ∂μ, GreedyTo p (utility F) a (Q.table u) l) →
    (1 - Real.exp (-(l : ℝ) / (a * (k : ℝ)))) * avg p (utility F) ν R k ≤
      avg p (utility F) μ Q l ∧
    (a = 1 → l = k →
      (1 - 1 / Real.exp 1) * avg p (utility F) ν R k ≤ avg p (utility F) μ Q k)

theorem prove_claim_1 : claim_1 := by
  intro I S σ τ _ _ _ _ μ _ ν _ p F a Q R l k hind ha hl hk hg
  have hm := deployment_mono p F
  have hd := deployment_submod p hind F
  have h : (1 - Real.exp (-(l : ℝ) / (a * (k : ℝ)))) * avg p (utility F) ν R k ≤
      avg p (utility F) μ Q l := by
    apply avg_compare
    refine hg.mono fun u hu => ?_
    exact ae_of_all ν fun v =>
      table_bound p (utility F) hm hd a ha (Q.table u) (R.table v) l k hl hk hu
  refine ⟨h, ?_⟩
  intro ha' he
  subst l
  subst a
  rwa [greedy_equal_exp k hk] at h

end Audit.A11399
