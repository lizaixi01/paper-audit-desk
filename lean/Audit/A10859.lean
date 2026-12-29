import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10859

-- Original derivation of 1804.09699v4, Theorem 3.5.
-- h hidden layers, followed by one affine layer. Entry k stores layer k+1.
abbrev RlVec (d : ℕ) := Fin d → ℝ

structure RlNet (n : ℕ → ℕ) where
  w : ∀ k, Fin (n (k+1)) → RlVec (n k)
  b : ∀ k, RlVec (n (k+1))

structure RlBox (n : ℕ → ℕ) where
  lo : ∀ k, RlVec (n (k+1))
  hi : ∀ k, RlVec (n (k+1))
  -- [REPAIR] At [0,0] the two stable classes overlap. Allow either diagonal
  -- entry independently at each such coordinate. Both multiply a zero input.
  tie : ∀ k, Fin (n (k+1)) → Bool

noncomputable def rlDot {d : ℕ} (w x : RlVec d) : ℝ := ∑ i, w i * x i

noncomputable def rlPhi {n : ℕ → ℕ} (N : RlNet n) (x : RlVec (n 0)) :
    (k : ℕ) → RlVec (n k)
  | 0 => x
  | k+1 => fun r => max (rlDot (N.w k r) (rlPhi N x k) + N.b k r) 0

noncomputable def rlOut {n : ℕ → ℕ} (N : RlNet n) (h : ℕ) (x : RlVec (n 0)) :
    RlVec (n (h+1)) := fun j => rlDot (N.w h j) (rlPhi N x h) + N.b h j

def rlValid {n : ℕ → ℕ} (N : RlNet n) (h : ℕ) (I : RlBox n)
    (S : Set (RlVec (n 0))) : Prop :=
  ∀ x ∈ S, ∀ k < h, ∀ r, I.lo k r ≤ rlOut N k x r ∧ rlOut N k x r ≤ I.hi k r

noncomputable def rlSlope (l u : ℝ) (t : Bool) : ℝ :=
  if l < 0 ∧ 0 < u then u / (u - l)
  else if 0 ≤ l then (if u = 0 then (if t then 1 else 0) else 1) else 0

-- true selects T (upper), false selects H (lower).
noncomputable def rlShift (upper : Bool) (l u a : ℝ) : ℝ :=
  if l < 0 ∧ 0 < u then
    if upper then (if 0 < a then l else 0) else (if a < 0 then l else 0)
  else 0

theorem rlCross {l u z : ℝ} (hl : l < 0) (hu : 0 < u) (hz : l ≤ z) (hy : z ≤ u) :
    0 < u / (u - l) ∧
    u / (u - l) * z ≤ max z 0 ∧ max z 0 ≤ u / (u - l) * (z - l) := by
  have hp : 0 < u - l := sub_pos.mpr (hl.trans hu)
  have hd := div_pos hu hp
  refine ⟨hd, ?_, max_le ?_ (mul_nonneg hd.le (sub_nonneg.mpr hz))⟩
  · rcases le_total z 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hd.le h).trans (le_max_right _ _)
    · have h1 : u / (u - l) ≤ 1 := (div_le_one₀ hp).mpr (by linarith)
      exact (mul_le_of_le_one_left h h1).trans (le_max_left _ _)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (neg_nonneg.mpr hl.le)]

theorem rlScalar (l u z w : ℝ) (t : Bool) (hz : l ≤ z) (hy : z ≤ u) :
    let a := w * rlSlope l u t
    a * (z - rlShift false l u a) ≤ w * max z 0 ∧
    w * max z 0 ≤ a * (z - rlShift true l u a) := by
  by_cases hc : l < 0 ∧ 0 < u
  · obtain ⟨hd, hL, hU⟩ := rlCross hc.1 hc.2 hz hy
    rcases lt_trichotomy w 0 with hw | hw | hw
    · have ha := mul_neg_of_neg_of_pos hw hd
      simp only [rlSlope, rlShift, ite_eq_left hc, Bool.false_eq_true, ite_false,
        ite_true, ite_eq_left ha, ite_eq_right (not_lt.mpr ha.le), sub_zero, mul_assoc]
      exact ⟨mul_le_mul_of_nonpos_left hU hw.le, mul_le_mul_of_nonpos_left hL hw.le⟩
    · simp [hw]
    · have ha := mul_pos hw hd
      simp only [rlSlope, rlShift, ite_eq_left hc, Bool.false_eq_true, ite_false,
        ite_true, ite_eq_left ha, ite_eq_right (not_lt.mpr ha.le), sub_zero, mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left hL hw.le, mul_le_mul_of_nonneg_left hU hw.le⟩
  · by_cases hl : 0 ≤ l
    · have h := hl.trans hz
      by_cases hu : u = 0
      · have h0 : z = 0 := le_antisymm (hy.trans_eq hu) h
        simp [rlShift, hc, h0]
      · simp [rlShift, rlSlope, hc, hl, hu, max_eq_left h]
    · have h : z ≤ 0 := hy.trans (le_of_not_gt fun hu => hc ⟨lt_of_not_ge hl, hu⟩)
      simp [rlShift, rlSlope, hc, hl, max_eq_right h]

-- A is formed by right multiplication by the diagonal matrix.
noncomputable def rlA {n : ℕ → ℕ} (I : RlBox n) (k : ℕ) (w : RlVec (n (k+1))) :
    RlVec (n (k+1)) := fun r => w r * rlSlope (I.lo k r) (I.hi k r) (I.tie k r)

noncomputable def rlPull {n : ℕ → ℕ} (N : RlNet n) (k : ℕ) (a : RlVec (n (k+1))) :
    RlVec (n k) := fun i => ∑ r, a r * N.w k r i

noncomputable def rlBias {n : ℕ → ℕ} (N : RlNet n) (I : RlBox n) (k : ℕ)
    (a : RlVec (n (k+1))) (upper : Bool) : ℝ :=
  ∑ r, a r * (N.b k r - rlShift upper (I.lo k r) (I.hi k r) (a r))

-- Evaluate Definition 3.4 recursively, collecting one hidden bias per step.
-- The terminal dot product uses D⁽⁰⁾ = Id. The output bias is added only once.
noncomputable def rlBackward {n : ℕ → ℕ} (N : RlNet n) (I : RlBox n)
    (upper : Bool) (x : RlVec (n 0)) : (k : ℕ) → RlVec (n k) → ℝ
  | 0, w => rlDot w x
  | k+1, w =>
    let a := rlA I k w
    rlBackward N I upper x k (rlPull N k a) + rlBias N I k a upper

noncomputable def rlExplicit {n : ℕ → ℕ} (N : RlNet n) (h : ℕ) (I : RlBox n)
    (upper : Bool) (x : RlVec (n 0)) : RlVec (n (h+1)) :=
  fun j => rlBackward N I upper x h (N.w h j) + N.b h j

theorem rlCollect {n : ℕ → ℕ} (N : RlNet n) (I : RlBox n) (k : ℕ)
    (a : RlVec (n (k+1))) (upper : Bool) (x : RlVec (n 0)) :
    rlDot (rlPull N k a) (rlPhi N x k) + rlBias N I k a upper =
    ∑ r, a r * (rlOut N k x r - rlShift upper (I.lo k r) (I.hi k r) (a r)) := by
  unfold rlBias rlPull rlOut rlDot
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem rlSandwich {n : ℕ → ℕ} (N : RlNet n) (I : RlBox n) (x : RlVec (n 0))
    (h : ℕ) (hb : ∀ k < h, ∀ r, I.lo k r ≤ rlOut N k x r ∧ rlOut N k x r ≤ I.hi k r)
    (w : RlVec (n h)) :
    rlBackward N I false x h w ≤ rlDot w (rlPhi N x h) ∧
    rlDot w (rlPhi N x h) ≤ rlBackward N I true x h w := by
  induction h with
  | zero => simp [rlBackward, rlPhi]
  | succ k ih =>
    let a := rlA I k w
    obtain ⟨hl, hu⟩ := ih (fun i hi => hb i (Nat.lt_succ_of_lt hi)) (rlPull N k a)
    have hs (r : Fin (n (k+1))) :=
      rlScalar (I.lo k r) (I.hi k r) (rlOut N k x r) (w r) (I.tie k r)
        (hb k (Nat.lt_succ_self k) r).1 (hb k (Nat.lt_succ_self k) r).2
    rw [rlBackward, rlBackward]
    constructor
    · refine (add_le_add_left hl (rlBias N I k a false)).trans ?_
      rw [rlCollect]
      exact Finset.sum_le_sum fun r _ => (hs r).1
    · refine le_trans ?_ (add_le_add_left hu (rlBias N I k a true))
      rw [rlCollect]
      exact Finset.sum_le_sum fun r _ => (hs r).2

def rlBall {d : ℕ} (p : ENNReal) (c : RlVec d) (ε : ℝ) : Set (RlVec d) :=
  {x | ‖(WithLp.toLp p (x - c) : PiLp p (fun _ : Fin d => ℝ))‖ ≤ ε}

-- A simple interval construction suffices for existence. The proof above
-- works equally for any sharper valid intervals used in Definitions 3.3-3.4.
noncomputable def rlMajor {n : ℕ → ℕ} (N : RlNet n) (c : RlVec (n 0)) (ε : ℝ) :
    (k : ℕ) → RlVec (n k)
  | 0 => fun i => |c i| + ε
  | k+1 => fun r => (∑ i, |N.w k r i| * rlMajor N c ε k i) + |N.b k r|

theorem rlMajorStep {n : ℕ → ℕ} (N : RlNet n) (c x : RlVec (n 0)) (ε : ℝ)
    (k : ℕ) (h : ∀ i, |rlPhi N x k i| ≤ rlMajor N c ε k i) (r : Fin (n (k+1))) :
    |rlOut N k x r| ≤ rlMajor N c ε (k+1) r := by
  rw [rlMajor]
  unfold rlOut rlDot
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem rlBoxExists {n : ℕ → ℕ} (N : RlNet n) (h : ℕ) (p : ENNReal) (hp : 1 ≤ p)
    (c : RlVec (n 0)) (ε : ℝ) : ∃ I, rlValid N h I (rlBall p c ε) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  refine ⟨⟨fun k r => -rlMajor N c ε (k+1) r, fun k => rlMajor N c ε (k+1),
    fun _ _ => true⟩, ?_⟩
  intro x hx k _ r
  have hφ (j : ℕ) : ∀ i, |rlPhi N x j i| ≤ rlMajor N c ε j i := by
    induction j with
    | zero =>
      intro i
      have hc : |x i - c i| ≤ ε := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le
          (WithLp.toLp p (x - c) : PiLp p (fun _ : Fin (n 0) => ℝ)) i).trans hx
      rw [rlPhi, rlMajor]
      calc
        |x i| = |c i + (x i - c i)| := by rw [add_sub_cancel]
        _ ≤ |c i| + |x i - c i| := abs_add_le _ _
        _ ≤ |c i| + ε := add_le_add_right hc _
    | succ j ih =>
      intro i
      have hy := rlMajorStep N c x ε j ih i
      rw [rlPhi, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans hy) ((abs_nonneg _).trans hy)
  exact abs_le.mp (rlMajorStep N c x ε k (hφ k) r)

-- [REPAIR] Make the interval convention explicit (text preceding Def. 3.3
-- and first sentence of the appendix proof). Establish existence as well
-- as correctness for every valid choice. No interval oracle is assumed.
def claim_1 : Prop :=
  ∀ (n : ℕ → ℕ) (N : RlNet n) (h : ℕ) (p : ENNReal), 1 ≤ p →
    ∀ (c : RlVec (n 0)) (ε : ℝ), 0 ≤ ε →
      (∃ I, rlValid N h I (rlBall p c ε)) ∧
      ∀ I, rlValid N h I (rlBall p c ε) →
        ∃ fL fU : RlVec (n 0) → RlVec (n (h+1)),
          fL = rlExplicit N h I false ∧ fU = rlExplicit N h I true ∧
          ∀ j, ∀ x ∈ rlBall p c ε, fL x j ≤ rlOut N h x j ∧ rlOut N h x j ≤ fU x j

theorem prove_claim_1 : claim_1 := by
  intro n N h p hp c ε _
  refine ⟨rlBoxExists N h p hp c ε, ?_⟩
  intro I hI
  refine ⟨rlExplicit N h I false, rlExplicit N h I true, rfl, rfl, ?_⟩
  intro j x hx
  obtain ⟨hl, hu⟩ := rlSandwich N I x h (hI x hx) (N.w h j)
  exact ⟨add_le_add_left hl (N.b h j), add_le_add_left hu (N.b h j)⟩

end Audit.A10859
