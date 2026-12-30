import Audit.A9083
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11091

open Audit.A9083 Finset Filter
open scoped Topology BigOperators
private abbrev Point := Fin 1 → ℝ

private def box : Set Point := Set.Icc 0 1
private noncomputable def spike (P : ℕ) : ℝ := 3 * P
private noncomputable def slopeAt (P t : ℕ) : ℝ :=
  if (t-1)%P = 0 then spike P else -1
private noncomputable def loss (P t : ℕ) (z : Point) := slopeAt P t * z 0
private noncomputable def gradAt (P t : ℕ) (_ : Point) : Point := fun _ => slopeAt P t
variable {P N L : ℕ} {b c α : ℝ}

private theorem model (hP : 0 < P) :
    IsOnlineConvexProblem box 1 (spike P) (loss P) (gradAt P) := by
  have hp : (1:ℝ) ≤ spike P := by
    unfold spike
    have : (1:ℝ) ≤ P := by exact_mod_cast hP
    linarith
  refine ⟨by decide,⟨0,le_rfl,zero_le_one⟩,isClosed_Icc,convex_Icc _ _,⟨zero_le_one,?_⟩,
    zero_le_one.trans hp,?_,?_,?_⟩
  · intro x hx y hy i
    exact abs_sub_le_iff.mpr
      ⟨sub_le_self _ (hy.1 i) |>.trans (hx.2 i),sub_le_self _ (hx.1 i) |>.trans (hy.2 i)⟩
  · intro t _
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ a b _ _ _
    simp only [loss,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact le_of_eq (by ring)
  · intro t _ x _
    have h : loss P t = gradCLM (gradAt P t x) := by
      funext z
      simp [loss,gradCLM,gradAt]
    unfold HasGradAt
    rw [h]
    exact ContinuousLinearMap.hasFDerivAt _
  · intro t _ x _ i
    unfold gradAt slopeAt
    split
    · exact (abs_of_nonneg (zero_le_one.trans hp)).le
    · simpa using hp

private theorem atStart (P j : ℕ) : slopeAt P (j*P+1) = spike P := by
  simp [slopeAt]

private theorem later {k : ℕ} (j : ℕ) (hk : k < P) (h : 0 < k) :
    slopeAt P (j*P+k+1) = -1 := by
  simp [slopeAt,Nat.add_mod,Nat.mod_eq_of_lt hk,h.ne']

private theorem slopeAbs (hP : 0 < P) (t : ℕ) :
    |slopeAt P t| ≤ spike P := by
  have h : (1:ℝ) ≤ P := by exact_mod_cast hP
  unfold slopeAt spike
  split
  · exact (abs_of_nonneg (by positivity)).le
  · rw [abs_neg,abs_one]; linarith


private theorem choosePeriod (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ L N : ℕ, 0 < N ∧
      1 + 1/Real.sqrt (1-c) ≤ (L:ℝ)/8 ∧
      b^N * (spike ((L+1)*N) + 1) ≤ 1/2 ∧ c^N * (spike ((L+1)*N))^2 ≤ 1 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (8*(1+1/Real.sqrt (1-c)))
  let K : ℝ := 3*((L:ℝ)+1)
  have hx : Tendsto (fun n : ℕ => b^n * (spike ((L+1)*n) + 1)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hb hb').const_mul K).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb')
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards with n
    unfold K spike
    push_cast
    ring
  have hy : Tendsto (fun n : ℕ => c^n * (spike ((L+1)*n))^2) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hc hc').const_mul (K^2)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards with n
    unfold K spike
    push_cast
    ring
  obtain ⟨N,hn,hs,ht⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((hx.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (hy.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  exact ⟨L,N,hn,by linarith,hs.le,ht.le⟩


private noncomputable def clip (z : ℝ) : ℝ := min 1 (max 0 z)

private theorem clipMem (z : ℝ) : 0 ≤ clip z ∧ clip z ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

private theorem clipBest {z y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (clip z - z)^2 ≤ (y-z)^2 := by
  unfold clip
  by_cases h : z ≤ 0
  · rw [max_eq_left h,min_eq_right zero_le_one]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [max_eq_right (le_of_not_ge h)]
  by_cases h' : z ≤ 1
  · rw [min_eq_right h',sub_self]; simpa using sq_nonneg (y-z)
  rw [min_eq_left (le_of_not_ge h'),← neg_sq (1-z),← neg_sq (y-z)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

private theorem clipUniq {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : (x-z)^2 ≤ (clip z-z)^2) : x = clip z := by
  have hd : (clip z-z)^2 ≤ ((x+clip z)/2-z)^2 :=
    clipBest (by linarith [(clipMem z).1]) (by linarith [(clipMem z).2])
  nlinarith [sq_nonneg (x-clip z)]

private structure Path (P : ℕ) (α b c : ℝ) (x m v : ℕ → ℝ) : Prop where
  x0 : ∀ k, 0 ≤ x (k+1)
  x1 : ∀ k, x (k+1) ≤ 1
  mz : m 0 = 0
  vz : v 0 = 0
  mp : ∀ t, m (t+1) = b * m t + (1-b)*slopeAt P (t+1)
  vp : ∀ t, v (t+1) = c * v t + (1-c)*(slopeAt P (t+1))^2
  pos : ∀ t, 0 < v (t+1)
  xp : ∀ t, x (t+2) = clip (x (t+1) - (α / Real.sqrt ((t+1:ℕ):ℝ)) *
        m (t+1) / Real.sqrt (v (t+1)))

private theorem scalarPath {x g m v : ℕ → Point}
    (hr : IsAdamRun box (gradAt P) α b c 0 x g m v) :
    Path P α b c (fun t => x t 0) (fun t => m t 0) (fun t => v t 0) := by
  obtain ⟨hx,hm,hv,h⟩ := hr
  have hb (k : ℕ) : x (k+1) ∈ box := by
    cases k
    · exact hx
    · exact (h _).2.2.2.2.1
  refine ⟨fun k => (hb k).1 0,fun k => (hb k).2 0,by simp [hm],by simp [hv],?_,?_,?_,?_⟩
  · intro t
    simpa only [(h t).1,gradAt] using (h t).2.1 0
  · intro t
    simpa only [(h t).1,gradAt] using (h t).2.2.1 0
  · exact fun t => by simpa only [add_zero] using (h t).2.2.2.1 0
  · intro t
    let z := x (t+1) 0 - α/Real.sqrt ((t+1:ℕ):ℝ)*m (t+1) 0/Real.sqrt (v (t+1) 0)
    apply clipUniq ((hb (t+1)).1 0) ((hb (t+1)).2 0)
    have hu : (fun _ : Fin 1 => clip z) ∈ box :=
      ⟨fun _ => (clipMem z).1,fun _ => (clipMem z).2⟩
    have he := (h t).2.2.2.2.2 _ hu
    rw [Fin.sum_univ_one,Fin.sum_univ_one] at he
    have hp := (h t).2.2.2.1 0
    simp only [add_zero] at he hp
    exact le_of_mul_le_mul_left he (Real.sqrt_pos.mpr hp)


variable {x m v : ℕ → ℝ}

private theorem momentBounds (h : Path P α b c x m v)
    (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1)
    (hP : 0 < P) (k : ℕ) :
    m k ≤ spike P ∧ 0 ≤ v k ∧ v k ≤ (spike P)^2 := by
  induction k with
  | zero => rw [h.mz,h.vz]; exact ⟨by unfold spike; positivity,le_rfl,sq_nonneg _⟩
  | succ k ih =>
    obtain ⟨hm,_,hv⟩ := ih
    have hg := slopeAbs hP (k+1)
    have hsq : slopeAt P (k+1)^2 ≤ spike P ^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hg 2
    refine ⟨?_,(h.pos k).le,?_⟩
    · rw [h.mp]
      linarith only [mul_le_mul_of_nonneg_left hm hb,
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hg) (sub_nonneg.mpr hb'.le)]
    · rw [h.vp]
      linarith only [mul_le_mul_of_nonneg_left hv hc,
        mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hc'.le)]

private theorem phaseBounds (h : Path P α b c x m v)
    (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1)
    (j k : ℕ) (hk : k < P) :
    m (j*P+k+1) ≤ b^k * spike P ∧
    m (j*P+k+1) + 1 ≤ b^k * (spike P+1) ∧
    c^k*((1-c)*spike P^2) ≤ v (j*P+k+1) ∧
    v (j*P+k+1) ≤ 1 + c^k * spike P^2 := by
  induction k with
  | zero =>
    have hh := momentBounds h hb hb' hc hc' (by omega) (j*P+1)
    simp only [Nat.add_zero,pow_zero,one_mul]
    refine ⟨hh.1,add_le_add_left hh.1 _,?_,by linarith [hh.2.2]⟩
    rw [h.vp,atStart]
    exact le_add_of_nonneg_left (mul_nonneg hc
      (momentBounds h hb hb' hc hc' (by omega) (j*P)).2.1)
  | succ k ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih (by omega)
    rw [h.mp,h.vp,later j hk (by omega),← Nat.add_assoc,pow_succ,pow_succ]
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [hb',mul_le_mul_of_nonneg_left h1 hb]
    · linarith only [mul_le_mul_of_nonneg_left h2 hb]
    · linarith only [hc',mul_le_mul_of_nonneg_left h3 hc]
    · linarith only [mul_le_mul_of_nonneg_left h4 hc]

private theorem ratioHigh (h : Path P α b c x m v)
    (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1)
    (hbc : b < Real.sqrt c) (j k : ℕ) (hk : k < P) :
    m (j*P+k+1) / Real.sqrt (v (j*P+k+1)) ≤ 1/Real.sqrt (1-c) := by
  obtain ⟨h1,_,h3,_⟩ := phaseBounds h hb hb' hc hc' j k hk
  have hv := h.pos (j*P+k)
  have hp : 0 < 1-c := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans
  apply le_trans _ (Real.sqrt_le_sqrt h3)
  have he : Real.sqrt (c^k) = Real.sqrt c ^ k := by
    calc
      _ = Real.sqrt ((Real.sqrt c ^ k)^2) := by rw [pow_right_comm,Real.sq_sqrt hc]
      _ = _ := Real.sqrt_sq (by positivity)
  rw [Real.sqrt_mul (pow_nonneg hc _),Real.sqrt_mul hp.le,Real.sqrt_sq (by unfold spike; positivity),
    he,mul_comm (Real.sqrt (1-c)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hb hbc.le k) (by unfold spike; positivity)) (Real.sqrt_nonneg _)


private theorem lateRatio (h : Path P α b c x m v)
    (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1)
    (hN₁ : b^N * (spike P + 1) ≤ 1/2) (hN₂ : c^N * spike P^2 ≤ 1)
    (j k : ℕ) (hNk : N ≤ k) (hk : k < P) :
    m (j*P+k+1) / Real.sqrt (v (j*P+k+1)) ≤ -(1/4) := by
  obtain ⟨_,h2,_,h4⟩ := phaseBounds h hb hb' hc hc' j k hk
  have hm := (h2.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hb hb'.le hNk) (by unfold spike; positivity))).trans hN₁
  have hv := (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hc hc'.le hNk) (sq_nonneg (spike P))).trans hN₂
  have hv2 : Real.sqrt (v (j*P+k+1)) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (h.pos _))]
  linarith

private noncomputable def step (α : ℝ) (t : ℕ) := α / Real.sqrt ((t+1:ℕ):ℝ)

private theorem stepMono (ha : 0 < α) {u w : ℕ} (h : u ≤ w) :
    step α w ≤ step α u :=
  div_le_div_of_nonneg_left ha.le (by positivity)
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right h 1))

private theorem stepHalf (ha : 0 < α) {j k : ℕ} (hj : 1 ≤ j) (hk : k < P) :
    step α (j*P) / 2 ≤ step α (j*P+k) := by
  have h₁ : k ≤ j*P := hk.le.trans (Nat.le_mul_of_pos_left _ hj)
  have h₂ : Real.sqrt ((j*P+k+1:ℕ):ℝ) ≤ Real.sqrt ((j*P+1:ℕ):ℝ) * 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    have hw : (k:ℝ) ≤ (j:ℝ)*P := by exact_mod_cast h₁
    linarith
  unfold step
  rw [div_div]
  exact div_le_div_of_nonneg_left ha.le (by positivity) h₂


private theorem drift (z : ℕ → ℝ) (a K : ℝ) (ha : 0 < a)
    (hN : 0 < N) (hL : 1 + K ≤ (L:ℝ)/8)
    (he : ∀ k < N, z k - a*K ≤ z (k+1))
    (hl : ∀ k, N ≤ k → k < (L+1)*N → min 1 (z k + a/8) ≤ z (k+1)) :
    min 1 (z 0 + a) ≤ z ((L+1)*N) := by
  have hn (k : ℕ) (hk : k ≤ N) : z 0 - k*(a*K) ≤ z k := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      linarith only [ih (by omega),he k hk]
  let y := z 0 - N*(a*K)
  have hs (r : ℕ) (hr : r ≤ L*N) : min 1 (y + r*(a/8)) ≤ z (N+r) := by
    induction r with
    | zero =>
      simpa using (min_le_right 1 y).trans (hn N le_rfl)
    | succ r ih =>
      have hu := ih (by omega)
      have hw := hl (N+r) (by omega) (by rw [Nat.add_mul,one_mul]; omega)
      rw [← Nat.add_assoc]
      refine le_trans ?_ hw
      apply le_min (min_le_left _ _)
      rcases min_le_iff.mp hu with hi|hi
      · exact (min_le_left _ _).trans (by linarith)
      · apply (min_le_right _ _).trans
        push_cast
        linarith
  have hw : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [Nat.add_mul,one_mul,Nat.add_comm]
  apply le_trans _ (hs (L*N) le_rfl)
  apply min_le_min le_rfl
  unfold y
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ (N:ℝ)*a by positivity),
    mul_le_mul_of_nonneg_right hw ha.le]

private theorem driftPeriod (h : Path P α b c x m v)
    (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1)
    (hbc : b < Real.sqrt c) (ha : 0 < α)
    (hN : 0 < N) (hL : 1 + 1/Real.sqrt (1-c) ≤ (L:ℝ)/8)
    (hN₁ : b^N * (spike P + 1) ≤ 1/2) (hN₂ : c^N * spike P^2 ≤ 1)
    (hp : P = (L+1)*N) (j : ℕ) (hj : 1 ≤ j) :
    min 1 (x (j*P+1) + step α (j*P)) ≤ x ((j+1)*P+1) := by
  have hstep (t : ℕ) : 0 < step α t := by unfold step; positivity
  have he (k : ℕ) : x (j*P+(k+1)+1) =
      clip (x (j*P+k+1) - step α (j*P+k) * (m (j*P+k+1) / Real.sqrt (v (j*P+k+1)))) := by
    rw [← Nat.add_assoc,h.xp,mul_div_assoc]
    rfl
  rw [Nat.add_mul,one_mul]
  have hh := drift (L:=L) (N:=N) (fun k => x (j*P+k+1)) (step α (j*P))
    (1/Real.sqrt (1-c)) (hstep _) hN hL
  rw [← hp] at hh
  refine hh ?_ ?_
  · intro k hk
    have hk' : k < P := by rw [hp,Nat.add_mul,one_mul]; omega
    rw [he]
    have hK : 0 ≤ 1 / Real.sqrt (1-c) := by positivity
    apply le_min
    · exact (sub_le_self _ (mul_nonneg (hstep _).le hK)).trans (h.x1 _)
    apply le_trans _ (le_max_right _ _)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (ratioHigh h hb hb' hc hc' hbc j k hk') (hstep _).le |>.trans
        (mul_le_mul_of_nonneg_right (stepMono ha (Nat.le_add_right _ _)) hK)) _
  · intro k hk hk'
    rw [he]
    apply min_le_min le_rfl
    apply le_trans _ (le_max_right _ _)
    have hr := lateRatio h hb hb' hc hc' hN₁ hN₂ j k hk hk'
    linarith only [stepHalf ha hj hk',mul_le_mul_of_nonneg_left hr (hstep (j*P+k)).le]


private theorem largeStep (ha : 0 < α) (P : ℕ) :
    ∃ M : ℕ, 1 < M * step α ((M+1)*P) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((2*(P:ℝ)+1)/α^2 + 1)
  have h₁ : (1:ℝ) < M := by linarith [show 0 < (2*(P:ℝ)+1)/α^2 by positivity]
  have h₂ : 2*(P:ℝ)+1 < (M:ℝ) * α^2 :=
    (div_lt_iff₀ (by positivity)).mp (by linarith)
  have h₃ : (( (M+1)*P+1 : ℕ) : ℝ) < ((M:ℝ)*α)^2 := by
    push_cast
    linarith only [h₁,mul_lt_mul_of_pos_left h₂ (show 0 < (M:ℝ) by linarith),
      mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg (α:=ℝ) P)]
  have hs : Real.sqrt (((M+1)*P+1:ℕ):ℝ) < (M:ℝ)*α := by
    exact (Real.sqrt_lt (by positivity) (by positivity)).mpr h₃
  refine ⟨M,?_⟩
  unfold step
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul]
  exact hs

private theorem reachesOne (z : ℕ → ℝ) (ha : 0 < α)
    (h0 : ∀ j, 0 ≤ z j) (h1 : ∀ j, z j ≤ 1)
    (hd : ∀ j, 1 ≤ j → min 1 (z j + step α (j*P)) ≤ z (j+1)) :
    ∃ J : ℕ, ∀ j, J ≤ j → z j = 1 := by
  obtain ⟨M,hM⟩ := largeStep ha P
  set a := step α ((M+1)*P) with ha'
  have grow (k : ℕ) (hk : k ≤ M) : min 1 (k*a) ≤ z (k+1) := by
    induction k with
    | zero => simpa using h0 1
    | succ k ih =>
      have ht : a ≤ step α ((k+1)*P) := by
        rw [ha']
        exact stepMono ha (Nat.mul_le_mul_right _ (by omega))
      apply le_trans _ (hd (k+1) (by omega))
      apply le_min (min_le_left _ _)
      rcases min_le_iff.mp (ih (by omega)) with hu|hu
      · have : 0 < step α ((k+1)*P) := by unfold step; positivity
        exact (min_le_left _ _).trans (by linarith)
      · apply (min_le_right _ _).trans
        push_cast
        linarith
  refine ⟨M+1,?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have u := grow M le_rfl
    rw [min_eq_left hM.le] at u
    exact le_antisymm (h1 _) u
  | succ j hj ih =>
    have u := hd j (by omega)
    have hw : 0 < step α (j*P) := by unfold step; positivity
    rw [ih,min_eq_left (by linarith)] at u
    exact le_antisymm (h1 _) u


private noncomputable def total (P : ℕ) (u : ℕ → ℝ) (T : ℕ) :=
  ∑ t ∈ Icc 1 T, slopeAt P t * u t

private theorem totalStep (P : ℕ) (u : ℕ → ℝ) (t : ℕ) :
    total P u (t+1) = total P u t + slopeAt P (t+1) * u (t+1) :=
  sum_Icc_succ_top (Nat.succ_pos _) (fun i => slopeAt P i * u i)

private theorem lossLower (P t : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    -1 ≤ slopeAt P t * y := by
  unfold slopeAt spike
  split
  · exact (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity)
  · linarith

private theorem totalLeRegret (P : ℕ) (u : ℕ → Point) (T : ℕ) :
    total P (fun t => u t 0) T ≤ regret (loss P) u box T := by
  let F := fun y => ∑ t ∈ Icc 1 T, loss P t y
  have hb : BddBelow (F '' box) := by
    refine ⟨∑ _t ∈ Icc 1 T, (-1:ℝ),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact sum_le_sum fun t _ => lossLower P t (hy.1 0) (hy.2 0)
  have h₀ : (0 : ℝ) ∈ F '' box := by
    refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    simp [F,loss]
  exact (le_sub_self_iff _).mpr (csInf_le hb h₀)

private theorem blockGain (h : Path P α b c x m v) (hP : 0 < P)
    (j : ℕ) (hx : x (j*P+1) = 1) :
    total P x (j*P) + P ≤ total P x ((j+1)*P) := by
  have hk (r : ℕ) :
      total P x (j*P) + spike P - r ≤ total P x (j*P+1+r) := by
    induction r with
    | zero => simp [totalStep,atStart,hx]
    | succ r ih =>
      rw [← Nat.add_assoc,totalStep]
      push_cast
      linarith only [ih,lossLower P (j*P+1+r+1) (h.x0 (j*P+1+r)) (h.x1 _)]
  have ht := hk (P-1)
  rw [show j*P+1+(P-1)= (j+1)*P by rw [Nat.add_mul,one_mul]; omega] at ht
  rw [Nat.cast_sub hP] at ht
  unfold spike at ht
  push_cast at ht
  linarith


private theorem averageFails {u : ℕ → Point}
    (h : Path P α b c (fun t => u t 0) m v) (hP : 0 < P)
    (hHit : ∃ J : ℕ, ∀ j, J ≤ j → u (j*P+1) 0 = 1) :
    ¬ Tendsto (fun T => regret (loss P) u box T / (T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨J,hJ⟩ := hHit
  intro hh
  let w := fun t => u t 0
  have grow (k : ℕ) (hk : J ≤ k) :
      total P w (J*P) + ((k*P:ℕ):ℝ) ≤ total P w (k*P) + ((J*P:ℕ):ℝ) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hu : total P w (k*P) + P ≤ total P w ((k+1)*P) :=
        blockGain h hP k (hJ k hk)
      push_cast at ih ⊢
      linarith only [hu,ih]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hh.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨R,hR⟩ := exists_nat_gt (((J*P:ℕ):ℝ) - total P w (J*P))
  let k := J+T+2*R+1
  have hkp : k ≤ k*P := Nat.le_mul_of_pos_right _ hP
  have hk : 2*R ≤ k*P := le_trans (by unfold k; omega) hkp
  have hs := hT (k*P) (le_trans (by unfold k; omega) hkp)
  have ht : 0 < k*P := by unfold k; positivity
  have hz := (div_lt_iff₀ (by exact_mod_cast ht : (0:ℝ) < (k*P:ℕ))).mp hs
  have hq : 2*(R:ℝ) ≤ ((k*P:ℕ):ℝ) := by exact_mod_cast hk
  have hle : total P w (k*P) ≤ regret (loss P) u box (k*P) := totalLeRegret P u _
  linarith only [hz,hR,hq,hle,grow k (by unfold k; omega)]


private noncomputable def fstMoment (P : ℕ) (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => b * fstMoment P b t + (1-b) * slopeAt P (t+1)

private noncomputable def sndMoment (P : ℕ) (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => c * sndMoment P c t + (1-c) * slopeAt P (t+1)^2

private noncomputable def iterateX (P : ℕ) (α b c : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => clip (iterateX P α b c t - step α t * fstMoment P b (t+1) /
      Real.sqrt (sndMoment P c (t+1)))

private theorem sndPos (hP : 0 < P) (hc : 0 ≤ c) (hc' : c < 1) (t : ℕ) :
    0 < sndMoment P c (t+1) := by
  have hg : slopeAt P (t+1) ≠ 0 := by
    unfold slopeAt spike
    split
    · exact ne_of_gt (by positivity)
    · norm_num
  have hprev : 0 ≤ sndMoment P c t := by
    clear hg
    induction t with
    | zero => simp [sndMoment]
    | succ t ih =>
      rw [sndMoment]
      exact add_nonneg (mul_nonneg hc ih)
        (mul_nonneg (sub_nonneg.mpr hc'.le) (sq_nonneg _))
  rw [sndMoment]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hc hprev)
    (mul_pos (sub_pos.mpr hc') (sq_pos_of_ne_zero hg))

private theorem runExists (hP : 0 < P) (hc : 0 ≤ c) (hc' : c < 1) (α b : ℝ) :
    ∃ x g m v, IsAdamRun box (gradAt P) α b c 0 x g m v := by
  refine ⟨fun t _ => iterateX P α b c (t-1),fun t _ => slopeAt P t,
    fun t _ => fstMoment P b t,fun t _ => sndMoment P c t,?_,?_,?_,?_⟩
  · exact ⟨fun _ => le_rfl,fun _ => zero_le_one⟩
  · rfl
  · rfl
  intro t
  refine ⟨rfl,fun _ => ?_,fun _ => ?_,fun _ => ?_,?_⟩
  · change fstMoment P b (t+1) = _
    rw [fstMoment]
  · change sndMoment P c (t+1) = _
    rw [sndMoment]
  · simpa only [add_zero] using sndPos hP hc hc' t
  change IsWeightedProj box _ _ (fun _ => iterateX P α b c (t+1))
  rw [iterateX]
  simp only [Nat.add_sub_cancel,add_zero]
  refine ⟨⟨fun _ => (clipMem _).1,fun _ => (clipMem _).2⟩,?_⟩
  intro u hu
  rw [Fin.sum_univ_one,Fin.sum_univ_one]
  exact mul_le_mul_of_nonneg_left (clipBest (hu.1 0) (hu.2 0)) (Real.sqrt_nonneg _)


private theorem failureForPeriod (hb : 0 ≤ b) (hb' : b < 1)
    (hc : 0 ≤ c) (hc' : c < 1) (hbc : b < Real.sqrt c) (hN : 0 < N)
    (hL : 1 + 1/Real.sqrt (1-c) ≤ (L:ℝ)/8) (hP : 0 < P)
    (hN₁ : b^N * (spike P + 1) ≤ 1/2) (hN₂ : c^N * spike P^2 ≤ 1)
    (hp : P = (L+1)*N) (α : ℝ) (ha : 0 < α) :
    (∃ x g m v, IsAdamRun box (gradAt P) α b c 0 x g m v) ∧
    ∀ x g m v, IsAdamRun box (gradAt P) α b c 0 x g m v →
      ¬ Tendsto (fun T => regret (loss P) x box T / (T : ℝ)) atTop (𝓝 0) := by
  refine ⟨runExists hP hc hc' α b,?_⟩
  intro u g m v hr
  have h := scalarPath hr
  exact averageFails h hP (reachesOne (fun j => u (j*P+1) 0) ha
    (fun j => h.x0 (j*P)) (fun j => h.x1 (j*P))
    (driftPeriod h hb hb' hc hc' hbc ha hN hL hN₁ hN₂ hp))

theorem solution : Audit.A9083.claim_2 := by
  intro b c hb hb' hc hc' hbc
  obtain ⟨L,N,hN,hL,hN₁,hN₂⟩ := choosePeriod hb hb' hc hc'
  let P := (L+1)*N
  have hP : 0 < P := by unfold P; positivity
  refine ⟨1,box,1,spike P,loss P,gradAt P,model hP,?_⟩
  intro α u g m v ha hr
  exact (failureForPeriod hb hb' hc hc' hbc hN hL hP hN₁ hN₂ rfl α ha).2 u g m v hr

end Sub.S11091
