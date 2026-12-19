import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7657

open scoped BigOperators Matrix

structure FiniteMDP (S A : Type) [Fintype S] [Fintype A] where
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1
  reward : S → ℝ
  init : S → ℝ
  init_nonneg : ∀ s, 0 ≤ init s
  init_sum : ∑ s, init s = 1
  gamma : ℝ
  gamma_pos : 0 < gamma
  gamma_lt_one : gamma < 1

def IsPolicy {S A : Type} [Fintype S] [Fintype A] (π : S → A → ℝ) : Prop :=
  ∀ s, (∀ a, 0 ≤ π s a) ∧ ∑ a, π s a = 1

def policyTrans {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s s' => ∑ a, π s a * M.trans s a s'

def stateDist {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) (d0 : S → ℝ) : ℕ → S → ℝ
  | 0 => d0
  | t + 1 => fun s' => ∑ s, stateDist M π d0 t s * policyTrans M π s s'

noncomputable def eta {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) : ℝ :=
  ∑' t : ℕ, M.gamma ^ t * ∑ s, stateDist M π M.init t s * M.reward s

noncomputable def visitationFreq {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) (s : S) : ℝ :=
  ∑' t : ℕ, M.gamma ^ t * stateDist M π M.init t s

noncomputable def valueFn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π : S → A → ℝ) (s : S) : ℝ :=
  ∑' t : ℕ, M.gamma ^ t *
    ∑ s', stateDist M π (fun u => if u = s then 1 else 0) t s' * M.reward s'

noncomputable def qFn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π : S → A → ℝ) (s : S) (a : A) : ℝ :=
  M.reward s + M.gamma * ∑ s', M.trans s a s' * valueFn M π s'

noncomputable def advFn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π : S → A → ℝ) (s : S) (a : A) : ℝ :=
  qFn M π s a - valueFn M π s

noncomputable def meanAdv {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π π' : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, π' s a * advFn M π s a

noncomputable def surrogateL {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π π' : S → A → ℝ) : ℝ :=
  eta M π + ∑ s, visitationFreq M π s * meanAdv M π π' s

noncomputable def tvDist {A : Type} [Fintype A] (p q : A → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, |p a - q a|

def IsAlphaCoupled {S A : Type} [Fintype S] [Fintype A] [DecidableEq A]
    (π π' : S → A → ℝ) (α : ℝ) : Prop :=
  ∃ μ : S → A × A → ℝ, ∀ s,
    (∀ p, 0 ≤ μ s p) ∧
    (∀ a, ∑ a', μ s (a, a') = π s a) ∧
    (∀ a', ∑ a, μ s (a, a') = π' s a') ∧
    (∑ p ∈ Finset.univ.filter (fun p : A × A => p.1 ≠ p.2), μ s p ≤ α)

private theorem policyTrans_nonneg {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π) (s s' : S) :
    0 ≤ policyTrans M π s s' :=
  Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) (M.trans_nonneg s a s')

private theorem policyTrans_sum {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π) (s : S) :
    ∑ s', policyTrans M π s s' = 1 := by
  simp only [policyTrans]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.trans_sum, mul_one]
  exact (hπ s).2

private theorem stateDist_nonneg {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π)
    (d0 : S → ℝ) (hd0 : ∀ s, 0 ≤ d0 s) : ∀ t s, 0 ≤ stateDist M π d0 t s
  | 0, s => hd0 s
  | t + 1, s' => Finset.sum_nonneg fun s _ =>
      mul_nonneg (stateDist_nonneg M π hπ d0 hd0 t s) (policyTrans_nonneg M π hπ s s')

private theorem stateDist_sum {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π)
    (d0 : S → ℝ) (hd0 : ∑ s, d0 s = 1) : ∀ t, ∑ s, stateDist M π d0 t s = 1
  | 0 => hd0
  | t + 1 => by
      simp only [stateDist]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, policyTrans_sum M π hπ, mul_one]
      exact stateDist_sum M π hπ d0 hd0 t

private theorem stateDist_le_one {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π)
    (d0 : S → ℝ) (hd0 : ∀ s, 0 ≤ d0 s) (hsum : ∑ s, d0 s = 1) (t : ℕ) (s : S) :
    stateDist M π d0 t s ≤ 1 := by
  have h1 := stateDist_sum M π hπ d0 hsum t
  have h2 : stateDist M π d0 t s ≤ ∑ u, stateDist M π d0 t u :=
    Finset.single_le_sum (fun u _ => stateDist_nonneg M π hπ d0 hd0 t u) (Finset.mem_univ s)
  linarith

private theorem summable_gamma_dist_mul {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π)
    (d0 : S → ℝ) (hd0 : ∀ s, 0 ≤ d0 s) (hsum : ∑ s, d0 s = 1) (f : S → ℝ) :
    Summable (fun t : ℕ => M.gamma ^ t * ∑ s, stateDist M π d0 t s * f s) := by
  let B : ℝ := ∑ s, |f s|
  have hgeo : Summable (fun t : ℕ => M.gamma ^ t * B) :=
    (summable_geometric_of_lt_one M.gamma_pos.le M.gamma_lt_one).mul_right B
  refine Summable.of_norm_bounded hgeo (fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.gamma_pos.le t)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg M.gamma_pos.le t)
  calc |∑ s, stateDist M π d0 t s * f s|
      ≤ ∑ s, |stateDist M π d0 t s * f s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, stateDist M π d0 t s * |f s| := by
        apply Finset.sum_congr rfl; intro s _
        rw [abs_mul, abs_of_nonneg (stateDist_nonneg M π hπ d0 hd0 t s)]
    _ ≤ ∑ s, 1 * |f s| := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_right (stateDist_le_one M π hπ d0 hd0 hsum t s) (abs_nonneg _)
    _ = B := by simp [B]

private theorem summable_gamma_stateDist {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π)
    (d0 : S → ℝ) (hd0 : ∀ s, 0 ≤ d0 s) (hsum : ∑ s, d0 s = 1) (s : S) :
    Summable (fun t : ℕ => M.gamma ^ t * stateDist M π d0 t s) := by
  have hgeo : Summable (fun t : ℕ => M.gamma ^ t) :=
    summable_geometric_of_lt_one M.gamma_pos.le M.gamma_lt_one
  refine Summable.of_norm_bounded hgeo (fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg M.gamma_pos.le t)
    (stateDist_nonneg M π hπ d0 hd0 t s))]
  exact mul_le_of_le_one_right (pow_nonneg M.gamma_pos.le t)
    (stateDist_le_one M π hπ d0 hd0 hsum t s)

private theorem stateDist_linear {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π : S → A → ℝ) (d0 : S → ℝ) :
    ∀ t s', stateDist M π d0 t s' =
      ∑ s, d0 s * stateDist M π (fun u => if u = s then 1 else 0) t s'
  | 0, s' => by
      simp only [stateDist, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
  | t + 1, s' => by
      simp only [stateDist]
      conv_lhs => arg 2; ext u; rw [stateDist_linear M π d0 t u]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      ring

private theorem valueFn_bellman {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π) (s : S) :
    valueFn M π s = M.reward s + M.gamma * ∑ s', policyTrans M π s s' * valueFn M π s' := by
  let e : S → ℝ := fun u => if u = s then 1 else 0
  have he0 : ∀ u, 0 ≤ e u := fun u => by dsimp [e]; split_ifs <;> norm_num
  have hes : ∑ u, e u = 1 := by simp [e]
  have hsum := summable_gamma_dist_mul M π hπ e he0 hes M.reward
  unfold valueFn
  rw [hsum.tsum_eq_zero_add]
  have h0 : M.gamma ^ 0 * ∑ s', stateDist M π e 0 s' * M.reward s' = M.reward s := by
    simp [stateDist, e]
  rw [h0]
  congr 1
  have hstep : ∀ t, M.gamma ^ (t + 1) * ∑ s', stateDist M π e (t + 1) s' * M.reward s' =
      M.gamma * ∑ u, policyTrans M π s u *
        (M.gamma ^ t * ∑ s', stateDist M π (fun v => if v = u then 1 else 0) t s' * M.reward s') := by
    intro t
    have hrec : ∀ k u', stateDist M π e (k + 1) u' =
        stateDist M π (fun u => policyTrans M π s u) k u' := by
      intro k
      induction k with
      | zero => intro u'; simp [stateDist, e]
      | succ k ih =>
        intro u'
        change ∑ x, stateDist M π e (k + 1) x * policyTrans M π x u' =
          ∑ x, stateDist M π (fun u => policyTrans M π s u) k x * policyTrans M π x u'
        apply Finset.sum_congr rfl; intro x _; rw [ih x]
    have hd1 : ∀ s', stateDist M π e (t + 1) s' =
        ∑ u, policyTrans M π s u * stateDist M π (fun v => if v = u then 1 else 0) t s' :=
      fun s' => by rw [hrec t s', stateDist_linear]
    simp_rw [hd1, Finset.sum_mul, pow_succ', Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro s' _
    ring
  simp_rw [hstep, tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl; intro u _
    rw [tsum_mul_left]
  · intro u _
    have hu0 : ∀ v, 0 ≤ (if v = u then (1 : ℝ) else 0) := fun v => by split_ifs <;> norm_num
    have hus : ∑ v, (if v = u then (1 : ℝ) else 0) = 1 := by simp
    exact (summable_gamma_dist_mul M π hπ _ hu0 hus M.reward).mul_left _

private theorem eta_eq_init_valueFn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π) :
    eta M π = ∑ s, M.init s * valueFn M π s := by
  unfold eta valueFn
  have hterm : ∀ t, M.gamma ^ t * ∑ s', stateDist M π M.init t s' * M.reward s' =
      ∑ s, M.init s * (M.gamma ^ t * ∑ s', stateDist M π (fun u => if u = s then 1 else 0) t s' * M.reward s') := by
    intro t
    conv_lhs => arg 2; arg 2; ext s'; rw [stateDist_linear M π M.init t s']
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s' _
    ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl; intro s _
    rw [tsum_mul_left]
  · intro s _
    have hs0 : ∀ u, 0 ≤ (if u = s then (1 : ℝ) else 0) := fun u => by split_ifs <;> norm_num
    have hss : ∑ u, (if u = s then (1 : ℝ) else 0) = 1 := by simp
    exact (summable_gamma_dist_mul M π hπ _ hs0 hss M.reward).mul_left _

private theorem meanAdv_self_zero {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π) (s : S) :
    meanAdv M π π s = 0 := by
  unfold meanAdv advFn qFn
  simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, (hπ s).2, one_mul]
  have h1 : ∑ a, π s a * (M.gamma * ∑ s', M.trans s a s' * valueFn M π s') =
      M.gamma * ∑ s', policyTrans M π s s' * valueFn M π s' := by
    simp only [policyTrans]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s' _
    apply Finset.sum_congr rfl; intro a _
    ring
  rw [h1, ← valueFn_bellman M π hπ s, sub_self]

private theorem meanAdv_eq_bellman_diff {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π π' : S → A → ℝ) (hπ' : IsPolicy π') (s : S) :
    meanAdv M π π' s =
      M.reward s + M.gamma * (∑ s', policyTrans M π' s s' * valueFn M π s') - valueFn M π s := by
  unfold meanAdv advFn qFn
  simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, (hπ' s).2, one_mul]
  congr 1; congr 1
  simp only [policyTrans]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s' _
  apply Finset.sum_congr rfl; intro a _
  ring

def claim_2 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (π π' : S → A → ℝ),
    IsPolicy π → IsPolicy π' →
    eta M π' = eta M π +
      ∑' t : ℕ, M.gamma ^ t * ∑ s, stateDist M π' M.init t s * meanAdv M π π' s

theorem prove_claim_2 : claim_2 := by
  intro S A _ _ _ M π π' hπ hπ'
  have hsum_r := summable_gamma_dist_mul M π' hπ' M.init M.init_nonneg M.init_sum M.reward
  have hsum_v := summable_gamma_dist_mul M π' hπ' M.init M.init_nonneg M.init_sum (valueFn M π)
  have hsum_v1 : Summable (fun t : ℕ => M.gamma ^ (t + 1) * ∑ s, stateDist M π' M.init (t + 1) s * valueFn M π s) :=
    (summable_nat_add_iff 1).mpr hsum_v
  have hterm : ∀ t, M.gamma ^ t * ∑ s, stateDist M π' M.init t s * meanAdv M π π' s =
      M.gamma ^ t * ∑ s, stateDist M π' M.init t s * M.reward s +
      (M.gamma ^ (t + 1) * ∑ s, stateDist M π' M.init (t + 1) s * valueFn M π s -
       M.gamma ^ t * ∑ s, stateDist M π' M.init t s * valueFn M π s) := by
    intro t
    simp_rw [meanAdv_eq_bellman_diff M π π' hπ', mul_sub, Finset.sum_sub_distrib,
      mul_add, Finset.sum_add_distrib]
    have hshift : ∑ s, stateDist M π' M.init t s * (M.gamma * ∑ s', policyTrans M π' s s' * valueFn M π s') =
        M.gamma * ∑ s', stateDist M π' M.init (t + 1) s' * valueFn M π s' := by
      simp only [stateDist]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s' _
      apply Finset.sum_congr rfl; intro s _
      ring
    rw [hshift, pow_succ']
    ring
  simp_rw [hterm]
  rw [Summable.tsum_add hsum_r (hsum_v1.sub hsum_v), Summable.tsum_sub hsum_v1 hsum_v]
  have htele : (∑' t : ℕ, M.gamma ^ (t + 1) * ∑ s, stateDist M π' M.init (t + 1) s * valueFn M π s) -
      (∑' t : ℕ, M.gamma ^ t * ∑ s, stateDist M π' M.init t s * valueFn M π s) =
      -(∑ s, M.init s * valueFn M π s) := by
    rw [hsum_v.tsum_eq_zero_add]
    simp [stateDist]
  rw [htele, ← eta_eq_init_valueFn M π hπ]
  unfold eta
  ring

def claim_3 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π π' : S → A → ℝ) (α : ℝ),
    IsPolicy π → IsPolicy π' → IsAlphaCoupled π π' α →
    ∀ s, |meanAdv M π π' s| ≤
      2 * α * Finset.univ.sup' Finset.univ_nonempty (fun p : S × A => |advFn M π p.1 p.2|)

theorem prove_claim_3 : claim_3 := by
  intro S A _ _ _ _ _ _ M π π' α hπ hπ' ⟨μ, hμ⟩ s
  set ε : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × A => |advFn M π p.1 p.2|)
  have hε : ∀ a, |advFn M π s a| ≤ ε := fun a =>
    Finset.le_sup' (f := fun p : S × A => |advFn M π p.1 p.2|) (Finset.mem_univ (s, a))
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε (Classical.arbitrary A))
  obtain ⟨hμ0, hmarg1, hmarg2, hdis⟩ := hμ s
  have hdiff : meanAdv M π π' s = ∑ p : A × A, μ s p * (advFn M π s p.2 - advFn M π s p.1) := by
    have h1 : meanAdv M π π' s = ∑ a', (∑ a, μ s (a, a')) * advFn M π s a' := by
      unfold meanAdv
      apply Finset.sum_congr rfl; intro a' _; rw [hmarg2 a']
    have h2 : (0 : ℝ) = ∑ a, (∑ a', μ s (a, a')) * advFn M π s a := by
      rw [← meanAdv_self_zero M π hπ s]; unfold meanAdv
      apply Finset.sum_congr rfl; intro a _; rw [hmarg1 a]
    have hsum1 : ∑ p : A × A, μ s p * advFn M π s p.2 = ∑ a', (∑ a, μ s (a, a')) * advFn M π s a' := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro a' _; rw [Finset.sum_mul]
    have hsum2 : ∑ p : A × A, μ s p * advFn M π s p.1 = ∑ a, (∑ a', μ s (a, a')) * advFn M π s a := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum1, hsum2, ← h1, ← h2, sub_zero]
  rw [hdiff]
  calc |∑ p : A × A, μ s p * (advFn M π s p.2 - advFn M π s p.1)|
      = |∑ p ∈ Finset.univ.filter (fun p : A × A => p.1 ≠ p.2),
          μ s p * (advFn M π s p.2 - advFn M π s p.1)| := by
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : A × A => p.1 ≠ p.2)]
        have hzero : ∑ p ∈ Finset.univ.filter (fun p : A × A => ¬ p.1 ≠ p.2),
            μ s p * (advFn M π s p.2 - advFn M π s p.1) = 0 := by
          apply Finset.sum_eq_zero; intro p hp
          simp only [Finset.mem_filter, not_not] at hp
          rw [hp.2, sub_self, mul_zero]
        rw [hzero, add_zero]
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : A × A => p.1 ≠ p.2),
          |μ s p * (advFn M π s p.2 - advFn M π s p.1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : A × A => p.1 ≠ p.2), μ s p * (2 * ε) := by
        apply Finset.sum_le_sum; intro p _
        rw [abs_mul, abs_of_nonneg (hμ0 p)]
        apply mul_le_mul_of_nonneg_left _ (hμ0 p)
        calc |advFn M π s p.2 - advFn M π s p.1|
            ≤ |advFn M π s p.2| + |advFn M π s p.1| := abs_sub _ _
          _ ≤ ε + ε := add_le_add (hε p.2) (hε p.1)
          _ = 2 * ε := by ring
    _ = (∑ p ∈ Finset.univ.filter (fun p : A × A => p.1 ≠ p.2), μ s p) * (2 * ε) := by
        rw [← Finset.sum_mul]
    _ ≤ α * (2 * ε) := mul_le_mul_of_nonneg_right hdis (by linarith)
    _ = 2 * α * ε := by ring

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S]
    [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π π' : S → A → ℝ),
    IsPolicy π → IsPolicy π' →
    let α : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s => tvDist (π s) (π' s))
    let ε : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × A => |advFn M π p.1 p.2|)
    eta M π' ≥ surrogateL M π π' - (4 * ε * M.gamma / (1 - M.gamma) ^ 2) * α ^ 2

private theorem visitation_eq_sum {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : S → A → ℝ) (hπ : IsPolicy π) (f : S → ℝ) :
    ∑' t : ℕ, M.gamma ^ t * ∑ s, stateDist M π M.init t s * f s =
      ∑ s, visitationFreq M π s * f s := by
  have h1 : ∀ t, M.gamma ^ t * ∑ s, stateDist M π M.init t s * f s =
      ∑ s, (M.gamma ^ t * stateDist M π M.init t s) * f s := by
    intro t; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
  simp_rw [h1]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl; intro s _
    rw [tsum_mul_right]; rfl
  · intro s _
    exact (summable_gamma_stateDist M π hπ M.init M.init_nonneg M.init_sum s).mul_right (f s)

private theorem stateDist_l1_diff {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π π' : S → A → ℝ) (hπ : IsPolicy π) (hπ' : IsPolicy π')
    (α : ℝ) (hα : ∀ s, tvDist (π s) (π' s) ≤ α) :
    ∀ t, ∑ s, |stateDist M π' M.init t s - stateDist M π M.init t s| ≤ 2 * (t : ℝ) * α
  | 0 => by simp [stateDist]
  | t + 1 => by
      have hstep : ∀ s', |stateDist M π' M.init (t + 1) s' - stateDist M π M.init (t + 1) s'| ≤
          (∑ s, |stateDist M π' M.init t s - stateDist M π M.init t s| * policyTrans M π' s s') +
          (∑ s, stateDist M π M.init t s * |policyTrans M π' s s' - policyTrans M π s s'|) := by
        intro s'
        simp only [stateDist]
        have hsplit : (∑ s, stateDist M π' M.init t s * policyTrans M π' s s') -
            (∑ s, stateDist M π M.init t s * policyTrans M π s s') =
            (∑ s, (stateDist M π' M.init t s - stateDist M π M.init t s) * policyTrans M π' s s') +
            (∑ s, stateDist M π M.init t s * (policyTrans M π' s s' - policyTrans M π s s')) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro s _; ring
        rw [hsplit]
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
          rw [abs_mul, abs_of_nonneg (policyTrans_nonneg M π' hπ' s s')]
        · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
          rw [abs_mul, abs_of_nonneg (stateDist_nonneg M π hπ M.init M.init_nonneg t s)]
      have htrans_l1 : ∀ s, ∑ s', |policyTrans M π' s s' - policyTrans M π s s'| ≤ 2 * α := by
        intro s
        calc ∑ s', |policyTrans M π' s s' - policyTrans M π s s'|
            = ∑ s', |∑ a, (π' s a - π s a) * M.trans s a s'| := by
              apply Finset.sum_congr rfl; intro s' _
              simp only [policyTrans, ← Finset.sum_sub_distrib, ← sub_mul]
          _ ≤ ∑ s', ∑ a, |(π' s a - π s a) * M.trans s a s'| :=
              Finset.sum_le_sum fun s' _ => Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a, ∑ s', |π' s a - π s a| * M.trans s a s' := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro s' _
              rw [abs_mul, abs_of_nonneg (M.trans_nonneg s a s')]
          _ = ∑ a, |π s a - π' s a| := by
              apply Finset.sum_congr rfl; intro a _
              rw [← Finset.mul_sum, M.trans_sum, mul_one, abs_sub_comm]
          _ = 2 * tvDist (π s) (π' s) := by unfold tvDist; ring
          _ ≤ 2 * α := by linarith [hα s]
      calc ∑ s', |stateDist M π' M.init (t + 1) s' - stateDist M π M.init (t + 1) s'|
          ≤ (∑ s', ∑ s, |stateDist M π' M.init t s - stateDist M π M.init t s| * policyTrans M π' s s') +
            (∑ s', ∑ s, stateDist M π M.init t s * |policyTrans M π' s s' - policyTrans M π s s'|) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun s' _ => hstep s'
        _ = (∑ s, |stateDist M π' M.init t s - stateDist M π M.init t s|) +
            (∑ s, stateDist M π M.init t s * ∑ s', |policyTrans M π' s s' - policyTrans M π s s'|) := by
            congr 1
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s _
              rw [← Finset.mul_sum, policyTrans_sum M π' hπ', mul_one]
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s _
              rw [← Finset.mul_sum]
        _ ≤ 2 * (t : ℝ) * α + (∑ s, stateDist M π M.init t s * (2 * α)) := by
            refine add_le_add (stateDist_l1_diff M π π' hπ hπ' α hα t) ?_
            exact Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (htrans_l1 s) (stateDist_nonneg M π hπ M.init M.init_nonneg t s)
        _ = 2 * ((t + 1 : ℕ) : ℝ) * α := by
            rw [← Finset.sum_mul, stateDist_sum M π hπ M.init M.init_sum t, one_mul]
            push_cast; ring

theorem prove_claim_1 : claim_1 := by
  intro S A _ _ _ _ _ M π π' hπ hπ'
  dsimp only
  set α : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s => tvDist (π s) (π' s))
  set ε : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × A => |advFn M π p.1 p.2|)
  have hα : ∀ s, tvDist (π s) (π' s) ≤ α := fun s =>
    Finset.le_sup' (f := fun u => tvDist (π u) (π' u)) (Finset.mem_univ s)
  have hα0 : 0 ≤ α := le_trans (by unfold tvDist; positivity) (hα (Classical.arbitrary S))
  have hε : ∀ s a, |advFn M π s a| ≤ ε := fun s a =>
    Finset.le_sup' (f := fun p : S × A => |advFn M π p.1 p.2|) (Finset.mem_univ (s, a))
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε (Classical.arbitrary S) (Classical.arbitrary A))
  have hmean : ∀ s, |meanAdv M π π' s| ≤ 2 * α * ε := by
    intro s
    have hdiff : meanAdv M π π' s = ∑ a, (π' s a - π s a) * advFn M π s a := by
      have h0 := meanAdv_self_zero M π hπ s
      unfold meanAdv at h0 ⊢
      simp_rw [sub_mul, Finset.sum_sub_distrib, h0, sub_zero]
    rw [hdiff]
    calc |∑ a, (π' s a - π s a) * advFn M π s a|
        ≤ ∑ a, |(π' s a - π s a) * advFn M π s a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |π s a - π' s a| * ε := by
          apply Finset.sum_le_sum; intro a _
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hε s a) (abs_nonneg _)
      _ = (2 * tvDist (π s) (π' s)) * ε := by rw [← Finset.sum_mul]; unfold tvDist; ring
      _ ≤ (2 * α) * ε := mul_le_mul_of_nonneg_right (by linarith [hα s]) hε0
      _ = 2 * α * ε := by ring
  have hdiff_eq : eta M π' - surrogateL M π π' =
      ∑' t : ℕ, M.gamma ^ t * ∑ s, (stateDist M π' M.init t s - stateDist M π M.init t s) * meanAdv M π π' s := by
    have h1 := prove_claim_2 S A M π π' hπ hπ'
    unfold surrogateL
    rw [← visitation_eq_sum M π hπ (meanAdv M π π')]
    have hs1 := summable_gamma_dist_mul M π' hπ' M.init M.init_nonneg M.init_sum (meanAdv M π π')
    have hs2 := summable_gamma_dist_mul M π hπ M.init M.init_nonneg M.init_sum (meanAdv M π π')
    have hsub := Summable.tsum_sub hs1 hs2
    have heq : (fun t : ℕ => M.gamma ^ t * ∑ s, stateDist M π' M.init t s * meanAdv M π π' s -
        M.gamma ^ t * ∑ s, stateDist M π M.init t s * meanAdv M π π' s) =
        (fun t : ℕ => M.gamma ^ t * ∑ s, (stateDist M π' M.init t s - stateDist M π M.init t s) * meanAdv M π π' s) := by
      ext t; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro s _; ring
    rw [heq] at hsub
    linarith
  have hterm_le : ∀ t : ℕ, -(4 * α ^ 2 * ε * ((t : ℝ) * M.gamma ^ t)) ≤
      M.gamma ^ t * ∑ s, (stateDist M π' M.init t s - stateDist M π M.init t s) * meanAdv M π π' s := by
    intro t
    have habs : |M.gamma ^ t * ∑ s, (stateDist M π' M.init t s - stateDist M π M.init t s) * meanAdv M π π' s| ≤
        4 * α ^ 2 * ε * ((t : ℝ) * M.gamma ^ t) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg M.gamma_pos.le t)]
      calc M.gamma ^ t * |∑ s, (stateDist M π' M.init t s - stateDist M π M.init t s) * meanAdv M π π' s|
          ≤ M.gamma ^ t * ∑ s, |(stateDist M π' M.init t s - stateDist M π M.init t s) * meanAdv M π π' s| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg M.gamma_pos.le t)
        _ ≤ M.gamma ^ t * ∑ s, |stateDist M π' M.init t s - stateDist M π M.init t s| * (2 * α * ε) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg M.gamma_pos.le t)
            apply Finset.sum_le_sum; intro s _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hmean s) (abs_nonneg _)
        _ ≤ M.gamma ^ t * ((2 * (t : ℝ) * α) * (2 * α * ε)) := by
            rw [← Finset.sum_mul]
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg M.gamma_pos.le t)
            exact mul_le_mul_of_nonneg_right (stateDist_l1_diff M π π' hπ hπ' α hα t) (by positivity)
        _ = 4 * α ^ 2 * ε * ((t : ℝ) * M.gamma ^ t) := by ring
    linarith [(abs_le.mp habs).1]
  have hhas_t : HasSum (fun t : ℕ => (t : ℝ) * M.gamma ^ t) (M.gamma / (1 - M.gamma) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_of_pos M.gamma_pos]; exact M.gamma_lt_one : ‖M.gamma‖ < 1)
  have hsum_t : Summable (fun t : ℕ => (t : ℝ) * M.gamma ^ t) := hhas_t.summable
  have htsum_t : ∑' t : ℕ, (t : ℝ) * M.gamma ^ t = M.gamma / (1 - M.gamma) ^ 2 := hhas_t.tsum_eq
  have hsum_lhs : Summable (fun t : ℕ => -(4 * α ^ 2 * ε * ((t : ℝ) * M.gamma ^ t))) :=
    (hsum_t.mul_left (4 * α ^ 2 * ε)).neg
  have hsum_rhs : Summable (fun t : ℕ => M.gamma ^ t *
      ∑ s, (stateDist M π' M.init t s - stateDist M π M.init t s) * meanAdv M π π' s) := by
    have hs1 := summable_gamma_dist_mul M π' hπ' M.init M.init_nonneg M.init_sum (meanAdv M π π')
    have hs2 := summable_gamma_dist_mul M π hπ M.init M.init_nonneg M.init_sum (meanAdv M π π')
    convert hs1.sub hs2 using 1
    ext t; rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro s _; ring
  have hle := Summable.tsum_le_tsum hterm_le hsum_lhs hsum_rhs
  rw [tsum_neg, tsum_mul_left, htsum_t] at hle
  have hrhs_eq : (4 * ε * M.gamma / (1 - M.gamma) ^ 2) * α ^ 2 =
      4 * α ^ 2 * ε * (M.gamma / (1 - M.gamma) ^ 2) := by ring
  linarith

def claim_4 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π π' : S → A → ℝ) (α : ℝ) (t : ℕ),
    IsPolicy π → IsPolicy π' → IsAlphaCoupled π π' α →
    let lhs := |(∑ s, stateDist M π' M.init t s * meanAdv M π π' s) -
      (∑ s, stateDist M π M.init t s * meanAdv M π π' s)|
    let mid := 2 * α * Finset.univ.sup' Finset.univ_nonempty (fun s => meanAdv M π π' s)
    let rhs := 4 * α * (1 - (1 - α) ^ t) *
      Finset.univ.sup' Finset.univ_nonempty (fun p : S × A => |advFn M π p.1 p.2|)
    lhs ≤ mid ∧ mid ≤ rhs

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  let M : FiniteMDP (Fin 2) (Fin 2) := {
    trans := fun _ a s' => if s' = a then 1 else 0
    trans_nonneg := fun _ _ _ => by split_ifs <;> norm_num
    trans_sum := fun _ a => by simp
    reward := fun s => if s = 0 then 1 else 0
    init := fun s => if s = 0 then 1 else 0
    init_nonneg := fun _ => by split_ifs <;> norm_num
    init_sum := by simp
    gamma := 1 / 2
    gamma_pos := by norm_num
    gamma_lt_one := by norm_num
  }
  let π : Fin 2 → Fin 2 → ℝ := fun _ a => if a = 0 then 1 else 0
  let π' : Fin 2 → Fin 2 → ℝ := fun _ a => if a = 1 then 1 else 0
  have hπ : IsPolicy π := fun _ => ⟨fun _ => by dsimp [π]; split_ifs <;> norm_num, by simp [π]⟩
  have hπ' : IsPolicy π' := fun _ => ⟨fun _ => by dsimp [π']; split_ifs <;> norm_num, by simp [π']⟩
  have hc : IsAlphaCoupled π π' 1 := by
    refine ⟨fun _ p => if p = (0, 1) then 1 else 0, fun _ => ?_⟩
    refine ⟨fun _ => by dsimp; split_ifs <;> norm_num, ?_, ?_, ?_⟩
    · intro a; fin_cases a <;> simp [π]
    · intro a'; fin_cases a' <;> simp [π']
    · have hfilt : Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 ≠ p.2) = {(0, 1), (1, 0)} := by
        decide
      rw [hfilt]
      simp
  have h4 := (h (Fin 2) (Fin 2) M π π' 1 1 hπ hπ' hc).1
  have hP0 : ∀ s s', policyTrans M π s s' = if s' = 0 then 1 else 0 := by
    intro s s'; fin_cases s <;> fin_cases s' <;> simp [policyTrans, M, π]
  have hV0 : valueFn M π 0 = 2 := by
    have hb := valueFn_bellman M π hπ 0
    simp only [hP0, Fin.sum_univ_two, Fin.isValue, M] at hb
    norm_num at hb
    linarith
  have hV1 : valueFn M π 1 = 1 := by
    have hb := valueFn_bellman M π hπ 1
    simp only [hP0, Fin.sum_univ_two, Fin.isValue, M] at hb
    norm_num at hb
    linarith
  have hm0 : meanAdv M π π' 0 = -(1 / 2 : ℝ) := by
    simp only [meanAdv, advFn, qFn, Fin.sum_univ_two, Fin.isValue, π', M, hV0, hV1]
    norm_num
  have hm1 : meanAdv M π π' 1 = -(1 / 2 : ℝ) := by
    simp only [meanAdv, advFn, qFn, Fin.sum_univ_two, Fin.isValue, π', M, hV0, hV1]
    norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun s : Fin 2 => meanAdv M π π' s) = -(1 / 2 : ℝ) := by
    apply le_antisymm
    · apply (Finset.sup'_le_iff _ _).mpr
      intro s _; fin_cases s <;> simp [hm0, hm1]
    · have := Finset.le_sup' (f := fun s : Fin 2 => meanAdv M π π' s) (Finset.mem_univ (0 : Fin 2))
      linarith [hm0]
  rw [hsup] at h4
  have habs : 0 ≤ |(∑ s, stateDist M π' M.init 1 s * meanAdv M π π' s) -
      (∑ s, stateDist M π M.init 1 s * meanAdv M π π' s)| := abs_nonneg _
  linarith

end Audit.A7657
