import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8896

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

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) (π π' : S → A → ℝ) (α : ℝ) (t : ℕ) (a : A),
    IsPolicy π → IsPolicy π' → IsAlphaCoupled π π' α →
    let lhs := |(∑ s, stateDist M π' M.init t s * meanAdv M π π' s) -
      (∑ s, stateDist M π M.init t s * meanAdv M π π' s)|
    let mid := 2 * α * Finset.univ.sup' Finset.univ_nonempty (fun s => meanAdv M π π' s)
    let rhs := 4 * α * (1 - (1 - α) ^ t) *
      Finset.univ.sup' Finset.univ_nonempty (fun s => |advFn M π s a|)
    lhs ≤ mid ∧ mid ≤ rhs

theorem refute_claim_1 : ¬ claim_1 := by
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
  have h4 := (h (Fin 2) (Fin 2) M π π' 1 1 0 hπ hπ' hc).1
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

end Audit.A8896
