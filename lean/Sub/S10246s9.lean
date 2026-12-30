import Mathlib
import Audit.A10246
import Audit.A10246s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10246s9

open Audit.A10246 Audit.A10246s9 Finset

variable {S A : Type} [Fintype S] [Fintype A]

private theorem law_le_one {X : Type} [Fintype X] (d : Law X) (x : X) :
    d.w x ≤ 1 := by
  rw [← d.mass]
  exact single_le_sum (fun i _ => d.nn i) (mem_univ x)

private def envOf (D : MDP S A) (g : ℝ) (hg : 0 ≤ g) (hd : g < 1) : Env S A :=
  ⟨g, hg, hd, ⟨D.mu, D.mu_nonneg, D.mu_sum_eq_one⟩,
    fun s a => ⟨fun t => D.P (s,a,t), D.P_nonneg s a, D.P_sum_eq_one s a⟩⟩

private def polOf (u : Policy S A) : Act S A :=
  fun s => ⟨u.prob s, u.nonneg s, u.sum_eq_one s⟩

private def asMDP (M : Env S A) : MDP S A :=
  ⟨fun _ => 0, fun x => (M.tr x.1 x.2.1).w x.2.2,
   fun s a => (M.tr s a).nn, fun s a => law_le_one (M.tr s a),
   fun s a => (M.tr s a).mass, M.mu.w, M.mu.nn, law_le_one M.mu, M.mu.mass⟩

private def asPolicy (p : Act S A) : Policy S A :=
  ⟨fun s => (p s).w, fun s => (p s).nn, fun s => law_le_one (p s), fun s => (p s).mass⟩

private theorem state_move (D : MDP S A) (g : ℝ) (hg : 0 ≤ g) (hd : g < 1)
    (u : Policy S A) (n : ℕ) (t : S) :
    stateVisitProb D u (n+1) t =
      move (envOf D g hg hd) (polOf u) (stateVisitProb D u n) t := by
  rw [stateVisitProb]
  unfold move
  refine sum_congr rfl fun s _ => ?_
  rw [mul_comm]
  congr 1
  exact sum_congr rfl fun a _ => mul_comm _ _

private theorem visit_law (D : MDP S A) (u : Policy S A) (n : ℕ) :
    (∀ s, 0 ≤ stateVisitProb D u n s) ∧ ∑ s, stateVisitProb D u n s = 1 := by
  induction n with
  | zero => simpa only [stateVisitProb] using And.intro D.mu_nonneg D.mu_sum_eq_one
  | succ n ih =>
    simp only [state_move D 0 le_rfl zero_lt_one u n, move]
    constructor
    · intro t
      exact sum_nonneg fun s _ => mul_nonneg (ih.1 s) ((ker _ _ s).nn t)
    · rw [sum_comm]
      simp_rw [← mul_sum, Law.mass, mul_one]
      exact ih.2

private theorem summ_visit (D : MDP S A) (u : Policy S A) (g : ℝ)
    (hg : 0 ≤ g) (hd : g < 1) (s : S) :
    Summable (fun n : ℕ => g^n * stateVisitProb D u n s) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hg n)
    ((visit_law D u n).1 s)) (fun n => ?_) (summable_geometric_of_lt_one hg hd)
  have hi := visit_law D u n
  exact mul_le_of_le_one_right (pow_nonneg hg n)
    (law_le_one (X:=S) ⟨_,hi.1,hi.2⟩ s)

private theorem discounted_mass (D : MDP S A) (u : Policy S A) (g : ℝ)
    (hg : 0 ≤ g) (hd : g < 1) :
    ∑ s, discountedStateDist D g u s = 1 := by
  unfold discountedStateDist
  rw [← mul_sum, ← Summable.tsum_finsetSum (f := fun s n => g^n * stateVisitProb D u n s)
      (fun i _ => summ_visit D u g hg hd i)]
  simp only [← mul_sum,(visit_law D u _).2,mul_one]
  rw [tsum_geometric_of_lt_one hg hd, mul_inv_cancel₀ (sub_pos.mpr hd).ne']

private theorem discounted_move (D : MDP S A) (u : Policy S A) (g : ℝ)
    (hg : 0 ≤ g) (hd : g < 1) (t : S) :
    discountedStateDist D g u t = (1-g) * D.mu t +
      g * move (envOf D g hg hd) (polOf u) (discountedStateDist D g u) t := by
  let K := ker (envOf D g hg hd) (polOf u)
  let f : S → ℕ → ℝ := fun s n => g^n * stateVisitProb D u n s
  have fs (s : S) : Summable (f s) := summ_visit D u g hg hd s
  have tail : (∑' n, f t (n+1)) = g * ∑ s, (∑' n, f s n) * (K s).w t := by
    calc
      _ = ∑' n, g * ∑ s, f s n * (K s).w t := by
        apply tsum_congr
        intro n
        dsimp only [f]
        rw [state_move D g hg hd, pow_succ]
        unfold move
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun s _ => by dsimp [K]; ring
      _ = _ := by
        rw [tsum_mul_left, Summable.tsum_finsetSum
          (f := fun s n => f s n * (K s).w t)
          (fun s _ => (fs s).mul_right ((K s).w t))]
        simp_rw [tsum_mul_right]
  change (1-g) * (∑' n, f t n) =
    (1-g) * D.mu t + g * ∑ s, ((1-g) * ∑' n, f s n) * (K s).w t
  rw [(fs t).tsum_eq_zero_add, tail]
  have h0 : f t 0 = D.mu t := by simp only [f, pow_zero, one_mul, stateVisitProb]
  rw [h0]
  simp_rw [mul_assoc (1-g), ← mul_sum]
  ring

private noncomputable def process (D : MDP S A) (g : ℝ) (hg : 0 ≤ g) (hd : g < 1)
    (u : Policy S A) : Proc (envOf D g hg hd) where
  pol := polOf u
  d := ⟨discountedStateDist D g u, fun s => mul_nonneg (sub_nonneg.mpr hd.le)
    (tsum_nonneg fun n => mul_nonneg (pow_nonneg hg n) ((visit_law D u n).1 s)),
      discounted_mass D u g hg hd⟩
  flow := discounted_move D u g hg hd

private theorem unique_visit {M : Env S A} (P Q : Proc M) (h : P.pol = Q.pol) :
    P.d.w = Q.d.w := by
  let L := ∑ s, |P.d.w s - Q.d.w s|
  have ineq : L ≤ M.g * L := by
    calc
      _ ≤ ∑ t, M.g * ∑ s, |P.d.w s - Q.d.w s| * (ker M Q.pol s).w t := by
        refine sum_le_sum fun t _ => ?_
        rw [P.flow t, Q.flow t, h, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg M.pos]
        apply mul_le_mul_of_nonneg_left _ M.pos
        unfold move
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun s _ => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg ((ker M Q.pol s).nn t)]
      _ = _ := by
        rw [← mul_sum, sum_comm]
        simp_rw [← mul_sum,Law.mass,mul_one]
        rfl
  have hzero : L = 0 := by
    have hn : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
    exact le_antisymm (le_of_not_gt fun hpos =>
      (not_lt_of_ge ineq) (mul_lt_of_lt_one_left hpos M.disc)) hn
  exact funext fun i => sub_eq_zero.mp (abs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun s _ => abs_nonneg (P.d.w s - Q.d.w s)).mp hzero i (mem_univ i)))

private theorem tv_avg {M : Env S A} (P Q : Proc M) :
    drift P Q = ∑ s, P.d.w s * policyTV (asPolicy Q.pol) (asPolicy P.pol) s := by
  refine sum_congr rfl fun s _ => congrArg (P.d.w s * ·) ?_
  simp only [tv,ell,Pi.sub_apply,policyTV,asPolicy]
  ring

theorem solution : Audit.A10246.claim_9 ↔ Audit.A10246s9.claim_1 := by
  constructor
  · intro h S A _ _ D g hg hd u v
    let P := process D g hg hd u
    let Q := process D g hg hd v
    have a := h S A (envOf D g hg hd) P Q
    rw [tv_avg] at a
    exact a
  · intro h S A _ _ M P Q
    have hp : discountedStateDist (asMDP M) M.g (asPolicy P.pol) = P.d.w :=
      unique_visit (M:=M) (process (asMDP M) M.g M.pos M.disc (asPolicy P.pol)) P rfl
    have hq : discountedStateDist (asMDP M) M.g (asPolicy Q.pol) = Q.d.w :=
      unique_visit (M:=M) (process (asMDP M) M.g M.pos M.disc (asPolicy Q.pol)) Q rfl
    have a := h S A (asMDP M) M.g M.pos M.disc (asPolicy P.pol) (asPolicy Q.pol)
    rw [hp, hq] at a
    rw [tv_avg]
    exact a

end Sub.S10246s9
