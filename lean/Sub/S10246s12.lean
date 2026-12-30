import Mathlib
import Audit.A10246
import Audit.A10246s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10246s12

open Audit.A10246 Audit.A10246s12 Finset

variable {S A : Type} [Fintype S] [Fintype A]

private theorem law_le_one {X : Type} [Fintype X] (d : Law X) (x : X) :
    d.w x ≤ 1 := by
  rw [← d.mass]
  exact single_le_sum (fun i _ => d.nn i) (mem_univ x)

private def envOf (D : Env S A) (g : ℝ) (hg : 0 ≤ g) (hd : g < 1) : Env S A :=
  ⟨g,hg,hd,D.mu,D.tr⟩

private def weights (p : Act S A) := fun s => (p s).w
private def probTr (M : Env S A) := fun s a => (M.tr s a).w

private theorem state_move (D : Env S A) (g : ℝ) (hg : 0 ≤ g) (hd : g < 1)
    (u : Act S A) (n : ℕ) (t : S) :
    stateDist (probTr D) D.mu.w (weights u) (n+1) t =
      move (envOf D g hg hd) u (stateDist (probTr D) D.mu.w (weights u) n) t := by
  rw [stateDist]
  unfold move
  refine sum_congr rfl fun s _ => ?_
  rw [mul_comm]
  congr 1
  exact sum_congr rfl fun a _ => mul_comm _ _

private theorem visit_law (D : Env S A) (u : Act S A) (n : ℕ) :
    (∀ s, 0 ≤ stateDist (probTr D) D.mu.w (weights u) n s) ∧ ∑ s, stateDist (probTr D) D.mu.w (weights u) n s = 1 := by
  induction n with
  | zero => simpa only [stateDist] using And.intro D.mu.nn D.mu.mass
  | succ n ih =>
    simp only [state_move D 0 le_rfl zero_lt_one u n, move]
    constructor
    · intro t
      exact sum_nonneg fun s _ => mul_nonneg (ih.1 s) ((ker _ _ s).nn t)
    · rw [sum_comm]
      simp_rw [← mul_sum, Law.mass, mul_one]
      exact ih.2

private theorem summ_visit (D : Env S A) (u : Act S A) (g : ℝ)
    (hg : 0 ≤ g) (hd : g < 1) (s : S) :
    Summable (fun n : ℕ => g^n * stateDist (probTr D) D.mu.w (weights u) n s) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hg n)
    ((visit_law D u n).1 s)) (fun n => ?_) (summable_geometric_of_lt_one hg hd)
  have hi := visit_law D u n
  exact mul_le_of_le_one_right (pow_nonneg hg n)
    (law_le_one (X:=S) ⟨_,hi.1,hi.2⟩ s)

private theorem discounted_mass (D : Env S A) (u : Act S A) (g : ℝ)
    (hg : 0 ≤ g) (hd : g < 1) :
    ∑ s, discountedStateDist (probTr D) D.mu.w g (weights u) s = 1 := by
  unfold discountedStateDist
  rw [← mul_sum, ← Summable.tsum_finsetSum (f := fun s n => g^n * stateDist (probTr D) D.mu.w (weights u) n s)
      (fun i _ => summ_visit D u g hg hd i)]
  simp only [← mul_sum,(visit_law D u _).2,mul_one]
  rw [tsum_geometric_of_lt_one hg hd, mul_inv_cancel₀ (sub_pos.mpr hd).ne']

private theorem discounted_move (D : Env S A) (u : Act S A) (g : ℝ)
    (hg : 0 ≤ g) (hd : g < 1) (t : S) :
    discountedStateDist (probTr D) D.mu.w g (weights u) t = (1-g) * D.mu.w t +
      g * move (envOf D g hg hd) u (discountedStateDist (probTr D) D.mu.w g (weights u)) t := by
  let K := ker (envOf D g hg hd) u
  let f : S → ℕ → ℝ := fun s n => g^n * stateDist (probTr D) D.mu.w (weights u) n s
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
    (1-g) * D.mu.w t + g * ∑ s, ((1-g) * ∑' n, f s n) * (K s).w t
  rw [(fs t).tsum_eq_zero_add, tail]
  have h0 : f t 0 = D.mu.w t := by simp only [f, pow_zero, one_mul, stateDist]
  rw [h0]
  simp_rw [mul_assoc (1-g), ← mul_sum]
  ring

private noncomputable def process (D : Env S A) (g : ℝ) (hg : 0 ≤ g) (hd : g < 1)
    (u : Act S A) : Proc (envOf D g hg hd) where
  pol := u
  d := ⟨discountedStateDist (probTr D) D.mu.w g (weights u), fun s => mul_nonneg (sub_nonneg.mpr hd.le)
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

open scoped ENNReal
variable {M : Env S A}

private def chain (d : S → ℝ) (u v : S → A → ℝ) : Prop :=
  expectedVal d (fun s => ENNReal.ofReal (tvDiv (v s) (u s))) ≤
    expectedVal d (fun s => ennrealSqrt (ENNReal.ofReal (1/2) * klDiv (v s) (u s))) ∧
  expectedVal d (fun s => ennrealSqrt (ENNReal.ofReal (1/2) * klDiv (v s) (u s))) ≤
    ennrealSqrt (ENNReal.ofReal (1/2) * expectedVal d (fun s => klDiv (v s) (u s)))

private theorem log_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y = 0 → x = 0) :
    x - y ≤ x * Real.log (x / y) := by
  by_cases h : x = 0
  · subst x; simpa using hy
  have xp := lt_of_le_of_ne hx (Ne.symm h)
  have yp := lt_of_le_of_ne hy (Ne.symm (mt hxy h))
  have a := Real.log_le_sub_one_of_pos (div_pos yp xp)
  rw [← inv_div, Real.log_inv] at a
  have b := mul_le_mul_of_nonneg_left a hx
  rw [mul_sub, inv_div, mul_div_cancel₀ _ h] at b
  linarith

private theorem covered_kl (P Q : Proc M) (hc : covered P Q)
    (s : S) (hs : 0 < P.d.w s) :
    0 ≤ kl P Q s ∧ klDiv (weights Q.pol s) (weights P.pol s) = ENNReal.ofReal (kl P Q s) := by
  constructor
  · have a := sum_le_sum (s:=univ) fun i _ => log_bound _ _ ((Q.pol s).nn i)
      ((P.pol s).nn i) (hc s hs i)
    rw [sum_sub_distrib,Law.mass,Law.mass,sub_self] at a
    exact a
  · have hw : ∀ i, (Q.pol s).w i ≠ 0 → (P.pol s).w i ≠ 0 := fun i => mt (hc s hs i)
    unfold klDiv weights
    rw [ite_eq_left hw]
    apply congrArg ENNReal.ofReal
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : (Q.pol s).w i = 0 <;> simp [hi]

private theorem mean_real (d : Law S) (f : S → ℝ) (g : S → ℝ≥0∞)
    (h : ∀ s, 0 < d.w s → 0 ≤ f s ∧ g s = ENNReal.ofReal (f s)) :
    0 ≤ avg d f ∧ expectedVal d.w g = ENNReal.ofReal (avg d f) := by
  have hn (s : S) (_ : s ∈ univ) : 0 ≤ d.w s * f s := by
    rcases lt_or_eq_of_le (d.nn s) with hp|hp
    · exact mul_nonneg hp.le (h s hp).1
    · rw [← hp,zero_mul]
  refine ⟨sum_nonneg hn,?_⟩
  unfold avg expectedVal
  rw [ENNReal.ofReal_sum_of_nonneg hn]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (d.nn i)]
  rcases lt_or_eq_of_le (d.nn i) with hp|hp
  · rw [(h i hp).2]
  · simp [← hp]

private theorem sqrt_half (x : ℝ) (hx : 0 ≤ x) :
    ennrealSqrt (ENNReal.ofReal (1/2) * ENNReal.ofReal x) =
      ENNReal.ofReal (Real.sqrt (x/2)) := by
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2), show (1:ℝ)/2*x=x/2 by ring]
  simp [ennrealSqrt,ENNReal.toReal_ofReal (div_nonneg hx (by norm_num : (0:ℝ) ≤ 2))]

private theorem top_mean (d : Law S) (g : S → ℝ≥0∞) (i : S)
    (hi : 0 < d.w i) (hg : g i = ⊤) : expectedVal d.w g = ⊤ := by
  have h := single_le_sum (s:=univ) (f:=fun j => ENNReal.ofReal (d.w j) * g j)
    (fun j _ => bot_le) (mem_univ i)
  rw [hg, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hi).ne'] at h
  exact top_unique h

private theorem translate (P Q : Proc M) :
    ((drift P Q : WithTop ℝ) ≤ extMean P Q (mid P Q) ∧
      extMean P Q (mid P Q) ≤ extMean P Q (rad P Q)) ↔
    chain P.d.w (weights P.pol) (weights Q.pol) := by
  by_cases hc : covered P Q
  · have relEq := mean_real P.d (kl P Q)
      (fun s => klDiv (weights Q.pol s) (weights P.pol s)) (covered_kl P Q hc)
    have midEq := mean_real P.d (fun s => Real.sqrt (kl P Q s / 2))
      (fun s => ennrealSqrt (ENNReal.ofReal (1/2) * klDiv (weights Q.pol s) (weights P.pol s)))
      (fun s hs => by
        have hi := covered_kl P Q hc s hs
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        rw [hi.2,sqrt_half _ hi.1])
    have tvEq := mean_real P.d (tv P Q)
      (fun s => ENNReal.ofReal (tvDiv (weights Q.pol s) (weights P.pol s)))
      (fun s _ => by
        constructor
        · unfold tv ell
          exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
        · unfold tv tvDiv ell weights
          simp only [Pi.sub_apply]
          congr 1
          ring)
    unfold chain drift mid rad rel extMean
    rw [ite_eq_left hc,ite_eq_left hc,tvEq.2,midEq.2,relEq.2,sqrt_half _ relEq.1,
      ENNReal.ofReal_le_ofReal_iff midEq.1, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _),
      WithTop.coe_le_coe,WithTop.coe_le_coe]
  · have hbad := hc
    unfold covered at hbad
    push Not at hbad
    obtain ⟨s,hs,a,ha,hq⟩ := hbad
    have htop : klDiv (weights Q.pol s) (weights P.pol s) = ⊤ := by
      have hn : ¬ (∀ i, (Q.pol s).w i ≠ 0 → (P.pol s).w i ≠ 0) := fun he => he a hq ha
      unfold klDiv weights
      rw [ite_eq_right hn]
    have hmul : ennrealSqrt (ENNReal.ofReal (1/2) * ⊤) = ⊤ := by
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/2)).ne']
      simp [ennrealSqrt]
    have hr := top_mean P.d (fun i => klDiv (weights Q.pol i) (weights P.pol i)) s hs htop
    have hm := top_mean P.d
      (fun i => ennrealSqrt (ENNReal.ofReal (1/2) * klDiv (weights Q.pol i) (weights P.pol i)))
      s hs (by rw [htop,hmul])
    unfold chain extMean
    rw [hm,hr,hmul,ite_eq_right hc,ite_eq_right hc]
    simp

private theorem law_prob {X : Type} [Fintype X] (p : Law X) : isProbDist p.w :=
  ⟨fun i => ⟨p.nn i, law_le_one p i⟩,p.mass⟩

private def prob_law {X : Type} [Fintype X] (p : X → ℝ) (h : isProbDist p) : Law X :=
  ⟨p, fun i => (h.1 i).1, h.2⟩

theorem solution : Audit.A10246.claim_12 ↔ Audit.A10246s12.claim_1 := by
  constructor
  · intro h S A _ _ K μ g u v hk hμ hg hd hu hv
    let D : Env S A := ⟨g,hg,hd,prob_law μ hμ,fun s a => prob_law (K s a) (hk s a)⟩
    let P := process D g hg hd (fun s => prob_law (u s) (hu s))
    let Q := process D g hg hd (fun s => prob_law (v s) (hv s))
    exact (translate P Q).mp (h S A _ P Q)
  · intro h S A _ _ M P Q
    apply (translate P Q).mpr
    have hp : discountedStateDist (probTr M) M.mu.w M.g (weights P.pol) = P.d.w :=
      unique_visit (M:=M) (process M M.g M.pos M.disc P.pol) P rfl
    rw [← hp]
    exact h S A (probTr M) M.mu.w M.g (weights P.pol) (weights Q.pol)
      (fun s a => law_prob (M.tr s a)) (law_prob M.mu) M.pos M.disc
      (fun s => law_prob (P.pol s)) (fun s => law_prob (Q.pol s))

end Sub.S10246s12
