import Mathlib
import Audit.A2710
import Audit.A2710s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s24

open Audit.A2710 Audit.A2710s24

variable {n : ℕ}

theorem norm24 (hn : 2 ≤ n) (x : UotVec n) : vecInfNorm x = ‖x‖ := by
  let i : Fin n := ⟨0, by omega⟩
  have hb : ∀ j : Fin n, |x j| ≤ ‖x‖ := by
    intro j
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x j
  let S := {r : ℝ | ∃ j, r = |x j|}
  have hu : ∀ r ∈ S, r ≤ ‖x‖ := by
    rintro _ ⟨j, rfl⟩
    exact hb j
  have hbd : BddAbove S := ⟨‖x‖, hu⟩
  have hl (j : Fin n) : |x j| ≤ sSup S :=
    le_csSup hbd (show |x j| ∈ S from ⟨j, rfl⟩)
  refine le_antisymm (csSup_le (show S.Nonempty from ⟨|x i|, i, rfl⟩) hu) ?_
  apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hl i))).mpr
  intro j
  rw [Real.norm_eq_abs]
  exact hl j

theorem mass24 (hn : 2 ≤ n) (a : UotVec n) (ha : ∀ i, 0 < a i) : 0 < ∑ i, a i := by
  let i : Fin n := ⟨0, by omega⟩
  exact (ha i).trans_le (Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i))

theorem vUpdate24 (p : Uot n) (u v : UotVec n) :
    p.flip.up v u = updateV p.e p.t p.b p.c u v := by
  have hc (j : Fin n) : p.flip.marg v u j = colSum p.e p.c u v j := by
    unfold Uot.marg colSum
    apply Finset.sum_congr rfl
    intro i _
    dsimp [Uot.B, Uot.flip, transportEntry]
    rw [add_comm (v j) (u i)]
  funext j
  unfold Uot.up updateV
  rw [hc]
  rfl

theorem state24 (p : Uot n) (k : ℕ) :
    p.iter k = sinkhornState p.e p.t p.a p.b p.c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Uot.iter, ih, Uot.nextPair, vUpdate24]
    rfl

def bounds24 (p : Uot n) (u v : UotVec n) (k : ℕ) : Prop :=
  (0 < ‖p.u (k+1)-u‖ → (p.t+p.e)/p.t ≤ ‖p.v k-v‖/‖p.u (k+1)-u‖) ∧
  (0 < k → 0 < ‖p.v k-v‖ → (p.t+p.e)/p.t ≤ ‖p.u (k-1)-u‖/‖p.v k-v‖)

theorem bridge24 (p : Uot n) (u v : UotVec n) (k : ℕ) :
    bounds24 p u v k ↔
    (0 < vecInfNorm (fun i => sinkhornU p.e p.t p.a p.b p.c (k+1) i - u i) →
      (p.t+p.e)/p.t ≤ vecInfNorm (fun i => sinkhornV p.e p.t p.a p.b p.c k i - v i) /
        vecInfNorm (fun i => sinkhornU p.e p.t p.a p.b p.c (k+1) i - u i)) ∧
    (0 < k → 0 < vecInfNorm (fun i => sinkhornV p.e p.t p.a p.b p.c k i - v i) →
      (p.t+p.e)/p.t ≤ vecInfNorm (fun i => sinkhornU p.e p.t p.a p.b p.c (k-1) i - u i) /
        vecInfNorm (fun i => sinkhornV p.e p.t p.a p.b p.c k i - v i)) := by
  simp only [bounds24, norm24 p.hn, Uot.u, Uot.v, sinkhornU, sinkhornV, state24]
  rfl

noncomputable def K24 (p : Uot n) (v : UotVec n) (i : Fin n) :=
  ∑ j, Real.exp ((v j - p.c i j) / p.e)

theorem kPos24 (p : Uot n) (v : UotVec n) (i : Fin n) : 0 < K24 p v i :=
  (Real.exp_pos ((v i - p.c i i) / p.e)).trans_le
    (Finset.single_le_sum (fun j _ => (Real.exp_pos ((v j - p.c i j) / p.e)).le)
      (Finset.mem_univ i))

theorem fac24 (p : Uot n) (u v : UotVec n) (i : Fin n) :
    p.marg u v i = Real.exp (u i / p.e) * K24 p v i := by
  unfold Uot.marg K24 Uot.B
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Real.exp_add]
  congr 1
  ring

theorem up24 (p : Uot n) (u v : UotVec n) (i : Fin n) :
    p.up u v i = (Real.log (p.a i) - Real.log (K24 p v i)) * (p.e*p.t/(p.e+p.t)) := by
  unfold Uot.up
  rw [fac24, Real.log_mul (Real.exp_ne_zero _) (kPos24 p v i).ne', Real.log_exp]
  ring

theorem log24 (p : Uot n) (v w : UotVec n) (i : Fin n) :
    Real.log (K24 p v i) - Real.log (K24 p w i) ≤ ‖v-w‖ / p.e := by
  have hl : K24 p v i ≤ Real.exp (‖v-w‖ / p.e) * K24 p w i := by
    unfold K24
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Real.exp_add, ← add_div]
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ p.he.le
    have h := norm_le_pi_norm (v-w) j
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    linarith only [(le_abs_self _).trans h]
  have h := Real.log_le_log (kPos24 p v i) hl
  rw [Real.log_mul (Real.exp_ne_zero _) (kPos24 p w i).ne', Real.log_exp] at h
  linarith

theorem lip24 (p : Uot n) (x y u v : UotVec n) :
    (p.t+p.e)/p.t * ‖p.up x y - p.up u v‖ ≤ ‖y-v‖ := by
  have ht := p.ht
  have he := p.he
  have hd : ‖p.up x y - p.up u v‖ ≤ ‖y-v‖ / p.e * (p.e*p.t/(p.e+p.t)) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, up24, up24, ← sub_mul, abs_mul,
      abs_of_pos (show 0 < p.e*p.t/(p.e+p.t) by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h1 := log24 p y v i
    have h2 := log24 p v y i
    rw [norm_sub_rev v y] at h2
    rw [abs_le]
    constructor <;> linarith only [h1, h2]
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (p.t+p.e)/p.t)).trans_eq ?_
  field_simp
  <;> ring

theorem flip24 (p : Uot n) (u v : UotVec n) : p.flip.h v u = p.h u v := by
  have hs : (∑ j, p.flip.marg v u j) = ∑ i, p.marg u v i := by
    unfold Uot.marg
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [Uot.B, Uot.flip]
    rw [add_comm (v j) (u i)]
  unfold Uot.h
  rw [hs]
  dsimp [Uot.flip]
  ring

def stat24 (p : Uot n) (v x : UotVec n) :=
  ∀ i, Real.exp (x i / p.e) * K24 p v i = Real.exp (-x i / p.t) * p.a i

theorem upStat24 (p : Uot n) (u v : UotVec n) : stat24 p v (p.up u v) := by
  intro i
  have h1 := mul_pos (Real.exp_pos (p.up u v i / p.e)) (kPos24 p v i)
  have h2 := mul_pos (Real.exp_pos (-p.up u v i / p.t)) (p.ha i)
  refine (Real.exp_log h1).symm.trans ((congrArg Real.exp ?_).trans (Real.exp_log h2))
  rw [Real.log_mul (Real.exp_ne_zero _) (kPos24 p v i).ne',
    Real.log_mul (Real.exp_ne_zero _) (p.ha i).ne', Real.log_exp, Real.log_exp]
  have ht := p.ht
  have he := p.he
  have h := up24 p u v i
  field_simp at h ⊢
  linarith only [h]

theorem tangent24 {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (z w : ℝ) (hne : w ≠ z) :
    q * (Real.exp (z / q) * c) + (w - z) * (Real.exp (z / q) * c) <
      q * (Real.exp (w / q) * c) := by
  have hn : (w - z) / q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hq.ne'
  have hr := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hn) hq
  rw [add_mul, div_mul_cancel₀ _ hq.ne', one_mul] at hr
  have hex : Real.exp (w / q) = Real.exp ((w - z) / q) * Real.exp (z / q) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (w - z + q) * (Real.exp (z / q) * c) := by ring
    _ < (Real.exp ((w - z) / q) * q) * (Real.exp (z / q) * c) :=
      mul_lt_mul_of_pos_right hr (mul_pos (Real.exp_pos _) hc)
    _ = _ := by rw [hex]; ring

noncomputable def energy24 (p : Uot n) (v x : UotVec n) (i : Fin n) :=
  p.e * (Real.exp (x i / p.e) * K24 p v i) +
  p.t * (Real.exp (-x i / p.t) * p.a i)

theorem energySum24 (p : Uot n) (v x : UotVec n) :
    p.h x v = (∑ i, energy24 p v x i) + p.t * ∑ j, Real.exp (-v j / p.t) * p.b j := by
  unfold Uot.h energy24
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [fac24]

theorem strict24 (p : Uot n) (v y : UotVec n) (hy : stat24 p v y)
    (x : UotVec n) (i : Fin n) (hne : x i ≠ y i) :
    energy24 p v y i < energy24 p v x i := by
  have h₁ := tangent24 p.he (kPos24 p v i) (y i) (x i) hne
  have h₂ := tangent24 p.ht (p.ha i) (-y i) (-x i) (by
    intro he
    apply hne
    linarith only [he])
  unfold energy24
  rw [hy i] at h₁ ⊢
  linarith only [h₁, h₂]

theorem fixed24 (p : Uot n) (u v : UotVec n) (ho : p.opt u v) : p.up u v = u := by
  let y := p.up u v
  have hy : stat24 p v y := upStat24 p u v
  symm
  funext i
  by_contra hne
  have lt : (∑ j, energy24 p v y j) < ∑ j, energy24 p v u j := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : u j = y j
      · unfold energy24
        rw [hj]
      · exact (strict24 p v y hy u j hj).le
    · exact ⟨i, Finset.mem_univ i, strict24 p v y hy u i hne⟩
  have h := ho y v
  rw [energySum24, energySum24] at h
  linarith only [lt, h]

theorem solution : Audit.A2710.claim_24 ↔ Audit.A2710s24.claim_1 := by
  constructor
  · intro H m hm A B C u v ha hb hr ho k _ hk
    let p : Uot m := ⟨A, B, C, tau0, eta0, hm, ha, hb, hr.2.2.2.2, hr.2.2.2.1, hr.2.2.1⟩
    exact (bridge24 p u v k).mp (H m p u v ho k (Nat.even_iff.mp hk))
  · intro H m p u v ho k hk
    by_cases h : p.e = eta0 ∧ p.t = tau0 ∧ k ≤ 100
    · obtain ⟨he, ht, hl⟩ := h
      apply (bridge24 p u v k).mpr
      have hr : Regularity p.e p.t p.a p.b p.c :=
        ⟨mass24 p.hn p.a p.ha, mass24 p.hn p.b p.hb, p.he, p.ht, p.hc⟩
      have hm : IsDualMinimizer p.e p.t p.a p.b p.c u v := ho
      rw [he, ht] at hr hm ⊢
      exact H m p.hn p.a p.b p.c u v p.ha p.hb hr hm k hl (Nat.even_iff.mpr hk)
    · constructor
      · intro hu
        apply (le_div_iff₀ hu).mpr
        have hs : p.u (k+1) = p.up (p.u k) (p.v k) := by
          change (p.nextPair k (p.iter k)).1 = _
          rw [Uot.nextPair, if_pos hk]
          rfl
        have hl := lip24 p (p.u k) (p.v k) u v
        rw [fixed24 p u v ho] at hl
        rw [hs]
        exact hl
      · intro hk0 hv
        apply (le_div_iff₀ hv).mpr
        have ho' : p.flip.opt v u := by
          intro x y
          rw [flip24, flip24]
          exact ho y x
        have hs : p.v k = p.flip.up (p.v (k-1)) (p.u (k-1)) := by
          have hprev : (k-1) % 2 ≠ 0 := by omega
          have heq : p.v (k-1+1) = p.flip.up (p.v (k-1)) (p.u (k-1)) := by
            change (p.nextPair (k-1) (p.iter (k-1))).2 = _
            rw [Uot.nextPair, if_neg hprev]
            rfl
          rwa [Nat.sub_add_cancel hk0] at heq
        have hl := lip24 p.flip (p.v (k-1)) (p.u (k-1)) v u
        rw [fixed24 p.flip v u ho'] at hl
        rw [hs]
        exact hl

end Sub.S2710s24
