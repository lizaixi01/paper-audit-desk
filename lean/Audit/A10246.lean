import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246

open Filter Topology Matrix
open scoped BigOperators Matrix
variable {n m : ℕ}

structure Law (X : Type) [Fintype X] where
  w : X → ℝ
  nn : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1

structure Env (S A : Type) [Fintype S] [Fintype A] where
  g : ℝ
  pos : 0 ≤ g
  disc : g < 1
  mu : Law S
  tr : S → A → Law S

variable {S A : Type} [Fintype S] [Fintype A]
abbrev Pay (S A : Type) := S → A → S → ℝ
abbrev Act (S A : Type) [Fintype A] := S → Law A
noncomputable def avg {X : Type} [Fintype X] (p : Law X) (f : X → ℝ) := ∑ i, p.w i * f i

noncomputable def ker (M : Env S A) (p : Act S A) (s : S) : Law S where
  w t := ∑ a, (p s).w a * (M.tr s a).w t
  nn t := Finset.sum_nonneg fun a _ => mul_nonneg ((p s).nn a) ((M.tr s a).nn t)
  mass := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, Law.mass, mul_one]; exact (p s).mass

noncomputable def move (M : Env S A) (p : Act S A) (x : S → ℝ) (t : S) :=
  ∑ s, x s * (ker M p s).w t

structure Proc (M : Env S A) where
  pol : Act S A
  d : Law S
  flow : ∀ t, d.w t = (1-M.g) * M.mu.w t + M.g * move M pol d.w t

variable {M : Env S A}
theorem gap (M : Env S A) : 0 < 1-M.g := sub_pos.mpr M.disc

noncomputable def pay (P : Proc M) (R : Pay S A) (s : S) :=
  avg (P.pol s) (fun a => avg (M.tr s a) (R s a))
noncomputable def income (P : Proc M) (R : Pay S A) := avg P.d (pay P R) / (1 - M.g)
noncomputable def td (M : Env S A) (R : Pay S A) (f : S → ℝ) (s : S) (a : A) :=
  avg (M.tr s a) fun t => R s a t + M.g * f t - f s
noncomputable def res (P : Proc M) (R : Pay S A) (f : S → ℝ) (s : S) :=
  avg (P.pol s) (td M R f s)
noncomputable def valOf (P : Proc M) (R : Pay S A) (v : S → ℝ) : Prop :=
  ∀ s, res P R v s = 0
noncomputable def peak (P : Proc M) (R : Pay S A) (f : S → ℝ) (e : ℝ) : Prop :=
  IsGreatest (Set.range fun s => |res P R f s|) e

theorem peakNN {P : Proc M} {R : Pay S A} {f : S → ℝ} {e : ℝ}
    (he : peak P R f e) : 0 ≤ e := by
  obtain ⟨s,rfl⟩ := he.1
  exact abs_nonneg _

theorem avg_const {X : Type} [Fintype X] (p : Law X) (r : ℝ) :
    avg p (fun _ => r) = r := by rw [avg, ← Finset.sum_mul, p.mass, one_mul]

theorem avg_add {X : Type} [Fintype X] (p : Law X) (u v : X → ℝ) :
    avg p (fun x => u x + v x) = avg p u + avg p v := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub {X : Type} [Fintype X] (p : Law X) (u v : X → ℝ) :
    avg p (fun x => u x - v x) = avg p u - avg p v := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_scale {X : Type} [Fintype X] (p : Law X) (r : ℝ) (v : X → ℝ) :
    avg p (fun x => r * v x) = r * avg p v := by
  simp only [avg, Finset.mul_sum, mul_left_comm r]

theorem stepEval (M : Env S A) (p : Act S A) (s : S) (f : S → ℝ) :
    avg (p s) (fun a => avg (M.tr s a) f) = avg (ker M p s) f := by
  simp only [avg, ker, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem weakFlow (P : Proc M) (f : S → ℝ) :
    avg P.d f = (1-M.g) * avg M.mu f + M.g * avg P.d (fun s => avg (ker M P.pol s) f) := by
  calc
    _ = ∑ t, ((1-M.g) * M.mu.w t + M.g * move M P.pol P.d.w t) * f t :=
      Finset.sum_congr rfl fun t _ => congrArg (· * f t) (P.flow t)
    _ = _ := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold move avg
      simp only [Finset.sum_mul, mul_assoc, Finset.mul_sum]
      conv_lhs => rhs; rw [Finset.sum_comm]

def claim_7 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P : Proc M) (f : S → ℝ),
  (1-M.g) * avg M.mu f + avg P.d (fun s => avg (P.pol s)
    (fun a => avg (M.tr s a) (fun t => M.g * f t))) - avg P.d f = 0

theorem prove_claim_7 : claim_7 := by
  intro S A _ _ M P f
  simp_rw [avg_scale, stepEval]
  exact sub_eq_zero.mpr (weakFlow P f).symm

theorem balance (P : Proc M) (R : Pay S A) (f : S → ℝ) :
    avg P.d (res P R f) = (1-M.g) * (income P R - avg M.mu f) := by
  have h : ∀ s, res P R f s = pay P R s + M.g * avg (ker M P.pol s) f - f s := by
    intro s
    unfold res
    rw [show td M R f s = fun a => avg (M.tr s a) (fun t => R s a t + M.g * f t - f s) from rfl]
    simp only [pay, avg_sub, avg_add, avg_const, avg_scale, stepEval]
  rw [show res P R f = _ from funext h, avg_sub, avg_add, avg_scale]
  unfold income
  rw [mul_sub, mul_div_cancel₀ _ (gap M).ne']
  linarith [weakFlow P f]

def claim_24 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P : Proc M) (R : Pay S A) (v : S → ℝ),
    valOf P R v → avg M.mu v = avg P.d (pay P R) / (1-M.g)

theorem prove_claim_24 : claim_24 := by
  intro S A _ _ M P R v hv
  have h := balance P R v
  rw [funext hv, avg_const] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (gap M).ne')).symm

def claim_26 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P : Proc M) (R : Pay S A) (f : S → ℝ),
    income P R = avg M.mu f + avg P.d (res P R f) / (1-M.g)

theorem prove_claim_26 : claim_26 := by
  intro S A _ _ M P R f
  rw [balance, mul_div_cancel_left₀ _ (gap M).ne']
  ring

def claim_11 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (v : S → ℝ),
    valOf P R v → income Q R - income P R = avg Q.d (res Q R v) / (1-M.g)

theorem prove_claim_11 : claim_11 := by
  intro S A _ _ M P Q R v h
  rw [← show avg M.mu v = income P R from prove_claim_24 S A M P R v h,
    balance, mul_div_cancel_left₀ _ (gap M).ne']

noncomputable def tilt (M : Env S A) (R : Pay S A) (f : S → ℝ) : Pay S A :=
  fun s a t => R s a t + M.g * f t - f s

def claim_27 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P : Proc M) (R : Pay S A) (f : S → ℝ),
    income P (tilt M R f) = income P R - avg M.mu f

theorem prove_claim_27 : claim_27 := by
  intro S A _ _ M P R f
  change avg P.d (res P R f) / (1-M.g) = _
  rw [balance, mul_div_cancel_left₀ _ (gap M).ne']

noncomputable def ell {X : Type} [Fintype X] (x : X → ℝ) := ∑ i, |x i|
noncomputable def tv (P Q : Proc M) (s : S) := ell ((Q.pol s).w - (P.pol s).w) / 2
noncomputable def drift (P Q : Proc M) := avg P.d (tv P Q)
noncomputable def deltaD (P Q : Proc M) := ell (Q.d.w - P.d.w)

theorem ellLaw {X Y : Type} [Fintype X] [Fintype Y] (x : X → ℝ) (p : X → Law Y) :
    ell (fun t => ∑ s, x s * (p s).w t) ≤ ell x := by
  unfold ell
  refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [abs_mul, abs_of_nonneg ((p i).nn _), ← Finset.mul_sum, (p i).mass, mul_one]

theorem vecDiff (M : Env S A) (p q : Act S A) (x : S → ℝ) (t : S) :
    move M q x t - move M p x t =
    ∑ s, x s * ∑ a, ((q s).w - (p s).w) a * (M.tr s a).w t := by
  simp only [move, ker, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

def claim_35 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M),
    ell (move M Q.pol P.d.w - move M P.pol P.d.w) ≤ 2 * drift P Q

theorem prove_claim_35 : claim_35 := by
  intro S A _ _ M P Q
  unfold drift tv avg
  rw [Finset.mul_sum]
  unfold ell
  simp only [Pi.sub_apply, vecDiff]
  refine (Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  simp_rw [abs_mul, abs_of_nonneg (P.d.nn s), ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (ellLaw ((Q.pol s).w - (P.pol s).w) (M.tr s)) (P.d.nn s)
  simp only [ell, Pi.sub_apply] at h
  linarith

theorem subMove (M : Env S A) (q : Act S A) (x y : S → ℝ) (t : S) :
    move M q (x-y) t = move M q x t - move M q y t := by
  simp only [move, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

def claim_9 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M),
    deltaD P Q ≤ (2 * M.g / (1-M.g)) * drift P Q

theorem prove_claim_9 : claim_9 := by
  intro S A _ _ M P Q
  have h : deltaD P Q ≤ M.g * (deltaD P Q + 2 * drift P Q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
      (ellLaw (Q.d.w - P.d.w) (ker M Q.pol)) (prove_claim_35 S A M P Q)) M.pos)
    change (∑ t, |Q.d.w t - P.d.w t|) ≤
      M.g * ((∑ t, |move M Q.pol (Q.d.w - P.d.w) t|) +
        ∑ t, |move M Q.pol P.d.w t - move M P.pol P.d.w t|)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have eq : Q.d.w t - P.d.w t = M.g * (move M Q.pol (Q.d.w-P.d.w) t +
        (move M Q.pol P.d.w t - move M P.pol P.d.w t)) := by
      rw [subMove]
      linarith [Q.flow t, P.flow t]
    rw [eq, abs_mul, abs_of_nonneg M.pos]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) M.pos
  rw [div_mul_eq_mul_div, le_div_iff₀ (gap M)]
  linarith

theorem ellBound (P Q : Proc M) (f : S → ℝ) (e : ℝ) (he : ∀ s, |f s| ≤ e) :
    |avg Q.d f - avg P.d f| ≤ e * deltaD P Q := by
  unfold avg deltaD ell
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [← sub_mul, abs_mul, Pi.sub_apply, mul_comm e]
  exact mul_le_mul_of_nonneg_left (he s) (abs_nonneg _)

noncomputable def adv (P Q : Proc M) (R : Pay S A) (v : S → ℝ) := avg P.d (res Q R v)
noncomputable def err (M : Env S A) (e d : ℝ) := 2 * M.g * e / (1-M.g)^2 * d

theorem tvBound (P Q : Proc M) (R : Pay S A) (v : S → ℝ) {e : ℝ}
    (he : peak Q R v e) :
    |(income Q R - income P R) - (adv P Q R v - adv P P R v) / (1-M.g)| ≤
      err M e (drift P Q) := by
  have h := (ellBound P Q (res Q R v) e (fun s => he.2 ⟨s,rfl⟩)).trans
    (mul_le_mul_of_nonneg_left (prove_claim_9 S A M P Q) (peakNN he))
  change |avg Q.d (res Q R v) - adv P Q R v| ≤ _ at h
  have eq : (income Q R - income P R) - (adv P Q R v - adv P P R v) / (1-M.g) =
      (avg Q.d (res Q R v) - adv P Q R v) / (1-M.g) := by
    rw [show adv P P R v = _ from balance P R v, balance]
    have g := gap M
    field_simp
    <;> ring
  rw [eq, abs_div, abs_of_pos (gap M)]
  refine (div_le_div_of_nonneg_right h (gap M).le).trans_eq ?_
  unfold err
  have g := gap M
  field_simp
  <;> ring

theorem advantageBound (P Q : Proc M) (R : Pay S A) (v : S → ℝ) {e : ℝ}
    (hv : valOf P R v) (he : peak Q R v e) :
    |income Q R - income P R - adv P Q R v / (1-M.g)| ≤ err M e (drift P Q) := by
  have h := tvBound P Q R v he
  rw [show adv P P R v = 0 by unfold adv; rw [funext hv,avg_const],sub_zero] at h
  exact h

def claim_2 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (v : S → ℝ) (e : ℝ),
    valOf P R v → peak Q R v e →
    adv P Q R v / (1-M.g) - err M e (drift P Q) ≤ income Q R - income P R

theorem prove_claim_2 : claim_2 := by
  intro S A _ _ M P Q R v e hv he
  linarith [(abs_le.mp (advantageBound P Q R v hv he)).1]

def claim_3 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (C : Pay S A) (v : S → ℝ) (e : ℝ),
    valOf P C v → peak Q C v e →
    income Q C - income P C ≤ adv P Q C v / (1-M.g) + err M e (drift P Q)

theorem prove_claim_3 : claim_3 := by
  intro S A _ _ M P Q C v e hv he
  linarith [(abs_le.mp (advantageBound P Q C v hv he)).2]

noncomputable def importance (P Q : Proc M) (R : Pay S A) (f : S → ℝ) (b : ℝ) :=
  avg P.d fun s => avg (P.pol s) fun a =>
    (if (P.pol s).w a = 0 then 0 else ((Q.pol s).w a / (P.pol s).w a - b) * td M R f s a)
noncomputable def covered (P Q : Proc M) :=
  ∀ s, 0 < P.d.w s → ∀ a, (P.pol s).w a = 0 → (Q.pol s).w a = 0
theorem importanceCorrect (P Q : Proc M) (R : Pay S A) (f : S → ℝ) (b : ℝ)
    (h : covered P Q) :
    importance P Q R f b = adv P Q R f - b * adv P P R f := by
  unfold importance adv avg res
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : P.d.w s = 0
  · simp [hs]
  rw [mul_left_comm b, ← mul_sub]
  congr 1
  unfold avg
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : (P.pol s).w a = 0
  · simp [ha, h s (lt_of_le_of_ne (P.d.nn s) (Ne.symm hs)) a ha]
  simp only [if_neg ha]
  field_simp
  <;> ring

noncomputable def center (P Q : Proc M) (R : Pay S A) (f : S → ℝ) :=
  importance P Q R f 1 / (1-M.g)
noncomputable def exactAtSelf (P Q : Proc M) (R : Pay S A) (f : S → ℝ) (u : ℝ) :=
  P.pol = Q.pol → center P Q R f + u = 0 ∧ income Q R - income P R = 0 ∧
    center P Q R f - u = 0
noncomputable def bracket (P Q : Proc M) (R : Pay S A) (f : S → ℝ) (u : ℝ) :=
  income Q R - income P R ≤ center P Q R f + u ∧
  center P Q R f - u ≤ income Q R - income P R ∧ exactAtSelf P Q R f u

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (f : S → ℝ) (e : ℝ),
    peak Q R f e → bracket P Q R f (err M e (drift P Q))

def claim_8 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (f : S → ℝ) (e : ℝ),
    peak Q R f e → bracket P Q R f (e * deltaD P Q / (1-M.g))

def claim_31 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (f : S → ℝ),
    adv P Q R f = importance P Q R f 0

def claim_32 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (v : S → ℝ),
    valOf Q R v → peak Q R v 0 ∧ center P Q R v = income Q R - income P R ∧
    ∀ (f : S → ℝ) (e : ℝ), peak Q R f e →
      center P Q R f - e * deltaD P Q / (1-M.g) ≤ center P Q R v

def claim_33 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (v : S → ℝ),
    valOf Q R v → importance P Q R v 1 = -adv P P R v ∧
      importance P Q R v 1 = income Q R - income P R

noncomputable def coin (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : Law (Fin 2) where
  w i := if i = 0 then 1-x else x
  nn := by intro i; split <;> linarith
  mass := by simp [Fin.sum_univ_two]

noncomputable def unitLaw : Law Unit := ⟨fun _ => 1, by simp, by simp⟩
noncomputable def unitEnv (g : ℝ) (hg : 0 ≤ g) (hl : g < 1) : Env Unit (Fin 2) :=
  ⟨g,hg,hl,unitLaw,fun _ _ => unitLaw⟩
noncomputable def single {g : ℝ} {hg : 0 ≤ g} {hl : g < 1} (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    Proc (unitEnv g hg hl) where
  pol _ := coin x hx hy
  d := unitLaw
  flow := by
    intro t
    simp [move,ker,unitLaw,unitEnv,coin,Fin.sum_univ_two]
noncomputable def reward2 : Pay Unit (Fin 2) := fun _ a _ => if a = 0 then 0 else 1

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have bad := h Unit (Fin 2) (unitEnv 0 (by norm_num) (by norm_num))
    (single 0 (by norm_num) (by norm_num)) (single 1 (by norm_num) (by norm_num))
    reward2 (fun _ => 0) 1
  specialize bad (by norm_num [peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply, unitLaw])
  have z := bad.1
  norm_num [peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply, unitLaw] at z

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have bad := h Unit (Fin 2) (unitEnv 0 (by norm_num) (by norm_num))
    (single 0 (by norm_num) (by norm_num)) (single 1 (by norm_num) (by norm_num))
    reward2 (fun _ => 0) 1
  specialize bad (by norm_num [peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply, unitLaw])
  have z := bad.1
  norm_num [peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply, unitLaw] at z

theorem refute_claim_31 : ¬ claim_31 := by
  intro h
  have bad := h Unit (Fin 2) (unitEnv 0 (by norm_num) (by norm_num))
    (single 0 (by norm_num) (by norm_num)) (single 1 (by norm_num) (by norm_num))
    reward2 (fun _ => 0)
  have z := bad
  norm_num [peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply, unitLaw] at z

theorem refute_claim_32 : ¬ claim_32 := by
  intro h
  have bad := h Unit (Fin 2) (unitEnv 0 (by norm_num) (by norm_num))
    (single 0 (by norm_num) (by norm_num)) (single 1 (by norm_num) (by norm_num))
    reward2 (fun _ => 1)
  specialize bad (by norm_num [peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply, unitLaw])
  have z := bad.2.2 (fun _ => 2) 1 (by norm_num [peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply, unitLaw])
  norm_num [peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply, unitLaw] at z

theorem refute_claim_33 : ¬ claim_33 := by
  intro h
  have bad := h Unit (Fin 2) (unitEnv (1/2) (by norm_num) (by norm_num))
    (single (1/2) (by norm_num) (by norm_num)) (single 1 (by norm_num) (by norm_num))
    reward2 (fun _ => 2)
  specialize bad (by norm_num [peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply, unitLaw])
  have z := bad.2
  norm_num [peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply, unitLaw] at z

noncomputable def plusTilt (M : Env S A) (R : Pay S A) (f : S → ℝ) : Pay S A :=
  fun s a t => R s a t + M.g * f t + f s
noncomputable def best (P : Proc M) (R : Pay S A) := ∀ Q : Proc M, income Q R ≤ income P R
def claim_28 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P : Proc M) (R : Pay S A) (f : S → ℝ),
    best P R ↔ best P (plusTilt M R f)

noncomputable def plusModel : Env (Fin 2) (Fin 2) :=
  ⟨1/2,by norm_num,by norm_num,coin 0 (by norm_num) (by norm_num),
    fun _ a => if a = 0 then coin 0 (by norm_num) (by norm_num)
              else coin 1 (by norm_num) (by norm_num)⟩
noncomputable def stayZero : Proc plusModel where
  pol _ := coin 0 (by norm_num) (by norm_num)
  d := coin 0 (by norm_num) (by norm_num)
  flow := by
    intro t
    fin_cases t <;> norm_num [move,ker,plusModel,coin,Fin.sum_univ_two]
noncomputable def chooseOne : Proc plusModel where
  pol _ := coin 1 (by norm_num) (by norm_num)
  d := coin (1/2) (by norm_num) (by norm_num)
  flow := by
    intro t
    fin_cases t <;> norm_num [move,ker,plusModel,coin,Fin.sum_univ_two]

theorem refute_claim_28 : ¬ claim_28 := by
  intro h
  have good : best stayZero (fun _ _ _ => 0) := by
    intro Q
    simp [income,pay,avg]
  have bad := (h _ _ plusModel stayZero (fun _ _ _ => 0)
    (fun i => if i = 0 then 0 else 1)).mp good chooseOne
  norm_num [income,pay,avg,stayZero,chooseOne,plusTilt,plusModel,coin,Fin.sum_univ_two] at bad

theorem selfD {P Q : Proc M} (h : P.pol = Q.pol) : deltaD P Q = 0 := by
  have z : drift P Q = 0 := by simp [drift,tv,ell,avg,h]
  apply le_antisymm
  · simpa [z] using prove_claim_9 S A M P Q
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem tight {P Q : Proc M} (R : Pay S A) (f : S → ℝ) (u : ℝ)
    (hu : P.pol = Q.pol → u = 0) : exactAtSelf P Q R f u := by
  intro h
  have c : covered P Q := by rw [covered,h]; exact fun _ _ _ a => a
  have cu : center P Q R f = 0 := by
    rw [center,importanceCorrect P Q R f 1 c]
    have eq : res Q R f = res P R f := by funext i; simp [res,h]
    simp [adv,eq]
  have ne : ∀ i ∈ (Finset.univ : Finset S), 0 ≤ |(Q.d.w-P.d.w) i| := fun _ _ => abs_nonneg _
  have hh := (Finset.sum_eq_zero_iff_of_nonneg ne).mp (selfD h)
  have eq : Q.d.w = P.d.w := by
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (hh i (Finset.mem_univ _)))
  simp [cu,hu h,income,pay,avg,h,eq]
theorem onSupport {P Q : Proc M} (R : Pay S A) (f : S → ℝ) (e : ℝ)
    (he : peak Q R f e) (hc : covered P Q) :
    bracket P Q R f (err M e (drift P Q)) ∧
    bracket P Q R f (e * deltaD P Q / (1-M.g)) := by
  have hh := tvBound P Q R f he
  have hh' : center P Q R f = (adv P Q R f - adv P P R f)/(1-M.g) := by
    rw [center,importanceCorrect P Q R f 1 hc,one_mul]
  rw [← hh'] at hh
  have z := ellBound P Q (res Q R f) e (fun s => he.2 ⟨s,rfl⟩)
  have hz : (income Q R - income P R - center P Q R f)*(1-M.g) =
      avg Q.d (res Q R f) - avg P.d (res Q R f) := by
    rw [hh',show adv P P R f = _ from balance P R f, balance]
    unfold adv
    have g := gap M
    field_simp
    <;> ring
  rw [← hz, abs_mul, abs_of_pos (gap M), ← le_div_iff₀ (gap M)] at z
  have h1 := abs_le.mp hh
  have h2 := abs_le.mp z
  constructor
  · exact ⟨by linarith,by linarith,tight R f _ (by intro h; simp [err,drift,tv,avg,ell,h])⟩
  · exact ⟨by linarith,by linarith,tight R f _ (by intro h; simp [selfD h])⟩

noncomputable def infDiv (x : ℝ) := x * Real.log x - x + 1 - (3/2 : ℝ) * (x - 4 + 9/(x+2))
noncomputable def slopeD (x : ℝ) := Real.log x - (3/2 : ℝ) * (1 - 9/(x+2)^2)
theorem slopeDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt slopeD (((x-1)^2 * (x+8)) / (x*(x+2)^3)) x := by
  have h : 0 < x+2 := by linarith
  have d := (((hasDerivAt_id' x).add_const (2 : ℝ)).pow 2)
  unfold slopeD
  convert (Real.hasDerivAt_log hx.ne').sub
    ((((hasDerivAt_const x (9 : ℝ)).div d (pow_ne_zero 2 h.ne')).const_sub 1).const_mul (3/2 : ℝ)) using 1
  <;> norm_num [Pi.pow_apply] <;> field_simp <;> ring
theorem infDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt infDiv (slopeD x) x := by
  have h : 0 < x+2 := by linarith
  have d := (hasDerivAt_id' x).add_const (2 : ℝ)
  unfold infDiv slopeD
  convert ((((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).sub
    (hasDerivAt_id' x)).add_const 1).sub
    ((((hasDerivAt_id' x).sub_const 4).add
      ((hasDerivAt_const x (9 : ℝ)).div d h.ne')).const_mul (3/2 : ℝ)) using 1
  <;> norm_num [Pi.pow_apply] <;> field_simp <;> ring

theorem divergenceLower {x : ℝ} (hx : 0 < x) :
    3*(x-1)^2 ≤ 2*(x+2)*(x*Real.log x - x + 1) := by
  have hm : MonotoneOn slopeD (Set.Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun y hy => (slopeDeriv hy).continuousAt.continuousWithinAt)
      (f' := fun y => ((y-1)^2 * (y+8)) / (y*(y+2)^3))
    · exact fun y hy => (slopeDeriv (interior_subset hy)).hasDerivWithinAt
    · intro y hy
      have hy' : 0 < y := interior_subset hy
      positivity
  have h1 : slopeD 1 = 0 := by norm_num [slopeD]
  have h0 : infDiv 1 = 0 := by norm_num [infDiv]
  have h : 0 ≤ infDiv x := by
    rw [← h0]
    rcases le_total x 1 with h|h
    · have ha : AntitoneOn infDiv (Set.Ioc (0:ℝ) 1) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
          (fun y hy => (infDeriv hy.1).continuousAt.continuousWithinAt)
          (f' := slopeD)
        · exact fun y hy => (infDeriv (interior_subset hy).1).hasDerivWithinAt
        · intro y hy
          rw [← h1]
          exact hm (interior_subset hy).1 (Set.mem_Ioi.mpr one_pos) (interior_subset hy).2
      exact ha ⟨hx,h⟩ ⟨one_pos,le_rfl⟩ h
    · have ha : MonotoneOn infDiv (Set.Ici (1:ℝ)) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
          (fun y hy => (infDeriv (lt_of_lt_of_le one_pos hy)).continuousAt.continuousWithinAt)
          (f' := slopeD)
        · exact fun y hy => (infDeriv (lt_of_lt_of_le one_pos (interior_subset hy))).hasDerivWithinAt
        · intro y hy
          rw [← h1]
          exact hm (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos (Set.mem_Ici.mp (interior_subset hy)))) (Set.mem_Ici.mp (interior_subset hy))
      exact ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  have h' : 0 < x+2 := by linarith
  unfold infDiv at h
  field_simp at h
  linarith

theorem actionBound (p q t : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : q = 0 → p = 0) :
    6*t*|p-q| ≤ 3*t^2*(p+2*q) + 2*(p*Real.log (p/q)-p+q) := by
  rcases hq.eq_or_lt with hq|hq
  · rw [← hq, hc hq.symm]
    simp
  have h : 3*(p-q)^2 ≤ 2*(p+2*q)*(p*Real.log (p/q)-p+q) := by
    rcases hp.eq_or_lt with h|h
    · rw [← h]
      nlinarith
    have z := divergenceLower (div_pos h hq)
    field_simp at z
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < p+2*q by linarith)
  have k := sq_nonneg (t*(p+2*q) - |p-q|)
  rw [sub_sq,sq_abs] at k
  linarith

noncomputable def kl (P Q : Proc M) (s : S) :=
  ∑ a, (Q.pol s).w a * Real.log ((Q.pol s).w a / (P.pol s).w a)
noncomputable def rel (P Q : Proc M) := avg P.d (kl P Q)
noncomputable def rad (P Q : Proc M) := Real.sqrt (rel P Q / 2)
noncomputable def mid (P Q : Proc M) := avg P.d fun s => Real.sqrt (kl P Q s / 2)
theorem pinskerS {P Q : Proc M} {s : S} (c : covered P Q) (hs : 0 < P.d.w s) :
    (tv P Q s)^2 ≤ kl P Q s / 2 := by
  let p := Q.pol s
  let q := P.pol s
  let t := (∑ a, |p.w a - q.w a|)/3
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    actionBound (p.w i) (q.w i) t (p.nn i) (q.nn i) (c s hs i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,p.mass,q.mass] at h
  change ((∑ a, |p.w a - q.w a|)/2)^2 ≤
    (∑ a, p.w a * Real.log (p.w a / q.w a))/2
  unfold t at h
  linarith

theorem avg_le {X : Type} [Fintype X] {p : Law X} {f g : X → ℝ}
    (h : ∀ i, 0 < p.w i → f i ≤ g i) : avg p f ≤ avg p g := by
  apply Finset.sum_le_sum
  intro i _
  rcases (p.nn i).eq_or_lt with e | e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h i e) e.le

theorem mean_sq {X : Type} [Fintype X] (p : Law X) (f : X → ℝ) :
    (avg p f)^2 ≤ avg p (fun i => f i ^ 2) := by
  have h : avg p (fun i => 2 * avg p f * f i - (avg p f)^2) ≤ avg p (fun i => f i ^ 2) := by
    apply avg_le
    intro i hi
    linarith [sq_nonneg (f i - avg p f)]
  rw [avg_sub, avg_scale,avg_const] at h
  linarith

theorem klChain {P Q : Proc M} (h : covered P Q) :
    drift P Q ≤ mid P Q ∧ mid P Q ≤ rad P Q ∧ 0 ≤ rel P Q := by
  have sq : (mid P Q)^2 ≤ rel P Q / 2 := by
    refine (mean_sq P.d (fun i => Real.sqrt (kl P Q i / 2))).trans ?_
    rw [rel,div_eq_inv_mul,← avg_scale]
    apply avg_le
    intro i hi
    rw [Real.sq_sqrt ((sq_nonneg _).trans (pinskerS h hi))]
    linarith
  refine ⟨?_,Real.le_sqrt_of_sq_le sq,by linarith [sq_nonneg (mid P Q)]⟩
  exact avg_le fun i hi => Real.le_sqrt_of_sq_le (pinskerS h hi)

noncomputable def extMean (P Q : Proc M) (a : ℝ) : WithTop ℝ := by
  classical
  exact if covered P Q then ↑a else ⊤

def claim_12 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M),
    (drift P Q : WithTop ℝ) ≤ extMean P Q (mid P Q) ∧
      extMean P Q (mid P Q) ≤ extMean P Q (rad P Q)

theorem prove_claim_12 : claim_12 := by
  intro S A _ _ M P Q
  classical
  by_cases h : covered P Q
  · simpa [extMean,h] using And.intro (klChain h).1 (klChain h).2.1
  · simp [extMean,h]

theorem radStep {P Q : Proc M} {R : Pay S A} {v : S → ℝ} {e : ℝ}
    (he : peak Q R v e) (hc : covered P Q) :
    err M e (drift P Q) ≤ err M e (rad P Q) :=
  mul_le_mul_of_nonneg_left ((klChain hc).1.trans (klChain hc).2.1)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) M.pos) (peakNN he)) (sq_nonneg _))

theorem logSelf (x : ℝ) : Real.log (x/x) = 0 := by
  by_cases h : x = 0
  · simp [h]
  · rw [div_self h, Real.log_one]
theorem relSelf {P Q : Proc M} (h : P.pol = Q.pol) : rel P Q = 0 := by
  simp [rel,avg,kl,h,logSelf]
def claim_4 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M), covered P Q →
  (∀ (R : Pay S A) (f : S → ℝ) (e : ℝ), peak Q R f e →
    bracket P Q R f (err M e (rad P Q))) ∧
  (∀ (R : Pay S A) (v : S → ℝ) (e : ℝ), valOf P R v → peak Q R v e →
    adv P Q R v / (1-M.g) - err M e (rad P Q) ≤ income Q R - income P R) ∧
  (∀ (C : Pay S A) (v : S → ℝ) (e : ℝ), valOf P C v → peak Q C v e →
    income Q C - income P C ≤ adv P Q C v / (1-M.g) + err M e (rad P Q))

theorem prove_claim_4 : claim_4 := by
  intro S A _ _ M P Q hc
  refine ⟨?_,?_,?_⟩
  · intro R f e he
    obtain ⟨u,l,_⟩ := (onSupport R f e he hc).1
    exact ⟨by linarith [radStep he hc],by linarith [radStep he hc],
      tight R f _ (by intro h; simp [err,rad,relSelf h])⟩
  · intro R v e hv he
    linarith [prove_claim_2 S A M P Q R v e hv he,radStep he hc]
  · intro C v e hv he
    linarith [prove_claim_3 S A M P Q C v e hv he,radStep he hc]

noncomputable def admissible (P Q : Proc M) (D : Set (Proc M)) (z : ℝ) :=
  Q ∈ D ∧ covered P Q ∧ rel P Q ≤ z
noncomputable def solves (good : Proc M → Prop) (obj : Proc M → ℝ) (Q : Proc M) :=
  good Q ∧ ∀ W, good W → obj W ≤ obj Q
noncomputable def dropB (M : Env S A) (e z : ℝ) :=
  Real.sqrt (2*z) * M.g * e / (1-M.g)^2
theorem stepB {P Q : Proc M} {R : Pay S A} {v : S → ℝ} {e z : ℝ}
    (he : peak Q R v e) (hz : rel P Q ≤ z) : err M e (rad P Q) ≤ dropB M e z := by
  have a : 2 * Real.sqrt (z/2) = Real.sqrt (2*z) := by
    calc
      _ = Real.sqrt (2^2) * Real.sqrt (z/2) := by rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      _ = _ := by rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; ring
  unfold err dropB
  rw [← a]
  have u : 0 ≤ 2 * M.g * e / (1-M.g)^2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) M.pos) (peakNN he)) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hz (by norm_num : (0:ℝ) ≤ 2))) u).trans_eq ?_
  ring

theorem oldAdv {P : Proc M} {R : Pay S A} {v : S → ℝ} (h : valOf P R v) :
    adv P P R v = 0 := by unfold adv; rw [funext h,avg_const]

theorem coveredSelf (P : Proc M) : covered P P := fun _ _ _ a => a

theorem updateBound {P Q : Proc M} {R : Pay S A} {v : S → ℝ} {e z : ℝ}
    (hv : valOf P R v) (he : peak Q R v e) (hc : covered P Q) (hz : rel P Q ≤ z)
    (hn : 0 ≤ adv P Q R v) : -dropB M e z ≤ income Q R - income P R := by
  linarith [(prove_claim_4 S A M P Q hc).2.1 R v e hv he,stepB he hz,
    div_nonneg hn (gap M).le]

def claim_5 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (v : S → ℝ)
    (D : Set (Proc M)) (e z : ℝ),
  0 < z → P ∈ D → valOf P R v → peak Q R v e →
  solves (fun W => admissible P W D z) (fun W => adv P W R v) Q →
  -dropB M e z ≤ income Q R - income P R

theorem prove_claim_5 : claim_5 := by
  intro S A _ _ M P Q R v D e z hz hp hv he h
  apply updateBound hv he h.1.2.1 h.1.2.2
  rw [← oldAdv hv]
  exact h.2 P ⟨hp,coveredSelf P,by rw [relSelf rfl]; exact hz.le⟩

noncomputable def limitOk (P Q : Proc M) (C : Pay S A) (u : S → ℝ) (d : ℝ) :=
  income P C + adv P Q C u / (1-M.g) ≤ d
noncomputable def region (P : Proc M) (D : Set (Proc M)) (z : ℝ) (C : Fin m → Pay S A)
    (u : Fin m → S → ℝ) (d : Fin m → ℝ) (W : Proc M) :=
  admissible P W D z ∧ ∀ i, limitOk P W (C i) (u i) (d i)
noncomputable def cStep (P Q : Proc M) (R : Pay S A) (v : S → ℝ)
    (D : Set (Proc M)) (z : ℝ) (C : Fin m → Pay S A) (u : Fin m → S → ℝ)
    (d : Fin m → ℝ) :=
  solves (region P D z C u d) (fun W => adv P W R v) Q

def claim_6 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (v : S → ℝ)
    (D : Set (Proc M)) (z : ℝ) (m : ℕ) (C : Fin m → Pay S A)
    (u : Fin m → S → ℝ) (d : Fin m → ℝ),
  0 < z → P ∈ D → valOf P R v → (∀ i, valOf P (C i) (u i)) →
  cStep P Q R v D z C u d →
  ∀ (i : Fin m) (e : ℝ), peak Q (C i) (u i) e → income Q (C i) ≤ d i + dropB M e z

def claim_17 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (v : S → ℝ)
    (D : Set (Proc M)) (z : ℝ) (m : ℕ) (C : Fin m → Pay S A)
    (u : Fin m → S → ℝ) (d : Fin m → ℝ),
  0 < z → P ∈ D → valOf P R v → (∀ i, valOf P (C i) (u i)) →
  cStep P Q R v D z C u d →
  ∀ e : ℝ, peak Q R v e → -dropB M e z ≤ income Q R - income P R

theorem prove_claim_6 : claim_6 := by
  intro S A _ _ M P Q R v D z m C u d hz hp hv hu h i e he
  have H := (prove_claim_4 S A M P Q h.1.1.2.1).2.2 (C i) (u i) e (hu i) he
  have H' := h.1.2 i
  unfold limitOk at H'
  linarith [stepB he h.1.1.2.2]

theorem feasibleInherits {P Q : Proc M} {R : Pay S A} {v : S → ℝ}
    {D : Set (Proc M)} {z : ℝ} {C : Fin m → Pay S A}
    {u : Fin m → S → ℝ} {d : Fin m → ℝ}
    (hz : 0 < z) (hp : P ∈ D) (hv : valOf P R v) (hu : ∀ i, valOf P (C i) (u i))
    (h : cStep P Q R v D z C u d) (hf : ∀ i, income P (C i) ≤ d i)
    {e : ℝ} (he : peak Q R v e) : -dropB M e z ≤ income Q R - income P R := by
  apply updateBound hv he h.1.1.2.1 h.1.1.2.2
  rw [← oldAdv hv]
  apply h.2 P
  refine ⟨⟨hp,coveredSelf P,by rw [relSelf rfl]; exact hz.le⟩,fun i => ?_⟩
  simpa [limitOk, oldAdv (hu i)] using hf i

def claim_23 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (C b : Pay S A), (∀ s a t, 0 ≤ b s a t) →
    (∀ s a t, C s a t ≤ C s a t + b s a t) ∧
    ∀ P : Proc M, income P C ≤ income P (fun s a t => C s a t + b s a t)

theorem prove_claim_23 : claim_23 := by
  intro S A _ _ M C b h
  have he := fun s a t => le_add_of_nonneg_right (a := C s a t) (h s a t)
  exact ⟨he, fun _ => div_le_div_of_nonneg_right
    (avg_le fun s _ => avg_le fun a _ => avg_le fun t _ => he s a t) (gap M).le⟩

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  let U := unitEnv 0 (by norm_num) (by norm_num)
  let P : Proc U := single (1/2) (by norm_num) (by norm_num)
  let Q : Proc U := single 0 (by norm_num) (by norm_num)
  let v : Unit → ℝ := fun _ => 1/2
  let D : Set (Proc U) := {W | W = P ∨ W = Q}
  have hv : valOf P reward2 v := by norm_num [U,P,v,peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply,unitLaw]
  have bad := h Unit (Fin 2) U P Q reward2 v D 1 1 (fun _ => reward2)
    (fun _ => v) (fun _ => 0) one_pos (Or.inl rfl) hv (fun _ => hv)
  have hoc : covered P Q := by
    intro s hs i hi
    fin_cases i <;> norm_num [P,single,coin] at hi
  have hkl : rel P Q ≤ 1 := by
    norm_num [rel,kl,avg,P,Q,U,single,unitEnv,unitLaw,coin,Fin.sum_univ_two]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have cs : cStep P Q reward2 v D 1 (fun _ : Fin 1 => reward2)
      (fun _ => v) (fun _ => 0) := by
    refine ⟨⟨⟨Or.inr rfl,hoc,hkl⟩,?_⟩,?_⟩
    · intro i
      norm_num [limitOk,U,P,Q,v,peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply,unitLaw]
    · intro W hW
      have k := hW.2 (0 : Fin 1)
      rcases (show W = P ∨ W = Q from hW.1.1) with e | e
      · rw [e] at k
        norm_num [limitOk,U,P,Q,v,peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply,unitLaw] at k
      · rw [e]
  have z := bad cs (1/2) (by norm_num [Q,v,U,peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply,unitLaw])
  norm_num [dropB,U,P,Q,v,peak, IsGreatest, Set.range, upperBounds, valOf, center, importance, adv, res,
      income, err, deltaD, drift, tv, ell, td, pay, reward2, single, unitEnv, coin, avg,
      Fintype.sum_unique, Fin.sum_univ_two, Pi.sub_apply,unitLaw] at z

theorem nnLaw {X : Type} [Fintype X] (p : Law X) : (Finset.univ : Finset X).Nonempty := by
  by_contra h
  have z := p.mass
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at z
  exact zero_ne_one z
theorem peakEx (P : Proc M) (R : Pay S A) (v : S → ℝ) : ∃ e, peak P R v e := by
  obtain ⟨s,_,h⟩ := Finset.exists_max_image _ (fun s => |res P R v s|) (nnLaw P.d)
  exact ⟨_,⟨s,rfl⟩,by rintro _ ⟨t,rfl⟩; exact h t (Finset.mem_univ t)⟩
noncomputable def cap (M : Env S A) (R : Pay S A) (v : S → ℝ) :=
  ∑ s, ∑ a, |td M R v s a|
theorem capAt (M : Env S A) (R : Pay S A) (v : S → ℝ) (s : S) (a : A) :
    |td M R v s a| ≤ cap M R v :=
  le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (td M R v s j)) (Finset.mem_univ a))
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (td M R v i j)) (Finset.mem_univ s))
theorem peakCap {P : Proc M} {R : Pay S A} {v : S → ℝ} {e : ℝ} (he : peak P R v e) :
    e ≤ cap M R v := by
  obtain ⟨s,rfl⟩ := he.1
  unfold res avg
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← avg_const (P.pol s) (cap M R v)]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul,abs_of_nonneg ((P.pol s).nn a)]
  exact mul_le_mul_of_nonneg_left (capAt M R v s a) ((P.pol s).nn a)

def claim_15 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P Q : Proc M) (R : Pay S A) (v : S → ℝ) (e b t : ℝ),
    valOf P R v → peak Q R v e → (∀ s a, |td M R v s a| ≤ b) →
    IsGreatest (Set.range (tv P Q)) t →
    drift P Q ≤ t ∧ e ≤ 2*b*t ∧
    |income Q R - income P R - adv P Q R v / (1-M.g)| ≤ 4*M.g*b*t^2/(1-M.g)^2
theorem prove_claim_15 : claim_15 := by
  intro S A _ _ M P Q R v e b t hv he hb ht
  have ha : drift P Q ≤ t := by
    rw [← avg_const P.d t]
    exact avg_le fun i _ => ht.2 ⟨i,rfl⟩
  have ht0 : 0 ≤ t := by
    obtain ⟨i,rfl⟩ := ht.1
    exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have hbound : e ≤ 2*b*t := by
    obtain ⟨s,rfl⟩ := he.1
    obtain ⟨a,_⟩ := nnLaw (P.pol s)
    have hb0 := (abs_nonneg _).trans (hb s a)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.2 ⟨s,rfl⟩) (by positivity : 0 ≤ 2*b))
    have eq : res Q R v s = ∑ j, ((Q.pol s).w j - (P.pol s).w j) * td M R v s j := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact (sub_eq_self.mpr (hv s)).symm
    change |res Q R v s| ≤ _
    rw [eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show 2 * b * tv P Q s = b * ∑ j, |(Q.pol s).w j - (P.pol s).w j| by
      simp only [tv,ell,Pi.sub_apply]; ring,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul,mul_comm b]
    exact mul_le_mul_of_nonneg_left (hb s j) (abs_nonneg _)
  refine ⟨ha,hbound,(advantageBound P Q R v hv he).trans ?_⟩
  unfold err
  have hg := M.pos
  have h0 := peakNN he
  calc
    _ ≤ 2*M.g*e/(1-M.g)^2 * t := by gcongr
    _ ≤ 2*M.g*(2*b*t)/(1-M.g)^2 * t := by gcongr
    _ = _ := by ring

noncomputable def factor (M : Env S A) (R : Pay S A) (v : S → ℝ) :=
  2 * M.g * cap M R v / (1-M.g)^2 * Real.sqrt (1/2)

theorem goodFactor {P Q : Proc M} {R : Pay S A} {v : S → ℝ} {e : ℝ}
    (he : peak Q R v e) (hc : covered P Q) :
    err M e (rad P Q) ≤ factor M R v * Real.sqrt (rel P Q) := by
  unfold err rad factor
  rw [show rel P Q / 2 = 1/2 * rel P Q by ring,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_assoc _ (Real.sqrt (1/2))]
  have hg := M.pos
  have h0 := (klChain hc).2.2
  have he' := peakCap he
  gcongr

def safeAncestor (P Q : Proc M) (D : Set (Proc M)) (C : Fin m → Pay S A)
    (u : Fin m → S → ℝ) (d β : Fin m → ℝ) :=
  Q ∈ D ∧ covered P Q ∧ ∀ i, income P (C i) + adv P Q (C i) (u i) / (1-M.g) +
    β i * Real.sqrt (rel P Q) ≤ d i

def claim_16 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (P : Proc M) (R : Pay S A) (v : S → ℝ)
    (D : Set (Proc M)) (m : ℕ) (C : Fin m → Pay S A)
    (u : Fin m → S → ℝ) (d : Fin m → ℝ),
  P ∈ D → valOf P R v → (∀ i, valOf P (C i) (u i)) → (∀ i, income P (C i) ≤ d i) →
  ∃ (α : ℝ) (β : Fin m → ℝ),
    safeAncestor P P D C u d β ∧
    ∀ Q : Proc M, solves (fun W => safeAncestor P W D C u d β)
      (fun W => adv P W R v - α * Real.sqrt (rel P W)) Q →
    income P R ≤ income Q R ∧ ∀ i, income Q (C i) ≤ d i

theorem prove_claim_16 : claim_16 := by
  intro S A _ _ M P R v D m C u d hp hv hu hf
  let a := (1-M.g) * factor M R v
  let b := fun i => factor M (C i) (u i)
  have s : safeAncestor P P D C u d b := by
    refine ⟨hp,coveredSelf P,fun i => ?_⟩
    simpa [oldAdv (hu i),relSelf (P := P) (Q := P) rfl] using hf i
  refine ⟨a,b,s,fun Q h => ?_⟩
  have c := h.1.2.1
  constructor
  · obtain ⟨e,he⟩ := peakEx Q R v
    have ha := h.2 P s
    dsimp only at ha
    rw [oldAdv hv, relSelf (P := P) (Q := P) rfl,Real.sqrt_zero,mul_zero] at ha
    have hw : factor M R v * Real.sqrt (rel P Q) ≤ adv P Q R v / (1-M.g) := by
      rw [le_div_iff₀ (gap M)]
      unfold a at ha
      linarith
    linarith [(prove_claim_4 S A M P Q c).2.1 R v e hv he,goodFactor he c]
  intro i
  obtain ⟨e,he⟩ := peakEx Q (C i) (u i)
  have hw := h.1.2.2 i
  unfold b at hw
  linarith [(prove_claim_4 S A M P Q c).2.2 (C i) (u i) e (hu i) he,goodFactor he c]

variable [DecidableEq S]
noncomputable def tran (M : Env S A) (p : Act S A) : Matrix S S ℝ := Matrix.of fun t s => (ker M p s).w t
noncomputable def lhsM (M : Env S A) (p : Act S A) : Matrix S S ℝ := 1 - M.g • tran M p
noncomputable def green (M : Env S A) (p : Act S A) := (lhsM M p)⁻¹
theorem mapMove (M : Env S A) (p : Act S A) (x : S → ℝ) :
    (tran M p) *ᵥ x = move M p x := by
  funext t
  simp [tran,mulVec,dotProduct,move,mul_comm]
theorem opL (M : Env S A) (p : Act S A) (x : S → ℝ) :
    lhsM M p *ᵥ x = x - M.g • move M p x := by
  rw [lhsM,sub_mulVec,one_mulVec,smul_mulVec,mapMove]
theorem opBound (M : Env S A) (p : Act S A) (x : S → ℝ) :
    ell x * (1-M.g) ≤ ell (lhsM M p *ᵥ x) := by
  have h : ell x ≤ ell (lhsM M p *ᵥ x) + M.g * ell x := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ellLaw x (ker M p)) M.pos))
    rw [opL]
    unfold ell
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    change |x i| ≤ |x i - M.g * move M p x i| + M.g * |move M p x i|
    have hh := abs_add_le (x i - M.g * move M p x i) (M.g * move M p x i)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg M.pos] at hh
    exact hh
  linarith
theorem opUnit (M : Env S A) (p : Act S A) : IsUnit (lhsM M p).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  have z := opBound M p (x-y)
  rw [mulVec_sub,h,sub_self,show ell (0 : S → ℝ) = 0 by simp [ell]] at z
  have u : ell (x-y) ≤ 0 := nonpos_of_mul_nonpos_left z (gap M)
  funext t
  have a := Finset.single_le_sum (f := fun i => |(x-y) i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (a.trans u))

theorem solveFlow (P : Proc M) : P.d.w = (1-M.g) • (green M P.pol *ᵥ M.mu.w) := by
  have h : lhsM M P.pol *ᵥ P.d.w = (1-M.g) • M.mu.w := by
    rw [opL]
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith [P.flow i]
  have r := congrArg ((green M P.pol).mulVec) h
  rw [mulVec_mulVec, green, Matrix.nonsing_inv_mul _ (opUnit M P.pol),one_mulVec,mulVec_smul] at r
  exact r

def claim_29 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] (M : Env S A) (p q : Act S A),
    green M q - green M p = M.g • (green M q * (tran M q - tran M p) * green M p)
theorem prove_claim_29 : claim_29 := by
  intro S A _ _ _ M p q
  have e : M.g • (tran M q - tran M p) = lhsM M p - lhsM M q := by
    unfold lhsM
    rw [smul_sub]
    abel
  rw [← smul_mul_assoc, ← mul_smul_comm,e,mul_sub,sub_mul,mul_assoc (green M q) (lhsM M p)]
  unfold green
  rw [Matrix.mul_nonsing_inv _ (opUnit M p),Matrix.nonsing_inv_mul _ (opUnit M q),one_mul,mul_one]

def claim_30 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] (M : Env S A) (P Q : Proc M),
    Q.d.w - P.d.w = M.g • (green M Q.pol *ᵥ ((tran M Q.pol - tran M P.pol) *ᵥ P.d.w))
theorem prove_claim_30 : claim_30 := by
  intro S A _ _ _ M P Q
  rw [solveFlow P,solveFlow Q,← smul_sub,← sub_mulVec,
    prove_claim_29 S A M P.pol Q.pol,smul_mulVec,mulVec_smul,mulVec_smul,
    mulVec_mulVec,mulVec_mulVec,mul_assoc,smul_comm]

def claim_34 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] (M : Env S A) (p : Act S A),
    (∀ x : S → ℝ, ell (green M p *ᵥ x) ≤ (1-M.g)⁻¹ * ell x) ∧
    HasSum (fun k : ℕ => M.g ^ k) (1-M.g)⁻¹

theorem prove_claim_34 : claim_34 := by
  intro S A _ _ _ M p
  constructor
  · intro x
    rw [← div_eq_inv_mul, le_div_iff₀ (gap M)]
    have h := opBound M p (green M p *ᵥ x)
    rw [mulVec_mulVec,green,Matrix.mul_nonsing_inv _ (opUnit M p),one_mulVec] at h
    exact h
  · exact hasSum_geometric_of_lt_one M.pos M.disc

def claim_25 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] (M : Env S A) (P : Proc M),
    P.d.w = (1-M.g) • (green M P.pol *ᵥ M.mu.w) ∧
    ∀ s : S, HasSum (fun k : ℕ => (1-M.g) * (((M.g • tran M P.pol)^k *ᵥ M.mu.w) s)) (P.d.w s)

theorem prove_claim_25 : claim_25 := by
  intro S A _ _ _ M P
  refine ⟨solveFlow P,fun s => ?_⟩
  let T := M.g • tran M P.pol
  have ns (p : Law S) (k : ℕ) (t : S) : 0 ≤ ((T^k) *ᵥ p.w) t := by
    induction k generalizing t with
    | zero => simpa using p.nn t
    | succ k ih =>
      rw [pow_succ',← mulVec_mulVec]
      unfold T
      rw [smul_mulVec,mapMove,Pi.smul_apply,smul_eq_mul]
      exact mul_nonneg M.pos (Finset.sum_nonneg fun i _ => mul_nonneg (ih i) ((ker M P.pol i).nn t))
  have mass (k : ℕ) : ∑ t, ((T^k) *ᵥ P.d.w) t = M.g^k := by
    induction k with
    | zero => simpa using P.d.mass
    | succ k ih =>
      rw [pow_succ',← mulVec_mulVec,pow_succ']
      change (∑ t, ((M.g • tran M P.pol) *ᵥ (T ^ k *ᵥ P.d.w)) t) = _
      rw [smul_mulVec,mapMove]
      simp only [Pi.smul_apply,smul_eq_mul,move]
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp_rw [← Finset.mul_sum,Law.mass,mul_one]
      rw [ih]
  have small : Tendsto (fun k : ℕ => ((T^k) *ᵥ P.d.w) s) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => ns P.d k s) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.pos M.disc)
    exact (Finset.single_le_sum (fun i _ => ns P.d k i) (Finset.mem_univ s)).trans_eq (mass k)
  have iden : P.d.w - T *ᵥ P.d.w = (1-M.g) • M.mu.w := by
    unfold T
    rw [smul_mulVec,mapMove]
    funext t
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith [P.flow t]
  have part (k : ℕ) : (∑ j ∈ Finset.range k, (1-M.g) * ((T^j) *ᵥ M.mu.w) s) =
      P.d.w s - ((T^k) *ᵥ P.d.w) s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,pow_succ,← mulVec_mulVec]
      have h := congrFun (congrArg ((T^k).mulVec) iden) s
      rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
      linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => mul_nonneg (gap M).le (ns M.mu i s))]
  change Tendsto (fun k => ∑ j ∈ Finset.range k, (1-M.g) * ((T^j) *ᵥ M.mu.w) s) _ _
  simp_rw [part]
  simpa using (tendsto_const_nhds (x := P.d.w s)).sub small

abbrev Vec (n : ℕ) := Fin n → ℝ
structure MetricH (n : ℕ) where
  b : Vec n → Vec n → ℝ
  sym : ∀ x y, b x y = b y x
  linear : ∀ x y z a d, b x (a • y + d • z) = a * b x y + d * b x z
  definite : ∀ x, x ≠ 0 → 0 < b x x

noncomputable def normalH : MetricH 1 where
  b x y := x 0 * y 0
  sym := by intros; ring
  linear := by intros; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  definite := by
    intro x h
    have h' : x 0 ≠ 0 := by
      intro ha
      apply h
      funext i
      fin_cases i
      exact ha
    exact mul_self_pos.mpr h'

theorem scaledH (H : MetricH n) (x y : Vec n) (a : ℝ) :
    H.b x (a • y) = a * H.b x y := by simpa using H.linear x y y a 0
theorem sideH (H : MetricH n) (x : Vec n) (a : ℝ) :
    H.b (a • x) (a • x) = a^2 * H.b x x := by
  rw [scaledH,H.sym,scaledH]; ring
theorem diagH (H : MetricH n) (x : Vec n) : 0 ≤ H.b x x := by
  by_cases h : x = 0
  · rw [h]
    simpa using (scaledH H 0 0 0).ge
  exact (H.definite x h).le
theorem csH (H : MetricH n) (u v : Vec n) (hs : 0 < H.b v v) :
    H.b u v ^ 2 ≤ H.b u u * H.b v v := by
  let a := -H.b u v / H.b v v
  have h := diagH H ((1:ℝ) • u + a • v)
  rw [H.linear,H.sym _ u,H.sym _ v,H.linear,H.linear,H.sym v u] at h
  unfold a at h
  field_simp at h
  linarith

def claim_39 : Prop :=
  ∀ (n : ℕ) (H : MetricH n) (u v : Vec n), 0 < H.b v v →
    H.b u v ^ 2 / H.b v v - H.b u u ≤ 0
theorem prove_claim_39 : claim_39 := by
  intro n H u v hs
  exact sub_nonpos.mpr ((div_le_iff₀ hs).mpr (csH H u v hs))

def plane (H : MetricH n) (v : Vec n) (c : ℝ) (x : Vec n) :=
  c + H.b v x = 0
def inside (H : MetricH n) (d : ℝ) (x : Vec n) := H.b x x ≤ d
def strictOK (H : MetricH n) (v : Vec n) (c d : ℝ) :=
  ∃ x : Vec n, H.b v x + c < 0 ∧ H.b x x < d
def leastAt (good : Vec n → Prop) (f : Vec n → ℝ) (x : Vec n) :=
  good x ∧ ∀ y, good y → f x ≤ f y
def claim_40 : Prop :=
  ∀ (n : ℕ) (H : MetricH n) (v : Vec n) (c d : ℝ), 0 < d → strictOK H v c d →
  0 < H.b v v →
  let x := (c / H.b v v) • v
  leastAt (plane H v c) (fun y => H.b y y) x ∧ H.b x x = c^2 / H.b v v

theorem refute_claim_40 : ¬ claim_40 := by
  intro h
  have hs : strictOK normalH (fun _ => 1) 1 4 := by
    exact ⟨fun _ => -3/2,by norm_num [normalH],by norm_num [normalH]⟩
  have z := (h 1 normalH (fun _ => 1) 1 4 (by norm_num) hs (by norm_num [normalH])).1.1
  norm_num [plane,normalH] at z

def claim_41 : Prop :=
  ∀ (n : ℕ) (H : MetricH n) (v : Vec n) (c d : ℝ), 0 < d → 0 < H.b v v →
  ((∃ x, plane H v c x ∧ inside H d x) ↔ c^2 / H.b v v - d ≤ 0)

theorem prove_claim_41 : claim_41 := by
  intro n H v c d hd hs
  rw [sub_nonpos,div_le_iff₀ hs]
  constructor
  · rintro ⟨x,hx,h⟩
    have hx' : H.b x v = -c := by rw [H.sym]; unfold plane at hx; linarith
    have a := csH H x v hs
    rw [hx',neg_sq] at a
    exact a.trans (mul_le_mul_of_nonneg_right h hs.le)
  · intro h
    refine ⟨(-c/H.b v v) • v,?_,?_⟩
    · rw [plane,scaledH,div_mul_cancel₀ _ hs.ne']; ring
    · unfold inside
      rw [sideH]
      field_simp
      linarith

def claim_42 : Prop :=
  ∀ (n : ℕ) (H : MetricH n) (v : Vec n) (c d : ℝ), 0 < d → 0 < H.b v v →
  0 < c^2 / H.b v v - d →
  (c < 0 → ∀ x, inside H d x → H.b v x + c ≤ 0) ∧
  (0 < c → ¬ ∃ x, inside H d x ∧ H.b v x + c ≤ 0)

theorem prove_claim_42 : claim_42 := by
  intro n H v c d hd hs ht
  have h : d * H.b v v < c^2 := (lt_div_iff₀ hs).mp (sub_pos.mp ht)
  have ha (x : Vec n) (hx : inside H d x) : H.b v x ^ 2 < c^2 := by
    rw [H.sym v x]
    exact lt_of_le_of_lt ((csH H x v hs).trans (mul_le_mul_of_nonneg_right hx hs.le)) h
  constructor
  · intro hc x hx
    by_contra! he
    nlinarith [ha x hx]
  · rintro hc ⟨x,hx,he⟩
    nlinarith [ha x hx]

def nearest (x : ℝ) (D : Set ℝ) (y : ℝ) := y ∈ D ∧ ∀ z ∈ D, |y-x| ≤ |z-x|
def claim_36 : Prop :=
  ∀ (x a b : ℝ), a ≤ b → nearest x (Set.Icc a b) (max a (min b x))
theorem prove_claim_36 : claim_36 := by
  intro x a b h
  refine ⟨⟨le_max_left _ _,max_le h (min_le_left _ _)⟩,?_⟩
  rintro z ⟨ha,hb⟩
  rcases le_total x a with u|u
  · rw [min_eq_right (u.trans h),max_eq_left u,abs_of_nonneg (sub_nonneg.mpr u)]
    exact (show a-x ≤ z-x by linarith).trans (le_abs_self _)
  rcases le_total x b with v|v
  · rw [min_eq_right v,max_eq_right u,sub_self,abs_zero]
    exact abs_nonneg _
  rw [min_eq_left v,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr v)]
  exact le_trans (by linarith : -(b-x) ≤ -(z-x)) (neg_le_abs _)

noncomputable def dualAt (q r s c d l t : ℝ) :=
  -(q + 2*t*r + t^2*s)/(2*l) + t*c - l*d/2
noncomputable def nu (r s c l : ℝ) := max ((l*c-r)/s) 0
def claim_37 : Prop :=
  ∀ (q r s c d l : ℝ), 0 < s → 0 < l →
  0 ≤ nu r s c l ∧ ∀ t : ℝ, 0 ≤ t →
    dualAt q r s c d l t ≤ dualAt q r s c d l (nu r s c l)
theorem prove_claim_37 : claim_37 := by
  intro q r s c d l hs hl
  refine ⟨le_max_right _ _,fun t ht => ?_⟩
  unfold dualAt nu
  rcases le_total 0 (l*c-r) with h|h
  · rw [max_eq_left (div_nonneg h hs.le)]
    field_simp
    linarith [sq_nonneg (s*t-(l*c-r))]
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hs.le)]
  field_simp
  linarith [mul_nonpos_of_nonneg_of_nonpos ht h, mul_nonneg hs.le (sq_nonneg t)]

def activeL (r c : ℝ) : Set ℝ := {l | 0 < l*c-r ∧ 0 ≤ l}
def inactiveL (r c : ℝ) : Set ℝ := {l | l*c-r ≤ 0 ∧ 0 ≤ l}
def claim_38 : Prop :=
  ∀ (n : ℕ) (H : MetricH n) (u v : Vec n) (c d : ℝ), 0 < d → strictOK H v c d →
  0 < H.b v v →
  let r := H.b u v
  (c < 0 → activeL r c = Set.Ico 0 (r/c) ∧ inactiveL r c = Set.Ici (r/c)) ∧
  (0 < c → activeL r c = Set.Ici (r/c) ∧ inactiveL r c = Set.Ico 0 (r/c))
theorem refute_claim_38 : ¬ claim_38 := by
  intro h
  have hsl : strictOK normalH (fun _ => 1) 1 4 := by
    exact ⟨fun _ => -3/2,by norm_num [normalH],by norm_num [normalH]⟩
  have a := (h 1 normalH (fun _ => 1) (fun _ => 1) 1 4 (by norm_num) hsl
    (by norm_num [normalH])).2 one_pos
  have b : 1 ∈ activeL (normalH.b (fun _ => 1) (fun _ => 1)) 1 := by
    rw [a.1]
    norm_num [normalH]
  norm_num [activeL,normalH] at b

noncomputable def recLinear (a b x : ℝ) := -(a/x+b*x)/2
def claim_43 : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b →
  let z := Real.sqrt (a/b)
  0 < z ∧ recLinear a b z = -Real.sqrt (a*b) ∧
    ∀ x, 0 < x → recLinear a b x ≤ recLinear a b z
theorem prove_claim_43 : claim_43 := by
  intro a b ha hb
  let z := Real.sqrt (a/b)
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos ha hb)
  have eq : z^2 * b = a := by
    unfold z
    rw [Real.sq_sqrt (div_pos ha hb).le, div_mul_cancel₀ _ hb.ne']
  have root : Real.sqrt (a*b) = z*b := by
    have eq' : a*b = (z*b)^2 := by rw [mul_pow]; linarith [congrArg (· * b) eq]
    rw [eq',Real.sqrt_sq (mul_pos hz hb).le]
  have he : recLinear a b z = -Real.sqrt (a*b) := by
    rw [root,recLinear]
    field_simp
    linarith
  refine ⟨hz,he, fun x hx => ?_⟩
  change recLinear a b x ≤ recLinear a b z
  rw [he,root,recLinear]
  field_simp
  linarith [mul_nonneg hb.le (sq_nonneg (x-z))]

noncomputable def aValue (q r s c d l : ℝ) :=
  (r^2/s-q)/(2*l) + l/2*(c^2/s-d) - r*c/s
noncomputable def byCasesL (q r s c d l : ℝ) :=
  if 0 < l*c-r then aValue q r s c d l else recLinear q d l

def selectL (q r s c d l : ℝ) (weak : Bool) :=
  0 < s ∧ 0 ≤ (q-r^2/s)/(d-c^2/s) ∧ d-c^2/s ≠ 0 ∧
  ∃ a b : ℝ,
    nearest (Real.sqrt ((q-r^2/s)/(d-c^2/s))) (activeL r c) a ∧
    nearest (Real.sqrt (q/d)) (inactiveL r c) b ∧
    0 < a ∧ 0 < b ∧
    l = if (if weak then aValue q r s c d a ≥ recLinear q d b
                        else aValue q r s c d a > recLinear q d b) then a else b

def maxL (q r s c d l : ℝ) :=
  0 < l ∧ ∀ t : ℝ, 0 < t → byCasesL q r s c d t ≤ byCasesL q r s c d l

def claim_10 : Prop :=
  ∀ (n : ℕ) (H : MetricH n) (u v : Vec n) (c d : ℝ), 0 < d → strictOK H v c d →
  let q := H.b u u
  let r := H.b u v
  let s := H.b v v
  ∃ (x : Vec n) (l t : ℝ), maxL q r s c d l ∧ t = nu r s c l ∧
    x = (-(1/l)) • (u + t • v) ∧
    leastAt (fun y => H.b v y + c ≤ 0 ∧ inside H d y) (H.b u) x ∧
    selectL q r s c d l false

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have hs : strictOK normalH (fun _ => 1) (1/2) 1 :=
    ⟨fun _ => -3/4,by norm_num [normalH],by norm_num [normalH]⟩
  obtain ⟨x,l,t,hh,_⟩ := h 1 normalH (fun _ => -1) (fun _ => 1) (1/2) 1 one_pos hs
  have hl := hh.1
  have hw := hh.2 (l/2) (half_pos hl)
  norm_num [normalH,byCasesL,aValue,show 0 < l/2*(1/2)-(-1) by linarith,
    show 0 < l*(1/2)-(-1) by linarith] at hw
  try split_ifs at hw
  all_goals norm_num at hw <;> linarith

def claim_44 : Prop :=
  ∀ (n : ℕ) (H : MetricH n) (u v : Vec n) (c d : ℝ), 0 < d → strictOK H v c d →
  let q := H.b u u
  let r := H.b u v
  let s := H.b v v
  0 < s → c^2/s ≤ d →
  ∃ l, selectL q r s c d l true ∧ maxL q r s c d l

noncomputable def flatH : MetricH 2 where
  b x y := x 0 * y 0 + x 1 * y 1
  sym := by intros; ring
  linear := by intros; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  definite := by
    intro x h
    by_contra! hz
    apply h
    funext i
    fin_cases i <;> norm_num <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]

theorem refute_claim_44 : ¬ claim_44 := by
  intro h
  let v : Vec 2 := fun i => if i = 0 then 1 else 0
  have hs : strictOK flatH v (-1) 4 :=
    ⟨fun _ => 0,by norm_num [flatH],by norm_num [flatH]⟩
  obtain ⟨l,⟨_,_,_,a,b,ha,_⟩,_⟩ := h 2 flatH (fun _ => 1) v (-1) 4
    (by norm_num) hs (by norm_num [flatH,v]) (by norm_num [flatH,v])
  have z := ha.1
  norm_num [activeL,flatH,v] at z
  linarith [z.1,z.2]

def ok11 (H : MetricH n) (B : Fin m → Vec n) (c : Vec m) (d : ℝ) (x : Vec n) :=
  (∀ i, c i + H.b (B i) x ≤ 0) ∧ H.b x x / 2 ≤ d
noncomputable def displacement (u : Vec n) (B : Fin m → Vec n) (t : Vec m) :=
  u - ∑ i, t i • B i
noncomputable def proposedDual (H : MetricH n) (u : Vec n)
    (B : Fin m → Vec n) (c : Vec m) (d l : ℝ) (t : Vec m) :=
  -(H.b (displacement u B t) (displacement u B t))/(2*l) +
  (∑ i, t i * c i) - l*d/2
noncomputable def lag11 (H : MetricH n) (u : Vec n)
    (B : Fin m → Vec n) (c : Vec m) (d l : ℝ) (t : Vec m) (x : Vec n) :=
  -H.b u x + (∑ i, t i * (c i + H.b (B i) x)) + l*(H.b x x / 2 - d)
def max12 (H : MetricH n) (u : Vec n)
    (B : Fin m → Vec n) (c : Vec m) (d l : ℝ) (t : Vec m) :=
  0 < l ∧ (∀ i, 0 ≤ t i) ∧ ∀ (k : ℝ) (w : Vec m), 0 < k → (∀ i, 0 ≤ w i) →
    proposedDual H u B c d k w ≤ proposedDual H u B c d l t
def claim_20 : Prop :=
  ∀ (n m : ℕ) (H : MetricH n) (u : Vec n) (B : Fin m → Vec n) (c : Vec m)
    (d : ℝ), 0 < d → (∃ x, ok11 H B c d x) →
  ∀ (l : ℝ) (t : Vec m), 0 < l → (∀ i, 0 ≤ t i) →
    IsGLB (Set.range (lag11 H u B c d l t)) (proposedDual H u B c d l t)
def claim_21 : Prop :=
  ∀ (n m : ℕ) (H : MetricH n) (u : Vec n) (B : Fin m → Vec n) (c : Vec m)
    (d : ℝ), 0 < d → (∃ x, ok11 H B c d x) →
  ∀ (l : ℝ) (t : Vec m), max12 H u B c d l t →
    leastAt (ok11 H B c d) (fun x => -H.b u x) ((1/l) • displacement u B t)
theorem refute_claim_20 : ¬ claim_20 := by
  intro h
  have z := h 1 1 normalH (fun _ => 1) (fun _ _ => 0) (fun _ => -1) 1 one_pos
    ⟨fun _ => 0,by norm_num [ok11,normalH]⟩ 1 (fun _ => 0) one_pos (by simp)
  have e := z.1 (Set.mem_range_self (fun _ => (1 : ℝ)))
  norm_num [proposedDual,lag11,displacement,normalH] at e
theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  have sol : max12 normalH (fun _ => 1) (fun _ : Fin 1 => fun _ => 0)
      (fun _ => -1) 1 1 (fun _ => 0) := by
    refine ⟨one_pos,fun _ => le_rfl,fun k w hk hw => ?_⟩
    norm_num [proposedDual,displacement,normalH]
    field_simp
    linarith [sq_nonneg (k-1),mul_nonneg hk.le (hw 0)]
  have z := h 1 1 normalH (fun _ => 1) (fun _ _ => 0) (fun _ => -1) 1 one_pos
    ⟨fun _ => 0,by norm_num [ok11,normalH]⟩ 1 (fun _ => 0) sol
  have e := z.2 (fun _ => 5/4) (by norm_num [ok11,normalH])
  norm_num [displacement,normalH] at e

def claim_18 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (n : ℕ) (F : Vec n → Proc M) (x : Vec n)
    (L : Vec n →L[ℝ] ℝ), (∀ᶠ y in 𝓝 x, covered (F x) (F y)) →
    HasFDerivAt (fun y => rel (F x) (F y)) L x →
    rel (F x) (F x) = 0 ∧ L = 0

theorem prove_claim_18 : claim_18 := by
  intro S A _ _ M n F x L hc h
  have hh : rel (F x) (F x) = 0 := relSelf rfl
  have hmin : IsLocalMin (fun y => rel (F x) (F y)) x := by
    exact hc.mono fun y hy => hh.le.trans (klChain hy).2.2
  exact ⟨hh,hmin.hasFDerivAt_eq_zero h⟩

def claim_14 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : Env S A) (n : ℕ) (F : Vec n → Proc M) (x : Vec n)
    (R : Pay S A) (v : S → ℝ), valOf (F x) R v →
    (∀ s a, DifferentiableAt ℝ (fun y => ((F y).pol s).w a) x) →
    Asymptotics.IsLittleO (𝓝 x)
      (fun y => income (F y) R - income (F x) R - adv (F x) (F y) R v / (1-M.g))
      (fun y => y-x)

noncomputable def energy (x : Vec n) := ∑ i, (x i)^2
noncomputable def linObj (g x : Vec n) := ∑ i, g i * x i
def claim_13 : Prop :=
  ∀ (n : ℕ) (g : Vec n) (d : ℝ), 0 < d →
  ∃ r : ℝ, 0 < r ∧ (0 < energy g → r = d / Real.sqrt (energy g)) ∧
    energy (r • g) ≤ d^2 ∧
    ∀ x, energy x ≤ d^2 → linObj g x ≤ linObj g (r • g)

theorem prove_claim_13 : claim_13 := by
  intro n g d hd
  rcases (show 0 ≤ energy g from Finset.sum_nonneg fun i _ => sq_nonneg _).eq_or_lt with h|h
  · have hz : g = 0 := by
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (g j))).mp h.symm i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    subst g
    refine ⟨1,one_pos,?_,?_,?_⟩ <;> simp [linObj,energy,sq_nonneg]
  let r := d / Real.sqrt (energy g)
  have hr : 0 < r := div_pos hd (Real.sqrt_pos.mpr h)
  have he : r^2 * energy g = d^2 := by
    unfold r
    rw [div_pow,Real.sq_sqrt h.le,div_mul_cancel₀ _ h.ne']
  refine ⟨r,hr,fun _ => rfl,?_,?_⟩
  · simp only [energy,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    exact he.le
  intro x hx
  have hh := Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (r*g i-x i)
  have ha : 0 ≤ r^2 * energy g - 2*r*linObj g x + energy x := by
    simp only [energy,linObj,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    convert hh using 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hb : linObj g (r • g) = r * energy g := by
    rw [linObj,energy,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul]; ring
  rw [hb]
  apply le_of_mul_le_mul_left _ hr
  linarith

def claim_19 : Prop :=
  ∀ (n : ℕ) (Ω : Type) (E : (Ω → ℝ) → ℝ) (score : Ω → Vec n),
    (∀ f, (∀ ω, 0 ≤ f ω) → 0 ≤ E f) →
    (∀ z, 0 ≤ E (fun ω => (linObj (score ω) z)^2)) ∧
    ∀ (H : MetricH n) (m : ℕ) (B : Fin m → Vec n) (c : Vec m) (d : ℝ)
      (u : Vec n), 0 < d →
      Convex ℝ {x | ok11 H B c d x} ∧
        ∀ (x y : Vec n) (a b : ℝ), H.b u (a • x + b • y) = a * H.b u x + b * H.b u y

theorem prove_claim_19 : claim_19 := by
  intro n Ω E score h
  refine ⟨fun z => h _ (fun _ => sq_nonneg _), fun H m B c d u hd =>
    ⟨?_,fun x y a b => H.linear u x y a b⟩⟩
  intro x hx y hy a b ha hb hs
  refine ⟨fun i => ?_,?_⟩
  · rw [H.linear]
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hx.1 i),
      mul_nonpos_of_nonneg_of_nonpos hb (hy.1 i),congrArg (· * c i) hs]
  have z := diagH H ((1:ℝ) • x + (-1:ℝ) • y)
  rw [H.linear,H.sym _ x,H.sym _ y,H.linear,H.linear,H.sym y x] at z
  rw [H.linear,H.sym _ x,H.sym _ y,H.linear,H.linear,H.sym y x]
  linarith [mul_nonneg (mul_nonneg ha hb) z, mul_le_mul_of_nonneg_left hx.2 ha,
    mul_le_mul_of_nonneg_left hy.2 hb,congrArg (· * (a * H.b x x)) hs,
    congrArg (· * (b * H.b y y)) hs,congrArg (· * d) hs]

def claim_22 : Prop :=
  ∀ (n : ℕ) (H : MetricH n) (v : Vec n) (d : ℝ), 0 < d → 0 < H.b v v →
  let r := Real.sqrt (2*d/H.b v v)
  let x := (-r) • v
  H.b x x / 2 = d ∧
  (∀ y, H.b y y / 2 ≤ d → H.b v x ≤ H.b v y) ∧
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ (c : ℝ) (y : Vec n), r*H.b v v-η < c → c ≤ r*H.b v v →
    c+H.b v y ≤ 0 → H.b y y/2 ≤ d → H.b (y-x) (y-x) < ε^2

theorem prove_claim_22 : claim_22 := by
  intro n H v d hd hs
  let r := Real.sqrt (2*d/H.b v v)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have q : r^2 * H.b v v = 2*d := by
    unfold r
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hs.ne']
  have eq (y : Vec n) : H.b (y - (-r) • v) (y - (-r) • v) =
      H.b y y + 2*r*H.b v y + 2*d := by
    rw [neg_smul,sub_neg_eq_add,show y + r • v = (1:ℝ) • y + r • v by simp,
      H.linear,H.sym _ y,H.sym _ v,H.linear,H.linear,H.sym y v]
    linarith
  change H.b ((-r) • v) ((-r) • v)/2 = d ∧ _
  refine ⟨by rw [sideH,neg_sq,q];ring,?_,?_⟩
  · intro y hy
    change H.b v ((-r) • v) ≤ H.b v y
    rw [scaledH]
    apply le_of_mul_le_mul_left _ hr
    have a := diagH H (y-(-r) • v)
    rw [eq] at a
    linarith
  · intro ε hε
    refine ⟨ε^2/(2*r),by positivity,fun c y hc _ hb hy => ?_⟩
    change r*H.b v v - ε^2/(2*r) < c at hc
    have hc' := (lt_div_iff₀ (by positivity : 0 < 2*r)).mp (show r*H.b v v - c < ε^2/(2*r) by linarith)
    change H.b (y - (-r) • v) (y - (-r) • v) < _
    rw [eq]
    linarith [mul_nonpos_of_nonneg_of_nonpos hr.le hb]

def tests : List (ℕ × ℕ × Bool × ℕ) :=
  [(9,2,true,5),(32,8,true,10),(102,10,true,10),(9,2,false,5),(32,8,false,10)]
def claim_51 : Prop :=
  tests.length = 5 ∧
  ∀ n m : ℕ, ∀ t : Bool, ∀ k : ℕ,
    (n,m,t,k) ∈ tests ↔
      ((n,m) = (9,2) ∨ (n,m) = (32,8) ∨ (n,m) = (102,10)) ∧
      (n = 102 → t = true) ∧ k = if n = 9 then 5 else 10
theorem prove_claim_51 : claim_51 := by
  refine ⟨rfl,fun n m t k => ?_⟩
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> simp
  · rintro ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩),ht,rfl⟩ <;> cases t <;> simp_all

def claim_52 : Prop :=
  ∀ (r b : ℝ), (r,b) ∈ ([(15,2.5),(10,3),(10,2.5)] : List (ℝ × ℝ)) →
    0 < b ∧ b < r ∧
    ∀ x : ℝ, (if b < |x| then (1:ℝ) else 0) = 0 ↔ -b ≤ x ∧ x ≤ b
theorem prove_claim_52 : claim_52 := by
  intro r b h
  refine ⟨?_,?_,fun x => ?_⟩
  · simp at h
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  · simp at h
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  · simp [abs_le]

abbrev Setting := ℕ × ℕ × ℕ × ℝ × Option (ℕ × ℕ × ℝ) × ℝ
noncomputable def settings : List Setting :=
  [(50000,50,65,5,some (5,25,1),1),(100000,500,500,10,some (20,25,1),0.5),
   (50000,1000,1000,10,some (20,25,1),0.5),(50000,15,15,0.1,none,1),
   (100000,500,500,0.2,some (20,10,0.01),0.5)]
def claim_53 : Prop :=
  ∀ (b a z : ℕ) (d : ℝ) (m : Option (ℕ × ℕ × ℝ)) (l : ℝ),
    (b,a,z,d,m,l) ∈ settings →
    (m = none ↔ d = 0.1) ∧ (l = 1 ↔ z ≤ 65) ∧ (l = 0.5 ↔ 500 ≤ z) ∧
    ∀ t k α, m = some (t,k,α) → α = if d = 0.2 then 0.01 else 1
theorem prove_claim_53 : claim_53 := by
  intro b a z d m l h
  simp only [settings,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
    <;> norm_num

def claim_54 : Prop :=
  ∀ (d a : ℝ) (rate cost t : ℕ → ℝ), (∀ k, rate k = a) →
    ((∀ k, t (k+1) = max (t k + rate k * (cost k - d)) 0) ↔
      ∀ k, t (k+1) = max (t k + a * (cost k - d)) 0)
theorem prove_claim_54 : claim_54 := by
  intro d a rate cost t h
  simp_rw [h]

theorem prove_claim_14 : claim_14 := by
  intro S A _ _ M n F x R v hv hf
  let Z : Vec n → ℝ := fun y => ∑ i, ∑ j, ‖((F y).pol i).w j - ((F x).pol i).w j‖
  have zbig : Asymptotics.IsBigO (𝓝 x) Z (fun y => y-x) := by
    let D := fun (i : S) (j : A) (y : Vec n) => ‖((F y).pol i).w j - ((F x).pol i).w j‖
    have h : ∀ i j, Asymptotics.IsBigO (𝓝 x) (D i j) (fun y => y-x) :=
      fun i j => (hf i j).isBigO_sub.norm_left
    have a : Asymptotics.IsBigO (𝓝 x) (∑ i, ∑ j, D i j) (fun y => y-x) :=
      Asymptotics.IsBigO.sum fun i _ => Asymptotics.IsBigO.sum fun j _ => h i j
    have he : Z = ∑ i, ∑ j, D i j := by
      funext y
      simp only [Finset.sum_apply,D,Z]
    rw [he]
    exact a
  have yz : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun y => y) (𝓝 x) (𝓝 x)).sub (tendsto_const_nhds (x := x))
  have zs : Asymptotics.IsLittleO (𝓝 x) (fun y => Z y * Z y) (fun y => y-x) := by
    have zz := zbig.trans_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).mpr yz)
    have a := zbig.norm_right.mul_isLittleO zz
    simpa using a
  refine Asymptotics.IsBigO.trans_isLittleO ?_ zs
  refine Asymptotics.IsBigO.of_bound (4*M.g*cap M R v/(1-M.g)^2)
    (Filter.Eventually.of_forall fun y => ?_)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ (tv (F x) (F y)) (nnLaw (F x).d)
  obtain ⟨e,he⟩ := peakEx (F y) R v
  have hh := prove_claim_15 S A M (F x) (F y) R v e (cap M R v) (tv (F x) (F y) i)
    hv he (capAt M R v) ⟨⟨i,rfl⟩,by rintro _ ⟨t,rfl⟩; exact hi t (Finset.mem_univ t)⟩
  have b : 0 ≤ tv (F x) (F y) i :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have h : tv (F x) (F y) i ≤ Z y := by
    unfold Z
    refine le_trans ?_ (Finset.single_le_sum
      (fun s _ => Finset.sum_nonneg fun a _ => norm_nonneg (((F y).pol s).w a - ((F x).pol s).w a))
        (Finset.mem_univ i))
    simp only [tv,ell,Pi.sub_apply,Real.norm_eq_abs] at b ⊢
    linarith
  change ‖income (F y) R - income (F x) R - adv (F x) (F y) R v / (1-M.g)‖ ≤
    4*M.g*cap M R v/(1-M.g)^2 * ‖Z y * Z y‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs (Z y * Z y),abs_of_nonneg (mul_self_nonneg (Z y))]
  refine hh.2.2.trans ?_
  rw [← sq (Z y),mul_div_right_comm]
  have hp := M.pos
  have hn := (peakNN he).trans (peakCap he)
  gcongr

end Audit.A10246
