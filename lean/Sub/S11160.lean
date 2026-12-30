import Audit.A11130
import Audit.A11130s1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11160

open Finset Audit.A11130 Audit.A11130s1
open scoped Classical
variable {r : ℕ}
theorem step159 (d : Fin (r+1) → ℕ) (i : Fin r) :
    ∏ j ∈ Iio i.succ, d j = d 0 * ∏ j ∈ Iio i, d j.succ := by
  have e {s} (t : Fin s) : Iio t = univ.filter (fun x => x < t) := by ext; simp
  rw [e,e,prod_filter,prod_filter,Fin.prod_univ_succ]
  simp only [Fin.succ_pos,ite_true,Fin.succ_lt_succ_iff]

theorem lab159 (d : Fin r → ℕ) (a : Tuples d) :
    (moneLabel d a).val = serial d a := by
  induction r with
  | zero =>
    have h := (moneLabel d a).isLt
    simp at h
    simp [serial]; omega
  | succ n ih =>
    let f (i : Fin n) := d i.succ
    let b : Tuples f := fun i => a i.succ
    have s : serial d a = (a 0).val + serial f b * d 0 := by
      unfold serial
      rw [Fin.sum_univ_succ,sum_mul]
      have v : Iio (0:Fin (n+1)) = ∅ := by ext; simp
      rw [v,prod_empty,mul_one]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [step159]
      unfold f b
      ring
    rw [s,←ih f b,moneLabel]
    simp [finProdFinEquiv,Fin.consEquiv,f,b,mul_comm]
    exact .inl rfl
def mass159 (d : Fin r → ℕ) (w : Tuples d → ℕ) (i : Fin r) : ZMod (d i) :=
  ∑ a : Tuples d, w a • ((a i).val : ZMod (d i))
def tot159 (d : Fin r → ℕ) (w : Tuples d → ℕ) (i : Fin r) : ℕ :=
  ∑ a : Tuples d, (a i).val * w a
def C159 (d : Fin r → ℕ) :=
  ∀ w : Tuples d → ℕ, (∀ i, mass159 d w i = 0) ↔
    ∀ i, Nat.ModEq (d i) (tot159 d w i) 0

theorem drop159 (d : Fin (r+1) → ℕ) (h : d 0 = 1)
    (p : C159 (fun i : Fin r => d i.succ)) : C159 d := by
  let f (i : Fin r) := d i.succ
  let E : Tuples d ≃ Tuples f :=
    { toFun := fun a i => a i.succ
      invFun := fun b => Fin.cons (α:=fun i => Fin (d i)) ⟨0,by omega⟩ b
      left_inv := by
        intro a
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          have ha := (a 0).isLt
          apply Fin.ext
          change 0 = _
          omega
        · simp
      right_inv := by intro b; funext i; simp }
  intro w
  let v := w ∘ E.symm
  have g (i : Fin r) : mass159 d w i.succ = mass159 f v i := by
    have hi := E.sum_comp (fun b => v b • ((b i).val : ZMod (f i)))
    simp only [v,Function.comp_apply,Equiv.symm_apply_apply] at hi
    exact hi
  have k (i : Fin r) : tot159 d w i.succ = tot159 f v i := by
    have hi := E.sum_comp (fun b => (b i).val * v b)
    simp only [v,Function.comp_apply,Equiv.symm_apply_apply] at hi
    exact hi
  have g0 : mass159 d w 0 = 0 := by
    have : Subsingleton (ZMod (d 0)) := by rw [h]; infer_instance
    exact Subsingleton.elim _ _
  have k0 : Nat.ModEq (d 0) (tot159 d w 0) 0 := Nat.modEq_zero_iff_dvd.mpr (by rw [h];exact one_dvd _)
  constructor
  · intro a
    have u := (p v).mp (fun i => (g i).symm.trans (a i.succ))
    intro i
    cases i using Fin.cases with
    | zero => exact k0
    | succ i => rw [k]; exact u i
  · intro a
    have u := (p v).mpr (fun i => by have t := a i.succ;rw [k] at t; exact t)
    intro i
    cases i using Fin.cases with
    | zero => exact g0
    | succ i => rw [g];exact u i
theorem all159 (w : ∀ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) →
    (∀ i j, i ≤ j → d i ∣ d j) → C159 d)
    (d : Fin r → ℕ) (hp : ∀ t, 0 < d t) (hd : ∀ i j, i < j → d i ∣ d j) : C159 d := by
  have D : ∀ i j, i ≤ j → d i ∣ d j := by
    intro i j l
    rcases l.eq_or_lt with rfl|l
    · exact dvd_refl _
    · exact hd _ _ l
  induction r with
  | zero => exact w _ d (fun i => Fin.elim0 i) D
  | succ n ih =>
    by_cases h : d 0 = 1
    · apply drop159 d h
      exact ih (fun i => d i.succ) (fun i => hp _)
        (fun i j h => hd _ _ (Fin.succ_lt_succ_iff.mpr h))
        (fun i j h => D _ _ (Fin.succ_le_succ_iff.mpr h))
    · refine w _ d ?_ D
      intro i
      have m : d 0 ≤ d i := Nat.le_of_dvd (hp _) (D 0 i (Fin.zero_le _))
      have := hp 0
      omega
theorem group159 (d : Fin r → ℕ) (y : ℕ → ℕ) (i : Fin r) :
    digitSum d y i = ∑ a : Tuples d, (a i).val * y (serial d a) := by
  unfold digitSum
  simp_rw [mul_sum]
  simp_rw [sum_filter]
  rw [sum_comm]
  simp


theorem allWeights159 (h : Audit.A11130s1.claim_1)
    (r : ℕ) (d : Fin r → ℕ) (hp : ∀ t, 1 < d t) (hd : ∀ i j, i ≤ j → d i ∣ d j) : C159 d := by
  intro w
  let y (n : ℕ) := if j : n < ∏ i, d i then w ((moneLabel d).symm ⟨n,j⟩) else 0
  have e (a : Tuples d) : y (serial d a) = w a := by
    rw [←lab159]
    simp [y]
  have k := h r d hp hd y
  rw [funext_iff] at k
  simp only [sigmaT,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,group159,e] at k
  exact k

theorem solution : Audit.A11130.claim_1 ↔ Audit.A11130s1.claim_1 := by
  constructor
  · intro h r d hp hd y
    have p : ∀ i, 0 < d i := fun i => Nat.zero_lt_of_lt (hp i)
    have k := h r d p (fun i j j' => hd _ _ j'.le) (fun a => y a.val)
    simp only [lab159] at k
    exact k
  · intro h r d hp hd y
    have k := all159 (allWeights159 h) d hp hd (fun a => y (moneLabel d a))
    rw [funext_iff]
    have E (i : Fin r) : (∑ j : Fin (d i), j.val *
        ∑ a : moneDigits d with a i = j, y (moneLabel d a)) =
        tot159 d (fun a => y (moneLabel d a)) i := by
      unfold tot159
      simp_rw [mul_sum,sum_filter]
      rw [sum_comm]
      simp
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,E]
    exact k

end Sub.S11160
