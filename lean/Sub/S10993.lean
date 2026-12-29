import Mathlib
import Audit.A8974

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10993

open Audit.A8974 Polynomial
open scoped Classical

def cpBad (p j c v : ℕ) : ℕ := if p = 0 ∧ j = 0 ∧ c = v then 1 else 0
def cpDes (p j c v : ℕ) : ℕ := if c > v ∨ c = v ∧ p > j then 1 else 0

noncomputable def cpT (p j c v : ℕ) : Polynomial (Polynomial ℕ) :=
  X ^ cpBad p j c v * C (X ^ cpDes p j c v)

noncomputable def cpF (r : ℕ) (P : ℕ → Prop) : ℕ → ℕ → ℕ → Polynomial (Polynomial ℕ)
  | 0, _, c => if P c then C (X ^ (if 0 < c then 1 else 0 : ℕ)) else 0
  | n+1, p, c => ∑ j : Fin (n+1), ∑ v : Fin r, cpT p j c v * cpF r P n j v

def cpAt {n r : ℕ} (w : ColoredPerm n r) (p c : ℕ) (i : Fin n) : Prop :=
  if i.val = 0 then (w.1 i).val = 0 ∧ p = 0 ∧ c = (w.2 i).val else isBad w (w.1 i)

noncomputable def cpB {n r : ℕ} (w : ColoredPerm n r) (p c : ℕ) : ℕ :=
  (Finset.univ.filter (cpAt w p c)).card

def cpD {n r : ℕ} (w : ColoredPerm n r) (p c : ℕ) : ℕ :=
  (if h : 0 < n then cpDes p (w.1 ⟨0,h⟩).val c (w.2 ⟨0,h⟩).val
    else if 0 < c then 1 else 0) + coloredDes w

def cpLast {n r : ℕ} (w : ColoredPerm n r) (c : ℕ) : ℕ :=
  if n = 0 then c else lastColor w.2

def CpLink {n r : ℕ} (w : ColoredPerm n r) (j : Fin (n+1)) (v : Fin r)
    (u : ColoredPerm (n+1) r) : Prop :=
  u.1 0 = j ∧ u.2 0 = v ∧ (∀ i : Fin n, u.1 i.succ = j.succAbove (w.1 i)) ∧
    (∀ i : Fin n, u.2 i.succ = w.2 i)

theorem cpEquiv (n r : ℕ) :
    ∃ e : (Fin (n+1) × Fin r × ColoredPerm n r) ≃ ColoredPerm (n+1) r,
      ∀ j v w, CpLink w j v (e (j,v,w)) := by
  have hperm : ∃ e : (Fin (n+1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n+1)),
      ∀ j π, e (j,π) 0 = j ∧ ∀ i : Fin n, e (j,π) i.succ = j.succAbove (π i) := by
    cases n with
    | zero =>
      refine ⟨Equiv.Perm.decomposeFin.symm,fun j π => ⟨by omega,?_⟩⟩
      exact fun i => Fin.elim0 i
    | succ n =>
      exact ⟨Equiv.Perm.decomposeFin'.symm,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩
  obtain ⟨e,he⟩ := hperm
  let g := ((Equiv.prodAssoc (Fin (n+1)) (Fin r) (ColoredPerm n r)).symm.trans
    (Equiv.prodProdProdComm _ _ (Equiv.Perm (Fin n)) (Fin n → Fin r))).trans
      (e.prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => Fin r)))
  refine ⟨g,?_⟩
  intro j v w
  refine ⟨(he j w.1).1,?_,(he j w.1).2,?_⟩ <;> simp [g]

def cpStep {n r : ℕ} (w : ColoredPerm n r) (i : Fin n) : ℕ :=
  if colColor w.2 i.castSucc > colColor w.2 i.succ ∨
      (colColor w.2 i.castSucc = colColor w.2 i.succ ∧
        colVal w.1 i.castSucc > colVal w.1 i.succ) then 1 else 0

theorem cpStepSum {n r : ℕ} (w : ColoredPerm n r) :
    coloredDes w = ∑ i, cpStep w i := by
  simp only [coloredDes, cpStep, Finset.sum_boole, Nat.cast_id]

theorem cpStepLast {n r : ℕ} (w : ColoredPerm (n+1) r) :
    cpStep w (Fin.last n) = if 0 < (w.2 (Fin.last n)).val then 1 else 0 := by
  have hi := (w.1 ⟨n,Nat.lt_succ_self n⟩).isLt
  simp [cpStep,colColor,colVal,Fin.last,not_lt.mpr hi.le]

theorem cpStepCast {n r : ℕ} (w : ColoredPerm (n+1) r) (i : Fin n) :
    cpStep w i.castSucc = cpDes (w.1 i.castSucc).val (w.1 i.succ).val
      (w.2 i.castSucc).val (w.2 i.succ).val := by
  simp [cpStep,colColor,colVal,cpDes, i.isLt]
  rfl

theorem cpStepTail {n r : ℕ} (w : ColoredPerm n r) (j : Fin (n+1)) (v : Fin r)
    (u : ColoredPerm (n+1) r) (h : CpLink w j v u) (i : Fin n) :
    cpStep u i.succ = cpStep w i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.succ_last,cpStepLast,cpStepLast,← Fin.succ_last,h.2.2.2]
    · rw [Fin.succ_castSucc,cpStepCast,cpStepCast,Fin.castSucc_succ,h.2.2.1,
        h.2.2.1,h.2.2.2,h.2.2.2]
      simp [cpDes,Fin.succAbove_lt_succAbove_iff]

theorem cpStepHead {n r : ℕ} (w : ColoredPerm n r) (j : Fin (n+1)) (v : Fin r)
    (u : ColoredPerm (n+1) r) (h : CpLink w j v u) :
    cpStep u 0 = if h' : 0 < n then cpDes j (w.1 ⟨0,h'⟩).val v (w.2 ⟨0,h'⟩).val
      else if 0 < (v:ℕ) then 1 else 0 := by
  cases n with
  | zero => simpa [h.2.1] using cpStepLast u
  | succ n =>
    rw [← Fin.castSucc_zero,cpStepCast,Fin.castSucc_zero,h.1,h.2.1,h.2.2.1,h.2.2.2]
    simp [cpDes, Fin.succAbove_lt_iff]
    rfl

theorem cpDesLink {n r : ℕ} (w : ColoredPerm n r) (j : Fin (n+1)) (v : Fin r)
    (u : ColoredPerm (n+1) r) (h : CpLink w j v u) (p c : ℕ) :
    cpD u p c = cpDes p j c v + cpD w j v ∧ cpLast u c = cpLast w v := by
  constructor
  · unfold cpD
    rw [dite_eq_left (Nat.zero_lt_succ n),cpStepSum u,Fin.sum_univ_succ,cpStepHead w j v u h,
      cpStepSum w]
    have ht := cpStepTail w j v u h
    simp only [ht]
    change cpDes p (u.1 0) c (u.2 0) + _ = _
    rw [h.1,h.2.1]
  · cases n with
    | zero =>
      simp [cpLast,lastColor]
      exact congrArg Fin.val h.2.1
    | succ n =>
      simp [cpLast,lastColor]
      exact congrArg Fin.val (h.2.2.2 (Fin.last n))

def cpSuffix {n r : ℕ} (w : ColoredPerm n r) (i : Fin n) : Prop :=
  ∀ k : Fin n, i < k → w.1 i < w.1 k

theorem cpSuffixAt {n r : ℕ} (w : ColoredPerm n r) (i : Fin n) :
    (∀ k : ℕ, i.val + 1 < k → k ≤ n → valueAt w.1 (i.val + 1) < valueAt w.1 k) ↔
      cpSuffix w i := by
  constructor
  · intro h k hk
    have a := h (k.val + 1) (Nat.succ_lt_succ hk) k.isLt
    simp only [valueAt, dite_eq_left i.isLt, dite_eq_left k.isLt, Nat.add_lt_add_iff_right] at a
    exact a
  · intro h k hk kn
    cases k with
    | zero => omega
    | succ k =>
      have lk : k < n := by omega
      have a := h ⟨k,lk⟩ (show i.val < k by omega)
      simp only [valueAt, dite_eq_left i.isLt, dite_eq_left lk, Nat.add_lt_add_iff_right]
      exact a

theorem cpSuffixFirst {n r : ℕ} (w : ColoredPerm n r) (i : Fin n) (hi : i.val = 0) :
    cpSuffix w i ↔ (w.1 i).val = 0 := by
  constructor
  · intro h
    let z : Fin n := ⟨0,by omega⟩
    let k := w.1.symm z
    have e : (w.1 k).val = 0 := by simp [k,z]
    rcases eq_or_ne i k with e' | e'
    · exact e' ▸ e
    · have hlt : i < k := by omega
      have := h k hlt
      omega
  · intro h k hk
    have ne := w.1.injective.ne hk.ne
    omega

theorem cpIsBadFirst {n r : ℕ} (w : ColoredPerm n r) (i : Fin n) (hi : i.val = 0) :
    isBad w (w.1 i) ↔ (w.1 i).val = 0 ∧ (w.2 i).val = 0 := by
  have base : ∀ k : ℕ, 0 < k → k ≤ n → valueAt w.1 0 < valueAt w.1 k := by
    intro k hk kn
    cases k with
    | zero => omega
    | succ k => simp [valueAt,show k < n by omega]
  simp only [isBad, Equiv.symm_apply_apply, Nat.add_sub_cancel, cpSuffixAt, cpSuffixFirst w i hi]
  rw [show colorAt w.2 (i.val+1) = (w.2 i).val by simp [colorAt,i.isLt],hi]
  simp [colorAt]
  exact fun _ _ => base

theorem cpIsBadNext {n r : ℕ} (w : ColoredPerm n r) (i k : Fin n) (hk : k.val+1 = i.val) :
    isBad w (w.1 i) ↔ cpSuffix w i ∧ cpSuffix w k ∧ (w.2 i).val = (w.2 k).val := by
  simp only [isBad, Equiv.symm_apply_apply, Nat.add_sub_cancel, cpSuffixAt]
  rw [show colorAt w.2 (i.val+1) = (w.2 i).val by simp [colorAt,i.isLt], ← hk, cpSuffixAt]
  simp [colorAt,k.isLt]

theorem cpSuffixLink {n r : ℕ} (w : ColoredPerm n r) (j : Fin (n+1)) (v : Fin r)
    (u : ColoredPerm (n+1) r) (h : CpLink w j v u) (i : Fin n) :
    cpSuffix u i.succ ↔ cpSuffix w i := by
  constructor
  · intro hm k hk
    have a := hm k.succ (Fin.succ_lt_succ_iff.mpr hk)
    rwa [h.2.2.1, h.2.2.1, Fin.succAbove_lt_succAbove_iff] at a
  · intro hm k
    refine Fin.cases ?_ (fun t ht => ?_) k
    · intro hf
      exact ((Fin.not_lt_zero _) hf).elim
    · rw [h.2.2.1, h.2.2.1, Fin.succAbove_lt_succAbove_iff]
      exact hm t (Fin.succ_lt_succ_iff.mp ht)

theorem cpAtLink {n r : ℕ} (w : ColoredPerm n r) (j : Fin (n+1)) (v : Fin r)
    (u : ColoredPerm (n+1) r) (h : CpLink w j v u) (p c : ℕ) (i : Fin n) :
    cpAt u p c i.succ ↔ cpAt w j v i := by
  unfold cpAt
  rw [ite_eq_right (show i.succ.val ≠ 0 by simp)]
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi, cpIsBadNext u i.succ 0 (by simp [hi]), cpSuffixLink w j v u h,
      cpSuffixFirst w i hi, cpSuffixFirst u 0 rfl, h.1, h.2.1, h.2.2.2]
    simp [eq_comm]
  · let k : Fin n := ⟨i.val-1, by omega⟩
    have hk : k.val+1 = i.val := Nat.sub_add_cancel (by omega)
    rw [ite_eq_right hi,cpIsBadNext w i k hk,cpIsBadNext u i.succ k.succ (by simp [hk]),
      cpSuffixLink w j v u h,cpSuffixLink w j v u h,h.2.2.2,h.2.2.2]

theorem cpBSum {n r : ℕ} (w : ColoredPerm n r) (p c : ℕ) :
    cpB w p c = ∑ i : Fin n, if cpAt w p c i then (1:ℕ) else 0 := by
  rw [Finset.sum_boole,Nat.cast_id]
  rfl

noncomputable def badCount {n r : ℕ} (w : ColoredPerm n r) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => isBad w i)).card

theorem cpBadZero {n r : ℕ} (w : ColoredPerm n r) : cpB w 0 0 = badCount w := by
  have count : badCount w = ∑ i : Fin n, if isBad w i then (1:ℕ) else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]
    rfl
  rw [count,← Equiv.sum_comp w.1 (fun i => if isBad w i then (1:ℕ) else 0),cpBSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : cpAt w 0 0 i ↔ isBad w (w.1 i) := by
    by_cases hi : i.val = 0
    · rw [cpIsBadFirst w i hi,cpAt,ite_eq_left hi]
      simp [eq_comm]
    · rw [cpAt,ite_eq_right hi]
  simp only [eq]

theorem cpBadLink {n r : ℕ} (w : ColoredPerm n r) (j : Fin (n+1)) (v : Fin r)
    (u : ColoredPerm (n+1) r) (h : CpLink w j v u) (p c : ℕ) :
    cpB u p c = cpBad p j c v + cpB w j v := by
  rw [cpBSum,Fin.sum_univ_succ,cpBSum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · simp [cpAt,cpBad,h.1,h.2.1,and_left_comm]
  · simp only [cpAtLink w j v u h]

theorem cpDMatch (p j q i c v : ℕ) (hz : (p = 0 ∧ j = 0) ↔ (q = 0 ∧ i = 0))
    (ho : p > j ↔ q > i) : cpT p j c v = cpT q i c v := by
  unfold cpT cpBad cpDes
  simp only [← and_assoc, hz, ho]

theorem cpDBalance (m p j c v : ℕ) (hp : p ≤ m+1) (hj : j < m) :
    (if p = 0 then cpT 0 j c v else 0) +
      ((m-j) • cpT p j c v + j • cpT p (j+1) c v) =
    (m+1-p) • cpT p j c v + (p-1) • cpT (p-1) j c v := by
  by_cases h : p = 0
  · subst p
    by_cases h' : j = 0
    · subst j
      simp [add_mul, add_comm]
    rw [cpDMatch 0 (j+1) 0 j c v (by omega) (by omega), ← add_smul,
      Nat.sub_add_cancel hj.le]
    simp [add_mul, add_comm]
  rw [ite_eq_right h, zero_add]
  by_cases h' : p = j+1
  · subst p
    rw [show m + 1 - (j + 1) = m - j by omega, Nat.add_sub_cancel]
    by_cases hj' : j = 0
    · simp [hj']
    rw [cpDMatch (j+1) (j+1) j j c v (by omega) (by omega)]
  rw [cpDMatch p (j+1) p j c v (by omega) (by omega),
    cpDMatch (p-1) j p j c v (by omega) (by omega),
    ← add_smul, ← add_smul, show m-j+j = m+1-p+(p-1) by omega]

theorem cpDT (p j c v : ℕ) :
    derivative (cpT p j c v) = if p = 0 ∧ j = 0 ∧ c = v then 1 else 0 := by
  by_cases h : p = 0 ∧ j = 0 ∧ c = v
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp [cpT, cpBad, cpDes]
  · simp [cpT, cpBad, h]

theorem cpDRange (r : ℕ) (P : ℕ → Prop) (m p c : ℕ) :
    cpF r P (m+1) p c =
    ∑ j ∈ Finset.range (m+1), ∑ v : Fin r, cpT p j c v * cpF r P m j v := by
  rw [cpF]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ v : Fin r, cpT p j c v * cpF r P m j v) _

theorem cpDStart (r : ℕ) (P : ℕ → Prop) (m p c : ℕ) (hc : c < r) :
    derivative (cpF r P (m+1) p c) =
      (if p = 0 then cpF r P m 0 c else 0) +
      ∑ j ∈ Finset.range (m+1), ∑ v : Fin r, cpT p j c v * derivative (cpF r P m j v) := by
  rw [cpDRange]
  simp only [derivative_sum, derivative_mul, Finset.sum_add_distrib, cpDT]
  congr 1
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single ⟨c,hc⟩]
    · by_cases hp : p = 0 <;> simp [hp]
    · intro i _ hi
      have he : c ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [he]
    · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem cpDShift (m p c v : ℕ) (hp : p ≤ m+1) (f d : ℕ → Polynomial (Polynomial ℕ))
    (ih : ∀ j ≤ m, d j = (m-j) • f j + (j-1) • f (j-1)) :
    (if p = 0 then ∑ j ∈ Finset.range m, cpT 0 j c v * f j else 0) +
      ∑ j ∈ Finset.range (m+1), cpT p j c v * d j =
    (m+1-p) • (∑ j ∈ Finset.range m, cpT p j c v * f j) +
      (p-1) • (∑ j ∈ Finset.range m, cpT (p-1) j c v * f j) := by
  have haux : (∑ j ∈ Finset.range (m+1), cpT p j c v * d j) =
      (∑ j ∈ Finset.range (m+1), ((m-j) • cpT p j c v) * f j) +
      (∑ j ∈ Finset.range (m+1), ((j-1) • cpT p j c v) * f (j-1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), mul_add, mul_smul_comm,
      mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  rw [haux, Finset.sum_range_succ (f := fun j => ((m-j) • cpT p j c v) * f j),
    Finset.sum_range_succ' (f := fun j => ((j-1) • cpT p j c v) * f (j-1))]
  have hzero : (if p = 0 then ∑ j ∈ Finset.range m, cpT 0 j c v * f j else 0) =
      ∑ j ∈ Finset.range m, (if p = 0 then cpT 0 j c v else 0) * f j := by
    by_cases h : p = 0 <;> simp [h]
  rw [hzero, Finset.smul_sum, Finset.smul_sum]
  simp only [Nat.sub_self, Nat.zero_sub, Nat.add_sub_cancel, zero_smul, zero_mul, add_zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← add_mul, ← add_mul, cpDBalance m p j c v hp (Finset.mem_range.mp hj),
    add_mul, smul_mul_assoc, smul_mul_assoc]

theorem cpDGeneral (r : ℕ) (P : ℕ → Prop) (m p c : ℕ) (hp : p ≤ m+1) (hc : c < r) :
    derivative (cpF r P (m+1) p c) =
    (m+1-p) • cpF r P m p c + (p-1) • cpF r P m (p-1) c := by
  induction m generalizing p c with
  | zero =>
    rw [cpDStart r P 0 p c hc]
    have h : ∀ j v : ℕ, derivative (cpF r P 0 j v) = 0 := by
      intro j v
      rw [cpF]
      split <;> simp
    interval_cases p <;> simp [h]
  | succ m ih =>
    rw [cpDStart r P (m+1) p c hc, cpDRange r P m 0 c, cpDRange r P m p c,
      cpDRange r P m (p-1) c]
    have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin r))) rfl
      (fun v _ => cpDShift (m+1) p c v hp (fun j => cpF r P m j v)
        (fun j => derivative (cpF r P (m+1) j v)) (fun j hj => ih j v hj v.isLt))
    simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
      ← Finset.smul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))] at hh
    exact hh

theorem cpDerivative (r : ℕ) (P : ℕ → Prop) (n : ℕ) (hr : 1 ≤ r) :
    Polynomial.derivative (cpF r P (n+1) 0 0) = (n+1) • cpF r P n 0 0 := by
  simpa using cpDGeneral r P n 0 0 (by omega) hr

theorem cpCoeff (r : ℕ) (P : ℕ → Prop) (hr : 1 ≤ r) (b n : ℕ) :
    (cpF r P n 0 0).coeff b =
      (n.choose b : ℕ[X]) * eval 0 (cpF r P (n-b) 0 0) := by
  induction b generalizing n with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ b ih =>
    cases n with
    | zero =>
      simp only [cpF]
      split <;> simp [coeff_one]
    | succ n =>
      have h := congrArg (fun f : Polynomial ℕ[X] => f.coeff b) (cpDerivative r P n hr)
      simp only [coeff_derivative, nsmul_eq_mul, ← C_eq_natCast, coeff_C_mul] at h
      simp only [C_eq_natCast,Nat.cast_succ,map_add,map_one] at h
      apply mul_right_cancel₀ (show (↑b+1 : ℕ[X]) ≠ 0 by
        rw [← Nat.cast_succ];exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      rw [h,ih, Nat.succ_sub_succ_eq_sub]
      have he : ((n:ℕ[X])+1) * (n.choose b : ℕ[X]) =
          ((n+1).choose (b+1) : ℕ[X]) * ((b:ℕ[X])+1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n b
      rw [← mul_assoc,he]
      ring

theorem cpExpansion (r : ℕ) (P : ℕ → Prop) (hr : 1 ≤ r) (n : ℕ) :
    eval (1+X) (cpF r P n 0 0) = ∑ k ∈ Finset.range (n+1),
      C (n.choose k) * (1+X)^(n-k) * eval 0 (cpF r P k 0 0) := by
  have hd : (cpF r P n 0 0).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
    rw [cpCoeff r P hr b n,Nat.choose_eq_zero_of_lt hb,Nat.cast_zero,zero_mul]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [show n+1-1=n by omega,cpCoeff r P hr,Nat.choose_symm hkn,Nat.sub_sub_self hkn]
  rw [show C (n.choose k) = (↑(n.choose k):ℕ[X]) by simp]
  ring

theorem cpEnum (r : ℕ) (P : ℕ → Prop) (n p c : ℕ) :
    cpF r P n p c = ∑ w : ColoredPerm n r,
      if P (cpLast w c) then (X : Polynomial ℕ[X])^cpB w p c * C (X ^ cpD w p c) else 0 := by
  induction n generalizing p c with
  | zero =>
    have hz (w : ColoredPerm 0 r) : coloredDes w = 0 := by simp [coloredDes]
    have hb (w : ColoredPerm 0 r) : cpB w p c = 0 := by simp [cpB]
    simp [cpF,cpLast,cpD,hz,hb]
  | succ n ih =>
    obtain ⟨e,he⟩ := cpEquiv n r
    rw [cpF,← Equiv.sum_comp e,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ih,Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := he j v w
    obtain ⟨hd,hl⟩ := cpDesLink w j v _ h p c
    rw [hl,hd,cpBadLink w j v _ h p c]
    split
    · simp only [cpT,pow_add,map_mul]; ring
    · simp

theorem cpValue (r : ℕ) (P : ℕ → Prop) (n : ℕ) (Y : ℕ[X]) :
    eval Y (cpF r P n 0 0) =
      ∑ w ∈ Finset.univ.filter (fun w : ColoredPerm n r => P (lastColor w.2)),
        Y ^ badCount w * X ^ coloredDes w := by
  have hd (w : ColoredPerm n r) : cpD w 0 0 = coloredDes w := by
    unfold cpD
    split <;> simp [cpDes]
  have hl (w : ColoredPerm n r) : cpLast w 0 = lastColor w.2 := by
    by_cases h : n = 0
    · subst n; simp [cpLast,lastColor]
    · simp [cpLast,h]
  rw [cpEnum,eval_finsetSum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hl,cpBadZero,hd]
  split <;> simp

theorem cpDValue (r : ℕ) (P : ℕ → Prop) (n : ℕ) :
    eval 0 (cpF r P n 0 0) =
      ∑ w ∈ Finset.univ.filter (fun w : ColoredPerm n r =>
        P (lastColor w.2) ∧ ∀ i, ¬ isBad w i), X ^ coloredDes w := by
  rw [cpValue, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : badCount w = 0 ↔ ∀ i, ¬ isBad w i := by
    simp [badCount,Finset.filter_eq_empty_iff]
  by_cases hp : P (lastColor w.2)
  · by_cases hb : badCount w = 0
    · simp [hp,hb,h.mp hb]
    · simp [hp,zero_pow hb,← h,hb]
  · simp [hp]

theorem cpBoth (r : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    ATildePlus n r = eval (1+X) (cpF r (fun c => c = 0) n 0 0) ∧
    ATildeMinus n r = eval (1+X) (cpF r (fun c => c ≠ 0) n 0 0) := by
  constructor
  · rw [cpExpansion r _ hr]
    simp only [cpDValue,ATildePlus,dPlus]
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    ext w
    simp
  · rw [cpExpansion r _ hr]
    simp only [cpDValue,ATildeMinus,dMinus]
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    ext w
    simp

abbrev CnSeq (n r : ℕ) := (i : Fin n) → Fin (sColored n r (i.val+1))

def cnNum (n r p c : ℕ) := if c = 0 ∧ p = 0 then 0 else (n+1)*r - ((n+1)*c+p)
def cnRat (n r p c : ℕ) : ℚ := (cnNum n r p c : ℚ) / (((n+1)*r : ℕ):ℚ)
def cnBit (x : ℚ) : ℕ := if x = 0 then 0 else 1

def cnValues {n r : ℕ} (t : ℚ) (e : CnSeq n r) : Fin (n+1) → ℚ :=
  Fin.cons t (fun i => (e i : ℚ) / ((sColored n r (i.val+1) : ℕ) : ℚ))

def cnC {n r : ℕ} (t : ℚ) (e : CnSeq n r) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => cnValues t e i.castSucc = cnValues t e i.succ)).card

def cnA {n r : ℕ} (t : ℚ) (e : CnSeq n r) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => cnValues t e i.castSucc < cnValues t e i.succ)).card

noncomputable def cnW {n r : ℕ} (P : ℕ → Prop) (t : ℚ) (e : CnSeq n r) : ℕ[X] :=
  if P (cnBit (cnValues t e (Fin.last n))) then (1+X)^cnC t e * X^cnA t e else 0

def cnBase (n r p c : ℕ) : ℚ := ((c:ℚ) + (p:ℚ) / ((n:ℚ)+1)) / (r:ℚ)

def cnMirror (x : ℚ) := if x = 0 then 0 else 1-x

theorem cnBaseInfo (n r p c : ℕ) (hp : p ≤ n) (hc : c < r) :
    0 ≤ cnBase n r p c ∧ cnBase n r p c < 1 ∧ cnRat n r p c = cnMirror (cnBase n r p c) := by
  have hr : 0 < r := by omega
  have ht : (n+1)*c+p < (n+1)*r := by
    calc
      _ < (n+1)*(c+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  have id : cnBase n r p c = (((n+1)*c+p:ℕ):ℚ) / (((n+1)*r:ℕ):ℚ) := by
    unfold cnBase
    push_cast
    field_simp
  rw [id]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_lt_one (by positivity : (0:ℚ) < (((n+1)*r:ℕ):ℚ))]
    exact_mod_cast ht
  · unfold cnRat cnNum cnMirror
    by_cases h : c = 0 ∧ p = 0
    · simp [h.1,h.2]
    · have hn : 0 < (n+1)*c+p := by
        by_cases h₀ : c = 0
        · simp [h₀,show 0 < p by omega]
        · have cp : 0 < c := by omega
          positivity
      have nz : (((n+1)*c+p:ℕ):ℚ) / (((n+1)*r:ℕ):ℚ) ≠ 0 := by positivity
      rw [ite_eq_right h, ite_eq_right nz, Nat.cast_sub ht.le, sub_div, div_self (by positivity)]

theorem cnMirrorInfo (a b : ℚ) (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1) :
    (cnMirror a = cnMirror b ↔ a = b) ∧
    cnBit (cnMirror a) + (if cnMirror a < cnMirror b then 1 else 0 : ℕ) =
      (if b < a then 1 else 0 : ℕ) + cnBit (cnMirror b) := by
  rcases ha.eq_or_lt with h|h <;> rcases hb.eq_or_lt with k|k
  · simp [← h,← k]
  · simp [cnMirror,cnBit,← h,k.ne',k.ne,not_lt.mpr k.le,sub_pos.mpr hb',(sub_pos.mpr hb').ne',(sub_pos.mpr hb').ne]
  · simp [cnMirror,cnBit,← k,h.ne',h,(sub_pos.mpr ha').ne',not_lt.mpr (sub_pos.mpr ha').le]
  · simp [cnMirror,cnBit,h.ne',k.ne',(sub_pos.mpr ha').ne',(sub_pos.mpr hb').ne',
      Nat.add_comm]

theorem cnEquiv (n r : ℕ) (hr : 1 ≤ r) :
    ∃ e : (Fin (n+1) × Fin r) ≃ Fin ((n+1)*r), ∀ j v, (e (j,v)).val = cnNum n r j v := by
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let e : (Fin (n+1) × Fin r) ≃ Fin ((n+1)*r) :=
    ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm _ _))
  refine ⟨e.trans (Equiv.neg _),fun j v => ?_⟩
  have eq : (e (j,v)).val = (n+1)*v.val+j.val := by
    change j.val+(n+1)*v.val = _
    rw [add_comm]
  change (-e (j,v)).val = _
  rw [Fin.val_neg', eq]
  unfold cnNum
  by_cases h : v.val = 0 ∧ j.val = 0
  · simp [h.1,h.2]
  · have pos : 0 < (n+1)*v.val+j.val := by
      by_cases h₀ : v.val = 0
      · simp [h₀,show 0 < j.val by omega]
      · have cp : 0 < v.val := by omega
        positivity
    have ht := (e (j,v)).isLt
    rw [eq] at ht
    rw [ite_eq_right h,Nat.mod_eq_of_lt (by omega)]

theorem cnFractionCmp (n p j : ℕ) (hj : j ≤ n) :
    ((p:ℚ)/(((n:ℚ)+1)+1) = (j:ℚ)/((n:ℚ)+1) ↔ p = 0 ∧ j = 0) ∧
    ((j:ℚ)/((n:ℚ)+1) < (p:ℚ)/(((n:ℚ)+1)+1) ↔ p > j) := by
  let a := (p:ℚ)/(((n:ℚ)+1)+1)
  let b := (j:ℚ)/((n:ℚ)+1)
  have lt (h : p > j) : b < a := by
    have hp : (j:ℚ)+1 ≤ p := by exact_mod_cast h
    have hj' : (j:ℚ) ≤ n := by exact_mod_cast hj
    unfold a b
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hj',mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (n:ℚ)+1)]
  have le (h : p ≤ j) : a ≤ b := by
    have hp : (p:ℚ) ≤ j := by exact_mod_cast h
    unfold a b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [Nat.cast_nonneg (α := ℚ) j,
      mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (n:ℚ)+1)]
  refine ⟨⟨fun h => ?_,?_⟩,⟨fun h => lt_of_not_ge fun hg => (le hg).not_gt h,lt⟩⟩
  · have h₁ : p ≤ j := le_of_not_gt fun h' => (lt h').ne' h
    have hp : (p:ℚ) ≤ j := by exact_mod_cast h₁
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have hj₀ : (j:ℚ) ≤ 0 := by
      nlinarith only [h,mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (n:ℚ)+1)]
    have jj : j ≤ 0 := by exact_mod_cast hj₀
    omega
  · rintro ⟨rfl,rfl⟩
    simp

theorem cnBaseCmp (n r p c j v : ℕ) (hp : p ≤ n+1) (hc : c < r) (hj : j ≤ n) :
    (cnBase (n+1) r p c = cnBase n r j v ↔ p = 0 ∧ j = 0 ∧ c = v) ∧
    (cnBase n r j v < cnBase (n+1) r p c ↔ c > v ∨ c = v ∧ p > j) := by
  have hr : 0 < (r:ℚ) := by exact_mod_cast (show 0 < r by omega)
  have lp : 0 ≤ (p:ℚ)/(((n:ℚ)+1)+1) := by positivity
  have lj : 0 ≤ (j:ℚ)/((n:ℚ)+1) := by positivity
  have up : (p:ℚ)/(((n:ℚ)+1)+1) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (show p < n+1+1 by omega))
  have uj : (j:ℚ)/((n:ℚ)+1) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (show j < n+1 by omega))
  unfold cnBase
  rw [Nat.cast_add,Nat.cast_one,div_left_inj₀ hr.ne',div_lt_div_iff_of_pos_right hr]
  rcases lt_trichotomy c v with h | h | h
  · have cv : (c:ℚ)+1 ≤ v := by exact_mod_cast h
    have key : (c:ℚ)+p/(((n:ℚ)+1)+1) < (v:ℚ)+j/((n:ℚ)+1) := by linarith only [cv,up,lj]
    simp [h.ne,h.not_gt,key.ne,key.not_gt]
  · subst v
    simpa using cnFractionCmp n p j hj
  · have vc : (v:ℚ)+1 ≤ c := by exact_mod_cast h
    have key : (v:ℚ)+j/((n:ℚ)+1) < (c:ℚ)+p/(((n:ℚ)+1)+1) := by linarith only [vc,uj,lp]
    simp [h.ne',h,key.ne',key]

theorem cnStep (n r p c j v : ℕ) (hp : p ≤ n+1) (hc : c < r) (hj : j ≤ n) (hv : v < r) :
    let x := cnRat (n+1) r p c
    let y := cnRat n r j v
    (if x = y then 1 else 0 : ℕ) = cpBad p j c v ∧
      cnBit x + (if x < y then 1 else 0 : ℕ) = cpDes p j c v + cnBit y := by
  intro x y
  obtain ⟨lp,up,ep⟩ := cnBaseInfo (n+1) r p c hp hc
  obtain ⟨lj,uj,ej⟩ := cnBaseInfo n r j v hj hv
  obtain ⟨me,ms⟩ := cnMirrorInfo _ _ lp up lj uj
  obtain ⟨ce,cl⟩ := cnBaseCmp n r p c j v hp hc hj
  unfold x y cpBad cpDes
  simp only [ep,ej,me,ce,ms,cl,and_self]

theorem cnSplit (n r : ℕ) :
    ∃ E : (Fin ((n+1)*r) × CnSeq n r) ≃ CnSeq (n+1) r,
      ∀ (j : Fin ((n+1)*r)) (w : CnSeq n r) (t : ℚ),
        let y := (j.val : ℚ) / (((n+1)*r : ℕ):ℚ)
        cnA t (E (j,w)) = (if t < y then 1 else 0 : ℕ) + cnA y w ∧
        cnC t (E (j,w)) = (if t = y then 1 else 0 : ℕ) + cnC y w ∧
        cnValues t (E (j,w)) (Fin.last (n+1)) = cnValues y w (Fin.last n) := by
  have hsize (i : Fin n) : sColored n r (i.val+1) = sColored (n+1) r (i.succ.val+1) := by
    simp [sColored]
  let T : CnSeq n r ≃ ((i : Fin n) → Fin (sColored (n+1) r (i.succ.val+1))) :=
    Equiv.piCongrRight fun i => finCongr (hsize i)
  let E : (Fin ((n+1)*r) × CnSeq n r) ≃ CnSeq (n+1) r :=
    ((Equiv.refl _).prodCongr T).trans
      (Fin.consEquiv (fun i : Fin (n+1) => Fin (sColored (n+1) r (i.val+1))))
  refine ⟨E,?_⟩
  intro j w t y
  have h0 : cnValues t (E (j,w)) 0 = t := by simp [cnValues]
  have hv (i : Fin (n+1)) : cnValues t (E (j,w)) i.succ = cnValues y w i := by
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · change ((w k).val:ℚ) / (sColored (n+1) r (k.succ.val+1) : ℚ) = _
      rw [← hsize k]
      rfl
  have count {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
      (Finset.univ.filter P).card = ∑ i, (if P i then 1 else 0 : ℕ) := by
    rw [Finset.sum_boole, Nat.cast_id]
  refine ⟨?_,?_,?_⟩
  · unfold cnA
    rw [count,count,Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, h0, hv]
    simp [cnValues]
  · unfold cnC
    rw [count,count,Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, h0, hv]
    simp [cnValues]
  · rw [← Fin.succ_last,hv]

theorem cnERatio (m : ℕ) (s : ℕ → ℕ) (e : (i : Fin m) → Fin (s (i.val+1)))
    (f : (i : Fin (m+1)) → Fin (s (i.val+1))) (he : ∀ i : Fin m, f i.castSucc = e i)
    (i : Fin (m+1)) : ratio f i.castSucc = ratio e i := by
  cases i using Fin.cases with
  | zero => simp [ratio, augVal, augSize]
  | succ i => simp [ratio, augVal, augSize, Fin.castSucc_succ, he]

theorem cnELast (m : ℕ) (s : ℕ → ℕ) (e : (i : Fin m) → Fin (s (i.val+1))) :
    0 ≤ ratio e (Fin.last m) ∧ (ratio e (Fin.last m) = 0 ↔ lastEntry e = 0) := by
  constructor
  · unfold ratio
    positivity
  cases m with
  | zero => simp [ratio, augVal, lastEntry]
  | succ m =>
    have hp : 0 < (s ((Fin.last m).val + 1) : ℚ) := by
      exact_mod_cast Nat.zero_lt_of_lt (e (Fin.last m)).isLt
    rw [← Fin.succ_last m]
    simp only [ratio, augVal, augSize, Fin.cons_succ, div_eq_zero_iff, hp.ne', or_false,
      Nat.cast_eq_zero]
    simp [lastEntry, Fin.last]

theorem cnECounts (m : ℕ) (s : ℕ → ℕ) (e : (i : Fin m) → Fin (s (i.val+1)))
    (f : (i : Fin (m+1)) → Fin (s (i.val+1))) (he : ∀ i : Fin m, f i.castSucc = e i)
    (hz : lastEntry f = 0) :
    colCount f = colCount e + (if lastEntry e = 0 then 1 else 0) ∧ ascCount f = ascCount e := by
  have hz' := (cnELast (m+1) s f).2.mpr hz
  obtain ⟨hpos, heq⟩ := cnELast m s e
  have hrat := cnERatio m s e f he
  constructor
  · unfold colCount
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, hrat, Fin.succ_last, hz', heq]
  · unfold ascCount
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, hrat, Fin.succ_last, hz', not_lt_of_ge hpos, ite_false, add_zero]

theorem cnEZero (m : ℕ) (s : ℕ → ℕ) (hs : 0 < s (m+1)) :
    p s (m+1) 0 = eTilde s m := by
  let α := fun i : Fin (m+1) => Fin (s (i.val+1))
  let z : α (Fin.last m) := ⟨0,hs⟩
  have hlast : ∀ (x : α (Fin.last m)) (e : (i : Fin m) → α i.castSucc),
      lastEntry (s := s) (Fin.snocEquiv α (x,e)) = x.val := by
    intro x e
    rw [Fin.snocEquiv_apply]
    change lastEntry (s := s) (Fin.snoc (α := α) e x) = x.val
    simp only [lastEntry, Nat.succ_ne_zero, ↓reduceDIte]
    change (Fin.snoc (α := α) e x (Fin.last m)).val = x.val
    rw [Fin.snoc_last]
  unfold p eTilde
  rw [← (Fin.snocEquiv α).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
  · apply Finset.sum_congr rfl
    intro e _
    have hz : lastEntry (s := s) (Fin.snocEquiv α (z,e)) = 0 := hlast z e
    have he : ∀ i : Fin m, Fin.snocEquiv α (z,e) i.castSucc = e i := by
      intro i
      rw [Fin.snocEquiv_apply, Fin.snoc_castSucc]
    obtain ⟨hc, ha⟩ := cnECounts m s e (Fin.snocEquiv α (z,e)) he hz
    rw [ite_eq_left hz, hc, ha]
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro e _
    have hne : x.val ≠ 0 := fun h => hx (Fin.ext h)
    simp only [hlast x e, hne, ite_false]

theorem cnEnd (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    p (sColored n r) n 0 =
      eTilde (fun i => if i = 0 then 1 else (n-i+1)*r) (n-1) := by
  cases n with
  | zero => omega
  | succ m =>
    apply cnEZero m (sColored (m+1) r)
    simpa [sColored] using (show 0 < r from hr)

theorem cnRecur (r : ℕ) (hr : 1 ≤ r) (P : ℕ → Prop)
    (he : ∀ c, P c ↔ P (if c=0 then 0 else 1)) (n p c : ℕ) (hp : p ≤ n) (hc : c < r) :
    eval (1+X) (cpF r P n p c) =
      X ^ cnBit (cnRat n r p c) * ∑ e : CnSeq n r, cnW P (cnRat n r p c) e := by
  induction n generalizing p c with
  | zero =>
    have ht : cnBit (cnRat 0 r p c) = if c=0 then 0 else 1 := by
      have h0 : p = 0 := by omega
      by_cases h : c=0
      · simp [h,h0,cnBit,cnRat,cnNum]
      · have hrc : r-c ≠ 0 := by omega
        have hr0 : r ≠ 0 := by omega
        simp [h,h0,cnBit,cnRat,cnNum,hrc,hr0]
    have heq : (if 0 < c then 1 else 0 : ℕ) = if c=0 then 0 else 1 := by split <;> split <;> omega
    simp only [cpF,cnW,cnA,cnC]
    simp [cnValues,ht,heq,← he c]
    split <;> simp_all
  | succ n ih =>
    obtain ⟨D,hD⟩ := cnEquiv n r hr
    obtain ⟨E,hE⟩ := cnSplit n r
    rw [cpF,eval_finsetSum,← Equiv.sum_comp E,Fintype.sum_prod_type,
      ← Equiv.sum_comp D,Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_finsetSum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hj := Nat.le_of_lt_succ j.isLt
    rw [eval_mul,ih j v hj v.isLt, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := hE (D (j,v)) w (cnRat (n+1) r p c)
    rw [hD] at h
    obtain ⟨ha,hb,hl⟩ := h
    have hstep := cnStep n r p c j v hp hc hj v.isLt
    dsimp only at hstep
    change cnA _ _ = _ + cnA (cnRat n r j v) w at ha
    unfold cnW
    rw [hl,ha,hb]
    change _ = _ * (if P (cnBit (cnValues (cnRat n r j v) w (Fin.last n))) then _ else _)
    split
    · simp only [cpT,eval_mul,eval_pow,eval_X,eval_C]
      rw [pow_add, pow_add]
      have H := congrArg (fun z : ℕ => (X:ℕ[X])^z) hstep.2
      rw [pow_add,pow_add] at H
      rw [← hstep.1]
      let t := cnRat (n+1) r p c
      let y := cnRat n r j v
      calc
        _ = X ^ cpDes p j c v * X ^ cnBit y * ((1+X) ^ ((if t = y then 1 else 0 : ℕ) + cnC y w) * X ^ cnA y w) := by
          rw [pow_add]
          unfold y t
          ring
        _ = _ := by
          unfold y t
          rw [← H,pow_add]
          simp only [cnRat]
          ring_nf
    · simp

theorem cnValZero {n r : ℕ} (e : CnSeq n r) (i : Fin (n+1)) :
    cnValues 0 e i = ratio (s:=sColored n r) e i := by
  cases i using Fin.cases <;> simp [cnValues,ratio,augVal,augSize]

theorem cnLast {n r : ℕ} (hr : 1 ≤ r) (e : CnSeq n r) :
    lastEntry (s:=sColored n r) e < r ∧
    (cnBit (cnValues 0 e (Fin.last n)) = 0 ↔ lastEntry (s:=sColored n r) e = 0) := by
  cases n with
  | zero => simp [lastEntry,cnBit,cnValues]; exact hr
  | succ n =>
    have h : sColored (n+1) r ((Fin.last n).val + 1) = r := by simp [sColored]
    have hlt := lt_of_lt_of_eq (e (Fin.last n)).isLt h
    have hlast : lastEntry (s:=sColored (n+1) r) e = (e (Fin.last n)).val := by
      simp [lastEntry,Fin.last]
    rw [hlast,show Fin.last (n+1) = (Fin.last n).succ from rfl]
    refine ⟨hlt, ?_⟩
    have h0 : r ≠ 0 := by omega
    simp [cnBit,cnValues,sColored,h0]

theorem cnTotal (n r : ℕ) (hr : 1 ≤ r) (P : ℕ → Prop)
    (he : ∀ c, P c ↔ P (if c=0 then 0 else 1)) :
    eval (1+X) (cpF r P n 0 0) = ∑ e : CnSeq n r, cnW P 0 e := by
  have h := cnRecur r hr P he n 0 0 (by omega) hr
  have hz : cnRat n r 0 0 = 0 := by simp [cnRat,cnNum]
  simpa [hz,cnBit] using h

-- [REPAIR] L862-L888: use the sizes (n-i+1)r from L854 for each entry and its own predecessor size, correcting the shifted indices of L888. Reflect the nonzero digits as in L896 and account for crossings of zero by cnBit.
theorem prove_claim_1 : claim_1 := by
  intro n r hn hr
  obtain ⟨hp,hm⟩ := cpBoth r hr n
  rw [cnTotal n r hr _ (by intro c; split <;> simp_all)] at hp hm
  have hp' : ATildePlus n r = p (sColored n r) n 0 := by
    rw [hp]
    unfold p
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [cnW,(cnLast hr e).2]
    simp only [cnA,cnC,cnValZero,ascCount,colCount]
  refine ⟨hp',?_,hp'.trans (cnEnd n r hn hr)⟩
  rw [hm]
  unfold p
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨hlt,h0⟩ := cnLast hr e
  rw [Finset.sum_ite_eq]
  simp only [cnW,ne_eq,h0]
  simp only [cnA,cnC,cnValZero,ascCount,colCount,Finset.mem_Ico,hlt,and_true]
  simp only [Nat.one_le_iff_ne_zero,ne_eq]

end Sub.S10993
