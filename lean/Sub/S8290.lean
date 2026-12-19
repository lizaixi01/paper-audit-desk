import Mathlib
import Audit.A2381

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8290

open Audit.A2381

open PowerSeries
open scoped Classical
abbrev PS := PowerSeries ℤ

-- Recurrences of the two enumerations. For overpartitions, two
-- choices of marking occur exactly at positive multiplicities.
def raw (b : Bool) (m n : ℕ) :=
  ((List.range (n/(m+1)+1)).map (fun i => Audit.A2381.count b m (n-i*(m+1)))).sum

theorem rawStep (b : Bool) (m n : ℕ) :
    raw b m n=Audit.A2381.count b m n+if m+1≤n then raw b m (n-(m+1)) else 0 := by
  unfold raw
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,zero_mul,Nat.sub_zero]
  congr 1
  split
  · rename_i le
    rw [Nat.div_eq_sub_div (Nat.succ_pos m) le]
    simp only [Function.comp_def,Nat.succ_mul,Nat.sub_sub,add_comm (m+1)]
  · rename_i bad
    rw [Nat.div_eq_of_lt (by omega)]
    simp

theorem overRaw (m n : ℕ) :
    Audit.A2381.count true (m+1) n+Audit.A2381.count true m n=2*raw true m n := by
  rw [Audit.A2381.count,raw]
  simp only [Bool.not_true,Bool.false_and,List.range_succ_eq_map,List.map_cons,
    List.map_map,List.sum_cons,zero_mul,Nat.sub_zero]
  simp [Function.comp_def,List.sum_map_mul_left]
  ring

theorem overStep (m n : ℕ) :
    Audit.A2381.count true (m+1) n = Audit.A2381.count true m n +
      if m+1≤n then Audit.A2381.count true m (n-(m+1))+Audit.A2381.count true (m+1) (n-(m+1))
      else 0 := by
  have h := overRaw m n
  rw [rawStep] at h
  have g := overRaw m (n-(m+1))
  split <;> split at h <;> omega

theorem evenStep (m n : ℕ) :
    Audit.A2381.count false (2*m+2) n = Audit.A2381.count false (2*m+1) n +
      if 2*m+2≤n then Audit.A2381.count false (2*m+2) (n-(2*m+2)) else 0 := by
  have eq (d) : Audit.A2381.count false (2*m+2) d=raw false (2*m+1) d := by
    rw [Audit.A2381.count]
    simp only [raw,show 2*m+1+1=2*m+2 by omega,show (2*m+2)%2=0 by omega]
    simp
  rw [eq,eq,rawStep]

theorem oddStep (m n : ℕ) :
    Audit.A2381.count false (2*m+1) n=Audit.A2381.count false (2*m) n+
      if 2*m+1≤n then Audit.A2381.count false (2*m) (n-(2*m+1)) else 0 := by
  rw [Audit.A2381.count]
  simp only [show (2*m+1)%2=1 by omega,Bool.not_false,beq_self_eq_true,
    Bool.and_true,ite_true,Bool.false_and,Bool.false_eq_true,ite_false,one_mul]
  split
  · rename_i le
    have pos := (Nat.le_div_iff_mul_le (Nat.succ_pos (2*m))).mpr
      (show 1*(2*m+1) ≤ n by simpa using le)
    rw [min_eq_left pos]
    simp [List.range_succ]
  · rename_i bad
    rw [Nat.div_eq_of_lt (by omega)]
    simp

theorem stableCount (b : Bool) {m n : ℕ} (le : n ≤ m) :
    Audit.A2381.count b m n=Audit.A2381.count b n n := by
  induction m,le using Nat.le_induction with
  | base => rfl
  | succ m le ih =>
    rw [Audit.A2381.count,Nat.div_eq_of_lt (by omega)]
    simpa using ih

noncomputable def row (b : Bool) (m : ℕ) : PS :=
  PowerSeries.mk (fun n => (Audit.A2381.count b m n:ℤ))
noncomputable def bars (m : ℕ) := row true m
noncomputable def pods (m : ℕ) := row false (2*m)
noncomputable def geom (d : ℕ) : PS := PowerSeries.mk (fun n => if d∣n then 1 else 0)

theorem rowZero (b : Bool) : row b 0=1 := by
  ext n
  cases n <;> simp [row,coeff_one,Audit.A2381.count]
theorem barsZero : bars 0=1 := rowZero true
theorem podsZero : pods 0=1 := rowZero false

theorem geomUnit {d : ℕ} (pd : 0 < d) : (1-X^d)*geom d=1 := by
  ext n
  rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',geom,coeff_mk,coeff_mk,coeff_one]
  by_cases z : n=0
  · subst n;simp [pd.ne']
  · by_cases lo : d ≤ n
    · simp [lo,Nat.dvd_sub_iff_left lo (dvd_refl d),z]
    · have no : ¬d∣n := fun h => lo (Nat.le_of_dvd (Nat.pos_of_ne_zero z) h)
      simp [no,z,lo]

theorem barsStep (m : ℕ) :
    (1-X^(m+1))*bars (m+1)=(1+X*X^m)*bars m := by
  rw [pow_succ',sub_mul,one_mul,add_mul,one_mul,←pow_succ']
  ext n
  simp only [bars,row,map_sub,map_add,coeff_X_pow_mul',coeff_mk]
  have h := overStep m n
  split <;> split at h <;> omega

theorem podsStep (m : ℕ) :
    (1-(X^2)^(m+1))*pods (m+1)=(1+X*(X^2)^m)*pods m := by
  rw [←pow_mul,←pow_mul,show 2*(m+1)=2*m+2 by omega,mul_comm X (X^(2*m)),←pow_succ,
    sub_mul,one_mul,add_mul,one_mul]
  ext n
  simp only [pods,show 2*(m+1)=2*m+2 by omega,row,map_sub,map_add,coeff_X_pow_mul',coeff_mk]
  have h := evenStep m n
  have l := oddStep m n
  split_ifs <;> split at h <;> split at l <;> omega

theorem countPos (b : Bool) {m : ℕ} (le : (if b then 1 else 2) ≤ m) (n : ℕ) :
    0 < Audit.A2381.count b m n := by
  have up (v n : ℕ) : Audit.A2381.count b v n ≤ Audit.A2381.count b (v+1) n := by
    conv_rhs => rw [Audit.A2381.count]
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons]
    simp
  induction m,le using Nat.le_induction generalizing n with
  | succ m _ ih => exact (ih _).trans_le (up _ _)
  | base =>
    cases b with
    | true =>
      change 0 < Audit.A2381.count true 1 n
      induction n with
      | zero => norm_num [Audit.A2381.count]
      | succ n ih =>
        rw [overStep 0]
        simp only [zero_add,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ite_eq_left (show 1 ≤ n+1 by omega)]
        omega
    | false =>
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        change 0 < Audit.A2381.count false 2 n
        by_cases sm : n<2
        · interval_cases n <;> norm_num [Audit.A2381.count,List.range_succ]
        · rw [evenStep 0]
          have p := ih (n-2) (by omega)
          norm_num [show 2≤n by omega] at p ⊢
          omega

open Finset
variable {R : Type} [CommRing R] {N : ℕ} {x q : R} {P H : ℕ → R}

-- Work to finite precision q^(N+1)=0. The same calculation covers
-- both choices q=X and q=X², with x=X in both cases.
structure Laws (N : ℕ) (x q : R) (P H : ℕ → R) : Prop where
  nil : q^(N+1)=0
  zero : P 0=1
  step : ∀ j, (1-q^(j+1))*P (j+1)=(1+x*q^j)*P j
  inv : ∀ j : ℕ, 0 < j → (1-q^j)*H j=1

def series (N : ℕ) (q : R) (P f : ℕ → R) (l : ℕ) :=
  ∑ j∈range (N+1), P j*q^(l*j)*f j
def A (N : ℕ) (q : R) (P : ℕ → R) := series N q P (fun _ => 1)
def S (N : ℕ) (q : R) (P H : ℕ → R) (t l : ℕ) := series N q P (fun j => H (t+j)) l

theorem shiftIndex (D : ℕ → R) (N : ℕ) :
    (∑ j∈range (N+1), D (j+1))+D 0=(∑ j∈range (N+1),D j)+D (N+1) := by
  rw [←sum_range_succ',sum_range_succ]

theorem diffSeries (h : Laws N x q P H) (f : ℕ → R) {l : ℕ} (pos : 0 < l) :
    series N q P f l - series N q P f (l+1) =
    q^l*(series N q P (fun j => f (j+1)) l+x*series N q P (fun j => f (j+1)) (l+1)) := by
  let D (j : ℕ) := P j*q^(l*j)*f j - P j*q^((l+1)*j)*f j
  have z : D 0=0 := by simp [D]
  have top : D (N+1)=0 := by
    unfold D
    rw [mul_comm l (N+1),mul_comm (l+1) (N+1),pow_mul,pow_mul,h.nil]
    simp [pos.ne']
  have eq := shiftIndex D N
  rw [z,top,add_zero,add_zero] at eq
  unfold series
  rw [←sum_sub_distrib,←eq,mul_sum,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold D
  rw [add_mul l 1 (j+1),add_mul l 1 j,one_mul,one_mul,
    pow_add,pow_add,mul_add l j 1,mul_one,pow_add]
  linear_combination q^l*q^(l*j)*f (j+1)*h.step j

theorem recurrenceA (h : Laws N x q P H) {l : ℕ} (pos : 0 < l) :
    (1-q^l)*A N q P l=(1+x*q^l)*A N q P (l+1) := by
  have d : A N q P l-A N q P (l+1)=q^l*(A N q P l+x*A N q P (l+1)) :=
    diffSeries h (fun _ => 1) pos
  linear_combination d

theorem totalA (h : Laws N x q P H) (j : ℕ) :
    (1+x*q^j)*P j*A N q P (j+1)=P (N+1) := by
  have all (m : ℕ) : (1+x*q^m)*P m*A N q P (m+1)=(1+x*q^0)*P 0*A N q P 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [mul_assoc,←mul_assoc (1+x*q^m.succ),mul_comm (1+x*q^m.succ),mul_assoc,
        ←recurrenceA h (Nat.succ_pos m),←mul_assoc,mul_comm (P _),h.step]
      exact ih
  have last : A N q P (N+1+1)=1 := by
    unfold A series
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [h.zero]
    · intro i _ ne
      rw [pow_mul,show q^(N+1+1)=0 by rw [pow_succ,h.nil,zero_mul],zero_pow ne]
      simp
  rw [all,←all (N+1),last,h.nil]
  ring

theorem plainS (h : Laws N x q P H) {t : ℕ} (pt : 0 < t) (l : ℕ) :
    S N q P H t l - q^t*S N q P H t (l+1)=A N q P l := by
  unfold S A series
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have v := h.inv (t+j) (by omega)
  rw [pow_add] at v
  rw [add_mul,one_mul,pow_add]
  linear_combination P j*q^(l*j)*v

theorem recurrenceS (h : Laws N x q P H) {t l : ℕ} (pt : 0 < t) (pl : 0 < l) :
    (1-q^t)*S N q P H t l =
      (1-q^(t+l))*A N q P l-q^(t+l)*(q^(t+1)+x)*S N q P H (t+1) (l+1) := by
  have d : S N q P H t l - S N q P H t (l+1) =
      q^l*(S N q P H (t+1) l+x*S N q P H (t+1) (l+1)) := by
    simp only [S,show ∀ j, t+1+j=t+(j+1) by intro j;omega]
    exact diffSeries h (fun j => H (t+j)) pl
  rw [pow_add q t l]
  linear_combination plainS h pt l - q^t*d - (q^t*q^l)*plainS h (show 0 < t+1 by omega) l

theorem jump (h : Laws N x q P H) (i : ℕ) :
    P (i+1)-P i = (x+q)*q^i*P i*H (1+i) := by
  rw [add_comm 1 i]
  have step := h.step i
  rw [pow_succ] at step
  have inv := h.inv (i+1) (by omega)
  rw [pow_succ] at inv
  linear_combination H (i+1)*step - (P (i+1)-P i)*inv

theorem baseBar (h : Laws N x x P H) : 2*x*S N x P H 1 1 = P (N+1)-1 := by
  have eq : 2*x*S N x P H 1 1 = ∑ j∈range (N+1), (P (j+1)-P j) := by
    unfold S series
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [jump h,one_mul];ring
  rw [eq,sum_range_sub,h.zero]

theorem basePod (h : Laws N x (x^2) P H) :
    x^3*(1+x)*S N (x^2) P H 1 2 = (1-x)*P (N+1)-1 := by
  let q := x^2
  have eq : x^3*(1+x)*S N q P H 1 2 =
      ∑ j∈range (N+1), (P (j+1)-P j)*q^(j+1) := by
    unfold S series q
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [jump h,two_mul,pow_add,pow_succ (x^2) j]
    ring
  have shift := shiftIndex (fun j => P j*q^j) N
  have nil : q^(N+1)=0 := h.nil
  simp only [nil,mul_zero,h.zero,pow_zero,mul_one,add_zero] at shift
  have data := totalA h 0
  change (1+x*q^0)*P 0*A N q P (0+1)=P (N+1) at data
  simp only [A,series,pow_zero,h.zero,mul_one,one_mul,Nat.zero_add] at data
  rw [eq]
  simp only [sub_mul,sum_sub_distrib]
  have last : (∑ j∈range (N+1), P j*q^(j+1))=q*∑ j∈range (N+1), P j*q^j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [pow_succ];ring
  rw [last]
  have e : x^2=q := rfl
  linear_combination shift + (1-x)*data +
    (∑ j∈range (N+1), P j*q^j)*e

def RB (N : ℕ) (x : R) (P H : ℕ → R) (k : ℕ) :=
  2*P k*S N x P H (k+1) (k+1)
def RP (N : ℕ) (x : R) (P H : ℕ → R) (k : ℕ) :=
  (1+x*(x^2)^k)*P k*S N (x^2) P H (k+1) (k+1+1)

theorem nextBar (h : Laws N x x P H) (k : ℕ) :
    RB N x P H k+x^(2*(k+1)+1)*RB N x P H (k+1)=2*P (N+1) := by
  have inv := h.inv (k+1) (by omega)
  have eq := recurrenceS h (t:=k+1) (l:=k+1) (by omega) (by omega)
  have cancel : ∀ a b, (1-x^(k+1))*a=(1-x^(k+1))*b → a=b := by
    intro a b e
    calc
      _ = (1-x^(k+1))*a*H (k+1) := by rw [mul_right_comm,inv,one_mul]
      _ = b := by rw [e,mul_right_comm,inv,one_mul]
  apply cancel
  unfold RB
  linear_combination 2*P k*eq + 2*x^(2*(k+1)+1)*S N x P H (k+1+1) (k+1+1)*h.step k +
    2*(1-x^(k+1))*totalA h k

theorem nextPod (h : Laws N x (x^2) P H) (k : ℕ) :
    RP N x P H k+x^(4*(k+1)+3)*RP N x P H (k+1)=
    (1-x^(2*(k+1)+1))*P (N+1) := by
  have eq := recurrenceS h (t:=k+1) (l:=k+1+1) (by omega) (by omega)
  unfold RP
  linear_combination P (k+1)*eq - S N (x^2) P H (k+1) (k+1+1)*h.step k +
    (1-x^(2*(k+1)+1))*totalA h (k+1)

def Bsum (x : R) (k : ℕ) :=
  1+2*∑ j∈range k, (-1:R)^(j+1)*x^((j+1)^2)
def Psum (x : R) (k : ℕ) :=
  ∑ j∈range k, (-1:R)^j*(x^(j*(2*j+1))-x^((j+1)*(2*j+1)))

theorem gaussBar (h : Laws N x x P H) (k : ℕ) :
    Bsum x k*P (N+1)=1+(-1:R)^k*x^((k+1)^2)*RB N x P H k := by
  induction k with
  | zero =>
    simp only [Bsum,RB,h.zero,mul_one,pow_zero,range_zero,sum_empty,mul_zero,
      add_zero,one_mul,zero_add,one_pow,pow_one]
    linear_combination -(baseBar h)
  | succ k ih =>
    rw [show Bsum x (k+1)=Bsum x k+2*((-1:R)^(k+1)*x^((k+1)^2)) by
      rw [Bsum,Bsum,sum_range_succ];ring,add_mul,ih]
    linear_combination (-1:R)^k*x^((k+1)^2)*nextBar h k

theorem gaussPod (h : Laws N x (x^2) P H) (k : ℕ) :
    Psum x (k+1)*P (N+1)=
    1+(-1:R)^k*x^((k+1)*(2*(k+1)+1))*RP N x P H k := by
  induction k with
  | zero =>
    norm_num [Psum,RP,h.zero]
    linear_combination -(basePod h)
  | succ k ih =>
    rw [show Psum x (k+1+1)=Psum x (k+1)+
      (-1:R)^(k+1)*(x^((k+1)*(2*(k+1)+1))-x^((k+1+1)*(2*(k+1)+1))) by
      rw [Psum,Psum,sum_range_succ],add_mul,ih]
    linear_combination (-1:R)^k*x^((k+1)*(2*(k+1)+1))*nextPod h k

-- Reduce the formal products modulo X^(N+1). Equality here is
-- sufficient for the coefficient of degree N.
noncomputable def cut (N : ℕ) : Ideal PS := Ideal.span {X^(N+1)}
noncomputable def reduceAt (N : ℕ) := Ideal.Quotient.mk (cut N)
noncomputable def evenGeom (j : ℕ) := geom (2*j)

theorem reduceNil (N : ℕ) : (reduceAt N X)^(N+1)=0 := by
  rw [←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))

theorem sameCoeff {p q : PS} (e : reduceAt N p=reduceAt N q) :
    coeff N p=coeff N q := by
  have div : (X:PS)^(N+1) ∣ p-q := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  have a := PowerSeries.X_pow_dvd_iff.mp div N (Nat.lt_succ_self _)
  rwa [map_sub,sub_eq_zero] at a

theorem barLaw (N : ℕ) : Laws N (reduceAt N X) (reduceAt N X)
    (reduceAt N ∘ bars) (reduceAt N ∘ geom) := by
  refine ⟨reduceNil N,?_,?_,?_⟩
  · simp [barsZero]
  · intro j
    simpa only [Function.comp_apply,map_mul,map_add,map_sub,map_one,map_pow] using
      congrArg (reduceAt N) (barsStep j)
  · intro j pos
    simpa only [Function.comp_apply,map_mul,map_sub,map_one,map_pow] using
      congrArg (reduceAt N) (geomUnit pos)

theorem podLaw (N : ℕ) : Laws N (reduceAt N X) (reduceAt N X^2)
    (reduceAt N ∘ pods) (reduceAt N ∘ evenGeom) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [←pow_mul,mul_comm,pow_mul,reduceNil];norm_num
  · simp [podsZero]
  · intro j
    simpa only [Function.comp_apply,map_mul,map_add,map_sub,map_one,map_pow] using
      congrArg (reduceAt N) (podsStep j)
  · intro j pos
    simpa only [Function.comp_apply,evenGeom,map_mul,map_sub,map_one,map_pow,pow_mul] using
      congrArg (reduceAt N) (geomUnit (show 0<2*j by omega))

theorem exactBar (N k : ℕ) :
    coeff N (Bsum X k*bars (N+1)) =
      coeff N (1+(-1:PS)^k*X^((k+1)^2)*RB N X bars geom k) := by
  apply sameCoeff
  simpa only [Bsum,RB,S,series,Function.comp_apply,map_add,map_sum,map_one,map_mul,map_pow,
    map_neg,map_ofNat] using gaussBar (barLaw N) k

theorem exactPod (N k : ℕ) :
    coeff N (Psum X (k+1)*pods (N+1)) =
      coeff N (1+(-1:PS)^k*X^((k+1)*(2*(k+1)+1))*RP N X pods evenGeom k) := by
  apply sameCoeff
  simpa only [Psum,RP,S,series,Function.comp_apply,map_add,map_sum,map_one,map_mul,map_pow,
    map_neg,map_sub] using gaussPod (podLaw N) k

-- The remainder terms use only nonnegative factors. The j=0
-- summand alone has every coefficient positive.
def NN (f : PS) := ∀ n, 0 ≤ coeff n f
theorem nnRow (b : Bool) (m) : NN (row b m) := by
  intro n
  rw [row,coeff_mk]
  positivity
theorem nnGeom (d) : NN (geom d) := by
  intro n
  rw [geom,coeff_mk]
  split <;> norm_num

theorem nnMul {f g : PS} (hf : NN f) (hg : NN g) : NN (f*g) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (hf _) (hg _)
theorem nnPow {f : PS} (hf : NN f) (k) : NN (f^k) := by
  induction k with
  | zero => intro n;rw [pow_zero,coeff_one];split <;> norm_num
  | succ k ih => rw [pow_succ];exact nnMul ih hf
theorem nnX : NN X := by
  intro n
  simpa using (show 0 ≤ coeff n ((X:PS)^1) by rw [coeff_X_pow];split <;> norm_num)

theorem leadTerm {q : PS} {P H : ℕ → PS}
    (p0 : P 0=1) (p : ∀ j, NN (P j)) (g : ∀ j, NN (H j)) (pq : NN q)
    (N t l : ℕ) {c : PS} (hc : NN c) (n : ℕ) :
    coeff n (c*H t) ≤ coeff n (c*S N q P H t l) := by
  unfold S series
  rw [mul_sum,map_sum]
  have h := single_le_sum (s:=range (N+1)) (f:=fun j =>
      coeff n (c*(P j*q^(l*j)*H (t+j))))
    (fun j _ => nnMul hc (nnMul (nnMul (p j) (nnPow pq _)) (g _)) n)
    (show 0∈range (N+1) by simp)
  simpa only [p0,mul_zero,pow_zero,one_mul,add_zero] using h

theorem barPositive (N k n : ℕ) (pk : 1 ≤ k) : 0 < coeff n (RB N X bars geom k) := by
  have p : 0 < coeff n (bars k) := by
    rw [bars,row,coeff_mk]
    exact_mod_cast countPos true pk n
  have nn : NN (2*bars k) := by
    intro i
    rw [two_mul,map_add]
    exact add_nonneg (nnRow true k i) (nnRow true k i)
  apply lt_of_lt_of_le _ (leadTerm barsZero (fun j => nnRow true j) nnGeom nnX N _ _ nn n)
  rw [coeff_mul]
  have mem : (n,0) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero _)
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun a =>
    coeff a.1 (2*bars k) * coeff a.2 (geom (k+1))) (fun a _ => mul_nonneg (nn _) (nnGeom _ _)) mem)
  simp only [two_mul,map_add,geom,coeff_mk,dvd_zero,ite_true,mul_one]
  exact add_pos p p

theorem podPositive (N k n : ℕ) : 0 < coeff n (RP N X pods evenGeom k) := by
  let c : PS := (1+X*(X^2)^k)*pods k
  have nn : NN c := by
    apply nnMul _ (nnRow false (2*k))
    intro i
    rw [map_add,coeff_one]
    exact add_nonneg (by split <;> norm_num) (nnMul nnX (nnPow (nnPow nnX _) _) i)
  have eq : c*evenGeom (k+1)=pods (k+1) := by
    unfold c evenGeom
    rw [←podsStep,←pow_mul,mul_right_comm,geomUnit (by omega),one_mul]
  have low := leadTerm (H:=evenGeom) podsZero (fun j => nnRow false (2*j)) (fun j => nnGeom (2*j))
    (nnPow nnX 2) N (k+1) (k+1+1) nn n
  rw [eq,pods,row,coeff_mk] at low
  apply lt_of_lt_of_le _ low
  exact_mod_cast countPos false (show 2 ≤ 2*(k+1) by omega) n

theorem signEq (k : ℕ) : Audit.A2381.sign k=(-1:ℤ)^k := by
  simp [Audit.A2381.sign,neg_one_pow_eq_ite,Nat.even_iff]

theorem signCoeff (n k : ℕ) (f : PS) :
    coeff n ((-1:PS)^k*f)=Audit.A2381.sign k*coeff n f := by
  rw [show (-1:PS)^k=PowerSeries.C ((-1:ℤ)^k) by simp,coeff_C_mul,signEq]

theorem weight (b : Bool) {n m : ℕ} (h : n ≤ m) (e : ℕ) :
    coeff n (X^e*row b m)=Audit.A2381.value b ((n:ℤ)-e) := by
  rw [coeff_X_pow_mul',row,coeff_mk,Audit.A2381.value,Int.toNat_sub]
  by_cases le : e ≤ n
  · rw [ite_eq_left le,ite_eq_right (by omega),stableCount b (show n-e ≤ m by omega)]
    rfl
  · rw [ite_eq_right le,ite_eq_left (by omega)]

theorem sumRange (k : ℕ) (f : ℕ → ℤ) :
    ((List.range k).map f).sum=∑ i∈range k, f i := by
  simpa only [List.toFinset_range] using (List.sum_toFinset f (List.nodup_range (n:=k))).symm

theorem readBar (n k : ℕ) : barDelta n k=
    Audit.A2381.sign k*coeff n (Bsum X k*bars (n+1)) := by
  have h := weight true (show n≤n+1 by omega)
  have zero : coeff n (row true (n+1))=Audit.A2381.value true n := by simpa using h 0
  rw [barDelta,List.map_map,sumRange,Bsum,bars,add_mul,one_mul,map_add,zero,two_mul,two_mul,
    add_mul,map_add,sum_mul,map_sum]
  congr 3 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    rw [mul_assoc,signCoeff,h,Nat.cast_pow] <;> rfl

theorem readPod (n k : ℕ) : podDelta n (k+1)=
    Audit.A2381.sign k*coeff n (Psum X (k+1)*pods (n+1)) := by
  rw [podDelta,Nat.add_sub_cancel,sumRange,Psum,pods,sum_mul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h := weight false (show n ≤ 2*(n+1) by omega)
  rw [mul_assoc,signCoeff,sub_mul,map_sub,h,h]
  push_cast
  rfl

theorem signedRemainder {n : ℕ} (pn : 1 ≤ n) (k e : ℕ) (R : PS)
    (positive : ∀ i, 0 < coeff i R) :
    let d := Audit.A2381.sign k * coeff n (1+(-1:PS)^k*X^e*R)
    0 ≤ d ∧ (e≤n → 0 < d) := by
  have sq : Audit.A2381.sign k*Audit.A2381.sign k=1 := by
    unfold Audit.A2381.sign;split <;> norm_num
  dsimp only
  rw [map_add,coeff_one,ite_eq_right (by omega),zero_add,mul_assoc,signCoeff,←mul_assoc,sq,
    one_mul,coeff_X_pow_mul']
  split
  · rename_i le
    exact ⟨(positive _).le,fun _ => positive _⟩
  · omega

theorem prove_claim_1 : Audit.A2381.claim_1 := by
  intro n k pn pk
  rw [readBar,exactBar]
  have first := signedRemainder pn k ((k+1)^2) _ (barPositive n k · pk)
  refine ⟨first.1,first.2,?_⟩
  obtain _|i := k
  · omega
  rw [readPod,exactPod,mul_comm (2*(i+1)+1) (i+1)]
  exact signedRemainder pn i _ _ (podPositive n i)

end Sub.S8290
