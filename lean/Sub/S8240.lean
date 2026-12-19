import Mathlib
import Audit.A2352

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8240

open Audit.A2352

-- Separate the largest part by multiplicity, retaining exactly the
-- Boolean condition used by the finite enumeration.
abbrev Over := List (ℕ × Bool)
def plain (w : Over) := w.all (fun a => !a.2)
def good (w : Over) :=
  w.all fun (x,b) => !b || w.all (fun (y,c) => c || decide (y<x))

def rows (m n c : ℕ) : List Over :=
  let tails := overpartitionLists m (n-c*(m+1))
  if c=0 then tails else
    (tails.map fun w => List.replicate c (m+1,false) ++ w) ++
    (tails.map fun w => (m+1,true)::(List.replicate (c-1) (m+1,false) ++ w))

theorem enumerate (m n : ℕ) :
    overpartitionLists (m+1) n = (List.range (n/(m+1)+1)).flatMap (rows m n) := by
  rw [overpartitionLists];rfl

theorem boundParts {m n : ℕ} {w : Over} (hw : w∈overpartitionLists m n) :
    ∀ a∈w, a.1 ≤ m := by
  induction m generalizing n w with
  | zero =>
    rw [overpartitionLists] at hw
    split at hw <;> simp_all
  | succ m ih =>
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp ((enumerate m n) ▸ hw)
    unfold rows at hc
    dsimp only at hc
    split at hc
    · exact fun a ha => (ih hc a ha).trans (Nat.le_succ _)
    rw [List.mem_append] at hc
    rcases hc with a|a <;> obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a <;> intro z hz
    · rcases List.mem_append.mp hz with l|l
      · have e := (List.mem_replicate.mp l).2;subst z;simp
      · exact (ih hu z l).trans (Nat.le_succ _)
    · rcases List.mem_cons.mp hz with rfl|l
      · simp
      rcases List.mem_append.mp l with b|b
      · have e := (List.mem_replicate.mp b).2;subst z;simp
      · exact (ih hu z b).trans (Nat.le_succ _)

theorem plainRep (m c : ℕ) (w : Over) : plain (List.replicate c (m,false) ++ w) = plain w := by
  simp [plain]

theorem unmarked {m n : ℕ} {w : Over} (hw : w∈overpartitionLists m n) (c : ℕ) :
    good (List.replicate (c+1) (m+1,false) ++ w) = plain w := by
  rw [List.replicate_succ,List.cons_append]
  let u := List.replicate c (m+1,false) ++ w
  have bound : ∀ z∈u, z.1 ≤ m+1 := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · have := (List.mem_replicate.mp h).2;subst z;simp
    · exact (boundParts hw z h).trans (Nat.le_succ _)
  change good ((m+1,false)::u) = _
  rw [←plainRep (m+1) c w]
  change _ = plain u
  apply Bool.eq_iff_iff.mpr
  simp only [good,plain,List.all_eq_true,List.forall_mem_cons,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,h⟩ z hz
    obtain ⟨x,b⟩ := z
    rcases h (x,b) hz with yes|no
    · exact yes
    · have v : x ≤ m+1 := bound _ hz
      simp at no
      omega
  · intro h
    refine ⟨by simp,?_⟩
    rintro ⟨x,b⟩ hz
    exact Or.inl (h _ hz)

theorem marked {m n : ℕ} {w : Over} (hw : w∈overpartitionLists m n) :
    good ((m+1,true)::w) = good w := by
  apply Bool.eq_iff_iff.mpr
  simp only [good,List.all_eq_true,List.forall_mem_cons,Bool.or_eq_true,decide_eq_true_eq]
  simp
  exact fun _ a ha => boundParts hw (a,false) ha

theorem clash (m : ℕ) (w : Over) : good ((m,true)::(m,false)::w) = false := by
  simp [good]

def cnt (f : Over → Bool) (m n : ℕ) := ((overpartitionLists m n).filter f).length

theorem rowPlain (m n c : ℕ) :
    ((rows m n c).filter plain).length = cnt plain m (n-c*(m+1)) := by
  cases c with
  | zero => simp [rows,cnt]
  | succ c =>
    simp only [rows,Nat.succ_ne_zero,ite_false,List.filter_append,List.filter_map,
      Function.comp_def,plainRep,List.length_append,List.length_map]
    simp [plain,cnt]
    rfl

theorem rowGood (m n c : ℕ) :
    ((rows m n (c+1)).filter good).length =
      cnt plain m (n-(c+1)*(m+1)) + if c=0 then cnt good m (n-(m+1)) else 0 := by
  let d := n-(c+1)*(m+1)
  have first : ((overpartitionLists m d).filter
      (fun w => good (List.replicate (c+1) (m+1,false) ++ w))) =
      (overpartitionLists m d).filter plain :=
    List.filter_congr (fun _ hw => unmarked hw c)
  simp only [rows,Nat.succ_ne_zero,ite_false,List.filter_append,List.filter_map,
    Function.comp_def,Nat.add_sub_cancel,List.length_append,List.length_map]
  rw [first]
  congr 1
  cases c with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,ite_true,zero_add,one_mul]
    exact congrArg List.length (List.filter_congr fun w hw => marked hw)
  | succ c =>
    simp [List.replicate_succ,clash]

theorem levelCount (f : Over → Bool) (m n : ℕ) :
    cnt f (m+1) n = cnt f m n +
      ((List.range (n/(m+1))).map (fun c => ((rows m n (c+1)).filter f).length)).sum := by
  unfold cnt
  rw [enumerate,List.filter_flatMap,List.length_flatMap,List.range_succ_eq_map,List.map_cons,
    List.map_map,List.sum_cons]
  simp [rows,Function.comp_def]

theorem unmarkedCount (m n : ℕ) :
    cnt plain (m+1) n = cnt plain m n +
      if m+1≤n then cnt plain (m+1) (n-(m+1)) else 0 := by
  rw [levelCount]
  congr 1
  simp only [rowPlain]
  split
  · rename_i le
    rw [Nat.div_eq_sub_div (Nat.succ_pos m) le]
    unfold cnt
    rw [enumerate,List.filter_flatMap,List.length_flatMap]
    simp only [rowPlain,cnt,Nat.succ_mul,Nat.sub_sub]
    simp only [add_comm (m+1)]
  · rename_i lt
    rw [Nat.div_eq_of_lt (by omega)]
    simp

theorem overCount (m n : ℕ) :
    cnt good (m+1) n = cnt good m n +
      if m+1≤n then cnt good m (n-(m+1))+cnt plain (m+1) (n-(m+1)) else 0 := by
  have a := levelCount plain m n
  have b := unmarkedCount m n
  rw [levelCount]
  simp only [rowGood,List.sum_map_add]
  simp only [rowPlain] at a
  split
  · rename_i le
    rw [ite_eq_left le] at b
    have onlyOne : ((List.range (n/(m+1))).map
        (fun c => if c=0 then cnt good m (n-(m+1)) else 0)).sum=cnt good m (n-(m+1)) := by
      rw [Nat.div_eq_sub_div (Nat.succ_pos m) le,List.range_succ_eq_map]
      simp [Function.comp_def]
    rw [onlyOne]
    omega
  · rename_i lt
    rw [Nat.div_eq_of_lt (by omega)]
    simp

-- P counts ordinary partitions, G counts the separated ones, A counts
-- distinct partitions, and W is the two-color comparison series.
open PowerSeries
abbrev RingS := PowerSeries ℤ
noncomputable def P (m : ℕ) : RingS := PowerSeries.mk (fun n => (cnt plain m n:ℤ))
noncomputable def G (m : ℕ) : RingS := PowerSeries.mk (fun n => (cnt good m n:ℤ))
noncomputable def W (m : ℕ) : RingS := PowerSeries.mk (fun n => (twoDistinctCount m n:ℤ))
noncomputable def A : ℕ → RingS
  | 0 => 1
  | m+1 => (1+X^(m+1))*A m

theorem pZero : P 0=1 := by
  ext n
  cases n <;> simp [P,coeff_mk,cnt,overpartitionLists,coeff_one]
  rfl
theorem gZero : G 0=1 := by
  ext n
  cases n <;> simp [G,coeff_mk,cnt,overpartitionLists,good,coeff_one]
theorem wZero : W 0=1 := by
  ext n
  cases n <;> simp [W,coeff_mk,twoDistinctCount,coeff_one]

theorem pStep (m : ℕ) : (1-X^(m+1))*P (m+1)=P m := by
  rw [sub_mul,one_mul]
  ext n
  simp only [P,map_sub,coeff_X_pow_mul',coeff_mk]
  have h := unmarkedCount m n
  split <;> rename_i cond <;> simp only [cond,ite_true,ite_false] at h <;> omega

theorem gStep (m : ℕ) : G (m+1)=(1+X^(m+1))*G m+X^(m+1)*P (m+1) := by
  rw [add_mul,one_mul]
  ext n
  simp only [G,P,map_add,coeff_X_pow_mul',coeff_mk]
  rw [overCount]
  split <;> simp [add_assoc]

theorem wStep (m : ℕ) : W (m+1)=(1+X^(m+1))^2*W m := by
  rw [show (1+X^(m+1):RingS)^2*W m =
    W m+(X^(m+1)*W m+X^(m+1)*W m)+X^(2*(m+1))*W m by
      rw [mul_comm 2 (m+1),pow_mul];ring]
  ext n
  simp only [W,map_add,coeff_X_pow_mul',coeff_mk]
  rw [twoDistinctCount]
  split_ifs <;> omega

theorem wEq (m) : W m=A m^2 := by
  induction m with
  | zero => simp [wZero,A]
  | succ m h => rw [wStep,A,h,mul_pow]

noncomputable def U (m : ℕ) : RingS := PowerSeries.expand 2 (by decide) (P m)
theorem uZero : U 0 = 1 := by rw [U,pZero,map_one]
theorem uStep (m : ℕ) : (1-X^(2*(m+1)))*U (m+1)=U m := by
  have e := congrArg (PowerSeries.expand 2 (by decide)) (pStep m)
  simpa only [U,map_mul,map_sub,map_one,map_pow,expand_X,←pow_mul] using e

theorem pEq (m) : P m=A m*U m := by
  induction m with
  | zero => simp [pZero,uZero,A]
  | succ m h =>
    have unit : (1-X^(m+1) : RingS) ≠ 0 := by
      intro eq
      have c := congrArg (constantCoeff (R:=ℤ)) eq
      simp at c
    apply mul_left_cancel₀ unit
    rw [pStep,h,A,←uStep m,mul_comm 2 (m+1),pow_mul]
    ring

-- A finite q-series identity. Its last error term will disappear
-- modulo X^(m+1), so no interchange of infinite sums is needed.
noncomputable def S : ℕ → ℕ → RingS
  | 0, _ => 1
  | m+1, k => S m k + X^(k*(m+1))*U (m+1)

theorem gEq (m) : G m=A m*S m 1 := by
  induction m with
  | zero => simp [gZero,A,S]
  | succ m ih =>
    rw [gStep,ih,pEq,S,A,one_mul]
    ring

theorem shiftEq (m k : ℕ) :
    (1-X^k)*S m k=S m (k+2)-X^(k*(m+1))*U m := by
  induction m with
  | zero => simp [S,uZero]
  | succ m ih =>
    rw [S,S,mul_add,ih,←uStep m,
      add_mul (k:ℕ) 2 (m+1),pow_add,show k*(m+1+1)=k*(m+1)+k by ring,pow_add]
    ring

noncomputable def Q : ℕ → RingS
  | 0 => 1
  | m+1 => (1-X^(m+1))*Q m
noncomputable def B : ℕ → RingS
  | 0 => 1
  | m+1 => (1-X^(2*m+1))*B m

theorem inverseP (m) : P m*Q m=1 := by
  induction m with
  | zero => simp [pZero,Q]
  | succ m ih =>
    rw [Q,←mul_assoc,mul_comm (P (m+1)),pStep,ih]

theorem interleave (m) : A m*B m*Q m=Q (2*m) := by
  induction m with
  | zero => simp [A,B,Q]
  | succ m ih =>
    rw [A,B,Q,show 2*(m+1)=2*m+1+1 by ring,Q,Q,←ih,
      show 2*m+1+1=(m+1)*2 by ring,pow_mul]
    ring

-- First prove the identity after mapping to any commutative ring
-- in which all powers of X above the desired degree vanish.
theorem truncateEq {R : Type} [CommRing R] (m : ℕ) (π : RingS →+* R)
    (nil : ∀ i : ℕ, m < i → π (X^i)=0) : π (G m)=π (W m) := by
  have stable : ∀ j ≥ m, π (Q j)=π (Q m) := by
    intro j le
    induction j,le using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [Q,map_mul,map_sub,nil _ (by omega),map_one,sub_zero,one_mul,ih]
  have first : π (A m)*π (B m)=1 := by
    have base := congrArg π (interleave m)
    rw [map_mul,map_mul,stable (2*m) (by omega)] at base
    have inv : π (Q m)*π (P m)=1 := by
      rw [←map_mul,mul_comm,inverseP,map_one]
    exact calc
      _ = π (A m)*π (B m)*(π (Q m)*π (P m)) := by rw [inv,mul_one]
      _ = 1 := by rw [←mul_assoc,base,inv]
  have shift (k : ℕ) (pk : 0<k) :
      π (1-X^k)*π (S m k)=π (S m (k+2)) := by
    have high : m < k*(m+1) := by nlinarith
    rw [←map_mul,shiftEq,map_sub,map_mul,nil _ high,zero_mul,sub_zero]
  have chain (j : ℕ) : π (B j)*π (S m 1)=π (S m (2*j+1)) := by
    induction j with
    | zero => simp [B]
    | succ j ih =>
      rw [B,map_mul,mul_assoc,ih,shift _ (by omega),show 2*(j+1)+1=2*j+1+2 by omega]
  have last (i : ℕ) : π (S i (2*m+1))=1 := by
    induction i with
    | zero => rw [S,map_one]
    | succ i ih =>
      rw [S,map_add,map_mul,nil _ (by nlinarith),zero_mul,add_zero,ih]
  have e : π (S m 1)=π (A m) := calc
    _ = π (A m)*π (B m)*π (S m 1) := by rw [first,one_mul]
    _ = π (A m) := by rw [mul_assoc,chain,last,mul_one]
  rw [gEq,wEq,map_mul,map_pow,e,pow_two]

theorem prove_claim_1 : Audit.A2352.claim_1 := by
  intro n
  let I : Ideal RingS := Ideal.span {X^(n+1)}
  let π := Ideal.Quotient.mk I
  have nil (i : ℕ) (hi : n < i) : π (X^i)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (pow_dvd_pow _ (show n+1 ≤ i from hi)))
  have div : (X : RingS)^(n+1) ∣ G n-W n :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (truncateEq n π nil))
  have co := PowerSeries.X_pow_dvd_iff.mp div n (Nat.lt_succ_self _)
  rw [map_sub,sub_eq_zero,G,W,coeff_mk,coeff_mk] at co
  change cnt good n n=twoDistinctCount n n
  exact_mod_cast co

end Sub.S8240
