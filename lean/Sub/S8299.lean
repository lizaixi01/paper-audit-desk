import Mathlib
import Audit.A2372

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8299

open Audit.A2372

open PowerSeries Finset

abbrev SeriesZ := PowerSeries ℤ

-- Charge is the number of unmarked odd parts minus the number of
-- marked odd parts. Interchanging the markings negates the charge,
-- so the coefficients for the two signs are stored just once.
noncomputable def oddMon (m : ℕ) : SeriesZ := X^(2*m+1)

theorem oddNext (m : ℕ) : oddMon (m+1) = oddMon m * X^2 := by
  rw [oddMon,oddMon,← pow_add,show 2*(m+1)+1=2*m+1+2 by omega]

theorem evenUnit (m : ℕ) : IsUnit (1-X*oddMon m) := by
  rw [isUnit_iff_constantCoeff,map_sub,map_one,map_mul,constantCoeff_X,zero_mul,sub_zero]
  exact isUnit_one

noncomputable def geo (m : ℕ) : SeriesZ := ↑((evenUnit m).unit⁻¹)

theorem cancelGeo (m : ℕ) : (1-X*oddMon m)*geo m = 1 := by
  exact Units.mul_inv (evenUnit m).unit

def previous : ℕ → ℕ
  | 0 => 1
  | j+1 => j

noncomputable def charge : ℕ → ℕ → SeriesZ
  | 0,j => if j=0 then 1 else 0
  | m+1,j => geo m * ((1+oddMon m^2)*charge m j +
      oddMon m*(charge m (previous j)+charge m (j+1)))

theorem chargeStep (m j : ℕ) :
    (1-X*oddMon m)*charge (m+1) j = (1+oddMon m^2)*charge m j +
      oddMon m*(charge m (previous j)+charge m (j+1)) := by
  rw [charge,← mul_assoc,cancelGeo,one_mul]

theorem chargeZero {m j : ℕ} (h : m < j) : charge m j = 0 := by
  induction m generalizing j with
  | zero => rw [charge,ite_eq_right h.ne']
  | succ m ih =>
    have hp : m < previous j := by cases j <;> simp only [previous] <;> omega
    rw [charge,ih hp,ih (by omega : m < j),ih (by omega : m < j+1)]
    ring

-- Shifting the charge by one gives a finite identity. The exceptional
-- index zero uses the equality of the two charges +1 and -1.
theorem chargeShift (m j : ℕ) :
    (1-oddMon m*oddMon j)*charge m (j+1) = (oddMon j-oddMon m)*charge m j := by
  induction m generalizing j with
  | zero =>
    cases j <;> simp [charge]
  | succ m ih =>
    have ht : (oddMon j-oddMon m*X^2)*charge m (previous j) =
        (X^2-oddMon m*oddMon j)*charge m j := by
      cases j with
      | zero =>
        have hh := ih 0
        simp only [show oddMon 0 = X by rw [oddMon];simp] at hh ⊢
        rw [previous]
        linear_combination X*hh
      | succ j =>
        rw [previous,oddNext]
        linear_combination -(X^2)*(ih j)
    have hu := ih (j+1)
    rw [oddNext] at hu
    apply (evenUnit m).mul_left_cancel
    rw [oddNext,mul_left_comm (1-X*oddMon m),chargeStep,
      mul_left_comm (1-X*oddMon m),chargeStep,previous]
    linear_combination (X^2*oddMon m^2+1)*(ih j) + oddMon m*hu - oddMon m*ht

-- The series for a prescribed charge and an even largest part < 2m.
noncomputable def leading (m j : ℕ) : SeriesZ :=
  ∑ p ∈ range m, X^(2*p)*charge p j

theorem leadingStep (m j : ℕ) :
    X*(1-X*oddMon j)*charge (m+1) (j+1) =
      (X-oddMon m)*charge m (j+1)+X*oddMon m*charge m j-charge m (j+2) := by
  apply (evenUnit m).mul_left_cancel
  rw [mul_left_comm (1-X*oddMon m),chargeStep,previous]
  have hh := chargeShift m (j+1)
  rw [oddNext] at hh
  linear_combination hh + oddMon m*X^2*(chargeShift m j)

theorem leadingShift (m j : ℕ) :
    X*leading m j - X^2*oddMon j*leading m (j+2) =
      (1-X*oddMon j)*charge m (j+1) := by
  induction m with
  | zero => simp [leading,charge]
  | succ m ih =>
    have hs (i : ℕ) : leading (m+1) i = leading m i + X^(2*m)*charge m i := by
      rw [leading,leading,sum_range_succ]
    apply mul_left_cancel₀ (X_ne_zero (R:=ℤ))
    rw [hs,hs,← mul_assoc X (1-X*oddMon j),leadingStep]
    have hh := chargeShift m (j+1)
    rw [oddNext] at hh
    have he : oddMon m = X^(2*m)*X := by rw [oddMon,pow_succ]
    rw [he] at hh ⊢
    linear_combination X*ih + hh

theorem leadingZero {m j : ℕ} (h : m ≤ j) : leading m j = 0 := by
  apply sum_eq_zero
  intro p hp
  rw [chargeZero ((mem_range.mp hp).trans_le h),mul_zero]

noncomputable def total (m : ℕ) : SeriesZ :=
  charge m 0 + 2 * ∑ j ∈ range m, charge m (j+1)

noncomputable def totalLeading (m : ℕ) : SeriesZ :=
  leading m 0 + 2 * ∑ j ∈ range m, leading m (j+1)

theorem totalLeadingStep (m : ℕ) :
    totalLeading (m+1) = totalLeading m + X^(2*m) * total m := by
  have hs (i : ℕ) : leading (m+1) i = leading m i + X^(2*m)*charge m i := by
    rw [leading,leading,sum_range_succ]
  rw [totalLeading,totalLeading,total,sum_range_succ,leadingZero (le_refl (m+1)),add_zero]
  simp_rw [hs]
  rw [sum_add_distrib,← mul_sum]
  ring

theorem totalStep (m : ℕ) : (1-X*oddMon m)*total (m+1) = (1+oddMon m)^2*total m := by
  let S := ∑ j ∈ range m, charge m (j+1)
  have hs : (∑ j ∈ range (m+1), charge m (j+1)) = S := by
    rw [sum_range_succ,chargeZero (by omega : m < m+1),add_zero]
  have hl : (∑ j ∈ range (m+1), charge m j) = S + charge m 0 := sum_range_succ' _ _
  have hr : (∑ j ∈ range (m+1), charge m (j+1+1)) = S - charge m 1 := by
    have he := sum_range_succ' (fun j => charge m (j+1)) (m+1)
    rw [sum_range_succ,hs,chargeZero (by omega : m < m+1+1),add_zero] at he
    exact eq_sub_of_add_eq he.symm
  rw [total,total,mul_add,mul_left_comm (1-X*oddMon m) 2,mul_sum,chargeStep,previous]
  simp_rw [chargeStep,previous]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,hs,hl,hr]
  unfold S
  ring

theorem negateOdd (m : ℕ) : rescale (-1:ℤ) (oddMon m) = -oddMon m := by
  rw [oddMon,map_pow,rescale_X,map_neg,map_one,mul_pow,pow_succ (-1:SeriesZ),pow_mul (-1:SeriesZ)]
  simp

theorem negateCharge (m j : ℕ) :
    rescale (-1:ℤ) (charge m j) = (-1:SeriesZ)^j*charge m j := by
  induction m generalizing j with
  | zero =>
    rw [charge]
    split
    next h => simp [h]
    next => simp
  | succ m ih =>
    have hh := congrArg (rescale (-1:ℤ)) (chargeStep m j)
    have hp : (-1:SeriesZ)^(previous j) = -(-1:SeriesZ)^j := by
      cases j <;> simp [previous,pow_succ]
    simp only [map_mul,map_sub,map_add,map_pow,map_one,rescale_X,map_neg,
      negateOdd,ih,hp,neg_one_mul,neg_mul_neg] at hh
    apply (evenUnit m).mul_left_cancel
    rw [hh,mul_left_comm (1-X*oddMon m),chargeStep,pow_succ (-1:SeriesZ) j]
    ring

theorem evenChargeOddDegree {n j : ℕ} (m : ℕ) (hn : n % 2 = 1) (hj : j % 2 = 0) :
    coeff n (leading m j) = 0 := by
  have h : rescale (-1:ℤ) (leading m j) = leading m j := by
    rw [leading,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,map_pow,rescale_X,map_neg,map_one,neg_one_mul,(even_two_mul i).neg_pow,
      negateCharge,(Nat.even_iff.mpr hj).neg_one_pow,one_mul]
  have he := congrArg (coeff (R:=ℤ) n) h
  rw [coeff_rescale,(Nat.odd_iff.mpr hn).neg_one_pow] at he
  omega

abbrev SeriesTwo := PowerSeries (ZMod 2)
noncomputable def paritySeries := PowerSeries.map (Int.castRingHom (ZMod 2))
noncomputable def factorD (i : ℕ) : SeriesTwo := 1-X^i
noncomputable def fours (m : ℕ) := ∏ i ∈ range m, factorD (4*(i+1))
noncomputable def highFactors (m : ℕ) := ∏ i ∈ range m, factorD (2*(m+1+i))

theorem twoZeroSeries : (2:SeriesTwo) = 0 := by
  have he := congrArg (C (R:=ZMod 2)) (by decide : (2:ZMod 2)=0)
  simpa only [map_ofNat,map_zero] using he

theorem squareModTwo (v : SeriesTwo) : (1+v)^2 = 1-v^2 := by
  have h₁ : (2:SeriesTwo)*v = 0 := by rw [twoZeroSeries,zero_mul]
  have h₂ : (2:SeriesTwo)*v^2 = 0 := by rw [twoZeroSeries,zero_mul]
  linear_combination h₁ + h₂

theorem parityStep (m : ℕ) :
    factorD (2*(m+1))*paritySeries (total (m+1)) =
    factorD (2*(2*m+1))*paritySeries (total m) := by
  have hh := congrArg paritySeries (totalStep m)
  have hx : paritySeries X = X := map_X _
  rw [map_mul,map_sub,map_one,map_mul,hx,map_mul,map_pow,map_add,map_one,
    squareModTwo,oddMon,map_pow,hx,← pow_succ',← pow_mul] at hh
  rw [factorD,factorD,show 2*(m+1)=2*m+1+1 by omega,mul_comm 2 (2*m+1)]
  exact hh

theorem highStep (m : ℕ) :
    factorD (2*(m+1))*highFactors (m+1) =
      highFactors m * factorD (2*(2*m+1)) * factorD (4*(m+1)) := by
  let f (i : ℕ) := factorD (2*(m+1+i))
  have he : factorD (2*(m+1))*highFactors (m+1) = ∏ i ∈ range (m+2), f i := by
    rw [prod_range_succ',mul_comm]
    refine congrArg₂ (·*·) (prod_congr rfl ?_) rfl
    exact fun i _ => congrArg factorD (by omega)
  rw [he,prod_range_succ,prod_range_succ]
  have h₁ : f m = factorD (2*(2*m+1)) := congrArg factorD (by omega)
  have h₂ : f (m+1) = factorD (4*(m+1)) := congrArg factorD (by omega)
  rw [h₁,h₂]
  rfl

theorem factorUnit {d : ℕ} (hd : d ≠ 0) : IsUnit (factorD d) := by
  rw [isUnit_iff_constantCoeff,factorD,map_sub,map_one,map_pow,constantCoeff_X,
    zero_pow hd,sub_zero]
  exact isUnit_one

-- Pairing the odd and even factors leaves only an upper tail.
theorem clearFours (m : ℕ) :
    fours m * paritySeries (total m) = highFactors m := by
  induction m with
  | zero => simp [fours,highFactors,total,charge]
  | succ m ih =>
    apply (factorUnit (by omega : 2*(m+1) ≠ 0)).mul_left_cancel
    rw [highStep,← ih,show fours (m+1) = fours m * factorD (4*(m+1))
      by rw [fours,prod_range_succ];rfl]
    linear_combination (fours m * factorD (4*(m+1))) * (parityStep m)

theorem highCoeff (m j n : ℕ) (hn : n < 2*(m+1)) :
    coeff n (∏ i ∈ range j, factorD (2*(m+1+i))) = coeff n (1:SeriesTwo) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ,factorD,mul_sub,mul_one,map_sub,ih,coeff_mul_X_pow',
      ite_eq_right (by omega : ¬ 2*(m+1+j) ≤ n),sub_zero]

def Vanishes (N : ℕ) (f : SeriesTwo) : Prop :=
  ∀ n : ℕ, n < N → n%4=2 → coeff n f = 0

theorem undoFactor {N j : ℕ} {f : SeriesTwo}
    (h : Vanishes N (factorD (4*(j+1))*f)) : Vanishes N f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hr
    have hh := h _ hn hr
    rw [factorD,sub_mul,one_mul,map_sub,coeff_X_pow_mul'] at hh
    apply sub_eq_zero.mp hh |>.trans
    split
    next he => exact ih _ (by omega) (by omega) (by omega)
    next => rfl

theorem undoFours {N : ℕ} (m : ℕ) (f : SeriesTwo) (h : Vanishes N (fours m*f)) :
    Vanishes N f := by
  induction m with
  | zero => simpa [fours] using h
  | succ m ih =>
    rw [fours,prod_range_succ,mul_comm _ (factorD _),mul_assoc] at h
    exact ih (undoFactor h)

theorem chargeBaseEven {m n : ℕ} (hn : n < 2*(m+1)) (hr : n%4=2) :
    2 ∣ coeff n (charge m 0) := by
  have hh : Vanishes (2*(m+1)) (paritySeries (total m)) := by
    apply undoFours m
    rw [clearFours]
    intro r h₁ h₂
    rw [highFactors,highCoeff _ _ _ h₁,coeff_one,ite_eq_right (by omega : r ≠ 0)]
  have he := hh n hn hr
  rw [total,map_add,map_mul,map_ofNat,twoZeroSeries,zero_mul,add_zero,
    paritySeries,coeff_map] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he

theorem lowShift {m n : ℕ} (hn : n < 2*m+1) (j : ℕ) :
    coeff n (charge m (j+1)) =
      if 2*j+1 ≤ n then coeff (n-(2*j+1)) (charge m j) else 0 := by
  have hh := congrArg (coeff (R:=ℤ) n) (chargeShift m j)
  rw [oddMon,oddMon,sub_mul,one_mul,sub_mul,← pow_add,map_sub,map_sub,
    coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_right (by omega : ¬ 2*m+1+(2*j+1) ≤ n),
    ite_eq_right (by omega : ¬ 2*m+1 ≤ n),sub_zero,sub_zero] at hh
  exact hh

theorem evenRow {m n : ℕ} (hn : n < 2*m+1) (hr : n%4=2) (j : ℕ) :
    2 ∣ coeff n (charge m (2*j)) := by
  induction j generalizing n with
  | zero => exact chargeBaseEven (by omega) hr
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,lowShift hn]
    split
    next he =>
      rw [lowShift (by omega : n-(2*(2*j+1)+1) < 2*m+1)]
      split
      next => exact ih (by omega) (by omega)
      next => exact dvd_zero _
    next => exact dvd_zero _

theorem rowParity {m n : ℕ} (hn : n+1 < 2*m+1) (hr : n%4=1) (j : ℕ) :
    2 ∣ coeff n (leading m j) := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    by_cases he : j%2=0
    · rw [evenChargeOddDegree _ (by omega) he]
      exact dvd_zero _
    obtain ⟨w,hw⟩ : ∃ w, j+1=2*w := ⟨(j+1)/2,by omega⟩
    have hh := congrArg (coeff (R:=ℤ) (n+1)) (leadingShift m j)
    rw [oddMon,sub_mul,one_mul,map_sub,map_sub,
      show X^2*(X:SeriesZ)^(2*j+1)=X^(2*j+3) by rw [← pow_add];congr 1;omega,
      show (X:SeriesZ)*X^(2*j+1)=X^(2*j+2) by rw [← pow_succ'],
      show (X:SeriesZ)*leading m j=X^1*leading m j by rw [pow_one],
      coeff_X_pow_mul,coeff_X_pow_mul',coeff_X_pow_mul',hw] at hh
    have h₁ := evenRow hn (by omega) w
    have h₂ : 2 ∣ (if 2*j+2 ≤ n+1 then coeff (n+1-(2*j+2)) (charge m (2*w)) else 0) := by
      split
      next => exact evenRow (by omega) (by omega) _
      next => exact dvd_zero _
    have h₃ : 2 ∣ (if 2*j+3 ≤ n+1 then coeff (n+1-(2*j+3)) (leading m (j+2)) else 0) := by
      split
      next => exact ih _ (by omega) (by omega) (by omega) _
      next => exact dvd_zero _
    omega

theorem leadingModFour {m n : ℕ} (hn : n+1 < 2*m+1) (hr : n%4=1) :
    4 ∣ coeff n (totalLeading m) := by
  have hsum : 2 ∣ ∑ j ∈ range m, coeff n (leading m (j+1)) :=
    dvd_sum fun j _ => rowParity hn hr _
  rw [totalLeading,two_mul,map_add,map_add,map_sum,
    evenChargeOddDegree _ (by omega : n%2=1) (by decide : 0%2=0)]
  omega

abbrev Parts := List (ℕ × Bool)

def boundedParts (m : ℕ) (p : Parts) := ∀ a ∈ p, a.1 ≤ m
def highParts (v : ℕ) (p : Parts) := ∀ a ∈ p, a.1 = v

def extensions (m n k : ℕ) : List Parts :=
  let tails := choices m (n-k*(m+1))
  if k==0 then tails else
    (tails.map fun t => List.replicate k (m+1,false) ++ t) ++
    (tails.map fun t => (m+1,true)::(List.replicate (k-1) (m+1,false) ++ t))

theorem allChoices (m n : ℕ) : choices (m+1) n =
    ((List.range (n/(m+1)+1)).map (extensions m n)).flatten := by
  rw [choices]
  rfl

theorem plainHigh (v k : ℕ) : highParts v (List.replicate k (v,false)) := by
  intro a ha
  rw [(List.mem_replicate.mp ha).2]

theorem barHigh (v k : ℕ) : highParts v ((v,true)::List.replicate k (v,false)) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h
  · rfl
  exact plainHigh v k _ h

theorem joinBound {m : ℕ} {u t : Parts} (hu : highParts (m+1) u)
    (ht : boundedParts m t) : boundedParts (m+1) (u++t) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (fun h => (hu _ h).le) (fun h => Nat.le.step (ht _ h))

theorem choiceBound {m n : ℕ} {p : Parts} (h : p ∈ choices m n) : boundedParts m p := by
  induction m generalizing n p with
  | zero =>
    rw [choices] at h
    split at h
    · simp at h;subst p;simp [boundedParts]
    simp at h
  | succ m ih =>
    rw [allChoices] at h
    obtain ⟨L,hL,hp⟩ := List.mem_flatten.mp h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hL
    rw [extensions] at hp
    split at hp
    · exact fun a ha => Nat.le.step (ih hp a ha)
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      exact joinBound (plainHigh _ _) (ih hu)
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    exact joinBound (barHigh _ _) (ih hu)

def topPart (p : Parts) := p.foldl (fun m e => max m e.1) 0

theorem boundedFold {m : ℕ} {p : Parts} (h : boundedParts m p) :
    p.foldl (fun k e => max k e.1) m = m := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.foldl_cons,max_eq_left (h _ List.mem_cons_self)]
    exact ih (fun _ hp => h _ (List.mem_cons_of_mem _ hp))

theorem largestJoin {m : ℕ} {u t : Parts} (hu : highParts (m+1) u) (hn : u ≠ [])
    (ht : boundedParts m t) : topPart (u++t)=m+1 := by
  obtain ⟨a,y,rfl⟩ := List.exists_cons_of_ne_nil hn
  rw [topPart,List.cons_append,List.foldl_cons,hu _ List.mem_cons_self,max_eq_right (Nat.zero_le _)]
  exact boundedFold (joinBound (fun _ he => hu _ (List.mem_cons_of_mem _ he)) ht)

def localTest (p : Parts) (e : ℕ × Bool) : Bool :=
  if e.1%2==0 then !e.2 else
    decide ((p.filter fun d => e.1==d.1 && e.2==d.2).length ≤ 1)

theorem validJoin {m : ℕ} {u t : Parts} (hu : highParts (m+1) u) (ht : boundedParts m t) :
    valid (u++t) = (valid u && valid t) := by
  have h₁ (a : ℕ × Bool) (ha : a ∈ u) : localTest (u++t) a = localTest u a := by
    have he : (t.filter fun d => a.1==d.1 && a.2==d.2) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have := ht b hb
      have := hu a ha
      simp [show a.1 ≠ b.1 by omega]
    rw [localTest,localTest,List.filter_append,he,List.append_nil]
  have h₂ (a : ℕ × Bool) (ha : a ∈ t) : localTest (u++t) a = localTest t a := by
    have he : (u.filter fun d => a.1==d.1 && a.2==d.2) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have := ht a ha
      have := hu b hb
      simp [show a.1 ≠ b.1 by omega]
    rw [localTest,localTest,List.filter_append,he,List.nil_append]
  change (u++t).all (localTest (u++t)) = (u.all (localTest u) && t.all (localTest t))
  rw [List.all_append]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.all_eq_true]
  exact and_congr (forall_congr' fun a => forall_congr' fun ha => by rw [h₁ a ha])
    (forall_congr' fun a => forall_congr' fun ha => by rw [h₂ a ha])

def keep (e : Bool) (p : Parts) :=
  valid p && (!e || topPart p % 2 == 0)

def tally (e : Bool) (m n : ℕ) : ℕ := ((choices m n).filter (keep e)).length

theorem plainBlock (v k : ℕ) :
    valid (List.replicate (k+1) (v,false)) = (v%2==0 || k==0) := by
  apply Bool.eq_iff_iff.mpr
  simp [valid,List.filter_replicate]

theorem barBlock (v k : ℕ) :
    valid ((v,true)::List.replicate k (v,false)) =
      (!(v%2==0) && decide (k ≤ 1)) := by
  apply Bool.eq_iff_iff.mpr
  simp [valid]
  omega

theorem keepBlock {m n : ℕ} {u : Parts} (e : Bool) (hu : highParts (m+1) u) (hn : u ≠ []) :
    ((((choices m n).map fun t => u++t).filter (keep e)).length) =
      if valid u && (!e || (m+1)%2==0) then tally false m n else 0 := by
  let q := valid u && (!e || (m+1)%2==0)
  have hh (t : Parts) (ht : t ∈ choices m n) :
      keep e (u++t) = (q && keep false t) := by
    rw [keep,validJoin hu (choiceBound ht),largestJoin hu hn (choiceBound ht)]
    simp [q,keep,Bool.and_assoc,Bool.and_comm]
  rw [List.filter_map,List.length_map]
  have he : (choices m n).filter (keep e ∘ fun t => u++t) =
      (choices m n).filter (fun t => q && keep false t) := by
    apply List.filter_congr
    exact hh
  rw [he]
  change _ = if q then _ else _
  cases hq : q <;> simp [tally]

open Finset

def allowed (e : Bool) (v k : ℕ) : ℕ :=
  if v%2=0 then 1 else if e then 0 else if k=0 then 2 else if k=1 then 1 else 0

theorem extensionsCount (e : Bool) (m n k : ℕ) :
    ((extensions m n (k+1)).filter (keep e)).length =
      allowed e (m+1) k * tally false m (n-(k+1)*(m+1)) := by
  rw [extensions]
  simp only [beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero k),Bool.false_eq_true,
    ite_false,Nat.add_sub_cancel,List.filter_append,List.length_append]
  have he := keepBlock (m:=m) (n:=n-(k+1)*(m+1)) e (barHigh _ k) (by simp)
  simp only [List.cons_append] at he
  rw [he,keepBlock e (plainHigh _ (k+1)) (by simp),barBlock,plainBlock]
  cases e <;> by_cases hv : (m+1)%2=0 <;> simp [allowed,hv]
  split_ifs <;> omega

theorem tallyStep (e : Bool) (m n : ℕ) :
    tally e (m+1) n = tally e m n +
      ∑ k ∈ range (n/(m+1)), allowed e (m+1) k * tally false m (n-(k+1)*(m+1)) := by
  rw [tally,allChoices,List.filter_flatten,List.length_flatten,List.map_map,List.map_map,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,sum_range_succ',add_comm]
  refine congrArg₂ (·+·) ?_ (sum_congr rfl (fun k _ => extensionsCount e m n k))
  simp [extensions,tally]

theorem oddParts (m n : ℕ) :
    tally true (2*m+1) n = tally true (2*m) n := by
  rw [tallyStep]
  simp [allowed]

theorem evenParts (e : Bool) (m n : ℕ) :
    tally e (2*m+2) n = tally e (2*m+1) n +
      ∑ k ∈ range (n/(2*m+2)), tally false (2*m+1) (n-(k+1)*(2*m+2)) := by
  rw [tallyStep]
  simp [allowed,show (2*m+1+1)%2=0 by omega]

theorem oddWindow (m l : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ range l, allowed false (2*m+1) k * f k =
      (if 1 ≤ l then 2*f 0 else 0) + (if 2 ≤ l then f 1 else 0) := by
  rcases l with _|(_|l)
  · simp
  · simp [allowed]
  rw [sum_range_succ',sum_range_succ']
  simp [allowed]
  omega

theorem oddAll (m n : ℕ) :
    tally false (2*m+1) n = tally false (2*m) n +
      ((if 2*m+1 ≤ n then 2*tally false (2*m) (n-(2*m+1)) else 0) +
       (if 2*(2*m+1) ≤ n then tally false (2*m) (n-2*(2*m+1)) else 0)) := by
  rw [tallyStep,oddWindow m _ (fun k => tally false (2*m) (n-(k+1)*(2*m+1)))]
  simp only [Nat.le_div_iff_mul_le (show 0 < 2*m+1 by omega),one_mul,zero_add]

theorem positiveCopies (m n : ℕ) :
    (∑ k ∈ range (n/(2*m+2)), tally false (2*m+1) (n-(k+1)*(2*m+2))) =
      if 2*m+2 ≤ n then tally false (2*m+2) (n-(2*m+2)) else 0 := by
  split
  next h =>
    have he : n/(2*m+2) = (n-(2*m+2))/(2*m+2)+1 := by
      have hv := Nat.add_div_right (n-(2*m+2)) (show 0 < 2*m+2 by omega)
      rwa [Nat.sub_add_cancel h] at hv
    rw [he,sum_range_succ',evenParts,add_comm,zero_add,one_mul]
    refine congrArg₂ (·+·) rfl (sum_congr rfl ?_)
    intro i _
    rw [Nat.sub_sub,Nat.succ_mul (i+1),add_comm (2*m+2)]
  next h => rw [Nat.div_eq_of_lt (by omega : n < 2*m+2),range_zero,sum_empty]

theorem evenStep (e : Bool) (m n : ℕ) :
    tally e (2*m+2) n = tally e (2*m+1) n +
      if 2*m+2 ≤ n then tally false (2*m+2) (n-(2*m+2)) else 0 := by
  rw [evenParts,positiveCopies]

theorem stableStep (e : Bool) {m n : ℕ} (h : n ≤ m) :
    tally e (m+1) n = tally e m n := by
  rw [tallyStep,Nat.div_eq_of_lt (by omega : n < m+1),range_zero,sum_empty,add_zero]

theorem tallStable (e : Bool) {m n : ℕ} (h : n ≤ m) :
    tally e m n = tally e n n := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih => exact (stableStep e h).trans ih

noncomputable def countedSeries (e : Bool) (m : ℕ) : SeriesZ :=
  PowerSeries.mk (fun n => (tally e m n : ℤ))

theorem coefficient (e : Bool) (m n : ℕ) :
    coeff n (countedSeries e m) = (tally e m n:ℤ) := coeff_mk _ _

theorem oddSeries (m : ℕ) :
    countedSeries false (2*m+1) = (1+oddMon m)^2 * countedSeries false (2*m) := by
  let f := countedSeries false (2*m)
  have he : (1+oddMon m)^2*f =
      f + ((X^(2*m+1)*f+X^(2*m+1)*f) + X^(2*(2*m+1))*f) := by
    rw [oddMon,mul_comm 2 (2*m+1),pow_mul]
    ring
  rw [he]
  unfold f
  apply PowerSeries.ext
  intro n
  simp only [coefficient,oddAll,map_add,coeff_X_pow_mul']
  split_ifs <;> omega

theorem evenSeries (m : ℕ) (e : Bool) :
    countedSeries e (2*m+2) =
      countedSeries e (2*m+1) + X^(2*m+2)*countedSeries false (2*m+2) := by
  apply PowerSeries.ext
  intro n
  rw [coefficient,map_add,coeff_X_pow_mul',coefficient,coefficient,evenStep]
  split <;> omega

theorem noParts (e : Bool) : countedSeries e 0 = 1 := by
  apply PowerSeries.ext
  intro n
  rw [coefficient,coeff_one]
  by_cases hn : n=0 <;> simp [tally,choices,keep,valid,topPart,hn]

theorem totalExact (m : ℕ) : countedSeries false (2*m) = total m := by
  induction m with
  | zero => simp [noParts,total,charge]
  | succ m ih =>
    rw [Nat.mul_succ]
    apply (evenUnit m).mul_left_cancel
    rw [totalStep,← ih,← oddSeries,sub_mul,one_mul,oddMon,← pow_succ']
    exact sub_eq_iff_eq_add.mpr (evenSeries m false)

theorem limitedExact (m : ℕ) : countedSeries true (2*m) = totalLeading (m+1) := by
  induction m with
  | zero =>
    rw [totalLeadingStep]
    simp [noParts,totalLeading,leading,total,charge]
  | succ m ih =>
    have ho : countedSeries true (2*m+1) = countedSeries true (2*m) := by
      apply PowerSeries.ext
      intro n
      rw [coefficient,coefficient,oddParts]
    rw [Nat.mul_succ,evenSeries,ho,ih,totalLeadingStep (m+1),← Nat.mul_succ,totalExact]

theorem prove_claim_1 : Audit.A2372.claim_1 := by
  intro n
  let N := 4*n+1
  have hh := leadingModFour (m:=N+1) (n:=N) (by omega) (by unfold N;omega)
  rw [← limitedExact,coefficient,tallStable true (by omega : N ≤ 2*N)] at hh
  have ht : (4:ℕ) ∣ tally true N N := by exact_mod_cast hh
  exact Nat.mod_eq_zero_of_dvd ht

end Sub.S8299
