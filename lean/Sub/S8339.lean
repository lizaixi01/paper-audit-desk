import Mathlib
import Audit.A2403

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8339

open Audit.A2403 Polynomial Finset
open scoped Classical

abbrev B := Polynomial ℚ
variable {m p n k : ℕ} {R : Type} [CommRing R]

def bracket (x : R) (k : ℕ) := ∑ i∈range k, x^i
def fac (x : R) (n : ℕ) := ∏ i∈range n, bracket x (i+1)
def D (x : R) (n : ℕ) := ∏ i∈range n, (1-x^(i+1))

theorem facStep (x : R) (n : ℕ) : fac x (n+1)=fac x n*bracket x (n+1) := prod_range_succ _ _
theorem Dstep (x : R) (n : ℕ) : D x (n+1)=D x n*(1-x^(n+1)) := prod_range_succ _ _
theorem bracketId (x : R) (n : ℕ) : (1-x)*bracket x n=1-x^n := by
  unfold bracket
  linear_combination -mul_geom_sum x n

theorem facD (x : R) (n : ℕ) : D x n=(1-x)^n*fac x n := by
  induction n with
  | zero => simp [D,fac]
  | succ n ih =>
    rw [Dstep,ih,facStep,pow_succ (1-x),←bracketId]
    ring

theorem gaussianSelf (n : ℕ) : gaussian n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have z : gaussian n (n+1)=0 := by cases n <;> simp [gaussian]
    rw [gaussian,ite_eq_right (Nat.succ_ne_zero _),ite_eq_left le_rfl,
      Nat.sub_self,pow_zero,one_mul,Nat.add_sub_cancel,z,zero_add,ih]

-- Clear all denominators in the polynomial ring before passing
-- to a quotient, where a multiple of the cyclotomic factor vanishes.
theorem gaussianD {n k : ℕ} (le : k ≤ n) :
    gaussian n k * D (X:B) k * D X (n-k) = D X n := by
  induction n generalizing k with
  | zero => have : k=0 := by omega
            subst k;simp [gaussian,D]
  | succ n ih =>
    cases k with
    | zero => simp [gaussian,D]
    | succ k =>
      by_cases eq : n=k
      · subst n;rw [gaussianSelf,Nat.sub_self,one_mul,show D (X:B) 0=1 by simp [D],mul_one]
      have a := ih (k:=k+1) (by omega)
      have b := ih (k:=k) (by omega)
      have fact : D (X:B) (n-k)=D X (n-(k+1))*(1-X^(n-k)) := by
        simpa only [show n-(k+1)+1=n-k by omega] using Dstep (X:B) (n-(k+1))
      rw [gaussian,ite_eq_right (Nat.succ_ne_zero _),ite_eq_left le,Nat.add_sub_cancel,
        Nat.add_sub_add_right,Dstep X n]
      calc
        _ = (D X n:B)*(1-X^(n-k))+X^(n-k)*D X n*(1-X^(k+1)) := by
          rw [←a] at b
          rw [fact] at b
          rw [Dstep X k] at b
          rw [←a,fact,Dstep X k]
          linear_combination X^(n-k)*(1-X^(k+1))*b
        _ = _ := by rw [show n+1=n-k+(k+1) by omega,pow_add];ring

theorem centralD (n : ℕ) :
    gaussian (2*n) n*D (X:B) n^2 = D X (2*n) := by
  have h := gaussianD (n:=2*n) (k:=n) (by omega)
  rwa [show 2*n-n=n by omega,mul_assoc,←sq] at h

theorem centralFac (n m : ℕ) (pm : 0 < m) :
    let v := (X:B)^(m*m)
    (gaussian (2*n) n).comp v*fac v n^2=fac v (2*n) := by
  let v := (X:B)^(m*m)
  have ne : 1-v≠0 := by
    apply sub_ne_zero.mpr
    exact Ne.symm (sub_ne_zero.mp (by simpa [v] using X_pow_sub_C_ne_zero (show 0 < m*m by positivity) (1:ℚ)))
  have eq := congrArg (compRingHom v) (centralD n)
  have mx : compRingHom v X = v := X_comp
  have md (j : ℕ) : compRingHom v (D X j) = D v j := by
    simp only [D,map_prod,map_sub,map_one,map_pow,mx]
  rw [map_mul,map_pow,md,md,coe_compRingHom_apply] at eq
  rw [facD,facD,mul_pow,←pow_mul,mul_comm n 2] at eq
  change (gaussian (2*n) n).comp v*fac v n^2=fac v (2*n)
  apply mul_right_cancel₀ (pow_ne_zero (2*n) ne)
  linear_combination eq

-- Write m=p+1. Each block has p factors away from the multiples
-- of m, and one geometric sum at a multiple of m.
def shiftP (q : R) (p : ℕ) (y : R) := ∏ i∈range p, (y-q^(i+1))
def signedP (q : R) (p : ℕ) := ∏ i∈range p, -q^(i+1)
def part (q : R) (p k : ℕ) :=
  bracket (q^(p+1)) k * shiftP q p ((q^(p+1))^k)
def blocks (q : R) (p n : ℕ) := ∏ i∈range n, part q p (i+1)

theorem reflected (q : R) (p k : ℕ) :
    signedP q p*(∏ i∈range p, (1-q^((p+1)*k+i+1))) =
      shiftP q p ((q^(p+1))^(k+1)) := by
  unfold signedP shiftP
  conv_lhs => rhs;rw [←prod_range_reflect]
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [neg_mul, mul_sub,mul_one,←pow_add,←pow_mul,
    show i+1+((p+1)*k+(p-1-i)+1)=(p+1)*(k+1) by rw [Nat.mul_succ];omega]
  ring

theorem blockFactor (q : R) (p n : ℕ) :
    signedP q p ^ n * D q ((p+1)*n) = (1-q^(p+1))^n*blocks q p n := by
  induction n with
  | zero => simp [D,blocks]
  | succ n ih =>
    have step : D q ((p+1)*(n+1)) = D q ((p+1)*n) *
        ((∏ i∈range p, (1-q^((p+1)*n+i+1)))*(1-(q^(p+1))^(n+1))) := by
      rw [D,Nat.mul_succ,prod_range_add,prod_range_succ,D,←pow_mul,Nat.mul_succ]
      rfl
    have B : blocks q p (n+1) = blocks q p n*part q p (n+1) := prod_range_succ _ _
    rw [step,pow_succ,pow_succ (1-q^(p+1)),B,part,←bracketId,←reflected]
    linear_combination signedP q p*(∏ i∈range p, (1-q^((p+1)*n+i+1)))*
      (1-q^(p+1))*bracket (q^(p+1)) (n+1)*ih

theorem centralBlocks (p n : ℕ) :
    gaussian (2*(p+1)*n) ((p+1)*n)*blocks (X:B) p n ^ 2=blocks X p (2*n) := by
  have ne : (1:B)-X^(p+1)≠0 :=
    sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (by simpa using X_pow_sub_C_ne_zero (Nat.succ_pos p) (1:ℚ))))
  rw [mul_assoc 2]
  apply mul_left_cancel₀ (pow_ne_zero (2*n) ne)
  have h := blockFactor (X:B) p n
  have e := blockFactor (X:B) p (2*n)
  rw [show (p+1)*(2*n)=2*((p+1)*n) by ring,pow_mul' (signedP X p)] at e
  calc
    _ = gaussian (2*((p+1)*n)) ((p+1)*n)*((1-X^(p+1))^n*blocks (X:B) p n)^2 := by ring
    _ = _ := by
      rw [←h,mul_pow,mul_left_comm,centralD]
      exact e

-- Shift the variable to 1 before taking the first three coefficients.
noncomputable def shell (q : R) (p : ℕ) : Polynomial R :=
  ∏ i∈range p, ((X+1)-C (q^(i+1)))

theorem shellEval (q : R) (p : ℕ) (y : R) :
    (shell q p).eval y=shiftP q p (y+1) := by
  simp only [shell,shiftP,eval_prod,eval_sub,eval_add,eval_X,eval_one,eval_C]

theorem shellMap {S : Type} [CommRing S] (g : R →+* S) (q : R) (p : ℕ) :
    (shell q p).map g=shell (g q) p := by
  simp only [shell,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_one,map_X,map_C,Polynomial.map_pow,map_pow]

theorem rootIdentity {ζ : ℂ} (prim : IsPrimitiveRoot ζ (p+1)) :
    shell ζ p=∑ j∈range (p+1), (X+1)^j := by
  have poly := X_pow_sub_C_eq_prod prim (Nat.succ_pos p) (one_pow (p+1))
  rw [C_1,←mul_geom_sum,prod_range_succ',pow_zero,mul_one,mul_comm,eq_comm] at poly
  have q := mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero 1) poly
  have v := congrArg (compRingHom (X+1)) q
  simp only [map_prod,map_sub,map_sum,map_pow] at v
  simpa only [shell,X_comp,C_comp,mul_one,coe_compRingHom_apply] using v

theorem hockey (n i : ℕ) : (∑ j∈range n, j.choose i)=n.choose (i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

theorem rootCoefficient {ζ : ℂ} (prim : IsPrimitiveRoot ζ (p+1)) (i : ℕ) :
    (shell ζ p).coeff i=(Nat.choose (p+1) (i+1):ℂ) := by
  rw [rootIdentity prim,finsetSum_coeff]
  simp only [coeff_X_add_one_pow,←Nat.cast_sum,hockey]

theorem rootSquare (q : R) (p : ℕ) :
    shiftP q p (q^(p+1)) ^ 2 = (q^(p+1))^p * shiftP q p 1 ^ 2 := by
  have pair (i : ℕ) (hi : i∈range p) :
      (q^(p+1)-q^(i+1))*(q^(p+1)-q^(p-1-i+1)) =
      q^(p+1)*(1-q^(i+1))*(1-q^(p-1-i+1)) := by
    have lt := mem_range.mp hi
    have prod : q^(i+1)*q^(p-1-i+1)=q^(p+1) := by rw [←pow_add];congr 1;omega
    linear_combination (1-q^(p+1))*prod
  have h := prod_congr (s₁:=range p) rfl pair
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,card_range,
    prod_range_reflect (fun i => q^(p+1)-q^(i+1)),prod_range_reflect (fun i => 1-q^(i+1))] at h
  simpa only [shiftP,sq,mul_assoc] using h

-- Second-order expansions in an arbitrary ring with d³=0.
def jet (d a b c : R) := a+b*d+c*d^2

theorem mulJet {d : R} (nil : d^3=0) (a b c x y z : R) :
    jet d a b c*jet d x y z=jet d (a*x) (a*y+b*x) (a*z+b*y+c*x) := by
  unfold jet
  linear_combination (b*z+c*y+c*z*d)*nil

theorem jetEval (f : Polynomial R) {d : R} (nil : d^3=0) :
    f.eval d=jet d (f.coeff 0) (f.coeff 1) (f.coeff 2) := by
  induction f using Polynomial.induction_on' with
  | add f g a b => rw [eval_add,a,b,coeff_add,coeff_add,coeff_add];unfold jet;ring
  | monomial n a =>
    rw [eval_monomial]
    rcases n with _|_|_|n
    · simp [jet]
    · simp [jet,coeff_monomial]
    · simp [jet,coeff_monomial]
    · have high : d^(n+1+1+1)=0 := by rw [show n+1+1+1=3+n by omega,pow_add,nil,zero_mul]
      simp [jet,coeff_monomial,high]

theorem castTwo (k : ℕ) : 2*(k.choose 2:R)=(k:R)*(k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 1,Nat.choose_one_right]
    push_cast
    linear_combination ih

theorem castThree (k : ℕ) : 6*(k.choose 3:R)=(k:R)*(k-1)*(k-2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 2]
    push_cast
    linear_combination ih + 3*castTwo (R:=R) k

theorem powJet {d : R} (nil : d^3=0) (k : ℕ) :
    (1+d)^k=jet d 1 (k:R) (k.choose 2:R) := by
  induction k with
  | zero => simp [jet]
  | succ k ih =>
    rw [pow_succ,ih,Nat.choose_succ_succ' k 1,Nat.choose_one_right]
    push_cast
    unfold jet
    linear_combination (k.choose 2:R)*nil

theorem geoJet {d : R} (nil : d^3=0) (k : ℕ) :
    bracket (1+d) k=jet d k (k.choose 2:R) (k.choose 3:R) := by
  induction k with
  | zero => simp [bracket,jet]
  | succ k ih =>
    rw [bracket,sum_range_succ,←bracket,ih,powJet nil,Nat.choose_succ_succ' k 1,
      Nat.choose_succ_succ' k 2,Nat.choose_one_right]
    push_cast
    unfold jet
    ring

theorem nilPower {d : R} (nil : d^3=0) (k : ℕ) : ((1+d)^k-1)^3=0 := by
  rw [←mul_geom_sum,add_sub_cancel_left,mul_pow,nil,zero_mul]

theorem composeJet {d : R} (nil : d^3=0) (k : ℕ) (a b c : R) :
    jet ((1+d)^k-1) a b c = jet d a (b*k) (b*(k.choose 2:R)+c*(k:R)^2) := by
  rw [powJet nil]
  unfold jet
  linear_combination c*(2*k*(k.choose 2:R)+(k.choose 2:R)^2*d)*nil

def errorTerm (p : R) := (p+1)^2-1
def shellValue (d p k : R) :=
  jet d 24 (12*p*k) (6*p*k*(k-1)+4*p*(p-1)*k^2-errorTerm p*k)
def geoValue (d j m : R) :=
  jet d 12 (6*j*m) (3*j*m*(m-1)+2*j*(j-1)*m^2)

-- The reflected product determines the linear coefficient one
-- order more accurately than specialization at a root of unity.
theorem linearCorrection {d K L M : R} (nil : d^3=0) (p : ℕ) (unit : IsUnit K)
    (low : 2*L*d^2=p*K*d^2) (high : 6*M*d^2=p*((p:R)-1)*K*d^2)
    (reflected : jet d K L M ^ 2=(1+d)^p*K^2) :
    24*L*d=12*p*K*d-errorTerm (p:R)*K*d^2 := by
  rw [powJet nil] at reflected
  unfold jet at reflected
  have identity : 2*K*L*d+(L^2+2*K*M)*d^2=
      p*K^2*d+(p.choose 2:R)*K^2*d^2 := by
    linear_combination reflected - (2*L*M+M^2*d)*nil
  apply unit.mul_right_inj.mp
  unfold errorTerm
  linear_combination 12*identity - 3*(2*L+p*K)*low - 4*K*high +
    6*K^2*d^2*castTwo (R:=R) p

theorem exactShell {d K L M : R} (nil : d^3=0) (p k : ℕ)
    (low : 2*L*d^2=p*K*d^2) (high : 6*M*d^2=p*((p:R)-1)*K*d^2)
    (correction : 24*L*d=12*p*K*d-errorTerm (p:R)*K*d^2) :
    24*jet ((1+d)^k-1) K L M=K*shellValue d p k := by
  rw [composeJet nil]
  unfold shellValue jet
  linear_combination (k:R)*correction + 12*(k.choose 2:R)*low + 4*(k:R)^2*high +
    6*(p:R)*K*d^2*castTwo (R:=R) k

theorem exactBracket {d : R} (nil : d^3=0) (j m : ℕ) :
    12*bracket ((1+d)^m) (j+1)=((j:R)+1)*geoValue d j m := by
  have eq := geoJet (nilPower nil m) (j+1)
  rw [add_sub_cancel,composeJet nil] at eq
  rw [eq]
  unfold geoValue jet
  have a := castTwo (R:=R) (j+1)
  have b := castThree (R:=R) (j+1)
  push_cast at a b ⊢
  linear_combination (6*(m:R)*d+6*(m.choose 2:R)*d^2)*a + 2*(m:R)^2*d^2*b +
    3*((j:R)+1)*j*d^2*castTwo (R:=R) m

theorem compareJets {d : R} (nil : d^3=0) (p j : R) :
    24*(geoValue d j 1 * shellValue d p (j+1)) =
    geoValue d j (p+1)*shellValue d p 1*(24-j*errorTerm p*d^2) := by
  rw [show 24-j*errorTerm p*d^2=jet d 24 0 (-j*errorTerm p) by unfold jet;ring]
  unfold geoValue shellValue
  rw [mulJet nil,mulJet nil,mulJet nil]
  unfold jet errorTerm
  ring

variable {q d e : R}

structure Data (p : ℕ) (q d e : R) : Prop where
  power : q^(p+1)=1+d
  nil : d^3=0
  unit : IsUnit ((shell q p).coeff 0)
  low : 2*(shell q p).coeff 1*d^2=p*(shell q p).coeff 0*d^2
  high : 6*(shell q p).coeff 2*d^2=p*((p:R)-1)*(shell q p).coeff 0*d^2
  value : 24*e=errorTerm (p:R)*d^2
  tiny : e^2=0
  c12 : IsUnit (12:R)
  c24 : IsUnit (24:R)

theorem shellFormula (h : Data p q d e) (k : ℕ) :
    24*shiftP q p ((q^(p+1))^k)=(shell q p).coeff 0*shellValue d p k := by
  have reflection := rootSquare q p
  have one := jetEval (shell q p) h.nil
  have base : shiftP q p 1=(shell q p).coeff 0 := by
    simpa only [zero_add,coeff_zero_eq_eval_zero] using (shellEval q p 0).symm
  rw [shellEval,add_comm d 1] at one
  rw [h.power,one,base] at reflection
  have extra := linearCorrection h.nil p h.unit h.low h.high reflection
  have val := jetEval (shell q p) (nilPower h.nil k)
  rw [shellEval,sub_add_cancel] at val
  rw [h.power,val]
  exact exactShell h.nil p k h.low h.high extra

theorem partFormula (h : Data p q d e) (j : ℕ) :
    part q p (j+1) =
      bracket ((q^(p+1))^(p+1)) (j+1) * shiftP q p (q^(p+1)) * (1-j*e) := by
  let w := q^(p+1)
  let K := (shell q p).coeff 0
  have a : 12*bracket w (j+1)=((j:R)+1)*geoValue d j 1 := by
    simpa only [w,h.power,pow_one,Nat.cast_one] using exactBracket h.nil j 1
  have b : 12*bracket (w^(p+1)) (j+1)=((j:R)+1)*geoValue d j (p+1) := by
    simpa only [w,h.power,Nat.cast_succ] using exactBracket h.nil j (p+1)
  have u : 24*shiftP q p (w^(j+1))=K*shellValue d p (j+1) := by
    simpa only [Nat.cast_succ] using shellFormula h (j+1)
  have v : 24*shiftP q p w=K*shellValue d p 1 := by
    simpa only [pow_one,Nat.cast_one] using shellFormula h 1
  have scalar : 24*(1-j*e)=24-j*errorTerm (p:R)*d^2 := by
    linear_combination -(j:R)*h.value
  apply (h.c24.mul (h.c12.mul h.c24)).mul_right_inj.mp
  calc
    _ = ((j:R)+1)*K*(24*(geoValue d j 1*shellValue d p (j+1))) := by
      unfold part
      change 24*(12*24)*(bracket w (j+1)*shiftP q p (w^(j+1)))=_
      rw [show 24*(12*24)*(bracket w (j+1)*shiftP q p (w^(j+1))) =
        24*((12*bracket w (j+1))*(24*shiftP q p (w^(j+1)))) by ring,a,u]
      ring
    _ = (12*bracket (w^(p+1)) (j+1))*(24*shiftP q p w)*(24*(1-j*e)) := by
      rw [compareJets h.nil,b,v,scalar];ring
    _ = _ := by unfold w;ring

theorem blockFormula (h : Data p q d e) (n : ℕ) :
    blocks q p n=fac ((q^(p+1))^(p+1)) n * (shiftP q p (q^(p+1)))^n *
      (1-(n.choose 2:R)*e) := by
  induction n with
  | zero => simp [blocks,fac]
  | succ n ih =>
    have prod : blocks q p (n+1)=blocks q p n * part q p (n+1) := prod_range_succ _ _
    have step : (1-(n.choose 2:R)*e)*(1-n*e) = 1-((n+1).choose 2:R)*e := by
      rw [Nat.choose_succ_succ' n 1,Nat.choose_one_right,Nat.cast_add]
      linear_combination (n.choose 2:R)*n*h.tiny
    rw [prod,ih,partFormula h,facStep,pow_succ,←step]
    ring

theorem doubleChoose (n : ℕ) :
    ((2*n).choose 2:R) = 2*(n.choose 2:R)+(n:R)^2 := by
  have h : (2*n).choose 2=2*n.choose 2+n^2 := by
    have x := castTwo (R:=ℤ) (2*n)
    have y := castTwo (R:=ℤ) n
    apply Int.ofNat_inj.mp
    push_cast at x y ⊢
    linarith
  rw [h]
  push_cast
  rfl

theorem normalize {A B : R} (h : Data p q d e) (n : ℕ)
    (units : IsUnit (shiftP q p (q^(p+1))))
    (unitF : IsUnit (fac ((q^(p+1))^(p+1)) n))
    (big : A*(blocks q p n)^2=blocks q p (2*n))
    (small : B*(fac ((q^(p+1))^(p+1)) n)^2=fac ((q^(p+1))^(p+1)) (2*n)) :
    A=B-B*(n:R)^2*e := by
  let t := (n.choose 2:R)
  let F := fac ((q^(p+1))^(p+1)) n
  let S := shiftP q p (q^(p+1))
  rw [blockFormula h,blockFormula h,←small,doubleChoose,pow_mul'] at big
  have eq : A*(1-t*e)^2=B*(1-(2*t+(n:R)^2)*e) := by
    apply ((unitF.pow 2).mul (units.pow (n*2))).mul_right_inj.mp
    rw [pow_mul S n 2]
    unfold t
    linear_combination big
  linear_combination (1+2*t*e)*eq -
    (A*((-3)*t^2+2*t^3*e)+2*t*B*(2*t+(n:R)^2))*h.tiny

-- Transfer specialization at a genuine primitive root to modulus
-- Φ_(p+1)^3. Only the constant, linear and quadratic terms enter.
noncomputable def modulus (p : ℕ) : Ideal B := Ideal.span {(cyclotomic (p+1) ℚ)^3}
abbrev Layer (p : ℕ) := B ⧸ modulus p
noncomputable def red (p : ℕ) : B →+* Layer p := Ideal.Quotient.mk (modulus p)
noncomputable def rootX (p : ℕ) := red p X
noncomputable def delta (p : ℕ) := rootX p ^ (p+1)-1
noncomputable def error (p : ℕ) := red p (C ((((p:ℚ)+1)^2-1)/24))*delta p^2

theorem mapPart {S : Type} [CommRing S] (g : R →+* S) (q : R) (p n : ℕ) :
    g (blocks q p n)=blocks (g q) p n := by
  simp only [blocks,part,shiftP,bracket,map_prod,map_mul,map_sub,map_pow,map_sum]

theorem mapFac {S : Type} [CommRing S] (g : R →+* S) (q : R) (n : ℕ) :
    g (fac q n)=fac (g q) n := by simp only [fac,bracket,map_prod,map_sum,map_pow]

theorem mapShift {S : Type} [CommRing S] (g : R →+* S) (q y : R) (p : ℕ) :
    g (shiftP q p y)=shiftP (g q) p (g y) := by simp only [shiftP,map_prod,map_sub,map_pow]

theorem nearUnit {x y : R} (h : IsUnit y) (nil : (x-y)^3=0) : IsUnit x := by
  obtain ⟨y,rfl⟩ := h
  let b : R := ↑(y⁻¹)
  have hnil : IsNilpotent (b*(x-y)) := ⟨3,by rw [mul_pow,nil,mul_zero]⟩
  have eq : (y:R)*(1+b*(x-y))=x := by
    rw [mul_add,mul_one,←mul_assoc,show (y:R)*b=1 by simp [b],one_mul,add_sub_cancel]
  rw [←eq]
  exact y.isUnit.mul hnil.isUnit_one_add

theorem natUnit (p : ℕ) {k : ℕ} (pk : 0 < k) : IsUnit (k:Layer p) := by
  have u : IsUnit (k:ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
  simpa using (u.map (C : ℚ →+* B)).map (red p)

theorem nilDelta (p : ℕ) : delta p^3=0 := by
  unfold delta rootX
  rw [←map_pow,←map_one (red p),←map_sub,←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    (pow_dvd_pow_of_dvd (cyclotomic.dvd_X_pow_sub_one _ _) _))

variable {ζ : ℂ}

theorem residueZero (prim : IsPrimitiveRoot ζ (p+1)) {f : B} (zero : aeval ζ f=0) :
    red p f ^ 3=0 ∧ red p f * delta p^2=0 := by
  have dv : cyclotomic (p+1) ℚ ∣ f := by
    rw [cyclotomic_eq_minpoly_rat prim (Nat.succ_pos _)]
    exact minpoly.dvd _ _ zero
  constructor
  · rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd dv _))
  · unfold delta rootX
    rw [←map_pow,←map_one (red p),←map_sub,←map_pow,←map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    rw [show 3=2+1 from rfl,pow_succ']
    exact mul_dvd_mul dv (pow_dvd_pow_of_dvd (cyclotomic.dvd_X_pow_sub_one _ _) _)

theorem residueAt (prim : IsPrimitiveRoot ζ (p+1)) {f : B} {n : ℕ} (u : aeval ζ f=n) :
    red p f*delta p^2=(n:Layer p)*delta p^2 ∧ (0 < n → IsUnit (red p f)) := by
  have h := residueZero prim (f:=f-n) (by rw [map_sub,u,map_natCast,sub_self])
  rw [map_sub,map_natCast] at h
  exact ⟨sub_eq_zero.mp ((sub_mul _ _ _).symm.trans h.2),fun pos => nearUnit (natUnit p pos) h.1⟩

theorem coeffData (prim : IsPrimitiveRoot ζ (p+1)) (i : ℕ) :
    (shell (rootX p) p).coeff i*delta p^2=
      ((p+1).choose (i+1):Layer p)*delta p^2 ∧
    (0 < (p+1).choose (i+1) → IsUnit ((shell (rootX p) p).coeff i)) := by
  have eq {A : Type} [CommRing A] (g : B →+* A) :
      g ((shell (X:B) p).coeff i)=(shell (g X) p).coeff i := by
    rw [←coeff_map,shellMap]
  unfold rootX
  rw [←eq (red p)]
  apply residueAt prim
  have spec := eq (aeval ζ : B →ₐ[ℚ] ℂ).toRingHom
  simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,
    rootCoefficient prim] using spec

theorem prepared (prim : IsPrimitiveRoot ζ (p+1)) :
    Data p (rootX p) (delta p) (error p) := by
  have zero := coeffData prim 0
  have low := (coeffData prim 1).1
  have high := (coeffData prim 2).1
  rw [Nat.choose_one_right,Nat.cast_succ] at zero
  have a := castTwo (R:=Layer p) (p+1)
  have b := castThree (R:=Layer p) (p+1)
  rw [Nat.cast_succ] at a b
  refine ⟨by unfold delta;ring,nilDelta p,zero.2 (by omega),?_,?_,?_,?_,?_,?_⟩
  · rw [mul_assoc,low,mul_assoc,zero.1]
    linear_combination (delta p)^2*a
  · rw [mul_assoc,high,mul_assoc,zero.1]
    linear_combination (delta p)^2*b
  · rw [error,←mul_assoc]
    have e : (24:Layer p)*red p (C ((((p:ℚ)+1)^2-1)/24))=errorTerm (p:Layer p) := by
      calc
        _ = red p (C (24*((((p:ℚ)+1)^2-1)/24))) := by rw [map_mul,map_mul,map_ofNat,map_ofNat]
        _ = _ := by rw [show 24*((((p:ℚ)+1)^2-1)/24)=((p:ℚ)+1)^2-1 by ring];simp [errorTerm]
    rw [e]
  · unfold error
    rw [mul_pow,←pow_mul,show 2*2=3+1 by decide,pow_succ (delta p) 3,nilDelta];ring
  · simpa using natUnit p (k:=12) (by decide)
  · simpa using natUnit p (k:=24) (by decide)

theorem rootFactorial (p n : ℕ) (prim : IsPrimitiveRoot ζ (p+1)) :
    IsUnit (fac ((rootX p^(p+1))^(p+1)) n) := by
  let v := (X:B)^((p+1)*(p+1))
  have atOne : aeval ζ v=1 := by rw [show v=(X:B)^((p+1)*(p+1)) from rfl,
    map_pow,aeval_X,pow_mul,prim.pow_eq_one,one_pow]
  have h : aeval ζ (fac v n)=n.factorial := by
    simp only [fac,bracket,map_prod,map_sum,map_pow,atOne,one_pow,sum_const,card_range,
      nsmul_eq_mul,mul_one]
    rw [←Nat.cast_prod,Finset.prod_range_add_one_eq_factorial]
  have u := (residueAt prim h).2 (Nat.factorial_pos n)
  rw [mapFac] at u
  unfold v at u
  rw [map_pow,pow_mul] at u
  exact u

theorem rootShell (prim : IsPrimitiveRoot ζ (p+1)) :
    IsUnit (shiftP (rootX p) p (rootX p^(p+1))) := by
  have h : aeval ζ (shiftP (X:B) p (X^(p+1)))=(↑(p+1:ℕ):ℂ) := by
    simp only [shiftP,map_prod,map_sub,map_pow,aeval_X,prim.pow_eq_one]
    simpa using prim.prod_one_sub_pow_eq_order
  have u := (residueAt prim h).2 (by omega)
  rw [mapShift,map_pow] at u
  exact u

theorem gaussAtOne (n k : ℕ) : aeval (1:ℂ) (gaussian n k)=(n.choose k:ℂ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussian]
  | succ n ih =>
    cases k with
    | zero => simp [gaussian]
    | succ k =>
      rw [gaussian,ite_eq_right (Nat.succ_ne_zero _)]
      split
      · rw [map_add,map_mul,map_pow,aeval_X,one_pow,one_mul,Nat.add_sub_cancel,
          ih,ih,Nat.choose_succ_succ',Nat.cast_add,add_comm]
      · rename_i h
        rw [map_zero,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

theorem correctionFactor (p n : ℕ) (prim : IsPrimitiveRoot ζ (p+1)) :
    let g := (gaussian (2*n) n).comp ((X:B)^((p+1)*(p+1)))
    red p g*(n:Layer p)^2*error p =
      red p (C (((((p:ℚ)+1)^2-1)/12)*((n:ℚ)^2/2)*((2*n).choose n:ℚ)) *
        ((X:B)^(p+1)-1)^2) := by
  let g := (gaussian (2*n) n).comp ((X:B)^((p+1)*(p+1)))
  have eg : aeval ζ g=((2*n).choose n:ℂ) := by
    unfold g
    rw [aeval_comp,map_pow,aeval_X,pow_mul,prim.pow_eq_one,one_pow,gaussAtOne]
  have cast := (residueAt prim eg).1
  let u := (((p:ℚ)+1)^2-1)/24
  have eq : ((((p:ℚ)+1)^2-1)/12)*((n:ℚ)^2/2)*((2*n).choose n:ℚ) =
      ((2*n).choose n:ℚ) * (n:ℚ)^2*u := by unfold u;ring
  rw [eq,map_mul,map_mul C,map_mul C,map_pow C,map_mul (red p),map_mul (red p),
    map_pow (red p),map_natCast,map_natCast,map_pow,map_sub,map_one,map_pow]
  change red p g*(n:Layer p)^2*(red p (C u)*delta p^2) =
    ((2*n).choose n:Layer p)*(n:Layer p)^2*red p (C u)*delta p^2
  linear_combination (n:Layer p)^2*red p (C u)*cast

theorem prove_claim_1 : Audit.A2403.claim_1 := by
  intro m n hm
  obtain _|p := m
  · omega
  have prim := Complex.isPrimitiveRoot_exp (p+1) (by omega)
  have big := congrArg (red p) (centralBlocks p n)
  rw [map_mul,map_pow,mapPart,mapPart] at big
  have small := congrArg (red p) (centralFac n (p+1) (by omega))
  rw [map_mul,map_pow,mapFac,mapFac,map_pow (red p) X,pow_mul (red p X)] at small
  have eq := normalize (prepared prim) n (rootShell prim) (rootFactorial p n prim) big small
  rw [correctionFactor p n prim] at eq
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I:=modulus p)).mp
  rw [map_sub,Nat.cast_succ]
  exact eq

end Sub.S8339
