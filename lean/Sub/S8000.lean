import Mathlib
import Audit.A3514

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8000

open Audit.A3514 Finset Real
open scoped Classical
variable {m : ℕ}

-- The strict upper-tail event allows a strict estimate even when its
-- threshold is zero. At least one atom has positive mass.
theorem strictMarkov {I : Type} (s : Finset I) (p X : I → ℝ)
    (np : ∀ i, 0 ≤ p i) (norm : ∑ i ∈ s, p i = 1) (x t : ℝ) (pt : 0<t) :
    (∑ i ∈ s, if x < X i then p i else 0) <
      exp (-t*x) * ∑ i ∈ s, (exp (t * X i) * p i) := by
  have pos : ∃ j∈s, 0<p j := by
    by_contra! h
    linarith [sum_nonpos h]
  obtain ⟨j,hj,pj⟩ := pos
  have step (i : I) (hi : 0<p i) :
      (if x < X i then p i else 0) < exp (-t*x) * (exp (t*X i) * p i) := by
    rw [←mul_assoc,←exp_add]
    split
    next h =>
      exact lt_mul_of_one_lt_left hi (one_lt_exp_iff.mpr (by
        linarith [mul_lt_mul_of_pos_left h pt]))
    next => positivity
  rw [mul_sum]
  refine sum_lt_sum (fun i _ => ?_) ⟨j,hj,step j pj⟩
  rcases (np i).eq_or_lt with e|h
  · simp [←e]
  · exact (step i h).le

noncomputable def mass (q : Fin m → ℝ) (s : Finset (Fin m)) :=
  (∏ i ∈ s, q i) * (∏ i ∈ univ \ s, (1-q i))

theorem massExp (q w : Fin m → ℝ) (t : ℝ) :
    (∑ s ∈ (univ : Finset (Fin m)).powerset, exp (t*∑ i ∈ s, w i)*mass q s)
    = ∏ i, (exp (t*w i)*q i+(1-q i)) := by
  rw [prod_add]
  refine sum_congr rfl ?_
  intro s _
  rw [mass,mul_sum,Real.exp_sum,←mul_assoc,prod_mul_distrib]

theorem smallExp {η x : ℝ} (hη : 0<η) (hx : 0≤x) (le : x≤η/(2+η)) :
    exp x ≤ 1+(1+η/2)*x := by
  have h : 0≤η/2-(1+η/2)*x := by linarith [(le_div_iff₀ (by positivity)).mp le]
  apply le_of_mul_le_mul_left _ (exp_pos (-x))
  rw [←exp_add,neg_add_cancel,exp_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (by positivity))
  nlinarith [mul_nonneg hx h]

theorem prodBound (w q : Fin m → ℝ) {η z t : ℝ} (hη : 0<η) (pt : 0<t)
    (tz : t*z = η/(2+η)) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ z)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    (∏ i, (exp (t*w i)*q i+(1-q i))) ≤ exp ((1+η/2)*t*∑ i, q i*w i) := by
  rw [mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => add_nonneg (mul_nonneg (exp_pos _).le (hq i).1)
    (sub_nonneg.mpr (hq i).2)) ?_
  intro i _
  apply le_trans _ (add_one_le_exp _)
  have small := smallExp hη (mul_nonneg pt.le (hw i).1)
    ((mul_le_mul_of_nonneg_left (hw i).2 pt.le).trans_eq tz)
  linarith [mul_le_mul_of_nonneg_right small (hq i).1]

theorem prove_claim_6 : Audit.A3514.claim_6 := by
  intro η hη
  let b := η/(2+η)
  have pb : 0<b := by unfold b;positivity
  refine ⟨b/2,by positivity,?_⟩
  intro m w q z μ lam hw hq hμ hlam
  by_cases pz : 0<z
  · let t := b/z
    have pt : 0<t := div_pos pb pz
    have tz : t*z = b := div_mul_cancel₀ _ pz.ne'
    have pos (s : Finset (Fin m)) : 0 ≤ mass q s :=
      mul_nonneg (prod_nonneg fun i _ => (hq i).1)
        (prod_nonneg fun i _ => sub_nonneg.mpr (hq i).2)
    have norm : ∑ s ∈ (univ : Finset (Fin m)).powerset, mass q s = 1 := by
      simpa using massExp q w 0
    have mark := strictMarkov _ _ (fun s => ∑ i ∈ s, w i) pos norm (μ+lam) t pt
    rw [massExp] at mark
    refine lt_of_lt_of_le mark ?_
    apply le_trans (mul_le_mul_of_nonneg_left (prodBound w q hη pt tz hw hq) (exp_pos _).le)
    rw [←hμ,←exp_add,exp_le_exp,show -(b/2)*lam/z = -(t/2)*lam by unfold t;ring]
    linarith [mul_le_mul_of_nonneg_left hlam pt.le]
  · have zero (i) : w i=0 := by linarith [hw i]
    have emp : μ=0 := by simpa [zero] using hμ
    have nn : 0≤lam := by simpa [emp] using hlam
    have empty : wBernProb q w μ lam = 0 := by simp [wBernProb,zero,emp,not_lt.mpr nn]
    rw [empty]
    exact exp_pos _

-- Each of the two relevant bipartite graphs factors by its rows or by
-- its columns. We first estimate the row MGF of a high-degree indicator.
variable {n : ℕ} {p K t ε : ℝ}
abbrev Row (n : ℕ) := Fin n → Bool
abbrev Graph (n : ℕ) := Fin n × Fin n → Bool
abbrev Triple (n : ℕ) := Graph n × Graph n × Graph n

noncomputable def rwgt (p : ℝ) (a : Row n) := ∏ j, if a j then p else (1-p)
noncomputable def degree (a : Row n) : ℝ := (univ.filter (fun j => a j = true)).card
noncomputable def J (K : ℝ) := K*log K-K+1
noncomputable def cost (p K : ℝ) (n : ℕ) := J K*n*p

theorem rwgt_nn (a : Row n) (hp : 0<p) (h1 : p≤1) : 0 ≤ rwgt p a := by
  apply prod_nonneg
  intro j _
  split
  · exact hp.le
  · exact sub_nonneg.mpr h1

theorem rowSum (n : ℕ) (p : ℝ) : ∑ a : Row n, rwgt p a = 1 := by
  have e := Fintype.prod_sum (κ:=fun _ : Fin n => Bool)
    (fun _ b => if b then p else (1-p))
  simpa [Fintype.sum_bool,rwgt,Row] using e.symm

theorem rowExp (n : ℕ) (hp : 0<p) (hk : 1<K) :
    (∑ a : Row n, exp (log K * degree a)*rwgt p a) ≤ exp ((K-1)*n*p) := by
  have pk : 0<K := by linarith
  let f := fun b : Bool => if b then K*p else 1-p
  have term (a : Row n) : exp (log K * degree a)*rwgt p a = ∏ j, f (a j) := by
    unfold degree rwgt
    rw [←sum_boole,mul_sum,Real.exp_sum,←prod_mul_distrib]
    refine prod_congr rfl ?_
    intro j _
    cases h : a j <;> simp [f,exp_log pk]
  simp_rw [term]
  have e := Fintype.prod_sum (κ:=fun _ : Fin n => Bool) (fun _ b => f b)
  rw [←e,prod_const,card_univ,Fintype.card_fin,Fintype.sum_bool,
    show (K-1)*(n:ℝ)*p = n*((K-1)*p) by ring,exp_nat_mul]
  apply pow_le_pow_left₀
  · change 0 ≤ K*p+(1-p)
    linarith [mul_nonneg (show 0≤K-1 by linarith) hp.le]
  · change K*p+(1-p) ≤ _
    linarith [add_one_le_exp ((K-1)*p)]

noncomputable def spike (p K t : ℝ) (a : Row n) :=
  if K*n*p ≤ degree a then exp t else 1

theorem spikeBound (n : ℕ) (hp : 0<p) (h1 : p≤1) (hk : 1<K) (t : ℝ) :
    (∑ a : Row n, spike p K t a * rwgt p a) ≤ exp (exp (t-cost p K n)) := by
  let u := t-log K*(K*n*p)
  have term (a : Row n) : spike p K t a * rwgt p a ≤
      rwgt p a + exp u * (exp (log K * degree a)*rwgt p a) := by
    rw [←mul_assoc,←exp_add,←one_add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (rwgt_nn _ hp h1)
    unfold spike
    split
    next h =>
      apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      exact exp_le_exp.mpr (by unfold u;linarith [mul_le_mul_of_nonneg_left h (log_pos hk).le])
    next => exact le_add_of_nonneg_right (exp_pos _).le
  refine (sum_le_sum (fun a _ => term a)).trans ?_
  rw [sum_add_distrib,rowSum,←mul_sum]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rowExp n hp hk) (exp_pos _).le)) ?_
  rw [←exp_add,add_comm,show u+(K-1)*(n:ℝ)*p=t-cost p K n by unfold u cost J;ring]
  exact add_one_le_exp _

noncomputable def gwgt (p : ℝ) (g : Graph n) := ∏ i, rwgt p (fun j => g (i,j))
noncomputable def hits (p K : ℝ) (g : Graph n) :=
  (univ.filter (fun i => K*(n:ℝ)*p ≤ (degTo g i:ℝ))).card
noncomputable def tilt (p K t : ℝ) (g : Graph n) :=
  exp (t * hits p K g) * gwgt p g

def rev (g : Graph n) : Graph n := fun ij => g (ij.2,ij.1)

theorem gsplit (f : Row n → ℝ) :
    (∑ g : Graph n, ∏ i, f (fun j => g (i,j))) = (∑ a : Row n, f a)^n := by
  have e := (Equiv.curry (Fin n) (Fin n) Bool).sum_comp
    (fun h => ∏ i, f (h i))
  refine e.trans ?_
  rw [←Fintype.prod_sum (κ:=fun _ : Fin n => Row n) (fun _ a => f a),
    prod_const,card_univ,Fintype.card_fin]

theorem gsum (n : ℕ) (p : ℝ) : ∑ g : Graph n, gwgt p g = 1 := by
  unfold gwgt;rw [gsplit (rwgt p),rowSum,one_pow]

theorem gpos (g : Graph n) (hp : 0<p) (h1 : p≤1) : 0 ≤ gwgt p g :=
  prod_nonneg (fun _ _ => rwgt_nn _ hp h1)

theorem gExp (n : ℕ) (hp : 0<p) (h1 : p≤1) (hk : 1<K) (t : ℝ) :
    (∑ g : Graph n, tilt p K t g) ≤ exp (n*exp (t-cost p K n)) := by
  let f := fun a : Row n => spike p K t a * rwgt p a
  have term (g : Graph n) : tilt p K t g = ∏ i, f (fun j => g (i,j)) := by
    unfold tilt hits gwgt
    rw [←sum_boole,mul_sum,Real.exp_sum,←prod_mul_distrib]
    refine prod_congr rfl (fun i _ => ?_)
    have d : (degTo g i : ℝ) = degree (fun j : Fin n => g (i,j)) := rfl
    by_cases h : K*n*p ≤ (degTo g i:ℝ) <;> simp [f,spike,←d,h]
  simp_rw [term]
  rw [gsplit f,exp_nat_mul]
  refine pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg ?_ (rwgt_nn _ hp h1))
    (spikeBound n hp h1 hk t) n
  unfold spike
  split <;> positivity

theorem grev (g : Graph n) (p : ℝ) : gwgt p (rev g) = gwgt p g := by
  unfold gwgt rwgt rev
  exact prod_comm

def orient (X : Fin 3) (ω : Triple n) : Triple n :=
  if X.val=0 then ω
  else if X.val=1 then (rev ω.1,ω.2.2,ω.2.1)
  else (rev ω.2.2,rev ω.2.1,rev ω.1)

theorem orientation (X : Fin 3) (ω : Triple n) :
    orient X (orient X ω) = ω ∧ triWeight p (orient X ω) = triWeight p ω := by
  have eq (g : Triple n) : triWeight p g = gwgt p g.1 * gwgt p g.2.1 * gwgt p g.2.2 := rfl
  constructor
  · fin_cases X <;> rfl
  · rw [eq,eq]
    fin_cases X <;> simp [orient,grev] <;> ring

theorem high (p K : ℝ) (ω : Triple n) (X : Fin 3) :
    badCount ω X K p ≤ hits p K (orient X ω).1 + hits p K (orient X ω).2.1 := by
  let U := (orient X ω).1
  let V := (orient X ω).2.1
  let a := fun g : Graph n => univ.filter (fun i => K*n*p ≤ (degTo g i:ℝ))
  refine le_trans (card_le_card ?_) (card_union_le (a U) (a V))
  intro i hi
  suffices h : K*n*p ≤ ((max (degTo U i) (degTo V i):ℕ):ℝ) by
    rw [Nat.cast_max,le_max_iff] at h
    simpa [a] using h
  have hi' := (mem_filter.mp hi).2
  fin_cases X <;> simp [U,V,orient,degTo,rev,degFrom,max_comm] at hi' ⊢ <;> exact hi'

theorem triExp (n : ℕ) (hp : 0<p) (h1 : p≤1) (hk : 1<K)
    (X : Fin 3) (ht : 0<t) :
    (∑ ω : Triple n, exp (t*badCount ω X K p)*triWeight p ω) ≤
      exp (2*n*exp (t-cost p K n)) := by
  let F := fun ω : Triple n => tilt p K t ω.1 * tilt p K t ω.2.1 * gwgt p ω.2.2
  let e : Triple n ≃ Triple n := ⟨orient X,orient X,fun ω => (orientation (p:=p) X ω).1,
    fun ω => (orientation (p:=p) X ω).1⟩
  have pos (ω : Triple n) : 0 ≤ triWeight p ω :=
    mul_nonneg (mul_nonneg (gpos _ hp h1) (gpos _ hp h1)) (gpos _ hp h1)
  have point (ω : Triple n) : exp (t*badCount ω X K p)*triWeight p ω ≤ F (e ω) := by
    have h := high p K ω X
    rw [←(orientation (p:=p) X ω).2]
    apply le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) ht.le)) (pos _))
    rw [Nat.cast_add,mul_add,exp_add]
    change _ * (gwgt p (e ω).1*gwgt p (e ω).2.1*gwgt p (e ω).2.2) ≤ _
    unfold F tilt
    change exp (t*hits p K (e ω).1) * exp (t*hits p K (e ω).2.1) * _ ≤ _
    exact le_of_eq (by ring)
  refine (sum_le_sum (fun ω _ => point ω)).trans ((e.sum_comp F).trans_le ?_)
  have factors : (∑ ω : Triple n, F ω) = (∑ g : Graph n, tilt p K t g)^2 := by
    unfold F Triple
    simp only [Fintype.sum_prod_type,←mul_sum,←sum_mul,gsum,mul_one,sq]
  rw [factors,show 2*(n:ℝ)*exp (t-cost p K n) = n*exp (t-cost p K n)+n*exp (t-cost p K n)
    by ring,exp_add,←sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (gpos _ hp h1))
    (gExp n hp h1 hk t) _

theorem countTail (hp : 0<p) (h1 : p≤1) (hk : 1<K)
    (X : Fin 3) {C : ℝ} (hr : 0 < rKfun C ε K n p)
    (hd : 0 < cost p K n)
    (small : 2*n*exp (-(cost p K n)/2) ≤ cost p K n/4 * max 1 (rKfun C ε K n p)) :
    degFailProb n p ε C K X ≤ exp (-cost p K n/4 * rKfun C ε K n p) := by
  let D := cost p K n
  let t := D/2
  let r := rKfun C ε K n p
  have pt : 0<t := half_pos hd
  have step (ω : Triple n) :
      (if r ≤ badCount ω X K p then triWeight p ω else 0) ≤
      exp (-t*max 1 r)*(exp (t*badCount ω X K p)*triWeight p ω) := by
    have pos : 0 ≤ triWeight p ω :=
      mul_nonneg (mul_nonneg (gpos _ hp h1) (gpos _ hp h1)) (gpos _ hp h1)
    rw [←mul_assoc,←exp_add]
    split
    next large =>
      have one : 1 ≤ (badCount ω X K p:ℝ) := by
        have e : 0 < badCount ω X K p := Nat.cast_pos.mp (hr.trans_le large)
        exact_mod_cast e
      apply le_mul_of_one_le_left pos
      apply one_le_exp
      linarith [mul_le_mul_of_nonneg_left (max_le one large) pt.le]
    next => exact mul_nonneg (exp_pos _).le pos
  refine (sum_le_sum (s:=univ) (fun ω _ => step ω)).trans ?_
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (triExp n hp h1 hk X pt) (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp,show t-cost p K n = -cost p K n/2 by unfold t D;ring]
  unfold t D r
  linarith [mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (rKfun C ε K n p)) hd.le]

theorem rateLower (he : 0<ε) (hs : ε≤1) (hk : 1+ε<K) : ε^2*K/16 ≤ J K := by
  have pk : 0<K := by linarith
  have ps := sqrt_pos_of_pos pk
  have sq := sq_sqrt pk.le
  have bound : (√K-1)^2 ≤ J K := by
    have a := log_le_sub_one_of_pos (inv_pos.mpr ps)
    rw [log_inv,log_sqrt pk.le] at a
    have b := mul_le_mul_of_nonneg_right a pk.le
    rw [sub_mul,show (√K)⁻¹*K=√K by
      calc
        _ = (√K)⁻¹*(√K)^2 := by rw [sq]
        _ = _ := by field_simp] at b
    unfold J
    linarith
  apply le_trans _ bound
  have le : ε/2*K ≤ K-1 := by
    linarith [mul_nonneg (show 0≤2-ε by linarith) (show 0≤K-1-ε by linarith),
      mul_nonneg he.le (sub_nonneg.mpr hs)]
  have aux : ε/4*√K ≤ √K-1 := by
    apply le_of_mul_le_mul_right _ ps
    linarith [congrArg (fun x => ε*x) sq,sq_nonneg (√K-1)]
  have sqle := pow_le_pow_left₀ (by positivity) aux 2
  rw [mul_pow,sq] at sqle
  linarith

theorem rateLog (he : 0<ε) (hs : ε≤1) (hk : 1+ε<K) :
    ε^2*K*log K/32 ≤ J K := by
  have pk : 0<K := by linarith
  rcases le_total (log K) 2 with h|h
  · linarith [rateLower he hs hk,mul_le_mul_of_nonneg_left h
      (show 0 ≤ ε^2*K by positivity)]
  · have ps : ε^2≤1 := by nlinarith
    unfold J
    linarith [mul_le_mul_of_nonneg_right ps
      (mul_nonneg pk.le (show 0 ≤ log K by linarith)),mul_le_mul_of_nonneg_left h pk.le]

theorem qbound (he : 0<ε) (hs : ε≤1) (hk : 1+ε<K) (n : ℕ) (hp : 0<p) :
    exp (-cost p K n) ≤ qKfun (1/16) ε K n p := by
  have pk : 0<K := by linarith
  unfold qKfun cost
  refine le_min ?_ ?_
  · rw [rpow_def_of_pos (by positivity),log_div (exp_pos _).ne' pk.ne',log_exp,exp_le_exp,J]
    linarith [show 0 ≤ (n:ℝ)*p by positivity]
  · rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right (rateLower he hs hk)
      (show 0≤(n:ℝ)*p by positivity)]

theorem baseRate (he : 0<ε) (hs : ε≤1/1024) (hk : 1+ε<K) (hp : 0<p)
    (pn : 0<(n:ℝ)) (pl : (ε^3)⁻¹*(n:ℝ)⁻¹<p) :
    1 ≤ (n:ℝ)*p ∧ K/(16*ε) ≤ cost p K n ∧ 16 ≤ cost p K n := by
  have pk : 0<K := by linarith
  have unit : 1 ≤ ε^3*((n:ℝ)*p) := by
    rw [←mul_inv,←one_div] at pl
    linarith [(div_lt_iff₀ (by positivity)).mp pl]
  have h1 : ε≤1 := by linarith
  have d : K/(16*ε) ≤ cost p K n := by
    rw [div_le_iff₀ (by positivity),cost]
    have low := mul_le_mul_of_nonneg_right (rateLower he h1 hk)
      (show 0 ≤ (n:ℝ)*p*(16*ε) by positivity)
    linarith [mul_le_mul_of_nonneg_left unit pk.le]
  refine ⟨?_,d,le_trans ?_ d⟩
  · have u : ε^3 ≤ 1 := by simpa using pow_le_pow_left₀ he.le h1 3
    linarith [mul_le_mul_of_nonneg_right u (show 0≤(n:ℝ)*p by positivity)]
  · rw [le_div_iff₀ (by positivity)];linarith

theorem smallQ (he : 0<ε) (hs : ε≤1) (hk : 1+ε<K)
    (hp : 0<p) (p1 : p<1) (pn : 0<(n:ℝ)) (d : 16 ≤ cost p K n)
    (q : qKfun (1/16) ε K n p ≤ ((n:ℝ)^2)⁻¹) :
    let D := cost p K n
    let r := ε^2*n*p*log (1/p)/(K*log K)
    0 < r ∧ 2*n*exp (-D/2) ≤ D/4 * max 1 r ∧
    1/128*ε^4*n^2*p^2*log (1/p) ≤ D/4*r := by
  have pk : 0<K := by linarith
  have lk : 0<log K := log_pos (by linarith)
  have lp : 0<log (1/p) := log_pos ((lt_div_iff₀ hp).mpr (by linarith))
  dsimp only
  refine ⟨by positivity,?_,?_⟩
  · have bd := (qbound he hs hk n hp).trans q
    have small : (exp (-cost p K n/2))^2 ≤ ((n:ℝ)⁻¹)^2 := by
      rw [sq,←exp_add,add_halves,inv_pow]
      exact bd
    have e : exp (-cost p K n/2) ≤ (n:ℝ)⁻¹ :=
      le_of_sq_le_sq small (by positivity)
    have f := mul_le_mul_of_nonneg_left e pn.le
    rw [mul_inv_cancel₀ pn.ne'] at f
    linarith [mul_le_mul_of_nonneg_left
      (le_max_left (1:ℝ) (ε^2*n*p*log (1/p)/(K*log K))) (show 0≤cost p K n by linarith)]
  · rw [←mul_div_assoc,le_div_iff₀ (by positivity),cost]
    linarith [mul_le_mul_of_nonneg_right (rateLog he hs hk)
      (show 0≤ε^2*(n:ℝ)^2*p^2*log (1/p) by positivity)]

theorem smallCost {D : ℝ} (he : 0<ε) (hs : ε≤1/1024) (pk : 0<K)
    (lo : K/(16*ε)≤D) (d : 16≤D) (n : ℕ) :
    2*n*exp (-D/2) ≤ D/4 * max 1 (3*n*ε/K^4) := by
  have u : K/(128*ε) ≤ exp (D/8) := by
    linarith [add_one_le_exp (D/8),show K/(16*ε)/8=K/(128*ε) by ring]
  have e : exp (-D/2) ≤ (128*ε/K)^4 := by
    have a := pow_le_pow_left₀ (by positivity) u 4
    rw [←exp_nat_mul,show (4:ℕ)*(D/8)=D/2 by norm_num;ring] at a
    rw [neg_div,exp_neg,←inv_div (a:=K) (b:=128*ε),inv_pow]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) a
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
  calc
    _ ≤ 3*n*ε/K^4 := by
      rw [div_pow,←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have r := pow_le_pow_left₀ he.le hs 3
      linarith [mul_le_mul_of_nonneg_right r (show 0≤(n:ℝ)*ε by positivity),
        show 0≤(n:ℝ)*ε by positivity]
    _ ≤ _ := le_trans (le_max_right _ _)
      (le_mul_of_one_le_left (by positivity) (by linarith))

theorem largeEnough (B : ℝ) (hB : 0<B) : ∃ N : ℕ, 0<N ∧
    ∀ n : ℕ, N ≤ n → B^3 * (log n)^4 ≤ n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (5^5 * B^3))
  have h0 := (exp_pos _).trans hN
  refine ⟨N,Nat.cast_pos.mp h0,?_⟩
  intro n le
  have pn : 0<(n:ℝ) := h0.trans_le (Nat.cast_le.mpr le)
  have lg := log_le_log (exp_pos _) (hN.le.trans (Nat.cast_le.mpr le))
  rw [log_exp] at lg
  have pl : 0≤log n := (show 0≤5^5*B^3 by positivity).trans lg
  have est := pow_le_pow_left₀ (show 0≤log n/5 by positivity)
    (show log n/5 ≤ exp (log n/5) by linarith [add_one_le_exp (log n/5)]) 5
  rw [←exp_nat_mul,show (5:ℕ)*(log n/5)=log n by norm_num;ring,exp_log pn] at est
  linarith [mul_le_mul_of_nonneg_right lg (show 0≤(log n)^4 by positivity)]

theorem bigQ (he : 0<ε) (hs : ε≤1) (hk : 1+ε<K)
    (hp : 0<p) (p1 : p<1) (pn : 0<(n:ℝ)) (np : 1≤(n:ℝ)*p)
    (large : (32/ε^2)^3 * (log n)^4 ≤ n)
    (q : ((n:ℝ)^2)⁻¹ < qKfun (1/16) ε K n p) :
    1/128*ε^4*n^2*p^2*log (1/p) ≤ cost p K n/4*(3*n*ε/K^4) := by
  have pk : 0<K := by linarith
  have lp : 0<log (1/p) := log_pos ((lt_div_iff₀ hp).mpr (by linarith))
  have le : log (1/p) ≤ log n := log_le_log (by positivity) ((div_le_iff₀ hp).mpr np)
  have pl := lp.trans_le le
  have uq : ((n:ℝ)^2)⁻¹ < exp (-(1/16)*ε^2*K*n*p) := q.trans_le (min_le_right _ _)
  have lq := log_lt_log (by positivity) uq
  rw [log_inv,log_pow,log_exp] at lq
  push_cast at lq
  have lim : K*n*p ≤ 32/ε^2*log n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)];linarith
  have kl : K^3*p*log (1/p) ≤ 1 := by
    have upper := mul_le_mul (pow_le_pow_left₀ (by positivity) lim 3) le lp.le (by positivity)
    have bound : (K*n*p)^3*log (1/p) ≤ n := upper.trans (le_trans
      (by apply le_of_eq;ring) large)
    have u : 1 ≤ ((n:ℝ)*p)^2 := one_le_pow₀ np
    apply le_of_mul_le_mul_right _ pn
    linarith [mul_le_mul_of_nonneg_right u (show 0≤K^3*p*log (1/p)*n by positivity)]
  have h := mul_le_mul kl hs he.le zero_le_one
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),cost]
  linarith [mul_le_mul_of_nonneg_right h (show 0≤ε^3*K*(n:ℝ)^2*p by positivity),
    mul_le_mul_of_nonneg_right (rateLower he hs hk)
      (show 0≤(n:ℝ)^2*p*ε by positivity),show 0≤ε^3*K*(n:ℝ)^2*p by positivity]

theorem prove_claim_7 : Audit.A3514.claim_7 := by
  refine ⟨1/16,by norm_num,1/128,by norm_num,1/1024,by norm_num,by norm_num,?_⟩
  intro ε he hs
  obtain ⟨N,hN,large⟩ := largeEnough (32/ε^2) (by positivity)
  refine ⟨N,?_⟩
  intro n hn p hp h1 pl pu K hk X
  have pn : 0<(n:ℝ) := Nat.cast_pos.mpr (hN.trans_le hn)
  have pk : 0<K := by linarith
  have p1 : p<1 := pu.trans (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))
  have he1 : ε≤1 := by linarith
  obtain ⟨np,lo,d⟩ := baseRate he hs hk hp pn pl
  let D := cost p K n
  let r := rKfun (1/16) ε K n p
  have h : 0<r ∧ 2*n*exp (-D/2) ≤ D/4 * max 1 r ∧
      1/128*ε^4*n^2*p^2*log (1/p) ≤ D/4*r := by
    unfold r rKfun
    split
    next q =>
      exact ⟨by positivity,smallCost he hs pk lo d n,bigQ he he1 hk hp p1 pn np (large n hn) q⟩
    next q => exact smallQ he he1 hk hp p1 pn d (le_of_not_gt q)
  refine (countTail hp h1 (by linarith) X h.1 (by linarith) h.2.1).trans ?_
  rw [rpow_def_of_pos hp,exp_le_exp]
  have est := h.2.2
  rw [one_div p,log_inv] at est
  unfold D r at est
  linarith

end Sub.S8000
