import Mathlib
import Audit.A7338

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8269

open Audit.A7338

-- Majorize each power by a rising factorial, then sum the
-- differentiated geometric series. The argument includes k=0.
theorem moment (k : ℕ) {z : ℝ} (pz : 0 < z) (lz : z<1) :
    ∑' n : ℕ, ((n:ℝ)+1)^k*z^(n+1) ≤ (k.factorial:ℝ)/(1-z)^(k+1) := by
  have hz : ‖z‖<1 := by rw [Real.norm_of_nonneg pz.le];exact lz
  have sum := (hasSum_choose_mul_geometric_of_norm_lt_one k hz).mul_left (k.factorial:ℝ)
  have bound (n : ℕ) : ((n:ℝ)+1)^k*z^(n+1) ≤
      (k.factorial:ℝ)*(((n+k).choose k:ℝ)*z^n) := by
    have raw := Nat.pow_succ_le_ascFactorial (n+1) k
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at raw
    have le : ((n:ℝ)+1)^k ≤ (k.factorial:ℝ)*((n+k).choose k:ℝ) := by exact_mod_cast raw
    rw [←mul_assoc]
    exact mul_le_mul le (pow_le_pow_of_le_one pz.le lz.le (Nat.le_succ _)) (by positivity) (by positivity)
  have sm := Summable.of_nonneg_of_le (fun n => by positivity) bound sum.summable
  exact (sm.tsum_le_tsum bound sum.summable).trans_eq
    (sum.tsum_eq.trans (by rw [mul_one_div]))

-- Up to π/2, four Taylor terms beyond the constant already give
-- (1−x/2) exp x ≥ 1. Keep the estimate rational, using π < 22/7.
theorem lowerExp {x : ℝ} (hx : 0 ≤ x) (hi : x ≤ Real.pi/2) :
    x/2 ≤ 1-Real.exp (-x) := by
  have p : x ≤ 11/7 := by linarith [Real.pi_lt_d4]
  have le := Real.sum_le_exp_of_nonneg hx 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at le
  have rest : 0 ≤ 24-4*x^2-2*x^3-x^4 := by
    linarith only [pow_le_pow_left₀ hx p 2,pow_le_pow_left₀ hx p 3,pow_le_pow_left₀ hx p 4]
  have key : 1 ≤ (1-x/2)*Real.exp x := by
    have mul := mul_le_mul_of_nonneg_left le (show 0 ≤ 1-x/2 by linarith)
    linarith only [mul,mul_nonneg hx rest]
  rw [Real.exp_neg,le_sub_comm]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos x)).mpr key

theorem deltaBound {N : ℕ} (p : 1 ≤ N) :
    0 < deltaN N*Real.pi ∧ deltaN N*Real.pi/(N:ℝ) ≤ 1-Real.exp (-(2*Real.pi)/N) := by
  have pi := Real.pi_pos
  have n : 0 < (N:ℝ) := by exact_mod_cast p
  have x : 0 ≤ 2*Real.pi/(N:ℝ) := by positivity
  rw [neg_div]
  unfold deltaN
  split
  · rename_i big
    have lo : (4:ℝ) ≤ N := by exact_mod_cast big
    have hi : 2*Real.pi/(N:ℝ) ≤ Real.pi/2 := by
      rw [div_le_iff₀ n]
      nlinarith
    exact ⟨by positivity,by convert lowerExp x hi using 1;ring⟩
  · rename_i small
    have hi : (N:ℝ) ≤ 4 := by exact_mod_cast (le_of_not_ge small).trans (by omega)
    have bigger : Real.pi/2 ≤ 2*Real.pi/(N:ℝ) := by
      rw [le_div_iff₀ n]
      nlinarith
    have bound : Real.pi/4 ≤ 1-Real.exp (-(2*Real.pi/(N:ℝ))) := by
      have le := lowerExp (x:=Real.pi/2) (by positivity) le_rfl
      linarith [Real.exp_le_exp.mpr (neg_le_neg bigger)]
    split
    · rename_i one
      subst N
      exact ⟨by positivity,by convert bound using 1;norm_num;ring⟩
    · rename_i notOne
      have lo : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      refine ⟨by positivity,le_trans ((div_le_iff₀ n).mpr ?_) bound⟩
      nlinarith

theorem prove_claim_3 : Audit.A7338.claim_3 := by
  intro k N pn
  let z := Real.exp (-(2*Real.pi)/(N:ℝ))
  have pi := Real.pi_pos
  have n : 0 < (N:ℝ) := by exact_mod_cast pn
  have pz : 0 < z := Real.exp_pos _
  have lt : z < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div];exact neg_neg_of_pos (by positivity))
  have eq (i : ℕ) : Real.exp (-(2*Real.pi*((i:ℝ)+1))/N) = z^(i+1) := by
    unfold z
    rw [←Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp_rw [eq]
  have h := moment k pz lt
  refine ⟨h,h.trans ?_⟩
  obtain ⟨pd,le⟩ := deltaBound pn
  have positive := div_pos pd n
  calc
    _ ≤ (k.factorial:ℝ)/(deltaN N*Real.pi/N)^(k+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ positive.le le _)
    _ = _ := by rw [div_pow,div_div_eq_mul_div,mul_div_right_comm]

-- Exact bounds for the two finite products. The large numeral is
-- 181!, independently verified below. Beyond 181, the filter only
-- removes numbers having a common factor with this factorial.
def sieve : ℕ :=
  36362187312343308237908191978622497844074801684595067807218795663968119832564672550353604998289613062149318532287769329350456815925726000644523337334285978306103163294146384971986648048091326497552386466930424881860855684345291680413833226169665212441092813294256787492335190489473168179200000000000000000000000000000000000000000000
theorem sieveEq : sieve = Nat.factorial 181 := by decide +kernel

def takePrime (p : ℕ) : Bool :=
  if p≤181 then decide p.Prime else p.gcd sieve == 1

def turn (h p i : ℕ) : ℕ → ℕ
  | 0 => i
  | n+1 => if (i+2)^h ≤ p*(i+1)^h then i else turn h p (i+1) n

def factorPair (h p : ℕ) : ℕ × ℕ :=
  if takePrime p then
    let j := turn h p 1 21
    ((j+1)^h,p^j)
  else (1,1)

-- A balanced product of the numerator and denominator, separately.
def block (h : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, p => factorPair h p
  | j+1, p =>
    let a := block h j p
    let b := block h j (p+2^j)
    (a.1*b.1,a.2*b.2)

theorem cert10 : (block 10 10 0).1 < (4175*10^7)^10*(block 10 10 0).2 := by
  decide +kernel

open Finset

def weights (p : ℕ) (α : ℝ) :=
  {y : ℝ | ∃ j : ℕ, 1 ≤ j ∧ y = ((j:ℝ)+1)/(p:ℝ)^((j:ℝ)*α)}

noncomputable def localMax (p : ℕ) (α : ℝ) := sSup (weights p α)
noncomputable def smallPrimes (α : ℝ) := Nat.primesBelow ⌈(2:ℝ)^(1/α)⌉₊

theorem weightsMem {p : ℕ} {α y : ℝ} :
    y ∈ weights p α ↔ ∃ j : ℕ, 1 ≤ j ∧ y = ((j:ℝ)+1)/((p:ℝ)^α)^j := by
  simp only [weights,Set.mem_ofPred_eq,←Real.rpow_mul_natCast (Nat.cast_nonneg _ : 0 ≤ (p:ℝ)),
    mul_comm α]

theorem firstWeight (p : ℕ) (α : ℝ) : 2/(p:ℝ)^α ∈ weights p α :=
  weightsMem.mpr ⟨1,le_rfl,by norm_num⟩

-- Bernoulli's inequality gives a finite bound for every supremum.
theorem weightsBounded {p : ℕ} {α : ℝ} (prime : p.Prime) (pos : 0 < α) :
    BddAbove (weights p α) := by
  let x := (p:ℝ)^α
  have hx : 1 < x := Real.one_lt_rpow (by exact_mod_cast prime.one_lt) pos
  have dx := sub_pos.mpr hx
  refine ⟨2/(x-1),?_⟩
  intro y hy
  obtain ⟨j,pj,rfl⟩ := weightsMem.mp hy
  have lo : 1+(j:ℝ)*(x-1) ≤ x^j := by
    simpa only [add_sub_cancel] using one_add_mul_le_pow (show -2 ≤ x-1 by linarith) j
  have high : (1:ℝ) ≤ j := by exact_mod_cast pj
  apply (div_le_div_iff₀ (by positivity) dx).mpr
  change ((j:ℝ)+1)*(x-1) ≤ 2*x^j
  linarith [mul_nonneg (sub_nonneg.mpr high) dx.le]

theorem primeThreshold {p : ℕ} {α : ℝ} (pos : 0 < α) (prime : p.Prime) :
    p∈smallPrimes α ↔ (p:ℝ)^α < 2 := by
  have e : ((2:ℝ)^(1/α))^α=2 := by
    rw [←Real.rpow_mul (by norm_num),div_mul_cancel₀ _ pos.ne',Real.rpow_one]
  rw [smallPrimes,Nat.mem_primesBelow,Nat.lt_ceil,and_iff_left prime]
  exact (Real.rpow_lt_rpow_iff (Nat.cast_nonneg _) (by positivity) pos).symm.trans
    (by rw [e])

theorem localOne {p : ℕ} {α : ℝ} (pos : 0 < α) (mem : p∈smallPrimes α) :
    1 ≤ localMax p α := by
  have prime := (Nat.mem_primesBelow.mp mem).2
  have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
  have lt := (primeThreshold pos prime).mp mem
  exact le_trans ((le_div_iff₀ (show 0 < (p:ℝ)^α by positivity)).mpr (by linarith))
    (le_csSup (weightsBounded prime pos) (firstWeight p α))

theorem factorBound {p : ℕ} {α : ℝ} (pos : 0 < α) (prime : p.Prime) (j : ℕ) :
    (j:ℝ)+1 ≤ (if p∈smallPrimes α then localMax p α else 1) * ((p:ℝ)^j)^α := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
  rw [←Real.rpow_natCast_mul (by positivity),mul_comm (j:ℝ),Real.rpow_mul_natCast (by positivity)]
  split
  · rename_i mem
    by_cases z : j=0
    · subst j;simpa using localOne pos mem
    exact (div_le_iff₀ (by positivity)).mp (le_csSup (weightsBounded prime pos)
      (weightsMem.mpr ⟨j,by omega,rfl⟩))
  · rename_i mem
    have le : 2 ≤ (p:ℝ)^α := le_of_not_gt (mt (primeThreshold pos prime).mpr mem)
    rw [one_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) le j)
    simpa [add_comm 1 (j:ℝ),one_add_one_eq_two] using (show (1:ℝ)+(j:ℝ)*1 ≤ (1+1:ℝ)^j from one_add_mul_le_pow (by norm_num) j)

theorem divisorBound (α : ℝ) (N : ℕ) (pa : 0 < α) (pn : 1 ≤ N) :
    (N.divisors.card:ℝ) ≤ Cexp α * (N:ℝ)^α := by
  have ne : N ≠ 0 := by omega
  have card : (N.divisors.card:ℝ) = ∏ p ∈ N.primeFactors, ((N.factorization p:ℝ)+1) := by
    rw [Nat.divisors_eq_map_attach_Iic_factorization_prod_pow ne,card_map,card_attach,Finsupp.card_Iic]
    simp only [Nat.card_Iic,Nat.support_factorization,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
  have prod : ∏ p ∈ N.primeFactors, ((p:ℝ)^N.factorization p)^α = (N:ℝ)^α := by
    rw [Real.finsetProd_rpow _ _ (by intros;positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization ne).symm
  have sub : ∏ p∈N.primeFactors, (if p∈smallPrimes α then localMax p α else 1) ≤ Cexp α := by
    rw [←prod_filter]
    apply prod_le_prod_of_subset_of_one_le₀
    · exact fun p h => (mem_filter.mp h).2
    · exact fun p h => zero_le_one.trans (localOne pa (mem_filter.mp h).2)
    · exact fun p h _ => localOne pa h
  rw [card]
  calc
    _ ≤ ∏ p∈N.primeFactors, (if p∈smallPrimes α then localMax p α else 1) *
          ((p:ℝ)^N.factorization p)^α :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun p h => factorBound pa (Nat.prime_of_mem_primeFactors h) _)
    _ ≤ _ := by rw [prod_mul_distrib,prod];exact mul_le_mul_of_nonneg_right sub (by positivity)

-- Raising each local factor to h for α=1/h leaves a rational
-- expression. Its consecutive ratio is decreasing, so there is
-- exactly one initial interval of strict increases.
noncomputable def gain (h p i : ℕ) : ℝ := ((i:ℝ)+1)^h/(p:ℝ)^i

theorem gainStep {h p i : ℕ} (pos : 0 < p) :
    gain h p (i+1) ≤ gain h p i ↔ (i+2)^h ≤ p*(i+1)^h := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast pos
  unfold gain
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  have eq : ((i:ℝ)+1)^h*((p:ℝ)^i*p) = (p*((i:ℝ)+1)^h)*(p:ℝ)^i := by ring
  rw [eq,mul_le_mul_iff_left₀ (by positivity : 0 < (p:ℝ)^i),Nat.cast_add,Nat.cast_one,
    show (i:ℝ)+1+1=i+2 by ring]
  norm_cast

theorem tailGain {h p i : ℕ} (pos : 0 < p) (turning : (i+2)^h ≤ p*(i+1)^h)
    (j : ℕ) (le : i ≤ j) : gain h p j ≤ gain h p i := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine le_trans ((gainStep pos).mpr ?_) ih
    apply le_of_mul_le_mul_left _ (show 0 < (i+1)^h by positivity)
    calc
      _ = ((i+1)*(j+2))^h := (mul_pow _ _ _).symm
      _ ≤ ((i+2)*(j+1))^h := Nat.pow_le_pow_left (by nlinarith) h
      _ ≤ (i+1)^h*(p*(j+1)^h) := by
        rw [mul_pow]
        apply (Nat.mul_le_mul_right _ turning).trans_eq
        ring

theorem peakGain {h p i fuel : ℕ} (pos : 0 < p)
    (cap : (i+fuel+2)^h ≤ p*(i+fuel+1)^h) :
    i ≤ turn h p i fuel ∧ ∀ j ≥ i, gain h p j ≤ gain h p (turn h p i fuel) := by
  induction fuel generalizing i with
  | zero =>
    exact ⟨le_rfl,tailGain pos cap⟩
  | succ f ih =>
    rw [turn]
    split
    · rename_i turning
      exact ⟨le_rfl,tailGain pos turning⟩
    · rename_i rising
      obtain ⟨lo,dom⟩ := ih (i:=i+1) (by rw [show i+1+f=i+(f+1) by omega];exact cap)
      refine ⟨(Nat.le_succ _).trans lo,?_⟩
      intro j ge
      rcases ge.eq_or_lt with eq|lt
      · subst j
        exact (lt_of_not_ge (mt (gainStep pos).mp rising)).le.trans (dom _ le_rfl)
      · exact dom _ lt

theorem allGain {h p : ℕ} (cap : 24^h ≤ 2*23^h) (pp : 2 ≤ p) :
    1 ≤ turn h p 1 21 ∧ ∀ j ≥ 1, gain h p j ≤ gain h p (turn h p 1 21) :=
  peakGain (by omega) (cap.trans (Nat.mul_le_mul_right _ pp))

theorem powWeight (p j : ℕ) {h : ℕ} (ph : 0 < h) :
    (((j:ℝ)+1)/((p:ℝ)^(1/(h:ℝ)))^j)^h = gain h p j := by
  have pos : (h:ℝ) ≠ 0 := by positivity
  rw [div_pow,←pow_mul,mul_comm j h,pow_mul,←Real.rpow_mul_natCast (by positivity),
    div_mul_cancel₀ _ pos,Real.rpow_one]
  rfl

theorem primeIncluded {p : ℕ} (prime : p.Prime) : takePrime p = true := by
  rw [takePrime]
  split
  · exact decide_eq_true prime
  · rename_i large
    rw [sieveEq,beq_iff_eq]
    exact prime.coprime_factorial_of_lt (by omega)

theorem includedLarge {p : ℕ} (h : takePrime p = true) : 2 ≤ p := by
  rw [takePrime] at h
  split at h
  · exact (of_decide_eq_true h).two_le
  · omega

noncomputable def ratio (h p : ℕ) :=
  ((factorPair h p).1:ℝ)/((factorPair h p).2:ℝ)

theorem ratioEq (h p : ℕ) (ok : takePrime p=true) :
    ratio h p = gain h p (turn h p 1 21) := by
  simp [ratio,factorPair,ok,gain]

theorem ratioMajor {h p : ℕ} (ph : 0 < h) (cap : 24^h ≤ 2*23^h)
    (prime : p.Prime) : (localMax p (1/(h:ℝ)))^h ≤ ratio h p := by
  let i := turn h p 1 21
  have hi := allGain cap prime.two_le
  have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
  have ne : (weights p (1/(h:ℝ))).Nonempty := ⟨_,firstWeight _ _⟩
  have eq : localMax p (1/(h:ℝ)) = ((i:ℝ)+1)/((p:ℝ)^(1/(h:ℝ)))^i := by
    apply le_antisymm
    · apply csSup_le ne
      intro x hx
      obtain ⟨j,hj,rfl⟩ := weightsMem.mp hx
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) ph.ne').mp
      rw [powWeight p j ph,powWeight p i ph]
      exact hi.2 j hj
    · exact le_csSup (weightsBounded prime (by positivity)) (weightsMem.mpr ⟨i,hi.1,rfl⟩)
  rw [eq,powWeight p i ph,ratioEq _ _ (primeIncluded prime)]

-- It suffices that the sieve include every prime. Any extra
-- indices up to 2^h contribute factors at least one as well.
theorem ratioLarge {h p : ℕ} (cap : 24^h ≤ 2*23^h) (hp : p < 2^h) :
    1 ≤ ratio h p := by
  by_cases ok : takePrime p=true
  · rw [ratioEq _ _ ok]
    have le := includedLarge ok
    apply le_trans _ ((allGain cap le).2 1 le_rfl)
    rw [gain,pow_one,Nat.cast_one,one_add_one_eq_two]
    apply (le_div_iff₀ (by positivity : 0 < (p:ℝ))).mpr
    rw [one_mul]
    exact_mod_cast hp.le
  · simp [ratio,factorPair,ok]

theorem blockCorrect (h n a : ℕ) :
    0 < (block h n a).2 ∧
      ((block h n a).1:ℝ)/(block h n a).2 =
        ∏ j∈range (2^n), ratio h (a+j) := by
  induction n generalizing a with
  | zero =>
    constructor
    · rw [block,factorPair]
      split
      · rename_i mem
        have := includedLarge mem
        simp only
        positivity
      · exact one_pos
    · simp [block,ratio]
  | succ n ih =>
    obtain ⟨p,u⟩ := ih a
    obtain ⟨q,v⟩ := ih (a+2^n)
    rw [block]
    dsimp only
    refine ⟨Nat.mul_pos p q,?_⟩
    rw [Nat.cast_mul,Nat.cast_mul,←div_mul_div_comm,u,v,pow_succ,mul_two,prod_range_add]
    simp only [add_assoc]

theorem sharp {h B : ℕ} (ph : 0 < h) (cap : 24^h ≤ 2*23^h)
    (cert : (block h h 0).1 < B^h * (block h h 0).2) :
    Cexp (1/(h:ℝ)) < B := by
  let α := 1/(h:ℝ)
  have pos : 0 < α := by unfold α;positivity
  have small : smallPrimes α ⊆ range (2^h) := by
    unfold smallPrimes α
    have eq : (2:ℝ)^(1/(1/(h:ℝ)))=↑(2^h:ℕ) := by
      simp [Real.rpow_natCast]
    rw [eq,Nat.ceil_natCast]
    exact fun p mem => mem_range.mpr (Nat.mem_primesBelow.mp mem).1
  have nn (p) (hp : p∈smallPrimes α) : 0 ≤ localMax p α := zero_le_one.trans (localOne pos hp)
  have major : ∏ p∈smallPrimes α, ratio h p ≤ ∏ p∈range (2^h), ratio h p :=
    prod_le_prod_of_subset_of_one_le₀ small
      (fun p hp => zero_le_one.trans (ratioLarge cap (mem_range.mp (small hp))))
      (fun p hp _ => ratioLarge cap (mem_range.mp hp))
  have verified : ∏ p∈range (2^h), ratio h p < (B:ℝ)^h := by
    obtain ⟨d,eq⟩ := blockCorrect h h 0
    simp only [zero_add] at eq
    rw [←eq,div_lt_iff₀ (by exact_mod_cast d : 0 < ((block h h 0).2:ℝ))]
    exact_mod_cast cert
  change (∏ p∈smallPrimes α, localMax p α) < (B:ℝ)
  apply (pow_lt_pow_iff_left₀ (prod_nonneg nn) (Nat.cast_nonneg _) ph.ne').mp
  rw [←prod_pow]
  exact lt_of_le_of_lt (prod_le_prod₀ (fun p hp => pow_nonneg (nn _ hp) _)
    (fun p hp => ratioMajor ph cap (Nat.mem_primesBelow.mp hp).2)) (major.trans_lt verified)

theorem cert15 : (block 15 15 0).1 < (2751*10^117)^15*(block 15 15 0).2 := by
  decide +kernel

theorem prove_claim_4 : Audit.A7338.claim_4 := by
  refine ⟨divisorBound,?_,?_⟩
  · have h := sharp (h:=10) (B:=4175*10^7) (by decide) (by decide) cert10
    norm_num at h ⊢
    exact h
  · have h := sharp (h:=15) (B:=2751*10^117) (by decide) (by decide) cert15
    norm_num at h ⊢
    exact h

end Sub.S8269
