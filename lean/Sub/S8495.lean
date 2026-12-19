import Mathlib
import Audit.A2728

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8495

open Audit.A2728

open Finset Filter Topology
open scoped Classical
variable {N M n m p : ℕ} {A G : EPSet} {C : ℝ}

-- A rough one-sided Mertens product estimate suffices. Sum first over
-- the integers up to N² whose prime factors are all at most N.
lemma smoothWeight (N : ℕ) :
    (∑ b ∈ Icc 1 (N^2) with b ∈ (N+1).smoothNumbers, 1/(b:ℝ)) ≤
      (epProd (↑(N+1:ℕ)))⁻¹ := by
  let f : ℕ →* ℝ := {
    toFun := fun n => 1/(n:ℝ)
    map_one' := by simp
    map_mul' := fun a b => by simp [mul_comm] }
  have hf {q : ℕ} (hq : Nat.Prime q) : ‖f q‖ < 1 := by
    have h : (1:ℝ) < q := by exact_mod_cast hq.one_lt
    change ‖1/(q:ℝ)‖ < _
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < q),one_mul]
    exact h
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=f) hf (N+1)).2
  have ht := (hasSum_subtype_iff_indicator (f:=f) (s:=(N+1).smoothNumbers)).mp h
  have hn (i : ℕ) (_ : i ∉ Icc 1 (N^2)) : 0 ≤ (N+1).smoothNumbers.indicator f i := by
    exact Set.indicator_nonneg (fun j _ => by change 0 ≤ 1/(j:ℝ); positivity) i
  have hu := ht.summable.sum_le_tsum (Icc 1 (N^2)) hn
  rw [ht.tsum_eq,Finset.prod_inv_distrib] at hu
  rw [epProd,Nat.ceil_natCast,sum_filter]
  simpa [Nat.primesBelow,Set.indicator,f] using hu

noncomputable def lambdaOver (d : ℕ) : ℝ := ArithmeticFunction.vonMangoldt d / (d:ℝ)

def elementaryBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → |(∑ d ∈ Icc 1 n,lambdaOver d)-Real.log n| ≤ C

lemma chooseBound : ∃ C, 0 ≤ C ∧ elementaryBound C := by
  obtain ⟨C,hc,h⟩ := mertens_von_mangoldt_reciprocal
  refine ⟨C,hc,?_⟩
  intro n hn
  have he : mangoldt_reciprocal_partial_sum n = ∑ d ∈ Icc 1 n,lambdaOver d := by
    unfold mangoldt_reciprocal_partial_sum
    rw [tsum_eq_sum (s:=Icc 1 n)]
    · refine sum_congr rfl fun d hd => ?_
      rw [ite_eq_left (by simpa using mem_Icc.mp hd)]
      rfl
    intro d hd
    rw [ite_eq_right (by simpa [mem_Icc] using hd)]
  rw [← he]
  exact h n (by exact_mod_cast hn)

lemma harmonicLower (n : ℕ) : Real.log n ≤ harmonic n := by
  simpa using log_le_harmonic_floor n (by positivity)

lemma harmonicTriangle (n : ℕ) :
    (harmonic n:ℝ)^2 / 2 ≤ ∑ m ∈ Icc 1 n, (1/(m:ℝ)) * harmonic m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),harmonic_succ]
    push_cast
    rw [one_div]
    linarith only [ih,sq_nonneg (((n:ℝ)+1)⁻¹)]

lemma rowBound (h : elementaryBound C) (hm : m ∈ Icc 1 N) :
    ∑ d ∈ Ioc N (N^2/m), lambdaOver d ≤
      (harmonic N:ℝ) + 1 + 2*C - harmonic m := by
  obtain ⟨hm,hN⟩ := mem_Icc.mp hm
  have hp : 1 ≤ N := hm.trans hN
  have hq : N ≤ N^2/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [sq]; gcongr)
  have hu : Icc 1 N ∪ Ioc N (N^2/m) = Icc 1 (N^2/m) := by
    ext i; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  have hd : Disjoint (Icc 1 N) (Ioc N (N^2/m)) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_Ioc.mp h2).1.not_ge (mem_Icc.mp h1).2
  have ht := (abs_le.mp (h _ (hp.trans hq))).2
  rw [← hu,sum_union hd] at ht
  have h1 : (0:ℝ) < ((N^2/m:ℕ):ℝ) := by exact_mod_cast hp.trans hq
  have hcast := Nat.cast_div_le (α:=ℝ) (m:=N^2) (n:=m)
  rw [Nat.cast_pow] at hcast
  have hx := Real.log_le_log h1 hcast
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at hx
  norm_num only [Nat.cast_ofNat] at hx
  linarith only [hx,ht,(abs_le.mp (h N hp)).1,harmonicLower N,harmonic_le_one_add_log m]

lemma triangleBound (h : elementaryBound C) :
    (∑ m ∈ Icc 1 N, ∑ d ∈ Ioc N (N^2/m), (1/(m:ℝ))*lambdaOver d) ≤
      (harmonic N:ℝ)^2 / 2 + (1+2*C)*harmonic N := by
  let T := (harmonic N:ℝ) + 1 + 2*C
  have H (m) (hm : m ∈ Icc 1 N) :
      (∑ d ∈ Ioc N (N^2/m), (1/(m:ℝ))*lambdaOver d) ≤
        (1/(m:ℝ))*T - (1/(m:ℝ))*harmonic m := by
    rw [← mul_sum,← mul_sub]
    exact mul_le_mul_of_nonneg_left (rowBound h hm) (by positivity)
  have hh : ∑ m ∈ Icc 1 N, 1/(m:ℝ) = harmonic N := by
    rw [harmonic_eq_sum_Icc]
    simp
  have he := sum_le_sum H
  rw [sum_sub_distrib,← sum_mul,hh] at he
  unfold T at he
  linarith only [he,harmonicTriangle N]

lemma roughWeight (hn : 1 ≤ N) (h : elementaryBound C) :
    Real.log N * (∑ b ∈ Icc 1 (N^2) with b ∉ (N+1).smoothNumbers, 1/(b:ℝ)) ≤
      (harmonic N:ℝ)^2 / 2 + (1+2*C)*harmonic N := by
  let T := (Icc 1 (N^2)).filter (fun b => b ∉ (N+1).smoothNumbers)
  let R : Finset (Σ _m : ℕ, ℕ) := (Icc 1 N).sigma fun m => Ioc N (N^2/m)
  let w (z : Σ _m : ℕ, ℕ) := (1/(z.1:ℝ))*lambdaOver z.2
  have witness (b : ℕ) (hb : b ∈ T) :
      ∃ z ∈ R, b = z.1*z.2 ∧ Real.log N * (1/(b:ℝ)) ≤ w z := by
    obtain ⟨hb,hbad⟩ := mem_filter.mp hb
    obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
    rw [Nat.mem_smoothNumbers] at hbad
    have hbad' : ¬ ∀ p ∈ b.primeFactorsList, p < N+1 :=
      fun H => hbad ⟨by omega,H⟩
    push Not at hbad'
    obtain ⟨p,hp,hN⟩ := hbad'
    obtain ⟨hpr,m,rfl⟩ := (Nat.mem_primeFactorsList (by omega : b ≠ 0)).mp hp
    have hm : 0 < m := Nat.pos_of_mul_pos_left hb1
    have hmn : m ≤ N := by
      by_contra! hh
      rw [sq] at hb2
      exact hb2.not_gt (Nat.mul_lt_mul_of_lt_of_lt (by omega) hh)
    refine ⟨⟨m,p⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm,hmn⟩,
      mem_Ioc.mpr ⟨hN,(Nat.le_div_iff_mul_le hm).mpr hb2⟩⟩,mul_comm _ _,?_⟩
    change Real.log N * (1/((p*m:ℕ):ℝ)) ≤ (1/(m:ℝ))*lambdaOver p
    unfold lambdaOver
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr,Nat.cast_mul]
    have hp0 := hpr.pos
    have hl := Real.log_le_log (by positivity : (0:ℝ)<N)
      (by exact_mod_cast (show N ≤ p by omega) : (N:ℝ) ≤ p)
    field_simp
    exact hl
  choose! f hf hg hh using witness
  have hi : Set.InjOn f (T : Set ℕ) := by
    intro b hb c hc he
    exact (hg b hb).trans ((congrArg (fun z => z.1*z.2) he).trans (hg c hc).symm)
  rw [mul_sum]
  refine (sum_le_sum hh).trans ?_
  rw [← sum_image hi]
  have hs : T.image f ⊆ R := image_subset_iff.mpr hf
  have hpos (z) (_ : z ∈ R) (_ : z ∉ T.image f) : 0 ≤ w z := by
    exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
  refine (sum_le_sum_of_subset_of_nonneg hs hpos).trans ?_
  unfold R
  rw [sum_sigma]
  exact triangleBound h

lemma estimateProduct (h : elementaryBound C) (hc : 0 ≤ C) (hn : 1 ≤ N)
    (hN : 1000*(C+1) ≤ Real.log N) :
    epProd (↑(N+1:ℕ)) * Real.log (N+1:ℕ) ≤ 0.68 := by
  let L := Real.log N
  have hL : 1000*(C+1) ≤ L := hN
  have h0 : 0 < L := by linarith
  have hh : (harmonic N:ℝ) ≤ 1.001*L := by
    have : (harmonic N:ℝ) ≤ 1+L := harmonic_le_one_add_log _
    linarith
  have hh0 : 0 ≤ (harmonic N:ℝ) := h0.le.trans (harmonicLower _)
  have hsmall : 1+2*C ≤ 0.002*L := by linarith
  have hR : (harmonic N:ℝ)^2/2+(1+2*C)*harmonic N ≤ 0.51*L^2 := by
    linarith only [pow_le_pow_left₀ hh0 hh 2,
      mul_le_mul hsmall hh hh0 (show 0 ≤ 0.002*L by positivity),sq_nonneg L]
  have hpart := sum_filter_add_sum_filter_not (Icc 1 (N^2))
    (fun b => b ∈ (N+1).smoothNumbers) (fun b => 1/(b:ℝ))
  have htot : 2*L ≤ ∑ b ∈ Icc 1 (N^2), 1/(b:ℝ) := by
    have hz := harmonicLower (N^2)
    rw [Nat.cast_pow,Real.log_pow,harmonic_eq_sum_Icc] at hz
    simpa [L] using hz
  have hb : 1.49*L ≤ (epProd (↑(N+1:ℕ)))⁻¹ := by
    apply le_of_mul_le_mul_left _ h0
    have hu := (roughWeight hn h).trans hR
    change L * _ ≤ _ at hu
    linarith only [hu,mul_le_mul_of_nonneg_left (smoothWeight N) h0.le,
      mul_le_mul_of_nonneg_left (htot.trans_eq hpart.symm) h0.le]
  have hl : Real.log (N+1:ℕ) ≤ L+1 := by
    have hq : ((N+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (by omega : N+1 ≤ 2*N)
    have hh' := Real.log_le_log (by positivity) hq
    rw [Real.log_mul (by norm_num) (by positivity)] at hh'
    unfold L
    linarith [Real.log_two_lt_d9]
  have hp := epsProdPos (↑(N+1:ℕ))
  have hcmp : Real.log (N+1:ℕ) ≤ 0.68*(epProd (↑(N+1:ℕ)))⁻¹ := by linarith
  calc
    _ ≤ epProd (↑(N+1:ℕ)) * (0.68*(epProd (↑(N+1:ℕ)))⁻¹) := mul_le_mul_of_nonneg_left hcmp hp.le
    _ = _ := by field_simp

lemma largeProduct : ∃ M : ℕ, 2 ≤ M ∧ ∀ p : ℕ, M ≤ p → epProd p * Real.log p ≤ 0.68 := by
  obtain ⟨C,hc,h⟩ := chooseBound
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (1000*(C+1))))
  refine ⟨N+2,by omega,?_⟩
  rintro (_|p) hp
  · omega
  exact estimateProduct h hc (by omega) (hN p (by omega))

-- Stop on appending a very large prime to an even starting value.
def stops (M : ℕ) : EPSet :=
  {b | ∃ m p : ℕ, m ∈ epL 2 ∧ Nat.Prime p ∧ M ≤ p ∧ m^100 < p ∧ b=m*p}

lemma evenPrefix (hm : m ∈ epL 2) : 1 < m ∧ 2 ∣ m := by
  obtain ⟨b,hb,rfl,_⟩ := hm
  exact ⟨by omega,dvd_mul_left _ _⟩

lemma stopDomain (M : ℕ) : epDom (stops M) := by
  rintro _ ⟨m,p,hm,hp,_,_,rfl⟩
  exact (evenPrefix hm).1.trans_le (Nat.le_mul_of_pos_right m hp.pos)

lemma topPrime (hm : 0 < m) (hp : Nat.Prime p) (h : m < p) : epMax (m*p) = p := by
  apply le_antisymm _ (highP (Nat.mul_pos hm hp.pos) hp (dvd_mul_left p m))
  refine Finset.sup_le fun q hq => ?_
  obtain ⟨hq,hqp,_⟩ := Nat.mem_primeFactors.mp hq
  rcases hq.dvd_mul.mp hqp with hq|hq
  · exact (Nat.le_of_dvd hm hq).trans h.le
  exact Nat.le_of_dvd hp.pos hq

lemma stopDen (hm : 0 < m) (hp : Nat.Prime p) (h : m < p) :
    epDen (m*p) = 1/(m:ℝ) * epDen p := by
  rw [epDen,epDen,topPrime hm hp h,show epMax p = p by simp [epMax,hp.primeFactors],Nat.cast_mul]
  have hp0 := hp.pos
  field_simp

lemma stopGain (h : ∀ p : ℕ, M ≤ p → epProd p * Real.log p ≤ 0.68)
    (hb : n ∈ stops M) : 1.45*epDen n ≤ epW n := by
  obtain ⟨m,p,hm,hp,hpM,hmp,rfl⟩ := hb
  have hm1 := (evenPrefix hm).1
  have hm0 : 0 < m := by omega
  have hp0 := hp.pos
  have hl : m < p := (le_self_pow₀ hm1.le (by decide : (100:ℕ) ≠ 0)).trans_lt hmp
  have hx := Real.log_le_log (by positivity : (0:ℝ) < (m:ℝ)^100)
    (by exact_mod_cast hmp.le : (m:ℝ)^100 ≤ p)
  rw [Real.log_pow] at hx
  norm_num only [Nat.cast_ofNat] at hx
  have hlog : Real.log (m*p:ℕ) ≤ 1.01*Real.log p := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    linarith
  have hn : 1 < m*p := hm1.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have hn' : 1 < ((m*p:ℕ):ℝ) := by exact_mod_cast hn
  have hn0 : 0 < ((m*p:ℕ):ℝ) := zero_lt_one.trans hn'
  have hln := Real.log_pos hn'
  have ht : 1.45*epProd p*Real.log (m*p:ℕ) ≤ 1 := by
    linarith only [h p hpM,mul_le_mul_of_nonneg_left hlog (epsProdPos p).le]
  rw [epDen,epW,topPrime hm0 hp hl]
  field_simp
  exact ht

-- If an even starting value is still uncovered, each such extension is itself
-- a first stop. Every proper L-divisor would already cover it.
lemma firstStop (hg : epGen (stops M) G) (hm : m ∈ epL 2) (hun : m ∉ epLA G)
    (hp : Nat.Prime p) (hpM : M ≤ p) (hmp : m^100 < p) : m*p ∈ G := by
  have hm1 := (evenPrefix hm).1
  have hl : m < p := (le_self_pow₀ hm1.le (by decide : (100:ℕ) ≠ 0)).trans_lt hmp
  have h : m*p ∈ epLA G := by
    rw [hg.2.2]
    exact ⟨m*p,⟨m,p,hm,hp,hpM,hmp,rfl⟩,epsLself _⟩
  obtain ⟨a,ha,b,hb,he,hlow⟩ := h
  have ha1 := hg.2.1.1 _ ha
  have ha0 : 0 < a := by omega
  rcases hp.dvd_mul.mp (show p ∣ b*a by rw [← he]; exact dvd_mul_left _ _) with hpb|hpa
  · obtain ⟨c,rfl⟩ := hpb
    have hc : 0 < c := Nat.pos_of_mul_pos_left hb
    have he' : m=c*a := Nat.eq_of_mul_eq_mul_right hp.pos
      (he.trans (by ac_rfl))
    exact (hun ⟨a,ha,c,hc,he',fun q hq hqc => hlow q hq (dvd_mul_of_dvd_right hqc p)⟩).elim
  by_cases h1 : b=1
  · rwa [he,h1,one_mul]
  have hp' := (highP ha0 hp hpa).trans
    (hlow _ (Nat.minFac_prime h1) (Nat.minFac_dvd b))
  have hb' := hp'.trans (Nat.minFac_le hb)
  have hge := Nat.mul_le_mul hb' (Nat.le_of_dvd ha0 hpa)
  rw [← he] at hge
  exact (hl.not_ge (Nat.le_of_mul_le_mul_right hge hp.pos)).elim

lemma prefixRange (hN : 2 ≤ N) : N < N^101 := by
  exact lt_self_pow₀ (by omega) (by decide)

lemma primeBudget (hrough : ∀ a : ℕ, 1 < a → epW a ≤ 40 * epDen a)
    (hN : 2 ≤ N) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ N^101 ≤ p) ∧
      1 ≤ 8160 * Real.log N * (∑ p ∈ P, epDen p) := by
  have hNpow := prefixRange hN
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (N^101) (by omega)
  have hr := hrough q hq.one_lt
  rw [epW,epDen,show epMax q=q by simp [epMax,hq.primeFactors]] at hr
  have hq' : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hq0 : (0:ℝ) < q := by linarith
  have ht := Real.log_pos hq'
  have hlog : Real.log q ≤ 102*Real.log N := by
    have hq2 : (q:ℝ) ≤ (N:ℝ)^102 := by
      exact_mod_cast hu.trans (by rw [show 102 = 101+1 by decide,pow_succ' N 101]; gcongr)
    have hh := Real.log_le_log hq0 hq2
    simpa [Real.log_pow] using hh
  have hpr : (1:ℝ) ≤ 40 * epProd q * Real.log q := by
    field_simp at hr
    linarith only [hr]
  have hprod : 1 ≤ 4080*Real.log N * epProd (↑(N^101:ℕ)) := by
    have h := mul_le_mul (EprProdAnti hl.le) hlog ht.le (epsProdPos _).le
    linarith only [h,hpr]
  obtain ⟨Z,hz,hsmall⟩ := EprProdSmall (epProd (↑(N^101:ℕ))/2)
    (half_pos (epsProdPos _)) (N^101)
  refine ⟨(Ico (N^101) Z).filter Nat.Prime,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,(mem_Ico.mp (mem_filter.mp hp).1).1⟩
  rw [sum_filter]
  simp_rw [← EprDenDiff]
  rw [sum_Ico_eq_sub _ hz,sum_range_sub' (fun i : ℕ => epProd i),
    sum_range_sub' (fun i : ℕ => epProd i)]
  have hn := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  linarith only [hprod,mul_le_mul_of_nonneg_left hsmall.le hn.le]

def holes (G : EPSet) : EPSet := epL 2 \ epLA G

lemma displaced (hg : epGen (stops M) G) (hn : 2 ≤ N) (hm : M ≤ N)
    {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ N^101 ≤ p) :
    ∃ T : Finset ℕ, (∀ a ∈ T, N < a ∧ a ∈ G) ∧
      (∑ a ∈ T, epDen a) =
        (∑ m ∈ epSeg N (holes G), 1/(m:ℝ)) * ∑ p ∈ P, epDen p := by
  let H := epSeg N (holes G)
  have hmemb (m : ℕ) (h : m ∈ H) : 0 < m ∧ m ≤ N ∧ m ∈ epL 2 ∧ m ∉ epLA G := by
    obtain ⟨h,ha⟩ := mem_filter.mp h
    rw [Nat.floor_natCast] at h
    exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,ha⟩
  have hlt (m p) (h : m ∈ H) (h' : p ∈ P) : m < p :=
    (hmemb m h).2.1.trans_lt ((prefixRange hn).trans_le (hp p h').2)
  let f (x : ℕ × ℕ) := x.1*x.2
  have hi : Set.InjOn f (↑(H ×ˢ P)) := by
    rintro ⟨m,p⟩ hx ⟨m',p'⟩ hy he
    obtain ⟨hx,hp1⟩ := mem_product.mp hx
    obtain ⟨hy,hp2⟩ := mem_product.mp hy
    change m*p=m'*p' at he
    have he' : p=p' :=
      (topPrime (hmemb m hx).1 (hp p hp1).1 (hlt m p hx hp1)).symm.trans
        ((congrArg epMax he).trans (topPrime (hmemb m' hy).1 (hp p' hp2).1 (hlt m' p' hy hp2)))
    subst p'
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (hp p hp1).1.pos he) rfl
  refine ⟨(H ×ˢ P).image f,?_,?_⟩
  · intro a ha
    obtain ⟨⟨m,p⟩,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    obtain ⟨hm0,hmN,he,hu⟩ := hmemb m hx
    obtain ⟨hpr,hp'⟩ := hp p hy
    have hN := (prefixRange hn).trans_le hp'
    have hh : m^100 < p :=
      (Nat.pow_le_pow_left hmN 100).trans_lt
        ((pow_lt_pow_right₀ (by omega : 1 < N) (by decide : 100 < 101)).trans_le hp')
    exact ⟨hN.trans_le (Nat.le_mul_of_pos_left _ hm0),firstStop hg he hu hpr (by omega) hh⟩
  rw [sum_image hi,sum_product,sum_mul]
  exact sum_congr rfl fun m hx => by
    rw [mul_sum]
    exact sum_congr rfl fun p hy => stopDen (hmemb m hx).1 (hp p hy).1 (hlt m p hx hy)

lemma evenL (h0 : 0 < m) (h : 2 ∣ m) : m ∈ epL 2 := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨b,Nat.pos_of_mul_pos_left h0,mul_comm _ _,?_⟩
  intro q hq _
  simpa [epMax,Nat.prime_two.primeFactors] using hq.two_le

lemma stopEven (h : n ∈ stops M) : 2 ∣ n := by
  obtain ⟨m,p,hm,_,_,_,rfl⟩ := h
  exact dvd_mul_of_dvd_left (evenPrefix hm).2 p

lemma holeLog (hg : epGen (stops M) G) (x : ℝ) :
    epLog (holes G) x = epLog (epL 2) x - epLog (epLA G) x := by
  have sub : epLA G ⊆ epL 2 := by
    rintro _ ⟨a,ha,b,hb,rfl,_⟩
    have ht := hg.2.1.1 _ ha
    exact evenL (Nat.mul_pos hb (by omega)) (dvd_mul_of_dvd_right (stopEven (hg.1 ha)) b)
  have hs : epSeg x (epLA G) ⊆ epSeg x (epL 2) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,sub h⟩
  have he : epSeg x (holes G) = epSeg x (epL 2) \ epSeg x (epLA G) := by
    ext i
    rw [Finset.mem_sdiff]
    simp only [epSeg,holes,mem_filter,Set.mem_sdiff]
    tauto
  unfold epLog
  rw [he,← sub_div]
  congr 1
  exact eq_sub_iff_add_eq.mpr (sum_sdiff hs)

lemma denTwo : epDen 2 = 1/2 := by
  have h : ((range 2).filter Nat.Prime) = ∅ := by decide
  rw [epDen,show epMax 2=2 by simp [epMax,Nat.prime_two.primeFactors],epProd]
  norm_num [h]

lemma denNonneg (a : ℕ) : 0 ≤ epDen a := div_nonneg (epsProdPos _).le (by positivity)

-- Any positive logarithmic mass of uncovered even prefixes forces
-- a fixed positive mass arbitrarily far out in the convergent sum.
lemma saturate (hrough : ∀ a : ℕ, 1 < a → epW a ≤ 40 * epDen a)
    (h2 : Tendsto (epLog (epL 2)) atTop (𝓝 (epDen 2)))
    (hg : epGen (stops M) G) {d : ℝ} (hd : epSum G epDen d)
    (hlim : Tendsto (epLog (epLA G)) atTop (𝓝 d)) : 1/2 ≤ d := by
  by_contra! he
  let δ := (1/2-d)/2
  have hδ : 0 < δ := by unfold δ; linarith
  rw [denTwo] at h2
  have hh : Tendsto (epLog (holes G)) atTop (𝓝 (1/2-d)) := by
    rw [funext (holeLog hg)]
    exact h2.sub hlim
  have hh' := hh.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs : HasSum (G.indicator epDen) d := (hasSum_subtype_iff_indicator (f:=epDen)).mp hd
  have hchoose : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ M ≤ N ∧
      d-δ/8160 < ∑ i ∈ range N, G.indicator epDen i ∧ δ < epLog (holes G) N := by
    exact (eventually_ge_atTop 2).and ((eventually_ge_atTop M).and
      ((hs.tendsto_sum_nat.eventually (lt_mem_nhds (by linarith))).and
        (hh'.eventually (lt_mem_nhds (by unfold δ; linarith)))))
  obtain ⟨N,hn,hm,hnear,hholes⟩ := hchoose.exists
  obtain ⟨P,hp,hlarge⟩ := primeBudget hrough hn
  obtain ⟨T,ht,hsum⟩ := displaced hg hn hm hp
  have hdj : Disjoint (range N) T :=
    disjoint_left.mpr fun i h1 h2 => (ht i h2).1.not_ge (mem_range.mp h1).le
  have hs' := hs.summable.sum_le_tsum (range N ∪ T)
    (fun i _ => Set.indicator_nonneg (fun j _ => denNonneg j) i)
  have hat (i) (hi : i ∈ T) : G.indicator epDen i = epDen i :=
    Set.indicator_of_mem (ht i hi).2 _
  rw [sum_union hdj,sum_congr rfl hat,hsum,hs.tsum_eq] at hs'
  unfold epLog at hholes
  have hp0 : 0 ≤ ∑ p ∈ P, epDen p := sum_nonneg (fun p _ => denNonneg p)
  have hn' := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have hhh := (lt_div_iff₀ hn').mp hholes
  linarith only [hs',hnear,mul_le_mul_of_nonneg_left hlarge hδ.le,
    mul_le_mul_of_nonneg_right hhh.le hp0]

def oddLayer : EPSet := epP \ {2}

lemma oddInfo (hn : n ∈ oddLayer) : Nat.Prime n ∧ 2 < n ∧ ¬ 2 ∣ n := by
  obtain ⟨h,hne⟩ := hn
  change Nat.Prime n at h
  change n ≠ 2 at hne
  exact ⟨h,lt_of_le_of_ne h.two_le hne.symm,
    fun hd => hne (((Nat.dvd_prime h).mp hd).resolve_left (by decide)).symm⟩

lemma oddSeparate (hg : epGen (stops M) G) : Disjoint G oddLayer := by
  exact Set.disjoint_left.mpr fun _ hm hp => (oddInfo hp).2.2 (stopEven (hg.1 hm))

lemma mergeOdd (hg : epGen (stops M) G) : epLP (G ∪ oddLayer) := by
  have dom : epDom (G ∪ oddLayer) :=
    fun a ha => ha.elim (hg.2.1.1 a) (fun h => (oddInfo h).1.one_lt)
  refine ⟨dom,?_⟩
  intro a ha b hb hne h
  have ha1 := dom a ha
  rcases hb with hb|hb
  · rcases ha with ha|ha
    · exact hg.2.1.2 a ha b hb hne h
    obtain ⟨hap,h2,hodd⟩ := oddInfo ha
    obtain ⟨c,_,rfl,hc⟩ := h
    have he : 2 ∣ c := (Nat.prime_two.dvd_mul.mp (stopEven (hg.1 hb))).resolve_right hodd
    have hh := hc 2 Nat.prime_two he
    rw [show epMax a = a by simp [epMax,hap.primeFactors]] at hh
    exact h2.not_ge hh
  obtain ⟨c,_,he,_⟩ := h
  have hd : a ∣ b := he.symm ▸ dvd_mul_left _ _
  exact hne (((Nat.dvd_prime (oddInfo hb).1).mp hd).resolve_left ha1.ne')

lemma oddSum {s : ℝ} (h : epF epP s) : epF oddLayer (s - epW 2) := by
  have h' := (hasSum_subtype_iff_indicator (s:=epP) (f:=epW)).mp h
  have h2 : HasSum (({2}:EPSet).indicator epW) (epW 2) := by
    have ht := hasSum_single (f:=({2}:EPSet).indicator epW) (2:ℕ)
      (fun b hb => Set.indicator_of_notMem (show b ∉ ({2}:EPSet) from hb) _)
    rwa [Set.indicator_of_mem (Set.mem_singleton _) epW] at ht
  apply (hasSum_subtype_iff_indicator (s:=oddLayer) (f:=epW)).mpr
  rw [oddLayer,Set.indicator_sdiff (Set.singleton_subset_iff.mpr
    (show 2 ∈ epP from Nat.prime_two))]
  exact h'.sub h2

lemma unionSum {B : EPSet} {s t : ℝ} (hd : Disjoint A B) (h : epF A s) (g : epF B t) :
    epF (A ∪ B) (s+t) := by
  apply (hasSum_subtype_iff_indicator (s:=A ∪ B) (f:=epW)).mpr
  rw [Set.indicator_union_of_disjoint hd]
  exact ((hasSum_subtype_iff_indicator (s:=A) (f:=epW)).mp h).add
    ((hasSum_subtype_iff_indicator (s:=B) (f:=epW)).mp g)

lemma replaceTwo (hgen : genDomainP) (hlog : claim_29)
    (hrough : ∀ a : ℕ, 1 < a → epW a ≤ 40 * epDen a)
    (h2 : Tendsto (epLog (epL 2)) atTop (𝓝 (epDen 2))) : claim_56 := by
  obtain ⟨M,_,hM⟩ := largeProduct
  obtain ⟨G,hg,_⟩ := (hgen (stops M) (stopDomain M)).1
  obtain ⟨d,hd,hlim⟩ := hlog G hg.2.1
  have hmass := saturate hrough h2 hg hd hlim
  have hsum : HasSum (fun a : G => epDen a.val) d := hd
  have hws : Summable (fun a : G => epW a.val) :=
    Summable.of_nonneg_of_le (fun a => (EprWpos _ (hg.2.1.1 _ a.property)).le)
      (fun a => hrough _ (hg.2.1.1 _ a.property)) (hsum.summable.mul_left 40)
  have hgain := hasSum_le (fun a : G => stopGain hM (hg.1 a.property))
    (hsum.mul_left 1.45) hws.hasSum
  have h2lt : epW 2 < 1.45/2 := by
    unfold epW
    rw [Nat.cast_ofNat]
    have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    linarith only [Real.log_two_gt_d9]
  refine ⟨G ∪ oddLayer,_,_,mergeOdd hg,
    unionSum (oddSeparate hg) hws.hasSum (oddSum EprP.hasSum),EprP.hasSum,?_⟩
  linarith only [hgain,hmass,h2lt]

theorem prove_claim_56 : Audit.A2728.claim_56 :=
  replaceTwo toGenDomainP prove_claim_29 EprLowerProduct (EprSingleLogD 2 (by decide))

end Sub.S8495
