import Mathlib
import Audit.A2728

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8501

open Audit.A2728

open Finset Filter Topology
open scoped Classical
variable {N M n m p r : ℕ} {A G : EPSet} {C L u : ℝ}

noncomputable def lambdaOver (d : ℕ) : ℝ := ArithmeticFunction.vonMangoldt d / (d:ℝ)

def elementaryBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → |(∑ d ∈ Icc 1 n,lambdaOver d)-Real.log n| ≤ C

-- A logarithmic moment estimate for primes. The correction in passing
-- from log p / p to log p / (p-1) has a convergent sum.
noncomputable def charge (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log p / ((p:ℝ)-1) else 0

noncomputable def spent (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, charge i

lemma prime_error (hp : Nat.Prime p) :
    Real.log p / ((p:ℝ)-1) ≤ Real.log p / (p:ℝ) + 4 * (1 / (p:ℝ)^(3/2:ℝ)) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < p := by linarith
  have hb := Real.log_le_rpow_div hp'.le (by norm_num : (0:ℝ) < 1/2)
  have hprod : (p:ℝ)^(1/2:ℝ)*(p:ℝ)^(3/2:ℝ)=(p:ℝ)^2 := by
    rw [← Real.rpow_add hp',show (1/2:ℝ)+3/2=2 by norm_num,Real.rpow_two]
  field_simp
  nlinarith only [hprod,mul_le_mul_of_nonneg_right hb
    (show (0:ℝ) ≤ (p:ℝ)^(3/2:ℝ) by positivity),mul_le_mul_of_nonneg_left h hp'.le]

lemma chargeError (p : ℕ) :
    charge p ≤ lambdaOver p + 4 * (1/(p:ℝ)^(3/2:ℝ)) := by
  unfold charge lambdaOver
  split
  · rename_i hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact prime_error hp
  exact add_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    (by positivity)

def spentBound (C : ℝ) := ∀ n : ℕ, 1 ≤ n → spent n ≤ Real.log n + C

lemma spentUpper (he : ∃ c, 0 ≤ c ∧ elementaryBound c) :
    ∃ C, 0 ≤ C ∧ spentBound C := by
  obtain ⟨c,hc,h⟩ := he
  let f (p : ℕ) := 4 * (1/(p:ℝ)^(3/2:ℝ))
  have hs : Summable f :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left 4
  have hf (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  refine ⟨c+∑' p, f p,add_nonneg hc (tsum_nonneg hf),?_⟩
  intro n hn
  have hh := sum_le_sum (s:=Icc 1 n) (fun p _ => chargeError p)
  rw [sum_add_distrib] at hh
  unfold spent
  exact hh.trans (by rw [← add_assoc]; exact add_le_add (sub_le_iff_le_add'.mp
    (abs_le.mp (h n hn)).2) (hs.sum_le_tsum _ (fun p _ => hf p)))

lemma tangentNat {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : 0 ≤ z) (r : ℕ) :
    (r+1:ℝ)*z*x^r + y^(r+1) ≤ (y+z)^(r+1) := by
  have hy0 := hx.trans hy
  induction r with
  | zero => simp [add_comm]
  | succ r ih =>
    have hu := pow_le_pow_left₀ hx (hy.trans (le_add_of_nonneg_right hz)) (r+1)
    rw [Nat.cast_succ,pow_succ y (r+1),pow_succ (y+z) (r+1)]
    rw [pow_succ x r] at hu ⊢
    linarith only [mul_le_mul_of_nonneg_left ih hy0,
      mul_le_mul_of_nonneg_left hu hz,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ ((r:ℝ)+1)*z*x^r by positivity)]

lemma chargePos (p : ℕ) : 0 ≤ charge p := by
  unfold charge
  split
  · rename_i hp
    have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    exact div_nonneg (Real.log_pos h).le (by linarith)
  exact le_rfl

lemma momentCore (hC : spentBound C) (hL : 0 < L) (r : ℕ) (n : ℕ)
    (hn : ∀ q : ℕ, 1 ≤ q → q ≤ n → Real.log q ≤ L) :
    (r+1:ℝ)*(∑ q ∈ Icc 1 n, charge q / L * (1-Real.log q/L)^r) +
      (1+C/L-spent n/L)^(r+1) ≤ (1+C/L)^(r+1) := by
  induction n with
  | zero => simp [spent]
  | succ n ih =>
    have hi := ih (fun q hq h => hn q hq (by omega))
    have hx : 0 ≤ 1-Real.log (n+1:ℕ)/L :=
      sub_nonneg.mpr ((div_le_one hL).mpr (hn _ (by omega) le_rfl))
    have hy : 1-Real.log (n+1:ℕ)/L ≤ 1+C/L-spent (n+1)/L := by
      have h := div_le_div_of_nonneg_right (hC (n+1) (by omega)) hL.le
      rw [add_div] at h
      linarith only [h]
    have hz := div_nonneg (chargePos (n+1)) hL.le
    have he : 1+C/L-spent (n+1)/L+charge (n+1)/L = 1+C/L-spent n/L := by
      rw [spent,sum_Icc_succ_top (by omega),add_div,spent]
      ring
    have ht := tangentNat hx hy hz r
    rw [he] at ht
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    linarith only [hi,ht]

lemma momentBound (hC : spentBound C) (hc : 0 ≤ C) (hL : 0 < L) (hr : r < m)
    (hn : 1 ≤ n) (hl : Real.log n ≤ L) :
    (∑ p ∈ Icc 1 n, charge p / L * (1-Real.log p/L)^r) ≤
      (1+C/L)^m * (1/(r+1:ℝ)) := by
  have hb := momentCore hC hL r n
    (fun q hq h => (Real.log_le_log (by positivity) (by exact_mod_cast h : (q:ℝ) ≤ n)).trans hl)
  have he : 0 ≤ 1+C/L-spent n/L := by
    have h := div_le_div_of_nonneg_right ((hC _ hn).trans (add_le_add_left hl _)) hL.le
    rw [add_div,div_self hL.ne'] at h
    linarith
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact (le_add_of_nonneg_right (pow_nonneg he (r+1))).trans
    (hb.trans (pow_le_pow_right₀ (by simp [div_nonneg hc hL.le]) hr))

-- Compare the finite Euler product with a convergent product at 1+u.
noncomputable def tilt (u : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^(-u-1)
  map_one' := by simp
  map_mul' a b := by rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

lemma tiltSmall (hu : 0 < u) (hp : Nat.Prime p) : ‖tilt u p‖ < 1 := by
  change ‖(p:ℝ)^(-u-1)‖ < 1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

lemma tiltStep (hu : 0 < u) (hn : 1 ≤ n) :
    u * tilt u (n+1) ≤ (n:ℝ)^(-u) - ((n:ℝ)+1)^(-u) := by
  have hn0 : (0:ℝ) < n := by positivity
  have h1 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have h := EprLogStep hn0 h1
  rw [add_sub_cancel_left] at h
  have hx : u*(1/((n:ℝ)+1))+1 ≤ Real.exp ((Real.log n * -u) - Real.log ((n:ℝ)+1) * -u) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left h hu.le]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),← Real.rpow_def_of_pos hn0,
    ← Real.rpow_def_of_pos h1] at hx
  change u*((↑(n+1:ℕ):ℝ)^(-u-1)) ≤ _
  rw [Nat.cast_succ,Real.rpow_sub h1,Real.rpow_one]
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]

lemma tiltSum (hu : 0 < u) (hn : 1 ≤ n) :
    u * ∑ p ∈ Icc 1 n, tilt u p ≤ u+1-(n:ℝ)^(-u) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_succ]
    linarith only [ih,tiltStep hu hn]

lemma tiltProduct (hu : 0 < u) (n : ℕ) :
    (∏ p ∈ n.primesBelow, (1-tilt u p)⁻¹) ≤ 1+1/u := by
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=tilt u) (fun hp => tiltSmall hu hp) n).2
  have hs := (hasSum_subtype_iff_indicator (s:=n.smoothNumbers) (f:=tilt u)).mp h
  apply le_of_tendsto hs.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 2] with m hm
  have sub (p : ℕ) (_ : p ∈ range m) : n.smoothNumbers.indicator (tilt u) p ≤ tilt u p := by
    exact Set.indicator_le_self' (fun j _ => by change 0 ≤ (j:ℝ)^(-u-1); positivity) p
  refine (sum_le_sum sub).trans ?_
  have h0 : tilt u 0 = 0 := by
    change (↑(0:ℕ):ℝ)^(-u-1)=0
    rw [Nat.cast_zero,Real.zero_rpow (by linarith)]
  have he : range m = insert 0 (Icc 1 (m-1)) := by
    ext i; simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [he,sum_insert (by simp),h0,zero_add]
  apply le_of_mul_le_mul_left _ hu
  refine (tiltSum hu (by omega : 1 ≤ m-1)).trans ?_
  rw [mul_add,mul_one,mul_one_div_cancel hu.ne']
  exact sub_le_self _ (by positivity)

noncomputable def penalty (m : ℕ) (L : ℝ) (p : ℕ) :=
  ∑ j ∈ range m, charge p / L * (1-Real.log p/L)^j

lemma primeCompare (hL : 0 < L) (hm : 0 < m) (hp : Nat.Prime p) (hl : Real.log p ≤ L) :
    (1-1/(p:ℝ))⁻¹ ≤ (1-tilt (m/L) p)⁻¹ * Real.exp (penalty m L p) := by
  let x := Real.log p / L
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have ht := sub_pos.mpr ((le_abs_self _).trans_lt ((Real.norm_eq_abs _).symm ▸
    tiltSmall (by positivity : 0 < (m:ℝ)/L) hp))
  have hx : 0 ≤ 1-x := sub_nonneg.mpr ((div_le_one hL).mpr hl)
  have hh : (1-x)^m ≤ Real.exp (m*(-x)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hx (by linarith only [Real.add_one_le_exp (-x)]) _
  have hr : tilt (m/L) p = Real.exp (m*(-x)) / p := by
    change (p:ℝ)^(-(m/L)-1) = _
    rw [Real.rpow_sub hp0,Real.rpow_one,Real.rpow_def_of_pos hp0]
    unfold x
    congr 2
    ring
  have he : penalty m L p = (1-(1-x)^m)/((p:ℝ)-1) := by
    unfold penalty
    rw [charge,ite_eq_left hp,← mul_sum,← mul_neg_geom_sum]
    unfold x
    ring
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [he,hr]
  calc
    _ = (1-Real.exp (m*(-x)))/((p:ℝ)-1)+1 := by field_simp; ring
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_right (by linarith only [hh]) hp1.le) _

lemma penaltyBound (hC : spentBound C) (hc : 0 ≤ C) (hL : 0 < L)
    (hn : 1 ≤ n) (hl : Real.log n ≤ L) :
    ∑ p ∈ n.primesBelow, penalty m L p ≤ (1+C/L)^m * harmonic m := by
  have sub : n.primesBelow ⊆ Icc 1 n := by
    intro p hp
    obtain ⟨ht,hp⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hp.one_lt.le,(mem_range.mp ht).le⟩
  have hpos (p : ℕ) (hp : p ∈ Icc 1 n) (_ : p ∉ n.primesBelow) : 0 ≤ penalty m L p := by
    obtain ⟨hp,hpn⟩ := mem_Icc.mp hp
    have he := (Real.log_le_log (by positivity : (0:ℝ) < p)
      (by exact_mod_cast hpn : (p:ℝ) ≤ n)).trans hl
    exact sum_nonneg fun j _ => mul_nonneg (div_nonneg (chargePos _) hL.le)
      (pow_nonneg (sub_nonneg.mpr ((div_le_one hL).mpr he)) _)
  refine (sum_le_sum_of_subset_of_nonneg sub hpos).trans ?_
  unfold penalty
  rw [sum_comm]
  refine (sum_le_sum (s:=range m) (fun j hj =>
    momentBound hC hc hL (mem_range.mp hj) hn hl)).trans_eq ?_
  rw [← mul_sum]
  congr 1
  simp [harmonic]

lemma eulerBound (hC : spentBound C) (hc : 0 ≤ C) (hn : 1 < n) (hm : 0 < m) :
    (epProd n)⁻¹ ≤ (1+Real.log n/m) * Real.exp ((1+C/Real.log n)^m * harmonic m) := by
  have hr : (1:ℝ) < n := by exact_mod_cast hn
  have hL := Real.log_pos hr
  have hu : (0:ℝ) < m/Real.log n := by positivity
  have hh (p : ℕ) (hp : p ∈ n.primesBelow) :
      (1-1/(p:ℝ))⁻¹ ≤ (1-tilt (m/Real.log n) p)⁻¹ * Real.exp (penalty m (Real.log n) p) := by
    obtain ⟨hl,hp⟩ := mem_filter.mp hp
    have hpl := mem_range.mp hl
    have hq := hp.pos
    exact primeCompare hL hm hp (Real.log_le_log (by positivity) (by exact_mod_cast hpl.le))
  have hn0 (p : ℕ) (hp : p ∈ n.primesBelow) : 0 ≤ (1-1/(p:ℝ))⁻¹ := by
    have hp' : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith)))
  have ht := prod_le_prod₀ hn0 hh
  rw [prod_inv_distrib,prod_mul_distrib,← Real.exp_sum] at ht
  rw [epProd,Nat.ceil_natCast]
  refine ht.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr
    (penaltyBound hC hc hL hn.le le_rfl)) (Real.exp_pos _).le (by positivity))
  simpa only [one_div,inv_div] using tiltProduct hu n

lemma sharpUpper (H : ∃ c, 0 ≤ c ∧ elementaryBound c) {e : ℝ} (he : epE < e) :
    ∀ᶠ n : ℕ in atTop, epW n ≤ e*epDen n := by
  obtain ⟨C,hc,hC⟩ := spentUpper H
  obtain ⟨m,hm,hm1⟩ := ((Real.tendsto_harmonic_sub_log.rexp.eventually
    (gt_mem_nhds he)).and (eventually_gt_atTop 0)).exists
  change Real.exp ((harmonic m:ℝ)-Real.log m) < e at hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  rw [Real.exp_sub,Real.exp_log hm0,div_eq_inv_mul] at hm
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h1 : Tendsto (fun n : ℕ => 1/Real.log n + 1/(m:ℝ)) atTop (𝓝 ((m:ℝ)⁻¹)) := by
    simpa [one_div] using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hl).add_const (1/(m:ℝ))
  have h2 : Tendsto (fun n : ℕ =>
      Real.exp ((1+C/Real.log n)^m * harmonic m)) atTop (𝓝 (Real.exp (harmonic m))) := by
    simpa using ((((tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=C)).div_atTop hl)).pow m).mul_const (harmonic m:ℝ)).rexp
  filter_upwards [(h1.mul h2).eventually (gt_mem_nhds hm),eventually_gt_atTop 1] with n ht hn
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have hp0 : (0:ℝ) < n := by linarith
  have hlog := Real.log_pos hp
  have he0 := (show 0 < epE from Real.exp_pos _).trans he
  have h : (epProd n)⁻¹ / Real.log n ≤ e := by
    refine (div_le_div_of_nonneg_right (eulerBound hC hc hn hm1) hlog.le).trans ?_
    refine le_trans ?_ (le_of_lt ht)
    apply le_of_eq
    field_simp
  have hpn := epsProdPos n
  rw [epW,epDen]
  have hle : epMax n ≤ n := Finset.sup_le (fun _ h => Nat.le_of_mem_primeFactors h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (EprProdAnti hle) hp0.le) he0.le)
  field_simp at h ⊢
  linarith only [h]

noncomputable def LL (x : ℝ) := Real.log (Real.log x)

lemma LLmono {x y : ℝ} (hx : 1 < x) (h : x ≤ y) : LL x ≤ LL y :=
  Real.log_le_log (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) h)

lemma LLtop : Tendsto LL atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

noncomputable def stepRate (c : ℝ) (m : ℕ) := c - c / ((m:ℝ)+2)

lemma stepRateInfo {c : ℝ} (hc : 0 < c) (m : ℕ) :
    0 < stepRate c m ∧ stepRate c m < c := by
  unfold stepRate
  exact ⟨sub_pos.mpr (div_lt_self hc (by linarith [Nat.cast_nonneg (α:=ℝ) m])),
    sub_lt_self _ (by positivity)⟩

lemma stepRateLimit (c : ℝ) : Tendsto (stepRate c) atTop (𝓝 c) := by
  have h := (tendsto_const_nhds (x:=c)).div_atTop
    (show Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop from
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop)
  unfold stepRate
  simpa only [sub_zero] using (tendsto_const_nhds (x:=c)).sub h

noncomputable def predecessors (A : EPSet) (n : ℕ) :=
  (Icc 2 n).filter (fun a => a ∈ A ∧ n ∈ epL a)
noncomputable def level (A : EPSet) (n : ℕ) := (predecessors A n).card

def reaches (A : EPSet) (c : ℝ) (m : ℕ) : EPSet :=
  {n | n ∈ A ∧ 1 < n ∧ m ≤ n ∧ stepRate c m * LL n ≤ level A n}

lemma epStepTrans {a b t : ℕ} (ha : 1 < a) (hb : 1 < b) (ht : 1 < t)
    (h : b ∈ epL a) (h' : t ∈ epL b) : t ∈ epL a :=
  (lexEpP ha ht).mpr (transP ((lexEpP ha hb).mp h) ((lexEpP hb ht).mp h'))

lemma epStepOrder {a b t : ℕ} (ha : 1 < a) (hab : a ≤ b) (ht : 1 < t)
    (h : t ∈ epL a) (h' : t ∈ epL b) : b ∈ epL a := by
  have hb := ha.trans_le hab
  have h1 := (lexEpP ha ht).mp h
  have h2 := (lexEpP hb ht).mp h'
  rcases le_total a.primeFactorsList.length b.primeFactorsList.length with he|he
  · exact (lexEpP ha hb).mpr (compP h1 h2 he)
  have heq : a=b := le_antisymm hab
    (Nat.le_of_dvd (by omega) (lmulDvd (compP h2 h1 he)))
  rw [heq]
  exact epsLself _

lemma levelLt {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (h : b ∈ epL a) (hB : b ∈ A) : level A a < level A b := by
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < b)
    (lmulDvd ((lexEpP ha hb).mp h))) hab
  apply card_lt_card
  constructor
  · intro t ht
    obtain ⟨ht,hA,h'⟩ := mem_filter.mp ht
    obtain ⟨ht,hle⟩ := mem_Icc.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,hle.trans hlt.le⟩,hA,epStepTrans ht ha hb h' h⟩
  intro e
  have hm : b ∈ predecessors A b :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,le_rfl⟩,hB,epsLself b⟩
  exact hlt.not_ge (mem_Icc.mp (mem_filter.mp (e hm)).1).2

lemma levelSum (T R : Finset ℕ) (hT : ∀ n ∈ T, 1 < n ∧ n ∈ A ∧ level A n ∈ R)
    (b : ℝ) (h : ∀ U : Finset ℕ, U ⊆ T → epLP (U:EPSet) → (∑ n ∈ U,epW n) ≤ b) :
    ∑ n ∈ T,epW n ≤ R.card*b := by
  have hs (i) (_ : i ∈ R) :
      (∑ n ∈ T with level A n=i, epW n) ≤ b := by
    apply h _ (filter_subset _ _)
    refine ⟨fun n hn => (hT n (mem_filter.mp hn).1).1,?_⟩
    intro x hx y hy hne hxy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    have lt := levelLt (hT x hx).1 (hT y hy).1 hne hxy (hT y hy).2.1
    exact lt.ne (h1.trans h2.symm)
  have hb := sum_le_sum hs
  have hmap : Set.MapsTo (level A) T R := fun n hn => (hT n hn).2.2
  rw [sum_fiberwise_of_maps_to hmap,sum_const,nsmul_eq_mul] at hb
  exact hb

lemma harmonicLog (A : EPSet) {x : ℝ} (hx : 1 < x) :
    epLog A x ≤ 1 + 1/Real.log x := by
  unfold epLog
  have hp := Real.log_pos hx
  apply (div_le_iff₀ hp).mpr
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul,add_comm]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun n _ _ => by positivity)) ?_
  have h := harmonic_floor_le_one_add_log x hx.le
  simpa [harmonic_eq_sum_Icc] using h

lemma logAtMostOne {d : ℝ} (h : Tendsto (epLog A) atTop (𝓝 d)) : d ≤ 1 := by
  have hu := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop Real.tendsto_log_atTop)
  rw [add_zero] at hu
  exact le_of_tendsto_of_tendsto h hu ((eventually_gt_atTop 1).mono fun _ hx => harmonicLog _ hx)

lemma coneLimit (hgen : genDomainP) (h29 : claim_29) (hd : epDom A) :
    ∃ d : ℝ, Tendsto (epLog (epLA A)) atTop (𝓝 d) := by
  obtain ⟨G,hg,_⟩ := (hgen A hd).1
  obtain ⟨d,_,h⟩ := h29 _ hg.2.1
  rw [hg.2.2] at h
  exact ⟨d,h⟩

lemma finiteCone (h29 : claim_29) (T : Finset ℕ) (ht : epLP (T:EPSet)) :
    Tendsto (epLog (epLA (T:EPSet))) atTop (𝓝 (∑ n ∈ T,epDen n)) := by
  obtain ⟨d,hs,h⟩ := h29 _ ht
  have hs' := (hasSum_subtype_iff_indicator (s:=(T:EPSet)) (f:=epDen)).mp hs
  have he : d = ∑ n ∈ T,epDen n := by
    rw [← hs'.tsum_eq,tsum_eq_sum (s:=T)]
    · exact sum_congr rfl (fun i hi => Set.indicator_of_mem hi _)
    exact fun i hi => Set.indicator_of_notMem hi _
  rwa [← he]

lemma coneBound (h29 : claim_29) (T : Finset ℕ) (ht : epLP (T:EPSet))
    {d : ℝ} (hs : (T:EPSet) ⊆ A) (h : Tendsto (epLog (epLA A)) atTop (𝓝 d)) :
    ∑ n ∈ T,epDen n ≤ d := by
  have he : epLA (T:EPSet) ⊆ epLA A := by
    rintro n ⟨a,ha,h⟩
    exact ⟨a,hs ha,h⟩
  exact le_of_tendsto_of_tendsto (finiteCone h29 T ht) h
    ((eventually_ge_atTop 1).mono (fun _ hx => EprLogMono he hx))

lemma weightPos (n : ℕ) : 0 ≤ epW n :=
  div_nonneg zero_le_one (mul_nonneg (by positivity) (Real.log_natCast_nonneg n))

lemma weightBound {e : ℝ} (he : 0 < e) (hN : ∀ n : ℕ, N ≤ n → epW n ≤ e*epDen n)
    {b : ℝ} {T : Finset ℕ} (ht : ∀ i ∈ T, N ≤ i) (h : ∑ i ∈ T,epDen i ≤ b) :
    ∑ i ∈ T,epW i ≤ e*b := by
  refine (sum_le_sum (s:=T) (fun i hi => hN i (ht i hi))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h he.le

-- Partial summation turns a small logarithmic density into a small
-- contribution to the doubly logarithmic sum.
noncomputable def logMass (B : EPSet) (n : ℕ) :=
  ∑ j ∈ Icc 1 n, B.indicator (fun i => 1/(i:ℝ)) j
noncomputable def wMass (B : EPSet) (n : ℕ) :=
  ∑ j ∈ Icc 1 n, B.indicator epW j

lemma epLogEq (B : EPSet) (n : ℕ) : epLog B n = logMass B n / Real.log n := by
  simp only [epLog,epSeg,Nat.floor_natCast,sum_filter,logMass,Set.indicator]

lemma epWEq (B : EPSet) (x : ℝ) : (∑ j ∈ epSeg x B,epW j) = wMass B ⌊x⌋₊ := by
  simp only [epSeg,wMass,sum_filter,Set.indicator]

lemma partialStep {b : ℝ} (hn : 2 ≤ n) (hb : 0 < b) (h : epLog A n ≤ b) :
    wMass A (n+1)-epLog A (n+1:ℕ) - b*LL (n+1:ℕ) ≤ wMass A n-epLog A n - b*LL n := by
  have h1 : 1 < (n:ℝ) := by exact_mod_cast hn
  have h2 : 1 < ((n+1:ℕ):ℝ) := by push_cast; linarith
  have hh1 := Real.log_pos h1
  have hh2 := Real.log_pos h2
  have hstep := EprLogStep hh1 hh2
  have hle : 0 ≤ Real.log (n+1:ℕ) - Real.log n :=
    sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans h1) (by push_cast; linarith))
  have hcost : (logMass A n / Real.log n) - (logMass A n / Real.log (n+1:ℕ)) ≤
      b * (LL (n+1:ℕ) - LL n) := by
    rw [epLogEq] at h
    calc
      _ = logMass A n/Real.log n *
          ((Real.log (n+1:ℕ) - Real.log n)/Real.log (n+1:ℕ)) := by field_simp
      _ ≤ b * ((Real.log (n+1:ℕ) - Real.log n)/Real.log (n+1:ℕ)) :=
        mul_le_mul_of_nonneg_right h (div_nonneg hle hh2.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep hb.le
  have hnew : A.indicator epW (n+1) =
      A.indicator (fun i : ℕ => 1/(i:ℝ)) (n+1) / Real.log (n+1:ℕ) := by
    by_cases h : n+1 ∈ A <;> simp [epW,Set.indicator,h,div_eq_inv_mul]
  rw [epLogEq,epLogEq]
  unfold wMass logMass
  rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),sum_Icc_succ_top (by omega : 1 ≤ n+1),
    hnew,add_div]
  unfold logMass at hcost
  linarith only [hcost]

lemma partialBound {b d : ℝ} (hb : 0 < b) (hd : d < b)
    (h : Tendsto (epLog A) atTop (𝓝 d)) :
    ∃ K : ℝ, ∀ᶠ x : ℝ in atTop, ∑ j ∈ epSeg x A,epW j ≤ K + b * LL x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (2:ℕ)).and
    ((h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (gt_mem_nhds hd)))
  let K := wMass A N-epLog A N-b*LL N
  have haux (n) (hn : N ≤ n) : wMass A n-epLog A n-b*LL n ≤ K := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      exact (partialStep (hN n hn).1 hb (hN n hn).2.le).trans ih
  refine ⟨K+b,?_⟩
  filter_upwards [eventually_ge_atTop (N:ℝ)] with x hx
  have hn := Nat.le_floor hx
  have ht := hN _ hn
  have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have he : 1 < (⌊x⌋₊:ℝ) := by exact_mod_cast ht.1
  have hm := LLmono he (Nat.floor_le hx0)
  rw [epWEq]
  have hh : epLog A ⌊x⌋₊ < b := ht.2
  linarith only [haux _ hn,hh,mul_le_mul_of_nonneg_left hm hb.le]

lemma segmentMem {x : ℝ} {n : ℕ} : n ∈ epSeg x A ↔ n ∈ Icc 1 ⌊x⌋₊ ∧ n ∈ A :=
  mem_filter

lemma unionW (S T : Finset ℕ) :
    (∑ n ∈ S ∪ T, epW n) ≤ (∑ n ∈ S, epW n) + ∑ n ∈ T,epW n := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun n _ => weightPos n)

lemma levelReach {x c : ℝ} (hc : 0 < c) (hn : n ∈ epSeg x (A ∩ Set.Ioi 1))
    (hm : m ≤ n) (h : ⌊stepRate c m * LL x⌋₊ < level A n) :
    n ∈ reaches A c m := by
  obtain ⟨hn,ha,h1⟩ := segmentMem.mp hn
  change 1 < n at h1
  have hx : (n:ℝ) ≤ x := by
    have hl := (mem_Icc.mp hn).2
    exact (Nat.cast_le.mpr hl).trans (Nat.floor_le (by
      by_contra! h
      rw [Nat.floor_of_nonpos h.le] at hl
      omega))
  refine ⟨ha,h1,hm,?_⟩
  exact (mul_le_mul_of_nonneg_left (LLmono (by exact_mod_cast h1) hx)
    (stepRateInfo hc m).1.le).trans (le_of_not_gt (fun e => h.not_ge (Nat.le_floor e.le)))

-- Count the first levels at full mass. Later levels all lie in a
-- specified union of L-multiples, which makes their mass smaller.
lemma splitLevels (h29 : claim_29) {x c d e : ℝ} (hc : 0 < c) (he : 0 < e)
    (hx : 0 ≤ LL x) (hm : m ≤ N) (hj : n ≤ N)
    (hN : ∀ i : ℕ, N ≤ i → epW i ≤ e * epDen i)
    (hd : d ≤ 1/2) (ht : Tendsto (epLog (epLA (reaches A c m))) atTop (𝓝 d)) :
    ∑ a ∈ epSeg x (A ∩ Set.Ioi 1),epW a ≤
      (∑ a ∈ Icc 1 N,epW a) + (stepRate c m * LL x+1)*e +
      ((c-stepRate c m)*LL x+1)*(e*(1/2)) +
      ∑ a ∈ epSeg x (epLA (reaches A c n)),epW a := by
  let T := epSeg x (A ∩ Set.Ioi 1)
  let a := stepRate c m * LL x
  let b := c * LL x
  let S := T.filter (fun i => N ≤ i ∧ level A i ≤ ⌊a⌋₊)
  let R := T.filter (fun i => N ≤ i ∧ ⌊a⌋₊ < level A i ∧ level A i ≤ ⌊b⌋₊)
  let E := epSeg x (epLA (reaches A c n))
  have hdom (i) (hi : i ∈ T) : 1 < i ∧ i ∈ A := by
    obtain ⟨_,ha,h1⟩ := segmentMem.mp hi
    exact ⟨h1,ha⟩
  have hsub : T ⊆ Icc 1 N ∪ S ∪ R ∪ E := by
    intro i hi
    simp only [mem_union]
    by_cases h : i ≤ N
    · exact Or.inl (Or.inl (Or.inl (mem_Icc.mpr ⟨(hdom i hi).1.le,h⟩)))
    have h0 := le_of_not_ge h
    by_cases hl : level A i ≤ ⌊a⌋₊
    · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hi,h0,hl⟩)))
    by_cases hu : level A i ≤ ⌊b⌋₊
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hi,h0,lt_of_not_ge hl,hu⟩))
    have hg : stepRate c n * LL x ≤ b := mul_le_mul_of_nonneg_right (stepRateInfo hc n).2.le hx
    have hi' := levelReach hc hi (hj.trans h0) ((Nat.floor_mono hg).trans_lt (lt_of_not_ge hu))
    exact Or.inr (segmentMem.mpr ⟨(segmentMem.mp hi).1,i,hi',epsLself i⟩)
  have ha : 0 ≤ a := mul_nonneg (stepRateInfo hc m).1.le hx
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (stepRateInfo hc m).2.le hx
  have hs : (∑ i ∈ S,epW i) ≤ (a+1)*e := by
    have level_s (i) (hi : i ∈ S) : 1 < i ∧ i ∈ A ∧ level A i ∈ range (⌊a⌋₊+1) := by
      obtain ⟨hi,_,hl⟩ := mem_filter.mp hi
      exact ⟨(hdom i hi).1,(hdom i hi).2,mem_range.mpr (by omega)⟩
    refine (levelSum S _ level_s e ?_).trans ?_
    · intro U hU hup
      have hh := weightBound he hN (T:=U)
        (fun i hi => (mem_filter.mp (hU hi)).2.1) (logAtMostOne (finiteCone h29 U hup))
      simpa only [mul_one] using hh
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le ha) _) he.le
  have hr : (∑ i ∈ R,epW i) ≤ ((c-stepRate c m)*LL x+1)*(e*(1/2)) := by
    have level_r (i) (hi : i ∈ R) : 1 < i ∧ i ∈ A ∧ level A i ∈ Ioc ⌊a⌋₊ ⌊b⌋₊ := by
      obtain ⟨hi,_,h⟩ := mem_filter.mp hi
      exact ⟨(hdom i hi).1,(hdom i hi).2,mem_Ioc.mpr h⟩
    refine (levelSum R _ level_r (e*(1/2)) ?_).trans ?_
    · intro U hU hup
      have hsub' : (U:EPSet) ⊆ reaches A c m := by
        intro i hi
        obtain ⟨ht,hN,hl,_⟩ := mem_filter.mp (hU hi)
        exact levelReach hc ht (hm.trans hN) hl
      exact weightBound he hN (fun i hi => (mem_filter.mp (hU hi)).2.1)
        ((coneBound h29 U hup hsub' ht).trans hd)
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hab)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [sub_mul]
    change (⌊b⌋₊:ℝ) - ⌊a⌋₊ ≤ b - a + 1
    linarith only [Nat.lt_floor_add_one a,Nat.floor_le (ha.trans hab)]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => weightPos i)).trans ?_
  exact (unionW _ E).trans (add_le_add_left ((unionW _ R).trans
    (add_le_add ((unionW _ S).trans (add_le_add_right hs _)) hr)) _)

lemma leadingTerm {d c K : ℝ} (h : epHigh (epLL A) d)
    (hu : ∀ᶠ x : ℝ in atTop, (∑ n ∈ epSeg x (A ∩ Set.Ioi 1),epW n) ≤ K + c*LL x) :
    d ≤ c := by
  by_contra! bad
  let ε := (d-c)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hu.and
    (LLtop.eventually ((eventually_gt_atTop 0).and (eventually_gt_atTop (K/ε)))))
  obtain ⟨x,hx,hl⟩ := h.2 ε hε X
  obtain ⟨hh,hp,hk⟩ := hX x hx
  have hlow := (le_div_iff₀ hp).mp hl
  have ht := (div_lt_iff₀ hε).mp hk
  unfold ε at ht hlow
  linarith only [ht,hlow,hh]

def coneFreq (A : EPSet) (c : ℝ) (m : ℕ) (d : ℝ) :=
  Tendsto (epLog (epLA (reaches A c m))) atTop (𝓝 d)

lemma denseCones (hgen : genDomainP) (h29 : claim_29)
    (H : ∃ c, 0 ≤ c ∧ elementaryBound c) {d c : ℝ}
    (hd : epHigh (epLL A) d) (hc : 0 < c) (heq : d=epE*c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∃ t, coneFreq A c m t ∧ ε ≤ t := by
  by_contra! hbad
  have small (ε : ℝ) (hε : 0 < ε) : ∃ m t, coneFreq A c m t ∧ t < ε := by
    obtain ⟨m,hm⟩ := hbad ε hε
    have hdom : epDom (reaches A c m) := fun _ h => h.2.1
    obtain ⟨t,ht⟩ := coneLimit hgen h29 hdom
    exact ⟨m,t,ht,hm t ht⟩
  obtain ⟨m,t,ht,ht'⟩ := small (1/2) (by norm_num)
  let r := (stepRate c m + c)/2
  have hr : 0 < r := by unfold r; linarith [(stepRateInfo hc m).1]
  have hr' : r < c := by unfold r; linarith [(stepRateInfo hc m).2]
  have hE : 0 < epE := Real.exp_pos _
  obtain ⟨e,he,he'⟩ := exists_between ((lt_div_iff₀ hr).mpr
    (show epE*r < d from (mul_lt_mul_of_pos_left hr' hE).trans_eq heq.symm))
  have he0 := hE.trans he
  let b := (d-e*r)/2
  have hb : 0 < b := by unfold b; linarith [(lt_div_iff₀ hr).mp he']
  obtain ⟨j,u,hu,hu'⟩ := small b hb
  obtain ⟨K,hK⟩ := partialBound hb hu' hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((sharpUpper H he).and
    ((eventually_ge_atTop m).and (eventually_ge_atTop j)))
  have hw (i) (hi : N ≤ i) := (hN i hi).1
  let B := (∑ a ∈ Icc 1 N,epW a) + e + e*(1/2) + K
  have hupper : ∀ᶠ x : ℝ in atTop,
      (∑ a ∈ epSeg x (A ∩ Set.Ioi 1),epW a) ≤ B+(e*r+b)*LL x := by
    filter_upwards [hK,LLtop.eventually (eventually_ge_atTop 0)] with x hx hl
    have hh := splitLevels h29 hc he0 hl (hN N le_rfl).2.1 (hN N le_rfl).2.2 hw ht'.le ht
    unfold B r
    linarith only [hx,hh]
  have he'' := leadingTerm hd hupper
  unfold b at he'' hb
  linarith

-- A single diagonal set retains positive upper logarithmic density.
-- A chain in this set reaches arbitrarily late levels with rates tending
-- to c, so the extracted chain is independent of the requested error.
def diagonalSet (A : EPSet) (c : ℝ) (X : ℕ → ℝ) : EPSet :=
  {b | ∃ m, (b:ℝ) ≤ X m ∧ b ∈ epLA (reaches A c m)}

lemma diagonalLog {c : ℝ} {X : ℕ → ℝ} (h : 1 ≤ X m) :
    epLog (epLA (reaches A c m)) (X m) ≤ epLog (diagonalSet A c X) (X m) := by
  unfold epLog
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg h)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro i hi
  obtain ⟨hi,hc⟩ := segmentMem.mp hi
  have he := (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le (zero_le_one.trans h))
  exact segmentMem.mpr ⟨hi,m,he,hc⟩

lemma diagonalChain (h6 : claim_6) {c : ℝ}
    (hd : ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∃ t, coneFreq A c m t ∧ ε ≤ t) :
    ∃ (X : ℕ → ℝ) (D : ℕ → ℕ), epChain (diagonalSet A c X) epLd D := by
  obtain ⟨ε,hε,hd⟩ := hd
  have chooseX (m : ℕ) : ∃ x : ℝ, 1 ≤ x ∧ m ≤ x ∧ ε/2 < epLog (epLA (reaches A c m)) x := by
    obtain ⟨t,ht,he⟩ := hd m
    exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (m:ℝ)).and
      ((show Tendsto _ _ _ from ht).eventually (lt_mem_nhds (by linarith : ε/2 < t))))).exists
  choose X h1 hm hh using chooseX
  let B := diagonalSet A c X
  have hp : epPos B := by
    rintro b ⟨i,_,a,ha,k,hk,rfl,_⟩
    have he : 1 < a := ha.2.1
    exact Nat.mul_pos hk (by omega)
  have hub : ∀ᶠ x : ℝ in atTop, 0 ≤ epLog B x ∧ epLog B x ≤ 2 := by
    filter_upwards [eventually_gt_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx hx'
    exact ⟨EprLogNonneg _ hx.le,(harmonicLog _ hx).trans (by
      have h := one_div_le_one_div_of_le zero_lt_one hx'
      linarith)⟩
  have hb := EprHigh (epLog B) 0 2 hub
  have hpos : 0 < limsup (epLog B) atTop := by
    by_contra! h
    obtain ⟨Y,hY⟩ := hb.1 (ε/2) (by positivity)
    obtain ⟨j,hj⟩ := exists_nat_ge Y
    have he := hY (X j) (hj.trans (hm j))
    have hh' : ε/2 < epLog B (X j) := (hh j).trans_le (diagonalLog (h1 j))
    linarith only [he,hh',h]
  exact ⟨X,h6 B hp _ hb hpos⟩

def ancestors (A : EPSet) (D : ℕ → ℕ) : EPSet :=
  {a | a ∈ A ∧ 1 < a ∧ ∃ i, D i ∈ epL a}

lemma chainTrans {D : ℕ → ℕ} (h : epChain G epLd D) (hmn : m ≤ n) : D n ∈ epL (D m) := by
  induction n,hmn using Nat.le_induction with
  | base => exact epsLself _
  | succ n _ ih =>
    exact epStepTrans (h.2.1 m).1 (h.2.1 n).1 (h.2.1 _).1 ih (h.2.2 n)

lemma orderedAncestors {D : ℕ → ℕ} (h : epChain G epLd D)
    {a b : ℕ} (ha : a ∈ ancestors A D) (hb : b ∈ ancestors A D) (hab : a ≤ b) :
    b ∈ epL a := by
  obtain ⟨_,ha,i,hi⟩ := ha
  obtain ⟨_,hb,j,hj⟩ := hb
  let t := max i j
  have ht := (h.2.1 t).1
  exact epStepOrder ha hab ht
    (epStepTrans ha (h.2.1 i).1 ht hi (chainTrans h (le_max_left i j)))
    (epStepTrans hb (h.2.1 j).1 ht hj (chainTrans h (le_max_right i j)))

lemma ancestorLate {X : ℕ → ℝ} {D : ℕ → ℕ} {c : ℝ}
    (h : epChain (diagonalSet A c X) epLd D) (m : ℕ) :
    ∃ j ≥ m, ∃ a ∈ ancestors A D, a ∈ reaches A c j := by
  obtain ⟨B,hB⟩ := ((Set.finite_Iio m).image X).bddAbove
  obtain ⟨i,hi⟩ := exists_nat_gt B
  have ht : B < D i := hi.trans_le (by exact_mod_cast h.1.id_le i)
  obtain ⟨j,hj,a,ha,he⟩ := (h.2.1 i).2
  have hm : m ≤ j := le_of_not_gt fun hj' =>
    ht.not_ge (hj.trans (hB ⟨j,hj',rfl⟩))
  exact ⟨j,hm,a,⟨ha.1,ha.2.1,i,he⟩,ha⟩

lemma ancestorCount {D : ℕ → ℕ} (h : epChain G epLd D) (ha : n ∈ ancestors A D) :
    level A n ≤ (epSeg n (ancestors A D)).card := by
  obtain ⟨_,hn,i,hi⟩ := ha
  apply card_le_card
  intro a ha
  obtain ⟨ha,hA,h'⟩ := mem_filter.mp ha
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  exact segmentMem.mpr ⟨mem_Icc.mpr ⟨by omega,by rw [Nat.floor_natCast]; exact hu⟩,
    hA,hl,i,epStepTrans hl hn (h.2.1 i).1 h' hi⟩

lemma oneChain (hgen : genDomainP) (h29 : claim_29) (h6 : claim_6)
    (H : ∃ c, 0 ≤ c ∧ elementaryBound c) : claim_8 := by
  intro A _ d hd hd0
  let c := d/epE
  have hE : 0 < epE := Real.exp_pos _
  have hc := div_pos hd0 hE
  have heq : d=epE*c := (mul_div_cancel₀ _ hE.ne').symm
  obtain ⟨X,D,hD⟩ := diagonalChain h6 (denseCones hgen h29 H hd hc heq)
  let P (n : ℕ) := n ∈ ancestors A D
  have hp : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨i,hi,a,ha,hr⟩ := ancestorLate hD (n+1)
    exact ⟨a,ha,hi.trans hr.2.2.1⟩
  let C := Nat.nth P
  have hm : StrictMono C := Nat.nth_strictMono hp
  have hmemb (i : ℕ) : C i ∈ ancestors A D := Nat.nth_mem_of_infinite hp i
  have he : Set.range C = ancestors A D := Nat.range_nth_of_infinite hp
  refine ⟨C,⟨hm,fun i => ⟨(hmemb i).2.1,(hmemb i).1⟩,
    fun i => orderedAncestors hD (hmemb i) (hmemb (i+1)) (hm.monotone (by omega))⟩,?_⟩
  intro ε hε Y
  have hr := (stepRateLimit c).eventually (lt_mem_nhds (sub_lt_self c hε))
  have hY := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop Y)
  have hL := (LLtop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_gt_atTop 0)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hr.and (hY.and hL))
  obtain ⟨j,hj,a,ha,hj'⟩ := ancestorLate hD m
  have hu : j ≤ a := hj'.2.2.1
  have hh := hm a (hj.trans hu)
  refine ⟨a,hh.2.1,?_⟩
  rw [he]
  apply (le_div_iff₀ hh.2.2).mpr
  have hc' : (level A a : ℝ) ≤ (epSeg a (ancestors A D)).card :=
    by exact_mod_cast ancestorCount hD ha
  exact (mul_le_mul_of_nonneg_right (hm j hj).1.le hh.2.2.le).trans (hj'.2.2.2.trans hc')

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

theorem prove_claim_8 : Audit.A2728.claim_8 :=
  oneChain toGenDomainP prove_claim_29 prove_claim_6 chooseBound

end Sub.S8501
