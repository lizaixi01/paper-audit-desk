import Mathlib
import Audit.A2687

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8437

open Audit.A2687

open Finset Filter Topology

variable {c x y a b : ℝ} {n p j m : ℕ}

lemma prime_near : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p:ℝ) ≤ 9/8*x := by
  have he := Nat.isEquivalent_primeCounting.isLittleO.bound (show (0:ℝ)<1/100 by norm_num)
  have ht : Tendsto (fun x : ℝ => 9/8*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [he,ht.eventually he,eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 10)] with x h1 h2 hx hl
  have hx1 : 1 < 9/8*x := by linarith
  have hp := Real.log_pos hx
  have hq := Real.log_pos hx1
  have hx0 := zero_lt_one.trans hx
  have he1 : (⌊x⌋₊.primeCounting : ℝ) ≤ 1.01*(x/Real.log x) := by
    simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_pos (div_pos hx0 hp),abs_le] at h1
    linarith
  have he2 : 0.99*(9/8*x/Real.log (9/8*x)) ≤ (⌊9/8*x⌋₊.primeCounting:ℝ) := by
    simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_pos (div_pos (zero_lt_one.trans hx1) hq),
      abs_le] at h2
    linarith
  have hv : 1.01*(x/Real.log x) < 0.99*(9/8*x/Real.log (9/8*x)) := by
    have hlog : Real.log (9/8*x) ≤ Real.log x + 1/8 := by
      rw [Real.log_mul (by norm_num) hx0.ne']
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<9/8 by norm_num)]
    rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff₀ hp hq]
    linarith [mul_le_mul_of_nonneg_left hlog hx0.le,mul_lt_mul_of_pos_left hl hx0]
  have hn : (Nat.primesLE ⌊x⌋₊).card < (Nat.primesLE ⌊9/8*x⌋₊).card := by
    rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast he1.trans_lt (hv.trans_le he2)
  obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card hn
  obtain ⟨hup,hp⟩ := Nat.mem_primesLE.mp hp
  exact ⟨p,hp,le_of_not_gt (fun h => hp' (Nat.mem_primesLE.mpr ⟨Nat.le_floor h.le,hp⟩)),
    (Nat.cast_le.mpr hup).trans (Nat.floor_le (by positivity))⟩

def slow (u : ℝ → ℕ) :=
  Tendsto (fun x : ℝ => (u x:ℝ)/Real.log (Real.log x)) atTop (𝓝 1)

lemma slow_grows {u : ℝ → ℕ} (h : slow u) : Tendsto u atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  apply tendsto_atTop.2
  intro N
  filter_upwards [h.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),
    hl.eventually (eventually_gt_atTop (2*(N:ℝ)))] with x h1 h2
  change 2*(N:ℝ) < Real.log (Real.log x) at h2
  have hp : 0 < Real.log (Real.log x) := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  exact Nat.cast_le (α:=ℝ) |>.mp (by linarith [(lt_div_iff₀ hp).mp h1])

lemma small_square {u : ℝ → ℕ} (h : slow u) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (u x:ℝ)^2 ≤ c*Real.log x := by
  have hl := Real.tendsto_log_atTop
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).bound
    (show 0<c/4 by positivity)
  filter_upwards [hl.eventually ho,hl.eventually (eventually_gt_atTop 1),
    h.eventually_lt_const (show (1:ℝ)<2 by norm_num)] with x ho hx hh
  have ht := Real.log_pos hx
  simp only [Real.norm_eq_abs,Real.rpow_one,Real.rpow_two,abs_of_nonneg (sq_nonneg (Real.log (Real.log x))),
    abs_of_pos (zero_lt_one.trans hx)] at ho
  have hb := (div_lt_iff₀ ht).mp hh
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (u x)) hb.le 2]

lemma selected_exists : ∃ u v, selectedNP (1/2) u v := by
  let u (x : ℝ) := ⌊Real.log (Real.log x)⌋₊
  let L (x : ℝ) := x^(1-1/2:ℝ) * (u x : ℝ)^2 / (u x).factorial
  have hu : slow u := tendsto_nat_floor_div_atTop.comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hl : Tendsto L atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num))
    filter_upwards [eventually_gt_atTop 1,(slow_grows hu).eventually (eventually_ge_atTop 1),
      small_square hu (show (0:ℝ)<1/4 by norm_num)] with x hx hn hs
    have h1 : (1:ℝ) ≤ u x := by exact_mod_cast hn
    have h0 : 0 < (u x:ℝ) := zero_lt_one.trans_le h1
    have ha : ((u x).factorial:ℝ) ≤ x^(1/4:ℝ) := by
      apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr (Nat.factorial_le_pow (u x)))
      rw [Nat.cast_pow,← Real.rpow_natCast,Real.rpow_def_of_pos h0,
        Real.rpow_def_of_pos (zero_lt_one.trans hx),Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos h0) h0.le]
    unfold L
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ x^(1/4:ℝ)*x^(1/4:ℝ) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = x^(1-1/2:ℝ) := by rw [← Real.rpow_add (zero_lt_one.trans hx)]; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  have hv : ∀ᶠ x in atTop, ∃ p, primeWindow x (1/2) (u x) p := by
    filter_upwards [hl.eventually prime_near,(slow_grows hu).eventually (eventually_gt_atTop 0)]
      with x he hn
    obtain ⟨p,hp,h1,h2⟩ := he
    exact ⟨p,hn,hp,h1,h2⟩
  obtain ⟨v,he⟩ := eventually_atTop.1 hv
  choose p hp using fun x => show ∃ p : ℕ, v ≤ x → primeWindow x (1/2) (u x) p from by
    by_cases h : v ≤ x
    · obtain ⟨p,hp⟩ := he x h
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun h' => (h h').elim⟩
  exact ⟨u,p,hu,eventually_atTop.2 ⟨v,hp⟩⟩

lemma xy_mem (hb : 0 ≤ b) : n ∈ xy a b ↔ a ≤ n ∧ (n:ℝ) ≤ b := by
  rw [xy,mem_Icc,Nat.ceil_le,Nat.le_floor_iff hb]

lemma xy_count (ha : 0 ≤ a) (hb : a ≤ b) :
    b-a-1 ≤ ((xy a b).card:ℝ) ∧ ((xy a b).card:ℝ) ≤ b-a+1 := by
  have h : ⌈a⌉₊ ≤ ⌊b⌋₊+1 := Nat.ceil_le.mpr
    (by push_cast; exact hb.trans (Nat.lt_floor_add_one b).le)
  rw [xy,Nat.card_Icc,Nat.cast_sub h]
  push_cast
  constructor
  · linarith [Nat.ceil_lt_add_one ha,Nat.lt_floor_add_one b]
  linarith [Nat.le_ceil a,Nat.floor_le (ha.trans hb)]

lemma xy_mult {d : ℕ} (hd : 0 < d) (ha : 0 ≤ a) (hb : a ≤ b) :
    (((xy a b).filter (fun n => d ∣ n)).card:ℝ) ≤ (b-a)/d+1 := by
  have hd' : 0 < (d:ℝ) := by positivity
  have h : ((xy a b).filter (fun n => d ∣ n)).card ≤ (xy (a/d) (b/d)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨hn,hv⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := (xy_mem (ha.trans hb)).mp hn
      rw [SetLike.mem_coe,xy_mem (div_nonneg (ha.trans hb) hd'.le),Nat.cast_div_charZero hv]
      exact ⟨div_le_div_of_nonneg_right hl hd'.le,div_le_div_of_nonneg_right hu hd'.le⟩
    intro n hn m hm he
    exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
      ((congrArg (·*d) he).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
  rw [sub_div]
  exact (Nat.cast_le.mpr h).trans (xy_count (by positivity)
    (div_le_div_of_nonneg_right hb hd'.le)).2

noncomputable def indices (n : ℕ) := xy (3*(n:ℝ)/4) n
noncomputable def scales (y : ℝ) := xy y (4*y/3)

noncomputable def reduced (n : ℕ) (y : ℝ) :=
  (indices n ×ˢ scales y).filter (fun t => t.2.Coprime t.1)

lemma pairs_eq (x c : ℝ) (n : ℕ) : pairsJM x c n = reduced n (x^c/n) := by
  unfold pairsJM reduced indices scales
  rw [show 4*(x^c/n)/3 = 4*x^c/(3*n) by ring]

lemma j_range {i : ℕ} (hi : i ∈ indices n) :
    3*(n:ℝ)/4 ≤ i ∧ (i:ℝ) ≤ n := (xy_mem (Nat.cast_nonneg _)).mp hi

lemma j_facts (hn : 0 < n) {i : ℕ} (hi : i ∈ indices n) :
    0 < i ∧ i ≤ n ∧ n ≤ 2*i ∧ i ∣ n.factorial := by
  obtain ⟨hl,hu⟩ := j_range hi
  have hp : 0 < (n:ℝ) := by positivity
  have h1 : 0 < i := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hl)
  have h2 : i ≤ n := by exact_mod_cast hu
  exact ⟨h1,h2,by exact_mod_cast (show (n:ℝ) ≤ 2*i by linarith),Nat.dvd_factorial h1 h2⟩

lemma m_range (hy : 0 ≤ y) (hm : m ∈ scales y) :
    y ≤ m ∧ (m:ℝ) ≤ 4*y/3 := (xy_mem (by positivity)).mp hm

lemma j_count (n : ℕ) :
    (n:ℝ)/4-1 ≤ (indices n).card ∧ ((indices n).card:ℝ) ≤ n/4+1 := by
  have h := xy_count (show (0:ℝ) ≤ 3*(n:ℝ)/4 by positivity)
    (show 3*(n:ℝ)/4 ≤ n by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold indices
  constructor <;> linarith

lemma m_count (hy : 0 ≤ y) :
    y/3-1 ≤ (scales y).card ∧ ((scales y).card:ℝ) ≤ y/3+1 := by
  have h := xy_count hy (show y ≤ 4*y/3 by linarith)
  unfold scales
  constructor <;> linarith

lemma tail_square (n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ Icc 2 n, (1/(d:ℝ))^2) ≤ 3/4-1/(n:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h0 : 0 < (n:ℝ) := by positivity
    have he : (1/((n:ℝ)+1))^2 ≤ 1/(n:ℝ)-1/(n+1) := by
      field_simp
      linarith
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    linarith

lemma inv_sum (hn : 10000 ≤ n) : (∑ d ∈ Icc 2 n, 1/(d:ℝ)) ≤ n/100 := by
  have hc := sum_mul_sq_le_sq_mul_sq (Icc 2 n) (fun _ => (1:ℝ)) (fun d => 1/(d:ℝ))
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at hc
  have hh : (∑ d ∈ Icc 2 n, (1/(d:ℝ))^2) ≤ 1 := by
    linarith [tail_square n (by omega),show (0:ℝ)≤1/n by positivity]
  have hb : ((Icc 2 n).card:ℝ) ≤ n := by
    exact_mod_cast (show (Icc 2 n).card ≤ n by rw [Nat.card_Icc]; omega)
  have hr : (10000:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Icc 2 n).card),
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) n)]

lemma common_count (hn : 10000 ≤ n) (hy : (n:ℝ) ≤ y) :
    (((indices n ×ˢ scales y).filter fun t => ¬ t.2.Coprime t.1).card:ℝ) ≤ 7/100*n*y := by
  let Z (d : ℕ) := ((indices n).filter fun i => d ∣ i) ×ˢ ((scales y).filter fun j => d ∣ j)
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hy' : 0 ≤ y := (Nat.cast_nonneg _).trans hy
  have hsub : ((indices n ×ˢ scales y).filter fun t => ¬ t.2.Coprime t.1) ⊆
      (Icc 2 n).biUnion Z := by
    rintro ⟨i,j⟩ h
    obtain ⟨h,hh⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨h1,h2,_⟩ := j_facts (by omega) hi
    change i ∈ indices n at hi
    change 0 < i at h1
    have h3 := Nat.gcd_pos_of_pos_right j h1
    have h4 : j.gcd i ≠ 1 := hh
    exact mem_biUnion.mpr ⟨j.gcd i,mem_Icc.mpr ⟨by omega,
      (Nat.le_of_dvd h1 (Nat.gcd_dvd_right j i)).trans h2⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨hi,Nat.gcd_dvd_right _ _⟩,mem_filter.mpr ⟨hj,Nat.gcd_dvd_left _ _⟩⟩⟩
  have hz (d) (hd : d ∈ Icc 2 n) : ((Z d).card:ℝ) ≤
      (n*y/12)*(1/(d:ℝ))^2 + (n/4+y/3)*(1/d) + 1 := by
    have hd' : 0 < d := by have := (mem_Icc.mp hd).1; omega
    have h1 := xy_mult hd' (show 0 ≤ 3*(n:ℝ)/4 by positivity)
      (show 3*(n:ℝ)/4 ≤ n by linarith)
    have h2 := xy_mult hd' hy' (show y ≤ 4*y/3 by linarith)
    rw [show (n:ℝ)-3*n/4=n/4 by ring] at h1
    rw [show 4*y/3-y=y/3 by ring] at h2
    unfold Z
    rw [card_product,Nat.cast_mul]
    exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  apply le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le))
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum hz)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have hu : (∑ d ∈ Icc 2 n, (1/(d:ℝ))^2) ≤ 3/4 :=
    (tail_square n (by omega)).trans (sub_le_self _ (by positivity))
  have hl : ((Icc 2 n).card:ℝ) ≤ n := by
    exact_mod_cast (show (Icc 2 n).card ≤ n by rw [Nat.card_Icc]; omega)
  have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)*y/12 by positivity)
  have hh := mul_le_mul_of_nonneg_left (inv_sum hn) (show 0 ≤ n/4+y/3 by positivity)
  linarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left (hn'.trans hy) (Nat.cast_nonneg (α:=ℝ) n)]

lemma reduced_size (hn : 10000 ≤ n) (hy : (n:ℝ) ≤ y) :
    n*y/100 ≤ (reduced n y).card ∧ ((reduced n y).card:ℝ) ≤ n*y := by
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hy' := (Nat.cast_nonneg _).trans hy
  have hp : (0:ℝ) ≤ n/4-1 := by linarith
  have hq : 0 ≤ y/3-1 := by linarith
  have h1 := j_count n
  have h2 := m_count hy'
  have h3 := card_filter_add_card_filter_not (s:=indices n ×ˢ scales y)
    (fun t => t.2.Coprime t.1)
  rw [card_product] at h3
  have h4 := congrArg (fun t : ℕ => (t:ℝ)) h3
  push_cast at h4
  unfold reduced
  constructor
  · linarith [mul_le_mul h1.1 h2.1 hq (Nat.cast_nonneg _), common_count hn hy,
      mul_le_mul_of_nonneg_right hn' hy',
      mul_le_mul_of_nonneg_left (hn'.trans hy) (Nat.cast_nonneg (α:=ℝ) n)]
  · apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

structure Regular (x c : ℝ) (n p : ℕ) : Prop where
  big : 10000 ≤ n
  xpos : 0 < x
  win : primeWindow x c n p
  long : (n:ℝ) ≤ x^c/n

lemma regular_eventually {u v : ℝ → ℕ} (hc : 0 < c) (hs : selectedNP c u v) :
    ∀ᶠ x in atTop, Regular x c (u x) (v x) := by
  filter_upwards [(slow_grows hs.1).eventually (eventually_ge_atTop 10000),
    eventually_gt_atTop 0,hs.2,small_square hs.1 hc] with x hn hx hw hq
  refine ⟨hn,hx,hw,?_⟩
  rw [le_div_iff₀ (by positivity : (0:ℝ)<u x),Real.rpow_def_of_pos hx]
  linarith [Real.add_one_le_exp (Real.log x*c)]

def massBase (n p : ℕ) := n.factorial*p

variable {a b : ℕ × ℕ}

lemma v_identity (hn : 0 < n) (ha : a ∈ pairsJM x c n) :
    vJM n p a * a.1 = massBase n p * a.2 := by
  have hd := (j_facts hn (mem_product.mp (mem_filter.mp ha).1).1).2.2.2
  calc
    _ = n.factorial / a.1 * a.1 * p * a.2 := by unfold vJM; ring
    _ = _ := by rw [Nat.div_mul_cancel hd]; rfl

lemma inject_pairs (R : Regular x c n p) : Set.InjOn (vJM n p) ↑(pairsJM x c n) := by
  have hn := R.win.1
  have hp : 0 < massBase n p := Nat.mul_pos n.factorial_pos R.win.2.1.pos
  have hdiv (a b : ℕ × ℕ) (ha : a ∈ pairsJM x c n) (hb : b ∈ pairsJM x c n)
      (he : vJM n p a = vJM n p b) : a.1 ∣ b.1 := by
    have hv : massBase n p * (a.2*b.1) = massBase n p * (b.2*a.1) := by
      rw [← mul_assoc,← mul_assoc,← v_identity hn ha,← v_identity hn hb,he]
      ring
    have hh := Nat.eq_of_mul_eq_mul_left hp hv
    exact (mem_filter.mp ha).2.symm.dvd_of_dvd_mul_left (by rw [hh]; exact dvd_mul_left _ _)
  intro a ha b hb he
  have he1 := Nat.dvd_antisymm (hdiv a b ha hb he) (hdiv b a hb ha he.symm)
  refine Prod.ext he1 (Nat.eq_of_mul_eq_mul_left hp ?_)
  rw [← v_identity hn ha,← v_identity hn hb,he1,he]

lemma Regular.base (R : Regular x c n p) :
    x^(1-c)*(n:ℝ)^2 ≤ (massBase n p:ℝ) ∧
    (massBase n p:ℝ) ≤ 9/8*x^(1-c)*(n:ℝ)^2 := by
  obtain ⟨_,_,h1,h2⟩ := R.win
  have hp : (0:ℝ)<n.factorial := by positivity
  unfold massBase
  push_cast
  rw [← mul_div_assoc] at h2
  constructor
  · linarith [(div_le_iff₀ hp).mp h1]
  · linarith [(le_div_iff₀ hp).mp h2]

lemma Regular.pair_data (R : Regular x c n p) (ha : a ∈ pairsJM x c n) :
    (0 < a.1 ∧ a.1 ≤ n ∧ n ≤ 2*a.1 ∧ a.1 ∣ n.factorial) ∧
    0 < a.2 ∧ a.2.Coprime a.1 ∧ x^c/n ≤ a.2 ∧ (a.2:ℝ) ≤ 4*(x^c/n)/3 := by
  rw [pairs_eq] at ha
  obtain ⟨h1,h2⟩ := mem_filter.mp ha
  obtain ⟨hi,hj⟩ := mem_product.mp h1
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr R.win.1
  have h3 := m_range (hn.le.trans R.long) hj
  exact ⟨j_facts R.win.1 hi,Nat.cast_pos.mp (hn.trans_le (R.long.trans h3.1)),h2,h3⟩

lemma paper_size (R : Regular x c n p) :
    x^c/100 ≤ (paperS x c n p).card ∧ ((paperS x c n p).card:ℝ) ≤ x^c := by
  rw [paperS,card_image_iff.mpr (inject_pairs R),pairs_eq]
  have h := reduced_size R.big R.long
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr R.win.1.ne' : (n:ℝ)≠0)] at h
  exact h

lemma paper_interval (R : Regular x c n p) : paperS x c n p ⊆ xy x (2*x) := by
  intro v hv
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  have hz := R.xpos
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr R.win.1
  have hj : 0 < (t.1:ℝ) := Nat.cast_pos.mpr (R.pair_data ht).1.1
  have hm := (R.pair_data ht).2.2.2
  have hi := j_range (mem_product.mp (mem_filter.mp ht).1).1
  have hx : x^(1-c)*x^c=x := by rw [← Real.rpow_add hz,sub_add_cancel,Real.rpow_one]
  have he : (vJM n p t:ℝ)*t.1 = (massBase n p:ℝ)*t.2 := by
    exact_mod_cast v_identity R.win.1 ht
  rw [xy_mem (by positivity)]
  constructor
  · apply le_of_mul_le_mul_right _ hj
    calc
      x*t.1 ≤ x*n := mul_le_mul_of_nonneg_left hi.2 hz.le
      _ = (x^(1-c)*(n:ℝ)^2)*(x^c/n) := by field_simp; linarith [congrArg (fun z => z*(n:ℝ)) hx]
      _ ≤ _ := (mul_le_mul R.base.1 hm.1 (by positivity) (Nat.cast_nonneg _)).trans_eq he.symm
  · apply le_of_mul_le_mul_right _ hj
    rw [he]
    calc
      _ ≤ (9/8*x^(1-c)*(n:ℝ)^2)*(4*(x^c/n)/3) :=
        mul_le_mul R.base.2 hm.2 (by positivity) (by positivity)
      _ = 2*x*(3*(n:ℝ)/4) := by field_simp; linarith [congrArg (fun z => z*(n:ℝ)) hx]
      _ ≤ _ := mul_le_mul_of_nonneg_left hi.1 (by positivity)

lemma cross_gcd {i j u v : ℕ} (hi : 0 < i) (hu : u.Coprime i) (hv : v.Coprime j) :
    Nat.gcd (u*j) (v*i) = Nat.gcd u v * Nat.gcd i j := by
  let d := Nat.gcd i j
  let a := i/d
  let b := j/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hi
  have hi' : d ∣ i := Nat.gcd_dvd_left _ _
  have hj' : d ∣ j := Nat.gcd_dvd_right _ _
  have h1 : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd
  have h2 : a.Coprime u := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hi') hu.symm
  have h3 : b.Coprime v := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hj') hv.symm
  have he : u*j = u*b*d := by rw [mul_assoc,show b*d=j from Nat.div_mul_cancel hj']
  have he' : v*i = v*a*d := by rw [mul_assoc,show a*d=i from Nat.div_mul_cancel hi']
  rw [he,he',Nat.gcd_mul_right,(h2.mul_right h1).gcd_mul_right_cancel_right,Nat.gcd_comm,
    h3.gcd_mul_right_cancel_right,Nat.gcd_comm v u]

lemma gcd_formula (R : Regular x c n p) (ha : a ∈ pairsJM x c n)
    (hb : b ∈ pairsJM x c n) :
    Nat.gcd (vJM n p a) (vJM n p b) * Nat.lcm a.1 b.1 = massBase n p * Nat.gcd a.2 b.2 := by
  have ht := R.pair_data ha
  have hu := R.pair_data hb
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left b.1 ht.1.1)
  have h1 : vJM n p a * (a.1*b.1) = massBase n p * (a.2*b.1) := by
    rw [← mul_assoc,v_identity R.win.1 ha,mul_assoc]
  have h2 : vJM n p b * (a.1*b.1) = massBase n p * (b.2*a.1) := by
    rw [mul_comm a.1,← mul_assoc,v_identity R.win.1 hb,mul_assoc]
  rw [mul_left_comm,Nat.gcd_mul_lcm,← Nat.gcd_mul_right,h1,h2,Nat.gcd_mul_left,
    cross_gcd ht.1.1 ht.2.2.1 hu.2.2.1]
  ring

lemma lcm_small (R : Regular x c n p) (ha : a ∈ pairsJM x c n) (hb : b ∈ pairsJM x c n) :
    0 < Nat.lcm a.1 b.1 ∧ Nat.lcm a.1 b.1 < n^2 := by
  obtain ⟨h1,h2,_⟩ := (R.pair_data ha).1
  obtain ⟨h3,h4,_⟩ := (R.pair_data hb).1
  have hn := R.big
  refine ⟨Nat.lcm_pos h1 h3,?_⟩
  by_cases he : a.1=b.1
  · rw [he,Nat.lcm_self,sq]
    exact h4.trans_lt (Nat.lt_mul_self_iff.mpr (by omega))
  have hlt : a.1*b.1 < n*n := by
    rcases lt_or_gt_of_ne he with h|h
    · exact Nat.mul_lt_mul_of_lt_of_le (h.trans_le h4) h4 R.win.1
    · rw [mul_comm]; exact Nat.mul_lt_mul_of_lt_of_le (h.trans_le h2) h2 R.win.1
  rw [sq]
  exact (Nat.le_of_dvd (Nat.mul_pos h1 h3) (Nat.lcm_dvd_mul _ _)).trans_lt hlt

lemma gcd_est (R : Regular x c n p) (ha : a ∈ pairsJM x c n) (hb : b ∈ pairsJM x c n) :
    ((Nat.gcd (vJM n p a) (vJM n p b)):ℝ) =
      (p:ℝ)*n.factorial*Nat.gcd a.2 b.2/Nat.lcm a.1 b.1 ∧
    (p:ℝ)*n.factorial/(n:ℝ)^2 < (Nat.gcd (vJM n p a) (vJM n p b):ℝ) ∧
    x^(1-c) ≤ (p:ℝ)*n.factorial/(n:ℝ)^2 := by
  have h1 : (0:ℝ) < n := Nat.cast_pos.mpr R.win.1
  have h2 : (0:ℝ) < p := Nat.cast_pos.mpr R.win.2.1.pos
  have h3 : (0:ℝ) < Nat.lcm a.1 b.1 := Nat.cast_pos.mpr (lcm_small R ha hb).1
  have h4 : (Nat.lcm a.1 b.1:ℝ) < (n:ℝ)^2 := by exact_mod_cast (lcm_small R ha hb).2
  have h5 : (1:ℝ) ≤ Nat.gcd a.2 b.2 := by
    exact_mod_cast Nat.gcd_pos_of_pos_left b.2 (R.pair_data ha).2.1
  have he := gcd_formula R ha hb
  unfold massBase at he
  rw [mul_comm n.factorial p] at he
  have hf : ((Nat.gcd (vJM n p a) (vJM n p b)):ℝ) =
      (p:ℝ)*n.factorial*Nat.gcd a.2 b.2/Nat.lcm a.1 b.1 :=
    (eq_div_iff h3.ne').mpr (by exact_mod_cast he)
  refine ⟨hf,?_,?_⟩
  · rw [hf]
    exact (div_lt_div_of_pos_left (by positivity) h3 h4).trans_le
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h5) h3.le)
  rw [le_div_iff₀ (by positivity),mul_comm (p:ℝ) (n.factorial:ℝ)]
  simpa only [massBase,Nat.cast_mul] using R.base.1

lemma pair_conclusions (R : Regular x c n p) :
    paperS x c n p ⊆ xy x (2*x) ∧ exactGcd x c n p ∧ modelPairs x c (paperS x c n p) := by
  refine ⟨paper_interval R,?_,?_⟩
  · intro a ha b hb
    obtain ⟨he,h1,h2⟩ := gcd_est R ha hb
    exact ⟨he,h1.le.trans_eq he,h2⟩
  · let S := paperS x c n p
    have h (w : ℕ × ℕ) (hw : w ∈ S ×ˢ S) : x^(1-c) < (Nat.gcd w.1 w.2:ℝ) := by
      obtain ⟨a,ha,ha'⟩ := mem_image.mp (mem_product.mp hw).1
      obtain ⟨b,hb,hb'⟩ := mem_image.mp (mem_product.mp hw).2
      rw [← ha',← hb']
      exact (gcd_est R ha hb).2.2.trans_lt (gcd_est R ha hb).2.1
    unfold modelPairs
    rw [filter_true_of_mem h,card_product,Nat.cast_mul,sq]
    exact div_le_self (by positivity) (by norm_num)

theorem tripleDvd {x y z N : ℤ} (hx : x ∣ N) (hy : y ∣ N) (hz : z ∣ N) :
    x*y*z ∣ N*((x-y)*(y-z)*(z-x)) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  refine ⟨c*(y-x)+a*(z-y)+b*(x-z),?_⟩
  linear_combination y*z*(z-y)*ha + z*x*(x-z)*hb + x*y*(y-x)*hc

theorem shortGap {x y M : ℕ} (hm : 0 < M) (he : x/M = y/M) :
    ((x:ℤ)-y).natAbs ≤ M := by
  have hb (j : ℕ) : j/M*M ≤ j ∧ j < j/M*M + M := by
    refine ⟨Nat.div_mul_le_self _ _,?_⟩
    simpa only [mul_add,add_mul,mul_one,one_mul,mul_comm M] using Nat.lt_mul_div_succ j hm
  have hx := hb x
  have hy := hb y
  rw [he] at hx
  omega

theorem blockBound {x y z N n M : ℕ} (hm : 0 < M) (hn : 0 < N)
    (hx : x ∣ N) (hy : y ∣ N) (hz : z ∣ N)
    (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z)
    (e₁ : x/M = y/M) (e₂ : x/M = z/M)
    (nx : n ≤ 2*x) (ny : n ≤ 2*y) (nz : n ≤ 2*z) :
    n^3 ≤ 8*N*M^3 := by
  have hd := tripleDvd (N:=(N:ℤ)) (x:=(x:ℤ)) (y:=(y:ℤ)) (z:=(z:ℤ))
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hz)
  have h := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  have hxy : 0 < ((x:ℤ)-y).natAbs := by omega
  have hyz : 0 < ((y:ℤ)-z).natAbs := by omega
  have hzx : 0 < ((z:ℤ)-x).natAbs := by omega
  have hg : x*y*z ≤ N*(M*M*M) :=
    (Nat.le_of_dvd (by positivity) h).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul (shortGap hm e₁) (shortGap hm (e₁.symm.trans e₂))) (shortGap hm e₂.symm)))
  calc
    n^3 = n*n*n := by ring
    _ ≤ 2*x*(2*y)*(2*z) := Nat.mul_le_mul (Nat.mul_le_mul nx ny) nz
    _ = 8*(x*y*z) := by ring
    _ ≤ 8*(N*(M*M*M)) := Nat.mul_le_mul_left _ hg
    _ = _ := by ring

-- Cancel the fixed factor n!p against d. Coprimality separates the
-- remaining divisibility condition into one condition per coordinate.
lemma separate {d : ℕ} (R : Regular x c n p) (ha : a ∈ pairsJM x c n)
    (hd : d ∣ vJM n p a) :
    let h := Nat.gcd d (massBase n p)
    a.1 ∣ massBase n p / h ∧ d/h ∣ a.2 := by
  let h := Nat.gcd d (massBase n p)
  have hp : 0 < massBase n p := Nat.mul_pos n.factorial_pos R.win.2.1.pos
  have hh : 0 < h := Nat.gcd_pos_of_pos_right _ hp
  have he : a.1*(d/h) ∣ massBase n p/h*a.2 := by
    apply Nat.dvd_of_mul_dvd_mul_left hh
    rw [mul_left_comm h a.1,← mul_assoc h (massBase n p/h), Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),← v_identity R.win.1 ha]
    rw [mul_comm a.1]; exact mul_dvd_mul hd (dvd_refl _)
  have hc : (d/h).Coprime (massBase n p/h) := Nat.coprime_div_gcd_div_gcd hh
  exact ⟨(R.pair_data ha).2.2.1.symm.dvd_of_dvd_mul_right
    ((dvd_mul_right _ _).trans he),hc.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans he)⟩

lemma few_indices {b M : ℕ} {A : ℝ} (hA : 0 < A) (hn : 0 < n) (hm : 0 < M)
    (hb : 0 < b) (hle : A*b ≤ 2*(n:ℝ)^2*M) (hbig : 16*(M:ℝ)^4 < A*n) :
    ((indices n).filter (fun j => j ∣ b)).card ≤ (n/M+1)*2 := by
  let I := (indices n).filter (fun j => j ∣ b)
  by_contra! h
  have hmap : ∀ j ∈ I, j/M ∈ range (n/M+1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (j_facts hn (mem_filter.mp hj).1).2.1))
  obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap
    (n:=2) (by rwa [card_range])
  obtain ⟨u,v,w,hu,hv,hw,h1,h2,h3⟩ := two_lt_card_iff.mp hi
  have hx (j : ℕ) (hj : j ∈ I.filter (fun t => t/M=i)) :
      j ∣ b ∧ j/M=i ∧ n ≤ 2*j := by
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact ⟨(mem_filter.mp hj).2,he,(j_facts hn (mem_filter.mp hj).1).2.2.1⟩
  obtain ⟨d1,e1,l1⟩ := hx _ hu
  obtain ⟨d2,e2,l2⟩ := hx _ hv
  obtain ⟨d3,e3,l3⟩ := hx _ hw
  have hc : (n:ℝ)^3 ≤ 8*b*(M:ℝ)^3 := by
    exact_mod_cast blockBound hm hb d1 d2 d3 h1 h2 h3 (e1.trans e2.symm) (e1.trans e3.symm)
      l1 l2 l3
  linarith only [mul_le_mul_of_nonneg_left hc hA.le,
    mul_le_mul_of_nonneg_right hle (show (0:ℝ) ≤ 8*(M:ℝ)^3 by positivity),
    mul_lt_mul_of_pos_right hbig (show 0 < (n:ℝ)^2 by positivity)]

lemma reduced_base_bound {A : ℝ} {d : ℕ} (R : Regular x c n p) (hA : 0 < A)
    (hd : A*x^(1-c) ≤ d) :
    let h := Nat.gcd d (massBase n p)
    A*(↑(massBase n p/h):ℝ) ≤ 2*(n:ℝ)^2*(↑(d/h):ℝ) := by
  let h := Nat.gcd d (massBase n p)
  have hx := R.xpos
  have hN : 0 < massBase n p := Nat.mul_pos n.factorial_pos R.win.2.1.pos
  have hh : 0 < h := Nat.gcd_pos_of_pos_right _ hN
  dsimp only
  rw [Nat.cast_div_charZero (Nat.gcd_dvd_right _ _),
    Nat.cast_div_charZero (Nat.gcd_dvd_left _ _),← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left R.base.2 hA.le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ (n:ℝ)^2 by positivity),
    show 0 ≤ A*x^(1-c)*(n:ℝ)^2 by positivity]

lemma paper_sparse {M d : ℕ} {A : ℝ} (R : Regular x c n p)
    (hA : 0 < A) (hm : 0 < M) (hmn : M ≤ n) (hbig : 16*(M:ℝ)^4 < A*n)
    (hd : A*x^(1-c) ≤ d) :
    (M:ℝ)*((paperS x c n p).filter (fun v => d ∣ v)).card ≤ 4*x^c := by
  let h := Nat.gcd d (massBase n p)
  let D := d/h
  let N := massBase n p/h
  let I := (indices n).filter (fun j => j ∣ N)
  let J := (scales (x^c/n)).filter (fun m => D ∣ m)
  have hn : 0 < n := R.win.1
  have hN0 : 0 < massBase n p := Nat.mul_pos n.factorial_pos R.win.2.1.pos
  have hN : 0 < N := Nat.div_pos (Nat.le_of_dvd hN0 (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ hN0)
  have hsub : (paperS x c n p).filter (fun v => d ∣ v) ⊆ (I ×ˢ J).image (vJM n p) := by
    intro v hv
    obtain ⟨hv,hdv⟩ := mem_filter.mp hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨hi,hj⟩ := separate R ha hdv
    rw [pairs_eq] at ha
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp ha).1
    exact mem_image.mpr ⟨a,mem_product.mpr ⟨mem_filter.mpr ⟨hu,hi⟩,
      mem_filter.mpr ⟨hv,hj⟩⟩,rfl⟩
  have hcount := (card_le_card hsub).trans card_image_le
  rw [card_product] at hcount
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) (Nat.cast_nonneg M)).trans
  rw [Nat.cast_mul]
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast R.big
  have hlong := R.long
  have hx := R.xpos
  have hnn : (0:ℝ) < n := by positivity
  have hh : x^c = n*(x^c/n) := (mul_div_cancel₀ _ hnn.ne').symm
  have hy := hnn.le.trans hlong
  rcases le_or_gt D M with ht|ht
  · have he : A*N ≤ 2*(n:ℝ)^2*M := by
      apply (reduced_base_bound R hA hd).trans
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)
    have hi : I.card ≤ (n/M+1)*2 := few_indices hA hn hm hN he hbig
    have h1 : (M:ℝ)*I.card ≤ 4*n := by
      exact_mod_cast (show M*I.card ≤ 4*n from (Nat.mul_le_mul_left M hi).trans
        (by rw [show M*((n/M+1)*2) = 2*(n/M*M+M) by ring]; have := Nat.div_mul_le_self n M; omega))
    have h2 : (J.card:ℝ) ≤ x^c/n := (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (by linarith [(m_count hy).2])
    rw [← mul_assoc]
    exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by linarith)
  · have h1 : (I.card:ℝ) ≤ n := (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (by linarith [(j_count n).2])
    have h2 : (M:ℝ)*J.card ≤ 4*(x^c/n) := by
      have hd0 : 0 < D := by omega
      have hd0' : 0 < (D:ℝ) := by positivity
      have h3 : (J.card:ℝ) ≤ (4*(x^c/n)/3-x^c/n)/D+1 :=
        xy_mult hd0 hy (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hd0'.le
      rw [mul_add,mul_div_cancel₀ _ hd0'.ne',mul_one] at h4
      have h5 : (M:ℝ)*J.card ≤ D*J.card :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.le) (Nat.cast_nonneg _)
      by_cases hD : (D:ℝ) ≤ 4*(x^c/n)/3
      · linarith
      have hz : J = ∅ := eq_empty_of_forall_notMem fun m h => by
        obtain ⟨h1,h2⟩ := mem_filter.mp h
        obtain ⟨hl,hu⟩ := m_range hy h1
        have hm : 0 < m := Nat.cast_pos.mp ((hnn.trans_le hlong).trans_le hl)
        exact hD ((Nat.cast_le.mpr (Nat.le_of_dvd hm h2)).trans hu)
      rw [hz,card_empty,Nat.cast_zero,mul_zero]
      positivity
    rw [mul_left_comm]
    exact (mul_le_mul h1 h2 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hnn.le).trans_eq (by linarith)

lemma model_full {u v : ℝ → ℕ} (hc : 0 < c) (hs : selectedNP c u v) :
    modelExample c u v := by
  have ht := regular_eventually hc hs
  refine ⟨ht.mono (fun _ R => pair_conclusions R),⟨1/100,1,by norm_num,by norm_num,?_⟩,?_⟩
  · filter_upwards [ht] with x R
    rw [one_mul,show 1/100*x^c=x^c/100 by ring]
    exact paper_size R
  intro A ε hA hε
  obtain ⟨M,hM⟩ := exists_nat_gt (400/ε)
  have hmp : (0:ℝ) < M := (show 0 < 400/ε by positivity).trans hM
  have hm : 0 < M := Nat.cast_pos.mp hmp
  have hg := slow_grows hs.1
  have hg' := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hg
  filter_upwards [ht,hg.eventually (eventually_ge_atTop M),
    hg'.eventually (eventually_gt_atTop (16*(M:ℝ)^4/A))] with x R hx hbig
  intro d hd
  have h1 := paper_sparse R hA hm hx
    (show 16*(M:ℝ)^4 < A*u x by rw [mul_comm A]; exact (div_lt_iff₀ hA).mp hbig) hd
  have hp := R.xpos
  have h2 := (div_lt_iff₀ hε).mp hM
  apply lt_of_mul_lt_mul_left _ hmp.le
  apply h1.trans_lt
  have h3 := mul_lt_mul_of_pos_right h2 (show 0 < x^c/100 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (paper_size R).1 (mul_pos hmp hε).le
  linarith

theorem prove_claim_33 : Audit.A2687.claim_33 := by
  exact ⟨1/2,by norm_num,by norm_num,selected_exists,fun _ _ h => model_full (by norm_num) h⟩

noncomputable def phiRatio (v : ℕ) := (v.totient:ℝ)/v

lemma phi_nn (v) : 0 ≤ phiRatio v := by unfold phiRatio; positivity

lemma phi_inv (v) : phiRatio v * copR v = 1 ∨ v=0 := by
  by_cases h : v=0
  · exact Or.inr h
  have h0 : v.totient ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero h)).ne'
  left
  unfold phiRatio copR
  field_simp

lemma harmonic_bound {v m : ℕ} (hv : 0 < v) (h : ∀ d ∈ Icc 1 m, d ∣ v) :
    Real.log (↑(m+1:ℕ):ℝ) ≤ copR v := by
  have he : (∑ d ∈ v.divisors, ((v/d).totient:ℝ)) = (v:ℝ) := by
    rw [← Nat.cast_sum,Nat.sum_div_divisors v Nat.totient,Nat.sum_totient]
  have hv0 : 0 < (v:ℝ) := by positivity
  have hv1 : 0 < (v.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv
  have h1 : (Icc 1 m) ⊆ v.divisors := fun d hd => Nat.mem_divisors.mpr ⟨h _ hd,hv.ne'⟩
  have hl := log_add_one_le_harmonic m
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hl
  calc
    _ ≤ ∑ i ∈ Icc 1 m, (i:ℝ)⁻¹ := hl
    _ ≤ ∑ d ∈ v.divisors, (d:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg h1 (fun _ _ _ => by positivity)
    _ ≤ ∑ d ∈ v.divisors, ((v/d).totient:ℝ) / v.totient := by
      refine sum_le_sum fun d hd => ?_
      have hdv := Nat.dvd_of_mem_divisors hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have ht := Nat.div_pos (Nat.le_of_dvd hv hdv) hd0
      have hm := copR_mono (Nat.div_dvd_of_dvd hdv) hv.ne'
      have ht0 : 0 < ((v/d).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr ht
      rw [copR,copR,Nat.cast_div_charZero hdv] at hm
      field_simp at hm ⊢
      linarith
    _ = _ := by rw [← sum_div,he,copR]

lemma v_pos (R : Regular x c n p) (ha : a ∈ pairsJM x c n) : 0 < vJM n p a := by
  have h0 := R.pair_data ha
  have h1 := Nat.div_pos (Nat.le_of_dvd n.factorial_pos h0.1.2.2.2) h0.1.1
  exact Nat.mul_pos (Nat.mul_pos h1 R.win.2.1.pos) h0.2.1

lemma large_copR (R : Regular x c n p) (ha : a ∈ pairsJM x c n) :
    Real.log n ≤ 2 * copR (vJM n p a) := by
  have hi := j_range (mem_product.mp (mem_filter.mp ha).1).1
  have h0 := (R.pair_data ha).1
  have hn := R.big
  have h1 : n/2 < a.1 := by
    have h2 : 3*n ≤ a.1*4 := by exact_mod_cast (div_le_iff₀ (by norm_num)).mp hi.1
    omega
  have haux (i) (h : i ∈ Icc 1 (n/2)) : i ∣ vJM n p a := by
    obtain ⟨hi,hj⟩ := mem_Icc.mp h
    have hle : i ≤ a.1-1 := by omega
    have hd := Nat.dvd_factorial hi hle
    have hj' : a.1*(a.1-1).factorial = a.1.factorial := by
      simpa only [Nat.sub_add_cancel h0.1] using (Nat.factorial_succ (a.1-1)).symm
    have he : i ∣ n.factorial/a.1 :=
      (Nat.dvd_div_iff_mul_dvd h0.2.2.2).mpr
        ((mul_dvd_mul (dvd_refl a.1) hd).trans (hj'.symm ▸ Nat.factorial_dvd_factorial h0.2.1))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _
  have hh := harmonic_bound (v_pos R ha) haux
  have hl : (n:ℝ) ≤ (↑(n/2+1:ℕ):ℝ)^2 := by
    exact_mod_cast (show n ≤ (n/2+1)^2 by nlinarith [show n ≤ 2*(n/2)+1 by omega])
  have hlog := Real.log_le_log (show (0:ℝ)<n by positivity) hl
  rw [Real.log_pow] at hlog
  push_cast at hlog hh
  linarith

lemma weight_sum (R : Regular x c n p) : weightedS x c n p =
    ∑ a ∈ pairsJM x c n, phiRatio (vJM n p a) := by
  rw [weightedS,wsum,paperS,sum_image (inject_pairs R)]
  rfl

lemma weight_upper (R : Regular x c n p) :
    weightedS x c n p ≤ 2*(x^c / Real.log n) := by
  have hn := R.big
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  rw [weight_sum R]
  calc
    _ ≤ ∑ _ ∈ pairsJM x c n, 2/Real.log n := by
      refine sum_le_sum fun a ha => ?_
      rw [le_div_iff₀ hl]
      have he := (phi_inv _).resolve_right (v_pos R ha).ne'
      linarith [mul_le_mul_of_nonneg_left (large_copR R ha) (phi_nn (vJM n p a))]
    _ = ((paperS x c n p).card:ℝ)*(2/Real.log n) := by
      rw [sum_const,nsmul_eq_mul,paperS,card_image_iff.mpr (inject_pairs R)]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (paper_size R).2 (by positivity)).trans_eq (by ring)

def Rmean (K : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → (∑ m ∈ Icc 1 ⌊H⌋₊, copR m) ≤ K*H

def Ramified (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → copR n.factorial ≤ C*Real.log n

variable {K C : ℝ}

lemma key_ratio (R : Regular x c n p) (ha : a ∈ pairsJM x c n)
    (hC : Ramified C) :
    copR (vJM n p a) ≤ C*Real.log n*2*copR a.2 := by
  have h0 := R.pair_data ha
  have h1 := Nat.div_pos (Nat.le_of_dvd n.factorial_pos h0.1.2.2.2) h0.1.1
  have h2 := R.win.2.1
  have h3 := (copR_mono (Nat.div_dvd_of_dvd h0.1.2.2.2) n.factorial_pos.ne').trans
    (hC n ((by decide : 2 ≤ 10000).trans R.big))
  exact (R_mul_le (Nat.mul_pos h1 h2.pos).ne' h0.2.1.ne').trans
    (mul_le_mul_of_nonneg_right ((R_mul_le h1.ne' h2.ne_zero).trans
    (mul_le_mul h3 (R_primePow h2.isPrimePow) (R_nonneg p) ((R_nonneg _).trans h3))) (R_nonneg _))

lemma complement_total (R : Regular x c n p) (hK : Rmean K) :
    (∑ a ∈ pairsJM x c n, copR a.2) ≤ 2*K*x^c := by
  let y := x^c/n
  have h1 : (10000:ℝ) ≤ n := by exact_mod_cast R.big
  have h2 : (n:ℝ) ≤ y := R.long
  have hn : (0:ℝ) < n := by linarith
  have hy : 1 ≤ 4*y/3 := by linarith
  have hm : scales y ⊆ Icc 1 ⌊4*y/3⌋₊ := by
    intro m hm
    obtain ⟨hl,hu⟩ := m_range (hn.le.trans h2) hm
    exact mem_Icc.mpr ⟨by exact_mod_cast (show (1:ℝ) ≤ m by linarith),Nat.le_floor hu⟩
  have hs : pairsJM x c n ⊆ indices n ×ˢ Icc 1 ⌊4*y/3⌋₊ := by
    rw [pairs_eq]
    exact (filter_subset _ _).trans (product_subset_product (Subset.refl _) hm)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => R_nonneg _))
  rw [sum_product]
  dsimp only
  rw [sum_const,nsmul_eq_mul]
  have hc : ((indices n).card:ℝ) ≤ n := by linarith [(j_count n).2]
  have ht := hK _ hy
  have hh := sum_nonneg (s:=Icc 1 ⌊4*y/3⌋₊) (fun m _ => R_nonneg m)
  apply (mul_le_mul hc ht hh hn.le).trans
  have he : (n:ℝ)*y=x^c := mul_div_cancel₀ _ hn.ne'
  have hp := mul_nonneg hn.le (hh.trans ht)
  linarith [congrArg (fun z => K*z) he]

lemma weight_lower (R : Regular x c n p) (hC : Ramified C) (hc : 0 < C)
    (hK : Rmean K) (hk : 0 < K) :
    (1/(40000*C*K))*(x^c/Real.log n) ≤ weightedS x c n p := by
  let A := pairsJM x c n
  have hn := R.big
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hx := Real.rpow_pos_of_pos R.xpos c
  have hs : (∑ a ∈ A, copR (vJM n p a)) ≤ C*Real.log n*2*(2*K*x^c) := by
    apply (sum_le_sum (fun a ha => key_ratio R ha hC)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (complement_total R hK) (by positivity)
  have ht := sum_sq_le_sum_mul_sum_of_sq_le_mul A (r:=fun _ => 1)
    (f:=fun a => phiRatio (vJM n p a)) (g:=fun a => copR (vJM n p a))
    (fun _ _ => phi_nn _) (fun _ _ => R_nonneg _)
    (fun a ha => by rw [one_pow]; exact ((phi_inv _).resolve_right (v_pos R ha).ne').ge)
  rw [sum_const,nsmul_eq_mul,mul_one] at ht
  have hsize := (paper_size R).1
  rw [paperS,card_image_iff.mpr (inject_pairs R)] at hsize
  have h := (pow_le_pow_left₀ (by positivity) hsize 2).trans
    (ht.trans (mul_le_mul_of_nonneg_left hs (sum_nonneg fun _ _ => phi_nn _)))
  rw [weight_sum R]
  apply le_of_mul_le_mul_right _ (show 0 < C*Real.log n*2*(2*K*x^c) by positivity)
  apply le_trans _ h
  exact le_of_eq (by field_simp; ring)

lemma bounded_case {u v : ℝ → ℕ} (hb : boundedNP c u v) :
    comparable (fun x => (v x:ℝ)) (fun x => x^(1-c)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in atTop,
      let S := paperS x c (u x) (v x)
      ε * S.card ≤ ((S.filter (fun a => v x ∣ a)).card : ℝ) := by
  obtain ⟨⟨B,hB⟩,hw⟩ := hb
  constructor
  · refine ⟨1/(B.factorial:ℝ),9/8*((B:ℝ)+1)^2,by positivity,by positivity,?_⟩
    filter_upwards [hB,hw,eventually_gt_atTop 0] with x hn hx h0
    obtain ⟨h1,_,hl,hu⟩ := hx
    have h2 : (1:ℝ) ≤ u x := by exact_mod_cast h1
    have h3 : (1:ℝ) ≤ (u x).factorial := by exact_mod_cast Nat.factorial_pos (u x)
    have h4 : ((u x).factorial:ℝ) ≤ B.factorial := by exact_mod_cast Nat.factorial_le hn
    have h5 : (u x:ℝ) ≤ B+1 := (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)
    constructor
    · apply le_trans _ hl
      rw [one_div,inv_mul_eq_div]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h4).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ h2)) (by positivity))
    apply hu.trans
    calc
      _ ≤ 9/8*(x^(1-c)*((B:ℝ)+1)^2) := mul_le_mul_of_nonneg_left
        ((div_le_self (by positivity) h3).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h5 _) (by positivity))) (by norm_num)
      _ = _ := by ring
  refine ⟨1,zero_lt_one,Eventually.of_forall fun x => ?_⟩
  have h (a) (ha : a ∈ paperS x c (u x) (v x)) : v x ∣ a := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  dsimp only
  rw [filter_true_of_mem h,one_mul]

lemma weighted_result (hC : Ramified C) (hcC : 0 < C) (hK : Rmean K) (hk : 0 < K) :
    claim_34 := by
  intro c hc _ u v
  refine ⟨fun hs => ?_,bounded_case⟩
  have ht := regular_eventually hc hs
  constructor
  · refine ⟨1/(40000*C*K),2,by positivity,by norm_num,?_⟩
    exact ht.mono fun _ R => ⟨weight_lower R hC hcC hK hk,weight_upper R⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (slow_grows hs.1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => 0)
    tendsto_const_nhds (hl.const_div_atTop 2) ?_ ?_
  · filter_upwards [ht] with x R
    rw [weight_sum R]
    exact div_nonneg (sum_nonneg fun _ _ => phi_nn _) (Real.rpow_pos_of_pos R.xpos _).le
  filter_upwards [ht] with x R
  change _ ≤ 2/Real.log (u x)
  rw [div_le_iff₀ (Real.rpow_pos_of_pos R.xpos c)]
  exact (weight_upper R).trans_eq (by ring)

lemma obtain_mean : ∃ K : ℝ, 0 < K ∧ Rmean K := by
  obtain ⟨K,hK,h⟩ := sieve_weighted_coprime
  refine ⟨K,hK,fun H hH => ?_⟩
  have hh := h 1 ⌊H⌋₊.factorial H (by decide) (Nat.factorial_pos _) hH
  rw [filter_true_of_mem (fun n _ => Nat.coprime_one_right n)] at hh
  simp only [Nat.primeFactors_one,filter_empty,
    prod_empty,mul_one] at hh
  apply le_trans _ hh
  apply le_of_eq
  refine sum_congr rfl fun n hn => ?_
  rw [Nat.gcd_eq_left (Nat.dvd_factorial (mem_Icc.mp hn).1 (mem_Icc.mp hn).2)]
  rfl

lemma obtain_factor : ∃ C : ℝ, 0 < C ∧ Ramified C := by
  obtain ⟨C,hC,h⟩ := prod_inv_one_sub_inv_prime_le
  refine ⟨C,hC,fun n hn => ?_⟩
  have hh : n.factorial.primeFactors = (Iic ⌊(n:ℝ)⌋₊).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primeFactors,mem_filter,mem_Iic,Nat.floor_natCast]
    constructor
    · exact fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1,n.factorial_pos.ne'⟩
  rw [R_eq n.factorial_pos.ne',hh]
  exact h _ (by exact_mod_cast hn)

theorem prove_claim_34 : Audit.A2687.claim_34 := by
  obtain ⟨C,hC,h⟩ := obtain_factor
  obtain ⟨K,hK,h'⟩ := obtain_mean
  exact weighted_result h hC h' hK

end Sub.S8437
