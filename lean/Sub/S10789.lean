import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Audit.A6964

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10789

open Finset Real Audit.A6964

/- A sum of h geometric sequences with nonzero ratios cannot have h
   adjacent zeros unless it vanishes identically. Equal ratios are
   allowed. The starting point of a block may be negative. -/
lemma spread_zero {a : ℂ} (ha : a ≠ 0) (f : ℤ → ℂ) (z : ℤ) (hf : f z = 0)
    (step : ∀ n : ℤ, f (n+1) = a * f n) : ∀ n : ℤ, f n = 0 := by
  have ht (t : ℤ) : f (z+t) = 0 := by
    induction t using Int.induction_on with
    | zero => simpa using hf
    | succ i ih => rw [← add_assoc, step, ih, mul_zero]
    | pred i ih =>
      rw [← mul_right_inj' ha,← step,add_assoc,sub_add_cancel,ih,mul_zero]
  intro n
  simpa using ht (n-z)

lemma recurrence_zero {ι : Type} (s : Finset ι) (a : ι → ℂ)
    (ha : ∀ i, a i ≠ 0) (f : ι → ℤ → ℂ)
    (hstep : ∀ i n, f i (n+1) = a i * f i n)
    (z : ℤ) (hz : ∀ j : ℕ, j < s.card → ∑ i ∈ s, f i (z+j) = 0) :
    ∀ n : ℤ, ∑ i ∈ s, f i n = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert b s hb ih =>
    rw [card_insert_of_notMem hb] at hz
    let g := fun (i : ι) (n : ℤ) => (a i - a b)*f i n
    have hstep' (i : ι) (n : ℤ) : g i (n+1) = a i * g i n := by
      unfold g
      rw [hstep]
      ring
    have he (n : ℤ) : ∑ i ∈ s, g i n =
        (∑ i ∈ insert b s, f i (n+1)) - a b * ∑ i ∈ insert b s, f i n := by
      rw [sum_insert hb,sum_insert hb,hstep,mul_add,add_sub_add_comm,sub_self,zero_add,
        mul_sum,← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by unfold g; rw [hstep,sub_mul])
    have hg (j : ℕ) (hj : j < s.card) : ∑ i ∈ s, g i (z+j) = 0 := by
      rw [he,show z+j+1=z+↑(j+1:ℕ) by omega,hz _ (by omega),hz _ (by omega),mul_zero,sub_zero]
    have init : ∑ i ∈ insert b s, f i z = 0 := by simpa using hz 0 (by omega)
    apply spread_zero (ha b) (fun n => ∑ i ∈ insert b s, f i n) z init
    intro n
    exact sub_eq_zero.mp ((he n).symm.trans (ih g hstep' hg n))

noncomputable def unitRoot (p : ℕ) := Complex.exp (2*Real.pi*Complex.I/(p:ℂ))

lemma unitRoot_spec {p : ℕ} (hp : p ≠ 0) : IsPrimitiveRoot (unitRoot p) p :=
  Complex.isPrimitiveRoot_exp _ hp

lemma unitRoot_ne_zero (p : ℕ) : unitRoot p ≠ 0 := Complex.exp_ne_zero _

lemma unitRoot_gap (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (z : ℤ) :
    ∃ j : ℕ, j < 2^s.card ∧ ∀ p ∈ s, ¬(p:ℤ) ∣ z+j := by
  classical
  let a (t : Finset ℕ) := ∏ p ∈ t, unitRoot p
  let f (t : Finset ℕ) (n : ℤ) := ∏ p ∈ t, -(unitRoot p^n)
  have ha (t : Finset ℕ) : a t ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p _ => unitRoot_ne_zero p)
  have hstep (t : Finset ℕ) (n : ℤ) : f t (n+1) = a t * f t n := by
    unfold f a
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    rw [zpow_add_one₀ (unitRoot_ne_zero p),mul_neg,mul_comm]
  have hex (n : ℤ) :
      (∑ t ∈ s.powerset, f t n) = ∏ p ∈ s, (1-unitRoot p^n) := by
    simp only [sub_eq_add_neg,prod_one_add,f]
  by_contra! h
  have hz (j : ℕ) (hj : j < s.powerset.card) : ∑ t ∈ s.powerset, f t (z+j) = 0 := by
    rw [card_powerset] at hj
    obtain ⟨p,hp,hpd⟩ := h j hj
    rw [hex]
    exact prod_eq_zero hp (sub_eq_zero.mpr ((unitRoot_spec (hs p hp).ne_zero
      |>.zpow_eq_one_iff_dvd _).mpr hpd).symm)
  have hone := recurrence_zero s.powerset a ha f hstep z hz 1
  rw [hex] at hone
  apply (prod_ne_zero_iff.mpr ?_) hone
  intro p hp
  rw [zpow_one]
  exact sub_ne_zero.mpr ((unitRoot_spec (hs p hp).ne_zero).ne_one (hs p hp).one_lt).symm

lemma listed_iff {l s : ℕ} : l ∈ primesBelow s ↔ l < s ∧ Nat.Prime l := by
  simp only [primesBelow, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Nat.prime_def_lt]
  constructor
  · rintro ⟨hlt, hl, hall⟩
    refine ⟨hlt, hl, fun d hd hdv => ?_⟩
    have hd0 := Nat.pos_of_dvd_of_pos hdv (show 0 < l by omega)
    by_contra hn
    have hd2 : 2 ≤ d := by omega
    have := hall d hd
    simp [hd2, Nat.mod_eq_zero_of_dvd hdv] at this
  · rintro ⟨hlt, hl, hall⟩
    refine ⟨hlt, hl, fun d hd => ?_⟩
    split
    · have hn : l % d ≠ 0 := fun h => by
        have := hall d hd (Nat.dvd_of_mod_eq_zero h)
        omega
      simp [hn]
    · rfl

lemma listed_nodup (s : ℕ) : (primesBelow s).Nodup :=
  List.nodup_range.filter _

lemma omega_card {m : ℕ} (hm : 0 < m) :
    omegaCount m = m.primeFactors.card := by
  let l := (primesBelow (m+1)).filter (fun p => m % p == 0)
  have hd : l.Nodup := (listed_nodup _).filter _
  have he : l.toFinset = m.primeFactors := by
    ext p
    rw [List.mem_toFinset,List.mem_filter,listed_iff,beq_iff_eq,
      Nat.mem_primeFactors,Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => ⟨h.1.2,h.2,hm.ne'⟩, fun h =>
      ⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero h.2.1)),h.1⟩,h.2.1⟩⟩
  exact (List.toFinset_card_of_nodup hd).symm.trans (congrArg Finset.card he)

lemma omega_positive {m : ℕ} (hm : 1 < m) : 0 < omegaCount m := by
  rw [omega_card (by omega),card_pos]
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩⟩

theorem exponential_gap {m : ℕ} (hm : 0 < m) :
    jacobsthalBound m (2^omegaCount m) := by
  rw [omega_card hm]
  intro z
  obtain ⟨j,hj,h⟩ := unitRoot_gap m.primeFactors (fun _ hp => (Nat.mem_primeFactors.mp hp).1) z
  refine ⟨j,hj,?_⟩
  change Nat.Coprime (z+j).natAbs m
  by_contra hc
  obtain ⟨p,hp,hd,hm'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact h p (Nat.mem_primeFactors.mpr ⟨hp,hm',hm.ne'⟩) (Int.natCast_dvd.mpr hd)

theorem kanold {m : ℕ} (hm : 0 < m) :
    ∃ g : ℕ, jacobsthalValue m g ∧ g ≤ 2^omegaCount m := by
  classical
  have hf : ∃ g, jacobsthalBound m g := ⟨_,exponential_gap hm⟩
  exact ⟨Nat.find hf,⟨Nat.find_spec hf,fun _ => Nat.find_min hf⟩,
    Nat.find_min' hf (exponential_gap hm)⟩

/- Linear sieve functions. Only the shape matters; their common
   normalizing constant will be chosen between the two functions. -/
open MeasureTheory
open scoped Interval

noncomputable def anti (g : ℝ → ℝ) (s : ℝ) := ∫ t in (1:ℝ)..s, g t

lemma anti_deriv {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    HasDerivAt (anti g) (g s) s :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

lemma anti_cont {g : ℝ → ℝ} (hg : Continuous g) : Continuous (anti g) :=
  continuous_iff_continuousAt.mpr (fun s => (anti_deriv hg s).continuousAt)

lemma anti_sub {g : ℝ → ℝ} (hg : Continuous g) (s t : ℝ) :
    anti g t - anti g s = ∫ u in s..t, g u := by
  have he := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ:=volume) 1 s)
    (hg.intervalIntegrable _ t)
  unfold anti
  linarith

noncomputable def sieveStart (b : Bool) : ℝ := if b then 1 else 0

noncomputable def sieveN : ℕ → Bool → ℝ → ℝ
  | 0, b, x => sieveStart b / max 1 x
  | n+1, b, x => (sieveStart b + anti (sieveN n (!b)) (max 1 (x-1))) / max 1 x

lemma sieveN_cont (n : ℕ) (b : Bool) : Continuous (sieveN n b) := by
  have hd : Continuous (fun x : ℝ => max 1 x) := continuous_const.max continuous_id
  have hn : ∀ x : ℝ, max 1 x ≠ 0 := fun x => (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hm : Continuous (fun x : ℝ => max 1 (x-1)) :=
    continuous_const.max (continuous_id.sub continuous_const)
  induction n generalizing b with
  | zero =>
    change Continuous (fun x => sieveN 0 b x)
    simp only [sieveN]
    exact continuous_const.div hd hn
  | succ n ih =>
    change Continuous (fun x => sieveN (n+1) b x)
    simp only [sieveN]
    exact (continuous_const.add ((anti_cont (ih (!b))).comp hm)).div hd hn

lemma anti_eq_to {g h : ℝ → ℝ} {x : ℝ} (hx : 1 ≤ x)
    (he : ∀ t ≤ x, g t = h t) : anti g x = anti h x := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hx]
  exact fun t ht => he t ht.2

lemma sieveN_agree (n : ℕ) (b : Bool) {x : ℝ} (hx : x ≤ n+2) :
    sieveN (n+1) b x = sieveN n b x := by
  induction n generalizing b x with
  | zero =>
    have hm : max 1 (x-1) = 1 := max_eq_left (by push_cast at hx;linarith)
    rw [sieveN,sieveN,hm]
    simp [anti]
  | succ n ih =>
    rw [sieveN,sieveN]
    congr 2
    apply anti_eq_to (le_max_left _ _)
    intro t ht
    exact ih _ (ht.trans (max_le (by linarith : (1:ℝ) ≤ n+2) (by push_cast at hx;linarith)))

noncomputable def sieveFn (b : Bool) (x : ℝ) := sieveN ⌈x⌉₊ b x

lemma sieveFn_eq {n : ℕ} {x : ℝ} (hx : x ≤ n) (b : Bool) :
    sieveFn b x = sieveN n b x := by
  have hn : ⌈x⌉₊ ≤ n := Nat.ceil_le.mpr hx
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [sieveN_agree n b (by linarith [Nat.ceil_le.mp hn])]
    exact ih (Nat.ceil_le.mp hn)

lemma sieveFn_cont (b : Bool) : Continuous (sieveFn b) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let n := ⌈x+1⌉₊
  have hn : x < n := by unfold n; linarith [Nat.le_ceil (x+1)]
  exact (sieveN_cont n b).continuousAt.congr_of_eventuallyEq
    ((eventually_le_nhds hn).mono (fun _ ht => sieveFn_eq ht b))

lemma sieveFn_formula (b : Bool) {x : ℝ} (hx : 1 ≤ x) :
    x*sieveFn b x = sieveStart b + anti (sieveFn (!b)) (max 1 (x-1)) := by
  let n := ⌈x⌉₊
  have hn : x ≤ n := Nat.le_ceil x
  have hn' : x ≤ (↑(n+1:ℕ):ℝ) := by push_cast; linarith
  rw [sieveFn_eq hn' b,sieveN,max_eq_right hx,mul_div_cancel₀ _ (by linarith : x ≠ 0)]
  congr 1
  symm
  exact anti_eq_to (le_max_left _ _) fun t ht =>
    sieveFn_eq (ht.trans (max_le (by linarith) (by linarith))) _

noncomputable def lowerF : ℝ → ℝ := sieveFn false
noncomputable def upperF : ℝ → ℝ := sieveFn true

lemma lower_cont : Continuous lowerF := sieveFn_cont false
lemma upper_cont : Continuous upperF := sieveFn_cont true

lemma lower_first {x : ℝ} (hx : x ≤ 2) : lowerF x = 0 := by
  rw [lowerF,sieveFn_eq (n:=2) (by norm_num; exact hx)]
  have hm : max 1 (x-1) = 1 := max_eq_left (by linarith)
  norm_num [sieveN,sieveStart,hm,anti]

lemma upper_first {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) : x*upperF x = 1 := by
  rw [upperF,sieveFn_formula true hx,max_eq_left (by linarith : x-1 ≤ 1)]
  simp [sieveStart,anti]

lemma lower_formula {x : ℝ} (hx : 2 ≤ x) : x*lowerF x = anti upperF (x-1) := by
  rw [lowerF,sieveFn_formula false (by linarith),max_eq_right (by linarith : 1 ≤ x-1)]
  simp [sieveStart,upperF]

lemma upper_formula {x : ℝ} (hx : 2 ≤ x) : x*upperF x = 1 + anti lowerF (x-1) := by
  rw [upperF,sieveFn_formula true (by linarith),max_eq_right (by linarith : 1 ≤ x-1)]
  rfl

/- Positivity of the difference follows from the averaging identity
   (x−1)D(x) = ∫_{x−1}^x D(t)dt, where D(x)=x(F(x)−f(x)). -/
noncomputable def spread (x : ℝ) := x*upperF x - x*lowerF x

lemma spread_cont : Continuous spread :=
  (continuous_id.mul upper_cont).sub (continuous_id.mul lower_cont)

lemma spread_first {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) : spread x = 1 := by
  rw [spread,upper_first hx hx',lower_first hx',mul_zero,sub_zero]

lemma delayed_deriv {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun u => anti g (u-1)) (g (x-1)) x := by
  simpa only [Function.comp_def,id_eq,mul_one] using
    (anti_deriv hg (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)

lemma spread_deriv {x : ℝ} (hx : 2 < x) :
    HasDerivAt spread (lowerF (x-1)-upperF (x-1)) x := by
  have hp := ((delayed_deriv lower_cont x).const_add 1).sub (delayed_deriv upper_cont x)
  exact hp.congr_of_eventuallyEq ((eventually_ge_nhds hx).mono (fun t ht => by
    rw [spread,upper_formula ht,lower_formula ht];rfl))

lemma spread_avg {x : ℝ} (hx : 2 ≤ x) :
    (x-1)*spread x = ∫ t in (x-1)..x, spread t := by
  have hd (s : ℝ) (hs : s ∈ Set.Ioo 2 x) :
      HasDerivAt (fun t => (t-1)*spread t) (spread s - spread (s-1)) s := by
    have h := ((hasDerivAt_id' s).sub_const 1).mul (spread_deriv hs.1)
    apply h.congr_deriv
    simp only [spread]
    ring
  have hcont : Continuous (fun t : ℝ => (t-1)*spread t) :=
    (continuous_id.sub continuous_const).mul spread_cont
  have hshift : Continuous (fun t : ℝ => spread (t-1)) :=
    spread_cont.comp (continuous_id.sub continuous_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont.continuousOn hd
    ((spread_cont.sub hshift).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (spread_cont.intervalIntegrable _ _)
    (hshift.intervalIntegrable _ _),intervalIntegral.integral_comp_sub_right,
    show (2:ℝ)-1=1 by norm_num,spread_first (by norm_num) le_rfl] at hi
  have h₁ : ∫ t in (1:ℝ)..2, spread t = 1 := by
    have he : Set.EqOn spread (fun _ => (1:ℝ)) (Set.uIcc 1 2) := by
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
      exact fun _ ht => spread_first ht.1 ht.2
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const]
    norm_num
  rw [← anti_sub spread_cont,← anti_sub spread_cont] at hi
  rw [← anti_sub spread_cont] at h₁ ⊢
  linarith

lemma spread_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ spread x := by
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hx)
    spread_cont.continuousOn
  have hy₁ := hy.1
  have hy₂ := hy.2
  apply le_trans _ (hmin (show x ∈ Set.Icc 1 x from ⟨hx,le_rfl⟩))
  rcases le_or_gt y 2 with h|h
  · rw [spread_first hy₁ h];norm_num
  have hm : ∫ _t in y-1..y, spread y ≤ ∫ t in y-1..y, spread t := by
    exact intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const)
      (spread_cont.intervalIntegrable _ _) (fun t ht =>
        hmin (show t ∈ Set.Icc 1 x from ⟨by linarith [ht.1],ht.2.trans hy₂⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul,← spread_avg h.le] at hm
  by_contra! hneg
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h) hneg]

lemma lower_le_upper {x : ℝ} (hx : 1 ≤ x) : lowerF x ≤ upperF x := by
  have h := spread_nonneg hx
  rw [spread] at h
  exact (mul_le_mul_iff_right₀ (by linarith : 0 < x)).mp (sub_nonneg.mp h)

lemma sieve_secants {a b L U : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc (a-1) (b-1), L ≤ upperF t ∧ lowerF t ≤ U) :
    (b-a)*L ≤ b*lowerF b - a*lowerF a ∧
    b*upperF b - a*upperF a ≤ (b-a)*U := by
  have hx : a-1 ≤ b-1 := by linarith
  rw [lower_formula ha,lower_formula (ha.trans hab),upper_formula ha,upper_formula (ha.trans hab),
    add_sub_add_left_eq_sub,anti_sub lower_cont,anti_sub upper_cont]
  have h₁ := intervalIntegral.integral_mono_on hx (intervalIntegrable_const (c:=L))
    (upper_cont.intervalIntegrable (μ:=volume) _ _) (fun t ht => (h t ht).1)
  have h₂ := intervalIntegral.integral_mono_on hx (lower_cont.intervalIntegrable (μ:=volume) _ _)
    (intervalIntegrable_const (c:=U)) (fun t ht => (h t ht).2)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_sub_cancel_right] at h₁ h₂
  exact ⟨h₁,h₂⟩

def nested (a b : ℝ) : Prop := lowerF a ≤ lowerF b ∧ upperF b ≤ upperF a

lemma nested_self (a : ℝ) : nested a a := ⟨le_rfl,le_rfl⟩

lemma nested_trans {a b c : ℝ} (h : nested a b) (h' : nested b c) : nested a c :=
  ⟨h.1.trans h'.1,h'.2.trans h.2⟩

lemma nested_of_secants {a b L U : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hL : lowerF a ≤ L) (hU : U ≤ upperF a)
    (h : ∀ t ∈ Set.Icc (a-1) (b-1), L ≤ upperF t ∧ lowerF t ≤ U) : nested a b := by
  obtain ⟨h₁,h₂⟩ := sieve_secants ha hab h
  have hb : 0 < b := by linarith
  constructor
  · apply (mul_le_mul_iff_right₀ hb).mp
    linarith only [mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hab),h₁]
  · apply (mul_le_mul_iff_right₀ hb).mp
    linarith only [mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hab),h₂]

lemma nested_next {u : ℝ} (hu : 2 ≤ u)
    (h : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ u → nested a b) :
    ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ u+1 → nested a b := by
  have he {x y : ℝ} (h₁ : u ≤ x) (h₂ : y ≤ u+1) (t : ℝ) (ht : t ∈ Set.Icc (x-1) (y-1)) :
      upperF u ≤ upperF t ∧ lowerF t ≤ lowerF u := by
    have hm := h t u (by linarith [ht.1]) (by linarith [ht.2]) le_rfl
    exact ⟨hm.2,hm.1⟩
  have hcross {x : ℝ} (hx : u ≤ x) (hx' : x ≤ u+1) : nested u x := by
    have hc := lower_le_upper (show 1 ≤ u by linarith)
    exact nested_of_secants hu hx hc hc (he le_rfl hx')
  intro a b ha hab hb
  rcases le_total b u with h₁|h₁
  · exact h a b ha hab h₁
  rcases le_total a u with h₂|h₂
  · exact nested_trans (h a u ha h₂ le_rfl) (hcross h₁ hb)
  have hx := hcross h₂ (hab.trans hb)
  have hc := lower_le_upper ha
  exact nested_of_secants (hu.trans h₂) hab (hc.trans hx.2) (hx.1.trans hc) (he h₂ hb)

lemma sieve_nested {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : nested a b := by
  have aux (n : ℕ) : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ n+2 → nested x y := by
    induction n with
    | zero =>
      intro x y hx hxy hy
      push_cast at hy
      rw [zero_add] at hy
      have h₁ := upper_first hx (hxy.trans hy)
      have h₂ := upper_first (hx.trans hxy) hy
      have hp : 0 < upperF y := pos_of_mul_pos_right (by linarith : 0 < y*upperF y)
        (by linarith)
      unfold nested
      rw [lower_first (hxy.trans hy),lower_first hy]
      refine ⟨le_rfl,(mul_le_mul_iff_right₀ (by linarith : 0 < x)).mp ?_⟩
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hxy hp.le]
    | succ n ih =>
      intro x y hx hxy hy
      exact nested_next (by linarith : (2:ℝ) ≤ n+2) ih x y hx hxy (by push_cast at hy; linarith)
  exact aux ⌈b⌉₊ a b ha hab (by linarith [Nat.le_ceil b])

lemma lower_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    lowerF a ≤ lowerF b := (sieve_nested ha hab).1

lemma upper_anti {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    upperF b ≤ upperF a := (sieve_nested ha hab).2

lemma lower_start {s : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) :
    (s-2)/6 ≤ lowerF s := by
  have he := (sieve_secants le_rfl hs (L:=upperF 2) (U:=lowerF 2) (by
    intro t ht
    have hm := sieve_nested (by linarith [ht.1] : 1 ≤ t) (by linarith [ht.2] : t ≤ 2)
    exact ⟨hm.2,hm.1⟩)).1
  rw [lower_first le_rfl] at he
  have hh := upper_first (by norm_num) (le_rfl : (2:ℝ) ≤ 2)
  have hpos := lower_mono (by norm_num) hs
  rw [lower_first le_rfl] at hpos
  nlinarith [mul_le_mul_of_nonneg_right hs' hpos]

/- One normalization works for every sieve level. The lower and upper
   updates are secant inequalities, including the initial flat part. -/
lemma sieve_normalization :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ s : ℝ, 1 ≤ s → lowerF s ≤ C ∧ C ≤ upperF s := by
  let T := lowerF '' (Set.Ici 1)
  have ht : T.Nonempty := ⟨lowerF 1,1,Set.self_mem_Ici,rfl⟩
  have hu (s : ℝ) (hs : 1 ≤ s) : ∀ a ∈ T, a ≤ upperF s := by
    rintro _ ⟨x,hx,rfl⟩
    rcases le_total x s with h|h
    · exact (lower_mono hx h).trans (lower_le_upper hs)
    · exact (lower_le_upper hx).trans (upper_anti hs h)
  have hb : BddAbove T := ⟨upperF 1,hu 1 le_rfl⟩
  have hmid (s : ℝ) (hs : 1 ≤ s) : lowerF s ≤ sSup T ∧ sSup T ≤ upperF s :=
    ⟨le_csSup hb ⟨s,hs,rfl⟩,csSup_le ht (hu s hs)⟩
  refine ⟨sSup T,?_,?_,hmid⟩
  · linarith [(hmid 3 (by norm_num)).1,lower_start (by norm_num) (le_rfl : (3:ℝ) ≤ 3)]
  · linarith [(hmid 1 le_rfl).2,upper_first le_rfl (by norm_num : (1:ℝ) ≤ 2)]

lemma upper_formula_all {x : ℝ} (hx : 1 ≤ x) :
    x * upperF x = 1 + anti lowerF (x-1) := by
  rcases le_total 2 x with h | h
  · exact upper_formula h
  have he : Set.EqOn lowerF (fun _ => (0:ℝ)) (Set.uIcc 1 (x-1)) := by
    intro t ht
    exact lower_first (ht.2.trans (max_le (by norm_num) (by linarith)))
  rw [upper_first hx h,anti,intervalIntegral.integral_congr he]
  simp

lemma lower_mono_all {x y : ℝ} (h : x ≤ y) : lowerF x ≤ lowerF y := by
  rcases le_total 1 x with hx | hx
  · exact lower_mono hx h
  rw [lower_first (by linarith : x ≤ 2)]
  rcases le_total 1 y with hy | hy
  · simpa [lower_first (by norm_num : (1:ℝ) ≤ 2)] using lower_mono le_rfl hy
  · rw [lower_first (by linarith : y ≤ 2)]

lemma upper_secant {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b*upperF b - a*upperF a ≤ (b-a)*lowerF (b-1) := by
  rw [upper_formula_all ha,upper_formula_all (ha.trans hab),add_sub_add_left_eq_sub,anti_sub lower_cont]
  have h := intervalIntegral.integral_mono_on (show a-1 ≤ b-1 by linarith)
    (lower_cont.intervalIntegrable (μ:=volume) _ _) (intervalIntegrable_const (c:=lowerF (b-1)))
    (fun _ ht => lower_mono_all ht.2)
  rwa [intervalIntegral.integral_const,smul_eq_mul,sub_sub_sub_cancel_right] at h

lemma upper_step {s r g : ℝ} (hg : 0 ≤ g) (hg' : g < 1)
    (hr : 1 ≤ r) (h : r ≤ s*(1-g)) :
    upperF s - g*lowerF (s-1) ≤ (1-g)*upperF r := by
  have hs : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*(1-g)) (by linarith)
  have hu := upper_anti hr h
  have hc := upper_secant (hr.trans h) (show s*(1-g) ≤ s by nlinarith)
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [hc,mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ s*(1-g))]

lemma lower_step {s r g : ℝ} (hg : 0 ≤ g) (hg' : g < 1)
    (hr : 2 ≤ r) (h : r ≤ s*(1-g)) :
    (1-g)*lowerF r ≤ lowerF s - g*upperF (s-1) := by
  have hs : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*(1-g)) (by linarith)
  have hl := lower_mono_all h
  have hc := (sieve_secants (hr.trans h) (show s*(1-g) ≤ s by nlinarith)
    (L:=upperF (s-1)) (U:=lowerF (s-1)) (by
      intro t ht
      exact ⟨upper_anti (by linarith [ht.1]) ht.2,lower_mono_all ht.2⟩)).1
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [hc,mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s*(1-g))]

/- The two functions below bound absolute counting errors, independently
   of the upper and lower main terms. A lower-to-upper update uses the
   quadratic branch down to s=2. The other update starts only at s>3. -/
noncomputable def lErr (s : ℝ) : ℝ :=
  if s ≤ 4 then (6-s)^2/10 else (2/5)*exp (4-s)

noncomputable def uErr (s : ℝ) : ℝ := exp (min (1/100) (3-s))

lemma exp_brackets :
    606/1000 ≤ exp (-(1/2)) ∧ 367/1000 ≤ exp (-1) ∧
    223/1000 ≤ exp (-(3/2)) ∧ 135/1000 ≤ exp (-2) := by
  have h₁ : (6065/10000:ℝ)^2 ≤ exp (-1) := by
    rw [Real.exp_neg,← one_div,le_div_iff₀ (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have he : exp (-(1/2)) ^ 2 = exp (-1) := by
    rw [sq,← Real.exp_add]
    norm_num
  have h : 6065/10000 ≤ exp (-(1/2)) := by nlinarith [Real.exp_pos (-(1/2))]
  have h₃ : exp (-(3/2)) = exp (-(1/2)) * exp (-1) := by
    rw [← Real.exp_add];norm_num
  have h₄ : exp (-2) = exp (-1)^2 := by rw [sq,← Real.exp_add];norm_num
  rw [h₃,h₄]
  refine ⟨by linarith,by linarith,?_,?_⟩
  · linarith only [mul_le_mul h h₁ (by positivity) (Real.exp_pos _).le]
  · linarith only [pow_le_pow_left₀ (by positivity) h₁ 2]

lemma exp_tangent {s a b : ℝ} (h : b ≤ exp a) (hs : 0 ≤ s)
    (hd : 0 ≤ 3-s-a+1) : s*(b*(3-s-a+1)) ≤ s*exp (3-s) := by
  apply mul_le_mul_of_nonneg_left _ hs
  apply le_trans (mul_le_mul_of_nonneg_right h hd)
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (3-s-a)) (Real.exp_pos a).le
  rwa [← Real.exp_add,add_sub_cancel] at ht

lemma exp_quadratic {s : ℝ} (h₁ : 3 ≤ s) (h₂ : s ≤ 5) :
    (31/200)*(7-s)^2 ≤ s * exp (3-s) := by
  obtain ⟨h,u,v,w⟩ := exp_brackets
  rcases le_total s (37/10) with h₃|h₃
  · apply le_trans _ (exp_tangent h (by linarith : 0 ≤ s) (by linarith))
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₃)]
  rcases le_total s (422/100) with h₄|h₄
  · apply le_trans _ (exp_tangent u (by linarith : 0 ≤ s) (by linarith))
    nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)]
  rcases le_total s (475/100) with h₅|h₅
  · apply le_trans _ (exp_tangent v (by linarith : 0 ≤ s) (by linarith))
    nlinarith [mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr h₅)]
  · apply le_trans _ (exp_tangent w (by linarith : 0 ≤ s) (by linarith))
    nlinarith [mul_nonneg (sub_nonneg.mpr h₅) (sub_nonneg.mpr h₂)]

lemma uErr_budget {s : ℝ} (hs : 3 ≤ s) :
    (31/20)*lErr (s-1) ≤ s*exp (3-s) := by
  rw [lErr]
  split
  · rename_i h
    linarith only [exp_quadratic hs (by linarith)]
  · rename_i h
    have he : (31/20)*(2/5)*exp 2 ≤ s := by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
    have ht := mul_le_mul_of_nonneg_right he (Real.exp_pos (3-s)).le
    rw [mul_assoc _ (exp 2),← Real.exp_add,show 2+(3-s)=4-(s-1) by ring] at ht
    linarith only [ht]

lemma uErr_anti {r s : ℝ} (h : r ≤ s) : uErr s ≤ uErr r := by
  rw [uErr,uErr,Real.exp_le_exp]
  exact min_le_min le_rfl (by linarith)

lemma uErr_pos (s : ℝ) : 0 < uErr s := Real.exp_pos _

lemma lErr_pos (s : ℝ) : 0 < lErr s := by
  rw [lErr]
  split
  · rename_i h
    have hh : 0 < 6-s := by linarith
    positivity
  · positivity

lemma uErr_max (s : ℝ) : (31/20)*uErr s ≤ 8/5 := by
  have h : uErr s ≤ exp (1/100) := Real.exp_le_exp.mpr (min_le_left _ _)
  linarith [h.trans (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))]

lemma uErr_recur {r s h : ℝ} (hs : 3 ≤ s) (hh : 0 ≤ h) (hh' : h ≤ 1/300)
    (hr : r ≤ s*(1-h)) :
    uErr s + ((31/20)*h)*lErr (s-1) ≤ uErr r := by
  have hb : 3-s*(1-h) ≤ 1/100 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ 1-h)]
  apply le_trans _ (uErr_anti hr)
  rw [uErr,uErr,min_eq_right (by linarith : 3-s ≤ 1/100),min_eq_right hb]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*h)) (Real.exp_pos (3-s)).le
  rw [← Real.exp_add,show 3-s+s*h = 3-s*(1-h) by ring] at he
  linarith only [he,mul_le_mul_of_nonneg_left (uErr_budget hs) hh]

lemma lErr_tail {r s : ℝ} (hs : 4 < s) :
    lErr s + (s-r)*lErr s ≤ lErr r := by
  have he (u : ℝ) :
      (2/5)*exp (4-s) + (s-u)*((2/5)*exp (4-s)) ≤ (2/5)*exp (4-u) := by
    have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s-u)) (Real.exp_pos (4-s)).le
    rw [← Real.exp_add,show 4-s+(s-u)=4-u by ring] at h'
    linarith
  rw [lErr,ite_eq_right (not_le.mpr hs),lErr]
  split
  · rename_i hr
    have hx : exp (4-s) ≤ 1 := (Real.exp_le_one_iff.mpr (by linarith))
    have h' := he 4
    rw [sub_self,Real.exp_zero] at h'
    nlinarith [sq_nonneg (4-r),mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr)]
  · exact he r

lemma lErr_recur {r s h : ℝ} (hr : 2 ≤ r) (hh : 0 ≤ h) (hh' : h ≤ 1/300)
    (hstep : r ≤ s*(1-h)) :
    lErr s + ((31/20)*h)*uErr (s-1) ≤ lErr r := by
  have hs : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*(1-h)) (by linarith)
  have hle : r ≤ s := by nlinarith
  rcases le_or_gt s 4 with h4|h4
  · rw [lErr,ite_eq_left h4,lErr,ite_eq_left (hle.trans h4)]
    have h₁ : 8 ≤ s*(6-s) := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_right (show s*h ≤ s-r by linarith) (by linarith : 0 ≤ 6-s)
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hh,sq_nonneg (s-r),
      mul_le_mul_of_nonneg_right (uErr_max (s-1)) hh]
  · apply le_trans _ (lErr_tail (r:=r) h4)
    rw [lErr,ite_eq_right (not_le.mpr h4),uErr,min_eq_right (by linarith : 3-(s-1) ≤ 1/100),
      show 3-(s-1)=4-s by ring]
    have h₁ : (31/20)*h ≤ (s-r)*(2/5) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (4-s)).le]

lemma lErr_anti {r s : ℝ} (hr : 2 ≤ r) (h : r ≤ s) : lErr s ≤ lErr r := by
  simpa using lErr_recur hr (le_refl (0:ℝ)) (by norm_num) (by simpa using h : r ≤ s*(1-0))

lemma error_floor {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    1/10 ≤ exp (s*t)*lErr s ∧ 1/10 ≤ exp (s*t)*uErr s := by
  have hst : s ≤ s*t := by nlinarith
  constructor
  · rw [lErr]
    split
    · rename_i h
      have h₁ : 1 ≤ exp (s*t) := Real.one_le_exp_iff.mpr (by linarith)
      have h₂ : (1:ℝ)/10 ≤ (6-s)^2/10 := by nlinarith
      simpa using mul_le_mul h₁ h₂ (by norm_num) (Real.exp_pos _).le
    · rw [mul_left_comm,← Real.exp_add]
      have h₁ : 1 ≤ exp (s*t+(4-s)) := Real.one_le_exp_iff.mpr (by linarith)
      linarith
  · rw [uErr,← Real.exp_add]
    have he : 1 ≤ exp (s*t+min (1/100) (3-s)) := by
      rw [Real.one_le_exp_iff]
      rcases le_total (1/100) (3-s) with h|h
      · rw [min_eq_left h];linarith
      · rw [min_eq_right h];linarith
    linarith

/- Counting on an interval (a,b] with real endpoints. Restricting to
   multiples of one new prime scales both endpoints exactly. -/
def allPrime (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

noncomputable def survivors (s : Finset ℕ) (a b : ℝ) :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => ∀ p ∈ s, ¬p ∣ n)

noncomputable def sift (s : Finset ℕ) (a b : ℝ) : ℝ := (survivors s a b).card

noncomputable def density (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - 1/(p:ℝ))

lemma survivor_iff {s : Finset ℕ} {n : ℕ} {a b : ℝ} :
    n ∈ survivors s a b ↔ (⌊a⌋₊ < n ∧ n ≤ ⌊b⌋₊) ∧ ∀ p ∈ s, ¬p ∣ n := by
  rw [survivors,mem_filter,mem_Ioc]

lemma survivor_dilate {s : Finset ℕ} {q : ℕ} (hs : allPrime s) (hq : Nat.Prime q)
    (hn : q ∉ s) (a b : ℝ) (d : ℕ) :
    d ∈ survivors s (a/q) (b/q) ↔ d*q ∈ survivors s a b := by
  rw [survivor_iff,survivor_iff,Nat.floor_div_natCast,Nat.floor_div_natCast,
    Nat.div_lt_iff_lt_mul hq.pos,Nat.le_div_iff_mul_le hq.pos]
  apply and_congr_right
  intro _
  constructor
  · intro h p hp hdiv
    rcases (hs p hp).dvd_mul.mp hdiv with h' | h'
    · exact h p hp h'
    · exact hn ((Nat.prime_dvd_prime_iff_eq (hs p hp) hq).mp h' ▸ hp)
  · intro h p hp hdiv
    exact h p hp (dvd_mul_of_dvd_left hdiv _)

lemma sift_insert {s : Finset ℕ} {q : ℕ} (hs : allPrime s) (hq : Nat.Prime q)
    (hn : q ∉ s) (a b : ℝ) :
    sift (insert q s) a b = sift s a b - sift s (a/q) (b/q) := by
  have h₁ : (survivors s (a/q) (b/q)).card =
      ((survivors s a b).filter (q ∣ ·)).card := by
    apply card_bij (fun d _ => d*q)
    · intro d hd
      exact mem_filter.mpr ⟨(survivor_dilate hs hq hn a b d).mp hd,dvd_mul_left _ _⟩
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_right hq.pos h
    · intro n hn'
      obtain ⟨h,⟨d,hd⟩⟩ := mem_filter.mp hn'
      rw [Nat.mul_comm] at hd
      exact ⟨d,(survivor_dilate hs hq hn a b d).mpr (hd ▸ h),hd.symm⟩
  have h₂ : (survivors s a b).filter (fun n => ¬ q ∣ n) = survivors (insert q s) a b := by
    ext n
    simp only [mem_filter,survivor_iff,forall_mem_insert]
    tauto
  have h := card_filter_add_card_filter_not (s:=survivors s a b) (q ∣ ·)
  rw [← h₁,h₂] at h
  unfold sift
  rw [← h,Nat.cast_add]
  ring

lemma sift_nonneg (s : Finset ℕ) (a b : ℝ) : 0 ≤ sift s a b := Nat.cast_nonneg _

lemma density_insert {s : Finset ℕ} {q : ℕ} (hn : q ∉ s) :
    density (insert q s) = (1-1/(q:ℝ))*density s := prod_insert hn

lemma density_half {s : Finset ℕ} (hs : allPrime s) :
    (1/2:ℝ)^s.card ≤ density s := by
  rw [← prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
  intro p hp
  have hm : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
  linarith [one_div_le_one_div_of_le (by norm_num) hm]

lemma density_pos {s : Finset ℕ} (hs : allPrime s) : 0 < density s :=
  lt_of_lt_of_le (by positivity) (density_half hs)

lemma crude_sift {s : Finset ℕ} (hs : allPrime s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |sift s a b - (b-a)*density s| ≤ 2^s.card := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have h : sift ∅ a b = (⌊b⌋₊:ℝ)-⌊a⌋₊ := by
      simp [sift,survivors,Nat.cast_sub (Nat.floor_mono hab)]
    rw [h,density,prod_empty,card_empty,pow_zero,abs_le]
    constructor <;> linarith [Nat.floor_le ha,Nat.floor_le (ha.trans hab),
      Nat.lt_floor_add_one a,Nat.lt_floor_add_one b]
  | @insert q s hn ih =>
    have hq := hs q (mem_insert_self _ _)
    have hs' : allPrime s := fun p hp => hs p (mem_insert_of_mem hp)
    have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
    rw [sift_insert hs' hq hn,density_insert hn,card_insert_of_notMem hn,pow_succ]
    have h₁ := abs_le.mp (ih hs' ha hab)
    have h₂ := abs_le.mp (ih hs' (div_nonneg ha hq'.le) (div_le_div_of_nonneg_right hab hq'.le))
    simp only [div_eq_mul_inv] at h₂ ⊢
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

/- A stage accounts for the next reference prime p with cost t.
   The actual deleted prime q may be larger. Here h=1/p and g=1/q. -/
lemma upper_update {Q D M E g h t s r : ℝ}
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hg : 0 ≤ g) (hgh : g ≤ h) (hh : h ≤ 1/300)
    (ht : exp (-t) ≤ (31/20)*h) (hr : 1 ≤ r) (hs : r ≤ s*(1-h))
    (h₁ : Q ≤ M*upperF s + E*uErr s) (hd : 0 ≤ D)
    (h₂ : 3 < s → M*g*lowerF (s-1) ≤ D + E*exp (-t)*lErr (s-1)) :
    Q-D ≤ M*(1-g)*upperF r + E*uErr r := by
  have hs0 : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*(1-h)) (by linarith)
  have hrs : r ≤ s := by nlinarith [hg.trans hgh]
  have hx := mul_le_mul_of_nonneg_left
    (upper_step (s:=s) hg (by linarith) hr (hs.trans (by nlinarith))) hM
  rcases le_or_gt s 3 with h₃ | h₃
  · rw [lower_first (by linarith : s-1 ≤ 2)] at hx
    linarith only [h₁,hd,hx,mul_le_mul_of_nonneg_left (uErr_anti hrs) hE]
  · have hm := uErr_recur h₃.le (hg.trans hgh) hh hs
    have h₄ := mul_le_mul_of_nonneg_right ht (lErr_pos (s-1)).le
    linarith only [h₁,hx,h₂ h₃,mul_le_mul_of_nonneg_left hm hE,
      mul_le_mul_of_nonneg_left h₄ hE]

lemma lower_update {Q D M E g h t s r : ℝ}
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hg : 0 ≤ g) (hgh : g ≤ h) (hh : h ≤ 1/300)
    (ht : exp (-t) ≤ (31/20)*h) (hr : 2 ≤ r) (hs : r ≤ s*(1-h))
    (h₁ : M*lowerF s ≤ Q + E*lErr s)
    (h₂ : D ≤ M*g*upperF (s-1) + E*exp (-t)*uErr (s-1)) :
    M*(1-g)*lowerF r ≤ Q-D + E*lErr r := by
  have hs0 : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*(1-h)) (by linarith)
  have hx := mul_le_mul_of_nonneg_left
    (lower_step (s:=s) hg (by linarith) hr (hs.trans (by nlinarith))) hM
  have hm := lErr_recur hr (hg.trans hgh) hh hs
  have h₄ := mul_le_mul_of_nonneg_right ht (uErr_pos (s-1)).le
  linarith only [h₁,hx,h₂,mul_le_mul_of_nonneg_left hm hE,mul_le_mul_of_nonneg_left h₄ hE]

def control (C H t : ℝ) (v : Finset ℕ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ s : ℝ, 1 ≤ s →
    C*sift v a b ≤ (b-a)*density v*upperF s + H*exp (s*t)*uErr s ∧
    (2 ≤ s → (b-a)*density v*lowerF s ≤ C*sift v a b + H*exp (s*t)*lErr s)

lemma control_init {C t : ℝ} (ht : 1 ≤ t) (hC : 0 < C) (hC' : C ≤ 1)
    (h : ∀ r : ℝ, 1 ≤ r → lowerF r ≤ C ∧ C ≤ upperF r)
    {v : Finset ℕ} (hv : allPrime v) {n : ℕ} (hn : v.card ≤ n) :
    control C (10*2^n) t v := by
  intro a b ha hab s hs
  have hl := (crude_sift hv ha hab).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hC.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hl).2 hC.le
  have h₃ := mul_le_mul_of_nonneg_right hC' (by positivity : 0 ≤ (2:ℝ)^n)
  have hM := mul_nonneg (sub_nonneg.mpr hab) (density_pos hv).le
  obtain ⟨he,he'⟩ := error_floor ht hs
  constructor
  · linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (h s hs).2 hM,
      mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (2:ℝ)^n)]
  · intro _
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left (h s hs).1 hM,
      mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^n)]

lemma control_mono {C H t u : ℝ} {v : Finset ℕ}
    (hH : 0 ≤ H) (htu : t ≤ u) (h : control C H t v) : control C H u v := by
  intro a b ha hab s hs
  have he : H*exp (s*t) ≤ H*exp (s*u) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left htu (by linarith))) hH
  obtain ⟨hu,hl⟩ := h a b ha hab s hs
  exact ⟨hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (uErr_pos s).le)),
    fun hs' => (hl hs').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (lErr_pos s).le))⟩

lemma control_insert {C H t u h : ℝ} {v : Finset ℕ} {q : ℕ}
    (hC : 0 < C) (hH : 0 < H) (ht : 1 ≤ t)
    (ht' : t ≤ u*(1-h)) (hu : 1 ≤ u) (hh : h ≤ 1/300)
    (he : exp (-t) ≤ (31/20)*h) (hv : allPrime v) (hq : Nat.Prime q) (hn : q ∉ v)
    (hqh : 1/(q:ℝ) ≤ h) (hb : control C H t v) : control C H u (insert q v) := by
  intro a b ha hab r hr
  let s := r*u/t
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hg : (0:ℝ) ≤ 1/q := by positivity
  have ht0 : 0 < t := by linarith
  have hs : s*t = r*u := div_mul_cancel₀ _ ht0.ne'
  have hs' : r ≤ s*(1-h) := by
    apply (mul_le_mul_iff_left₀ ht0).mp
    rw [mul_right_comm s,hs,mul_assoc r]
    exact mul_le_mul_of_nonneg_left ht' (by linarith)
  have hs0 : 0 < s := by unfold s; positivity
  have hsr : r ≤ s := by nlinarith [hg.trans hqh]
  have hM := mul_nonneg (sub_nonneg.mpr hab) (density_pos hv).le
  have hE : 0 ≤ H*exp (s*t) := by positivity
  have h₁ := hb a b ha hab s (hr.trans hsr)
  have h₂ := hb (a/q) (b/q) (div_nonneg ha hq'.le) (div_le_div_of_nonneg_right hab hq'.le)
    (s-1)
  have hshift : (s-1)*t=s*t+(-t) := by ring
  have hwidth : (b/q-a/q)*density v = (b-a)*density v*(1/q) := by ring
  rw [hshift,Real.exp_add,← mul_assoc H (exp (s*t)),hwidth] at h₂
  have hden : (b-a)*density (insert q v) = (b-a)*density v*(1-1/(q:ℝ)) := by
    rw [density_insert hn];ring
  rw [hden,← hs,sift_insert hv hq hn,mul_sub]
  constructor
  · exact upper_update hM hE hg hqh hh he hr hs' h₁.1
      (mul_nonneg hC.le (sift_nonneg _ _ _))
      (fun hs3 => (h₂ (by linarith)).2 (by linarith))
  · intro hr'
    exact lower_update hM hE hg hqh hh he hr' hs' (h₁.2 (hr'.trans hsr))
      (h₂ (by linarith)).1

lemma prime_step {n : ℕ} {v : Finset ℕ} (hv : allPrime v)
    (hc : v.card ≤ (n+1).primesLE.card) (hc' : n.primesLE.card < v.card) :
    Nat.Prime (n+1) ∧ ∃ q ∈ v, n+1 ≤ q ∧ (v.erase q).card ≤ n.primesLE.card := by
  have hsub : (n+1).primesLE ⊆ insert (n+1) n.primesLE := by
    intro p hp
    obtain ⟨hlt,hp⟩ := Nat.mem_primesLE.mp hp
    rcases eq_or_lt_of_le hlt with h|h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨by omega,hp⟩)
  have hh : (n+1).primesLE.card ≤ n.primesLE.card+1 :=
    (card_le_card hsub).trans (card_insert_le _ _)
  obtain ⟨p,hp,hpn⟩ := exists_mem_notMem_of_card_lt_card (hc'.trans_le hc)
  obtain ⟨q,hq,hqn⟩ := exists_mem_notMem_of_card_lt_card hc'
  have hp' := Nat.mem_primesLE.mp hp
  have he := (mem_insert.mp (hsub hp)).resolve_right hpn
  have hq' : ¬q ≤ n := fun h => hqn (Nat.mem_primesLE.mpr ⟨h,hv q hq⟩)
  refine ⟨he ▸ hp'.2,q,hq,by omega,?_⟩
  rw [card_erase_of_mem hq]
  omega

/- The parameter T only needs these local inequalities. No information
   on the location of the actual deleted primes is used beyond q≥p. -/
def levelOK (N : ℕ) (T : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, N ≤ n → 1 ≤ T n ∧ T n ≤ log n ∧ T n ≤ T (n+1) ∧
    (Nat.Prime (n+1) → ∃ h : ℝ,
      1/(↑(n+1:ℕ):ℝ) ≤ h ∧ h ≤ 1/300 ∧
      T n ≤ T (n+1)*(1-h) ∧ exp (-(T n)) ≤ (31/20)*h)

theorem sieve_levels {N : ℕ} {T : ℕ → ℝ} (ht : levelOK N T) :
    ∃ C H D : ℝ, 0 < C ∧ 0 < H ∧ 0 < D ∧
      ∀ n : ℕ, N ≤ n → ∀ v : Finset ℕ, allPrime v → v.card ≤ n.primesLE.card →
        D ≤ T n*density v ∧ control C H (T n) v := by
  obtain ⟨C,hC,hC',hmu⟩ := sieve_normalization
  let H := 10*(2:ℝ)^N.primesLE.card
  let D := (1/2:ℝ)^N.primesLE.card
  have hH : 0 < H := by unfold H; positivity
  refine ⟨C,H,D,hC,hH,by unfold D; positivity,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base =>
    intro v hv hc
    have h₁ := (ht N le_rfl).1
    refine ⟨?_,control_init h₁ hC hC' hmu hv hc⟩
    have hh : D ≤ density v :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc).trans (density_half hv)
    simpa using mul_le_mul h₁ hh (by unfold D; positivity) (by linarith)
  | succ n hn ih =>
    intro v hv hc
    obtain ⟨ht₁,_,ht₂,ht₃⟩ := ht n hn
    rcases le_or_gt v.card n.primesLE.card with h|h
    · obtain ⟨hl,hu⟩ := ih v hv h
      exact ⟨hl.trans (mul_le_mul_of_nonneg_right ht₂ (density_pos hv).le),
        control_mono hH.le ht₂ hu⟩
    obtain ⟨hp,q,hq,hqp,hcard⟩ := prime_step hv hc h
    obtain ⟨z,hz,hz',hstep,he⟩ := ht₃ hp
    have hq' := hv q hq
    have hqz : 1/(q:ℝ) ≤ z := le_trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hqp)) hz
    have hw : allPrime (v.erase q) := fun p hp => hv _ (mem_of_mem_erase hp)
    obtain ⟨hl,hu⟩ := ih _ hw hcard
    have ht' := ht₁.trans ht₂
    rw [← insert_erase hq]
    refine ⟨?_,control_insert hC hH ht₁ hstep ht' hz' he hw hq' (notMem_erase _ _) hqz hu⟩
    rw [density_insert (notMem_erase _ _),← mul_assoc]
    have hb : T n ≤ T (n+1)*(1-1/(q:ℝ)) :=
      hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    exact hl.trans (mul_le_mul_of_nonneg_right hb (density_pos hw).le)

lemma terminal_floor {t : ℝ} (ht : 1 ≤ t) :
    1/6 ≤ t * lowerF (2+1/t) ∧ lErr (2+1/t) ≤ 2 := by
  have hp : 0 < t := by linarith
  have ht' : 1/t ≤ 1 := (div_le_one hp).mpr ht
  have hpos : 0 < 1/t := by positivity
  have h₁ := lower_start (by linarith : 2 ≤ 2+1/t) (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
  have h₃ : t*(1/t) = 1 := by field_simp
  refine ⟨by linarith,?_⟩
  rw [lErr,ite_eq_left (by linarith : 2+1/t ≤ 4)]
  nlinarith

lemma terminal_error {n : ℕ} {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ log n) :
    exp ((2+1/t)*t)*lErr (2+1/t) ≤ 6*(n:ℝ)^2 := by
  have ht0 : 0 < t := by linarith
  have hn : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,Nat.cast_zero,Real.log_zero] at hu
    linarith
  have he : exp t ≤ n := (Real.exp_le_exp.mpr hu).trans_eq (Real.exp_log (by positivity))
  have h₁ : exp ((2+1/t)*t) ≤ 3*(n:ℝ)^2 := by
    rw [show (2+1/t)*t = 1+(t+t) by field_simp;ring,Real.exp_add,Real.exp_add,sq]
    exact mul_le_mul (by linarith [Real.exp_one_lt_d9])
      (mul_self_le_mul_self (Real.exp_pos _).le he) (by positivity) (by norm_num)
  apply le_trans (mul_le_mul h₁ (terminal_floor ht).2 (lErr_pos _).le (by positivity))
  exact le_of_eq (by ring)

theorem sieve_survives {N : ℕ} {T : ℕ → ℝ} (ht : levelOK N T) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, N ≤ n → ∀ v : Finset ℕ, allPrime v →
      v.card ≤ n.primesLE.card → ∀ a b : ℝ, 0 ≤ a →
      K*(n:ℝ)^2*log (n:ℝ)^2 ≤ b-a → 0 < sift v a b := by
  obtain ⟨C,H,D,hC,hH,hD,h⟩ := sieve_levels ht
  let K := 42*H/D
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro n hn v hv hc a b ha hb
  obtain ⟨h₁,h₂,_⟩ := ht n hn
  have hn' : 0 < n := by
    by_contra! hn''
    rw [show n=0 by omega] at h₁ h₂
    rw [Nat.cast_zero,Real.log_zero] at h₂
    linarith
  obtain ⟨hd,hs⟩ := h n hn v hv hc
  have ht0 : 0 < T n := by linarith
  have hlog : 0 < log n := by linarith
  have hlen : 0 < b-a := lt_of_lt_of_le (by positivity) hb
  have hx : K*(n:ℝ)^2*(T n)^2 ≤ b-a :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le h₂ 2) (by positivity)).trans hb
  let s := 2+1/(T n)
  have hs' : 2 ≤ s := by unfold s; linarith [show 0 < 1/(T n) by positivity]
  have hL : 0 ≤ lowerF s := by
    rw [← lower_first (by norm_num : (2:ℝ) ≤ 2)]
    exact lower_mono_all hs'
  have hm : D*(1/6) ≤ T n*density v*(T n*lowerF s) :=
    mul_le_mul hd (terminal_floor h₁).1 (by norm_num) (hD.le.trans hd)
  have htx : 7*H*(n:ℝ)^2 ≤ (b-a)*density v*lowerF s := by
    have hk : K*D=42*H := div_mul_cancel₀ _ hD.ne'
    have h₃ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ K*(n:ℝ)^2)
    have h₄ := mul_le_mul_of_nonneg_right hx (mul_nonneg (density_pos hv).le hL)
    linarith only [h₃,h₄,congrArg (fun u : ℝ => u*(n:ℝ)^2) hk]
  have hte := mul_le_mul_of_nonneg_left (terminal_error h₁ h₂) hH.le
  have hw := (hs a b ha (by linarith) s (by linarith)).2 hs'
  apply pos_of_mul_pos_right _ hC.le
  unfold s at *
  linarith only [htx,hte,hw,show 0 < H*(n:ℝ)^2 by positivity]

/- Two-sided estimates for the prime clock. The logarithm brackets,
   upper weights and weighted factorial reduction are from our proof
   of Lemma 10. The lower weights are separate certificates. -/
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction

def binaryBelow (x b : ℕ) : List ℕ → ℕ
  | [] => b
  | t::ts => binaryBelow x (if 2^(b+t) ≤ x then b+t else b) ts

def scaleLog (n : ℕ) :=
  binaryBelow (n^512) 0 [4096,2048,1024,512,256,128,64,32,16,8,4,2,1]

lemma binary_lower (x b : ℕ) (ts : List ℕ) (h : 2^b ≤ x) :
    2^(binaryBelow x b ts) ≤ x := by
  induction ts generalizing b with
  | nil => exact h
  | cons t ts ih =>
    rw [binaryBelow]
    apply ih
    split
    · assumption
    · exact h

lemma scale_lower {n : ℕ} (hn : 0 < n) :
    (scaleLog n : ℝ)*log 2 ≤ 512 * log n := by
  have h₁ : 2^scaleLog n ≤ n^512 :=
    binary_lower _ _ _ (by simp [show 1 ≤ n^512 from pow_pos hn _])
  have h₂ : (2 : ℝ)^scaleLog n ≤ (n : ℝ)^512 := by exact_mod_cast h₁
  have := log_le_log (by positivity) h₂
  rw [log_pow, log_pow] at this
  push_cast at this
  exact this

lemma scale_upper {n : ℕ} (hn : 0 < n) (hb : n^512 < 2^(scaleLog n+1)) :
    512 * log n ≤ ((scaleLog n : ℝ)+1)*log 2 := by
  have h : (n : ℝ)^512 ≤ (2 : ℝ)^(scaleLog n+1) := by exact_mod_cast hb.le
  have := log_le_log (by positivity) h
  rw [log_pow, log_pow] at this
  push_cast at this
  exact this

lemma log4096 : log 4096 = 12 * log 2 := by
  have h := log_pow 2 12
  norm_num at h
  exact h

lemma log12 : 512 * log 12 ≤ 1836 * log 2 := by
  have h := scale_upper (n:=12) (by decide) (by decide +kernel)
  rw [show scaleLog 12 = 1835 by decide +kernel] at h
  norm_num at h
  exact h

def posWeights : List (ℕ × ℕ) :=
  [(12,10833913),(13,769231),(14,714286),(15,666667),(16,625000),(17,588235),(18,555556),(19,526316),(20,500000),(21,476190),(22,454545),(23,434783),(27,425651),(29,344828),(31,274433),(32,41173),(33,263105),(35,285714),(45,7969),(53,188679),(55,29790),(59,116424),(72,546863)]

def negWeights : List (ℕ × ℕ) :=
  [(24,4583625),(36,2607974),(38,170488),(60,429728),(61,79841),(62,134864),(84,129690),(86,15320),(87,108457),(91,19804),(92,43166),(93,1569),(95,11677),(99,47687),(102,50476),(105,75810),(106,108420),(112,46372),(124,85875),(125,15956),(129,11570),(130,15357),(132,33214),(135,86574),(138,69580),(140,71429),(147,79173),(148,7940),(150,7079),(154,36638),(156,14979),(164,54570),(165,1787),(174,15851),(176,34833),(177,21636),(189,41032),(191,35647),(196,8146),(208,60627),(213,30688),(215,3791),(222,40774),(228,59942),(231,31150),(234,28545)]

def loPos : List (ℕ × ℕ) :=
  [(12,8163166),(13,2464002),(14,714286),(15,666667),(16,625000),(17,588235),(18,555556),(19,526316),(20,500000),(21,476190),(22,454545),(23,216196),(27,370370),(29,213613),(31,449744),(33,42783),(37,177701),(43,212400),(44,19700),(49,128720),(50,191521),(53,21714),(72,520721),(74,46285),(78,114275),(81,133964),(107,57671),(120,218411),(130,1341),(131,3712),(139,70910),(143,2312),(148,2088),(149,74301),(159,16686),(160,18216),(161,19586),(167,59880),(168,44328),(179,55866),(180,70735),(191,85899),(197,26574),(205,34577),(211,47393),(229,43668),(230,15720),(233,37979)]

def loNeg : List (ℕ × ℕ) :=
  [(24,3455437),(26,462770),(30,4562),(36,2204717),(38,217171),(39,265499),(52,131214),(54,277173),(55,169370),(57,241661),(60,769493),(62,97396),(63,13510),(64,63921),(65,76823),(66,21391),(68,3097),(70,197444),(75,78329),(82,45318),(84,43038),(88,87734),(91,113949),(94,35993),(95,5882),(97,27148),(98,7743),(102,112208),(105,12188),(109,37380),(111,73372),(117,116265),(123,16310),(134,17192),(135,34833),(137,38706),(154,25286)]

def rwt (i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j,q)::xs => q*(i%j)+rwt i xs

def checkAt (i : ℕ) : Bool := decide (rwt i posWeights + 10000000 ≤ rwt i negWeights)

set_option maxRecDepth 20000 in
lemma smallCheck : (List.range' 12 1524).all checkAt = true := by decide +kernel

lemma logCheck : scaleLog 12 = 1835 := by decide +kernel
lemma goodWeights : (posWeights ++ negWeights).all (fun p => decide (12 ≤ p.1 ∧ p.1 ≤ 234)) = true := by decide +kernel

/- The two lists encode a majorant by a linear combination of floors.
   Mass difference 10^7 gives leading coefficient one.
   For every integer i in [12,1536), the signed weighted sum of i % j
   is at most -10^7. The estimates above and below are kernel checks. -/
def mass (w : List (ℕ × ℕ)) := (w.map Prod.snd).sum

def weightedSize (w : List (ℕ × ℕ)) := (w.map fun t => t.2*t.1).sum

def weightedLog (w : List (ℕ × ℕ)) := (w.map fun t => t.2*scaleLog t.1).sum

def fw (i : ℕ) (w : List (ℕ × ℕ)) := (w.map fun t => t.2*(t.1*(i/t.1))).sum

lemma totals : mass posWeights = 19669351 ∧ weightedSize posWeights = 348247161 ∧
    weightedLog posWeights = 39991188510 ∧ mass negWeights = 9669351 ∧
    weightedSize negWeights = 480918657 ∧ weightedLog negWeights = 26071246343 := by
  decide +kernel

lemma upperScales : (posWeights ++ negWeights).all
    (fun p => decide (p.1^512 < 2^(scaleLog p.1+1))) = true := by decide +kernel

lemma fill (i : ℕ) (w : List (ℕ × ℕ)) :
    fw i w + rwt i w = mass w * i := by
  induction w with
  | nil => simp [fw,rwt,mass]
  | cons t w ih =>
    rcases t with ⟨j,q⟩
    change q*(j*(i/j)) + fw i w + (q*(i%j) + rwt i w) = (q + mass w)*i
    rw [add_add_add_comm,← mul_add,Nat.div_add_mod,ih,add_mul]

lemma crude (i : ℕ) (w : List (ℕ × ℕ)) (h : ∀ t ∈ w, 0 < t.1) :
    rwt i w + mass w ≤ weightedSize w := by
  induction w with
  | nil => simp [mass,weightedSize,rwt]
  | cons t w ih =>
    rcases t with ⟨j,q⟩
    change q*(i%j) + rwt i w + (q + mass w) ≤ q*j + weightedSize w
    rw [add_add_add_comm,← mul_add_one]
    exact Nat.add_le_add (Nat.mul_le_mul_left q (Nat.mod_lt i (h _ List.mem_cons_self)))
      (ih fun t ht => h _ (List.mem_cons_of_mem _ ht))

lemma grid_bound {i : ℕ} (hi : 12 ≤ i) :
    10000000*(i+1) + fw i negWeights ≤
      fw i posWeights + (if 1536 ≤ i then 348247161 else 0) := by
  obtain ⟨a,b,_,d,_,_⟩ := totals
  have ha := fill i posWeights
  have hb := fill i negWeights
  rw [a] at ha
  rw [d] at hb
  split
  · have hc := crude i posWeights (by
      intro t ht
      have hh := of_decide_eq_true (List.all_eq_true.mp goodWeights t (List.mem_append_left _ ht))
      omega)
    rw [a,b] at hc
    omega
  · have hm : i ∈ List.range' 12 1524 :=
      List.mem_range'.mpr ⟨i-12,by omega,by omega⟩
    have hc := of_decide_eq_true (List.all_eq_true.mp smallCheck i hm)
    omega

lemma ratio_bound {x n : ℕ} (hn : 0 < n) (hx : n ≤ x) :
    120000000*(x:ℝ)/n + (fw (12*x/n) negWeights : ℝ) ≤
      (fw (12*x/n) posWeights : ℝ) + (if n ≤ x/128 then 348247161 else 0) := by
  let i := 12*x/n
  have hi : 12 ≤ i := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hg := grid_bound hi
  have hcase : 1536 ≤ i ↔ n ≤ x/128 := by
    unfold i
    rw [Nat.le_div_iff_mul_le hn,Nat.le_div_iff_mul_le (by decide : 0 < 128)]
    omega
  simp only [hcase] at hg
  have hg' : 10000000*((i:ℝ)+1) + (fw i negWeights : ℝ) ≤
      (fw i posWeights : ℝ) + (if n ≤ x/128 then 348247161 else 0) := by
    split <;> rename_i h <;> simp only [h,ite_true,ite_false] at hg <;> exact_mod_cast hg
  have h' : 12*x < (i+1)*n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self i)
  have hi' : (12:ℝ)*x < ((i:ℝ)+1)*n := by exact_mod_cast h'
  refine le_trans (add_le_add_left ?_ _) hg'
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
  linarith

/- The weighted divisor sums are exactly log-factorials. -/
lemma factorial_sum {x y : ℕ} (hy : y ≤ x) :
    (∑ n ∈ range (x+1), Λ n * (↑(y/n):ℝ)) = log y.factorial := by
  have hswap :
      (∑ k ∈ range (y+1), ∑ n ∈ k.divisors, Λ n) =
      ∑ n ∈ range (x+1), ∑ _k ∈ (range (y+1)).filter (fun k => k ≠ 0 ∧ n ∣ k), Λ n := by
    apply Finset.sum_comm' (f := fun _ n => Λ n)
    intro k n
    simp only [mem_range,Nat.mem_divisors,mem_filter]
    constructor
    · rintro ⟨hk,hd,hn⟩
      have hnk := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
      exact ⟨⟨hk,hn,hd⟩,by omega⟩
    · rintro ⟨⟨hk,hn,hd⟩,_⟩
      exact ⟨hk,hd,hn⟩
  simp only [vonMangoldt_sum, sum_const, Nat.card_multiples', nsmul_eq_mul] at hswap
  rw [sum_range_succ', Nat.cast_zero, log_zero, add_zero] at hswap
  push_cast at hswap
  rw [Real.sum_log_add_one_eq_log_factorial] at hswap
  rw [hswap]
  exact sum_congr rfl fun _ _ => mul_comm _ _

noncomputable def weightedFact (x : ℕ) (w : List (ℕ × ℕ)) : ℝ :=
  (w.map fun t => (t.2:ℝ)*t.1*log (12*x/t.1).factorial).sum

lemma floor_fact (x : ℕ) (w : List (ℕ × ℕ)) (hw : ∀ t ∈ w, 12 ≤ t.1) :
    (∑ n ∈ range (x+1), Λ n * (fw (12*x/n) w : ℝ)) = weightedFact x w := by
  induction w with
  | nil => simp [fw,weightedFact]
  | cons t w ih =>
    rcases t with ⟨j,q⟩
    have hj : 12 ≤ j := hw _ List.mem_cons_self
    have hx : 12*x/j ≤ x := by
      rw [Nat.div_le_iff_le_mul (by omega : 0 < j)]
      have h' := Nat.mul_le_mul_right x hj
      rw [Nat.mul_comm j x] at h'
      omega
    have hw' : ∀ t ∈ w, 12 ≤ t.1 := fun _ h => hw _ (List.mem_cons_of_mem _ h)
    have he (n : ℕ) :
        Λ n * (fw (12*x/n) ((j,q)::w) : ℝ) =
          (q:ℝ)*j * (Λ n * (↑((12*x/j)/n):ℝ)) + Λ n * (fw (12*x/n) w : ℝ) := by
      change Λ n * (↑(q*(j*(12*x/n/j)) + fw (12*x/n) w):ℝ) = _
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul, Nat.mul_comm n j]
      push_cast
      ring
    simp_rw [he]
    rw [sum_add_distrib,← mul_sum,factorial_sum hx,ih hw']
    rfl

lemma psi_bound {x : ℕ} (hx : 4294967296 ≤ x) :
    (∑ n ∈ range (x/128+1), Λ n) ≤ (3/2)*(x:ℝ)/128 := by
  let y : ℝ := (x:ℝ)/128
  have hy : 16777216 ≤ y := by
    unfold y
    have : (4294967296:ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have hp : 0 < y := by linarith
  have hr : 4096 ≤ √y := by
    calc
      (4096:ℝ) = √((4096:ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √y := Real.sqrt_le_sqrt (by linarith)
  have hl4 : log 4 ≤ 7/5 := by
    have := log_pow 2 2
    norm_num at this
    linarith [log_two_lt_d9]
  have hl : log y ≤ (1/20)*√y := by
    have hl' := log_le_sub_one_of_pos (show 0 < √y/4096 by positivity)
    rw [log_div (by positivity) (by norm_num),log_sqrt hp.le,log4096] at hl'
    linarith [log_two_lt_d9]
  have hb : Chebyshev.psi y ≤ (3/2)*y := by
    apply le_trans (Chebyshev.psi_le (by linarith))
    nlinarith [Real.sq_sqrt hp.le, mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg y),
      mul_le_mul_of_nonneg_right hl4 hp.le]
  have hm : ⌊y⌋₊ = x/128 := by
    rw [show y = (x:ℝ)/(↑(128:ℕ):ℝ) by unfold y; norm_num,
      Nat.floor_div_natCast,Nat.floor_natCast]
  have hf : Icc 0 (x/128) = range (x/128+1) := by ext; simp
  rw [Chebyshev.psi_eq_sum_Icc,hm,hf] at hb
  unfold y at hb
  linarith

lemma allGoodWeights : ((posWeights ++ negWeights) ++ (loPos ++ loNeg)).all
    (fun p => decide (12 ≤ p.1 ∧ p.1 ≤ 234)) = true := by decide +kernel

lemma allUpperScales : ((posWeights ++ negWeights) ++ (loPos ++ loNeg)).all
    (fun p => decide (p.1^512 < 2^(scaleLog p.1+1))) = true := by decide +kernel

/- Uniform two-sided estimates for each of the log-factorials. -/
noncomputable def lead (x : ℕ) := 12*(log (x:ℝ)+log 12-1)
noncomputable def unitLog := 12*log 2/512
noncomputable def err := (1:ℝ)/10000

lemma logClockN : log 4294967296 = 32 * log 2 := by
  have h := log_pow 2 32
  norm_num at h
  exact h

lemma log_small {x : ℕ} (hx : 4294967296 ≤ x) : log x + 1 ≤ err*x := by
  have hx' : (4294967296:ℝ) ≤ x := by exact_mod_cast hx
  have hp : (0:ℝ) < x := by linarith
  have hh := log_le_sub_one_of_pos (show 0 < (x:ℝ)/4294967296 by positivity)
  rw [log_div hp.ne' (by norm_num),logClockN] at hh
  unfold err
  linarith [log_two_lt_d9]

lemma factorial_term {x j : ℕ} (hx : 4294967296 ≤ x) (hj : 12 ≤ j) (hj' : j ≤ 234)
    (hb : j^512 < 2^(scaleLog j+1)) :
    (lead x - ((scaleLog j:ℝ)+1)*unitLog - (j:ℝ)*err)*x ≤ (j:ℝ)*log (12*x/j).factorial ∧
      (j:ℝ)*log (12*x/j).factorial ≤ (lead x - (scaleLog j:ℝ)*unitLog + (j:ℝ)*err)*x := by
  have hKnown := scale_upper (show 0 < j by omega) hb
  clear hb
  have hx' : (4294967296:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  have hj₁ : (12:ℝ) ≤ j := by exact_mod_cast hj
  have hj₂ : (j:ℝ) ≤ 234 := by exact_mod_cast hj'
  have hj0 : (0:ℝ) < j := by linarith
  let y : ℝ := 12*x/j
  have hy : 1 ≤ y := (le_div_iff₀ hj0).mpr (by linarith)
  have hy' : y ≤ x := (div_le_iff₀ hj0).mpr (by linarith only [mul_le_mul_of_nonneg_right hj₁ hx0.le])
  have hlog : log y + 1 ≤ err*x :=
    (add_le_add_left (log_le_log (by linarith) hy') _).trans (log_small hx)
  have hbase : (j:ℝ)*(y*log y-y) = (lead x - 12*log j)*x := by
    have hmul : (j:ℝ)*y = 12*x := by unfold y; field_simp
    have hly : log y = log 12 + log x - log j := by
      unfold y
      rw [log_div (by positivity) hj0.ne', log_mul (by norm_num) hx0.ne']
    rw [mul_sub,← mul_assoc,hmul,hly]
    unfold lead
    ring
  have hf : ⌊y⌋₊ = 12*x/j := by
    rw [show y = (↑(12*x:ℕ):ℝ)/j by unfold y; push_cast; rfl,
      Nat.floor_div_natCast,Nat.floor_natCast]
  have hlow := Real.le_sum_log hy
  have hupp := Real.sum_log_le hy
  rw [Real.sum_log_eq_log_factorial,hf] at hlow hupp
  have h₁ : (scaleLog j:ℝ)*unitLog ≤ 12*log j := by
    unfold unitLog
    linarith [scale_lower (by omega : 0 < j)]
  have h₂ : 12*log j ≤ ((scaleLog j:ℝ)+1)*unitLog := by
    unfold unitLog
    linarith only [hKnown]
  constructor
  · linarith only [hbase, mul_le_mul_of_nonneg_left hlow hj0.le,
      mul_le_mul_of_nonneg_left hlog hj0.le, mul_le_mul_of_nonneg_right h₂ hx0.le,hj0]
  · linarith only [hbase, mul_le_mul_of_nonneg_left hupp hj0.le,
      mul_le_mul_of_nonneg_left hlog hj0.le, mul_le_mul_of_nonneg_right h₁ hx0.le]

lemma weigh_estimates {x : ℕ} (hx : 4294967296 ≤ x)
    (w : List (ℕ × ℕ)) (hw : ∀ t ∈ w, t ∈ (posWeights ++ negWeights) ++ (loPos ++ loNeg)) :
    ((mass w:ℝ)*lead x - ((weightedLog w:ℝ)+mass w)*unitLog - weightedSize w*err)*x ≤
      weightedFact x w ∧
    weightedFact x w ≤ ((mass w:ℝ)*lead x - (weightedLog w:ℝ)*unitLog + weightedSize w*err)*x := by
  induction w with
  | nil => simp [mass,weightedLog,weightedSize,weightedFact]
  | cons t w ih =>
    rcases t with ⟨j,q⟩
    have h := hw _ List.mem_cons_self
    obtain ⟨hj,hj'⟩ := of_decide_eq_true (List.all_eq_true.mp allGoodWeights _ h)
    have hb := of_decide_eq_true (List.all_eq_true.mp allUpperScales (j,q) h)
    dsimp only at hb
    obtain ⟨hlo,hhi⟩ := factorial_term (j:=j) hx hj hj' hb
    obtain ⟨hwl,hwh⟩ := ih (fun t ht => hw _ (List.mem_cons_of_mem _ ht))
    change (↑(q + mass w)*lead x - (↑(q * scaleLog j + weightedLog w) + ↑(q + mass w))*unitLog -
      ↑(q*j + weightedSize w)*err)*x ≤
        (q:ℝ)*j*log (12*x/j).factorial + weightedFact x w ∧
      (q:ℝ)*j*log (12*x/j).factorial + weightedFact x w ≤
        (↑(q + mass w)*lead x - ↑(q * scaleLog j + weightedLog w)*unitLog +
         ↑(q*j + weightedSize w)*err)*x
    push_cast
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) q),hwl]
    · linarith only [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α:=ℝ) q),hwh]

noncomputable def mangoldtSum (x : ℕ) := ∑ n ∈ range (x+1), Λ n/(n:ℝ)

lemma aggregation {x : ℕ} (hx : 4294967296 ≤ x) :
    120000000*(x:ℝ)*mangoldtSum x + weightedFact x negWeights ≤
      weightedFact x posWeights + 348247161*((3/2)*(x:ℝ)/128) := by
  have hp : ∀ t ∈ posWeights, 12 ≤ t.1 := fun t ht =>
    (of_decide_eq_true (List.all_eq_true.mp goodWeights t (List.mem_append_left _ ht))).1
  have hn : ∀ t ∈ negWeights, 12 ≤ t.1 := fun t ht =>
    (of_decide_eq_true (List.all_eq_true.mp goodWeights t (List.mem_append_right _ ht))).1
  have hs : (∑ n ∈ range (x+1), (if n ≤ x/128 then Λ n else 0)) ≤ (3/2)*(x:ℝ)/128 := by
    have hf : (range (x+1)).filter (fun n => n ≤ x/128) = range (x/128+1) := by
      ext n
      simp only [mem_filter,mem_range]
      omega
    rw [← sum_filter,hf]
    exact psi_bound hx
  have hh : 120000000*(x:ℝ)*mangoldtSum x + weightedFact x negWeights ≤
      weightedFact x posWeights + 348247161*(∑ n ∈ range (x+1), if n ≤ x/128 then Λ n else 0) := by
    rw [← floor_fact x _ hn,← floor_fact x _ hp,mangoldtSum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro n hmem
    by_cases hz : n = 0
    · subst n
      simp
    have hh := mul_le_mul_of_nonneg_left (ratio_bound (Nat.pos_of_ne_zero hz)
      (Nat.le_of_lt_succ (mem_range.mp hmem))) (vonMangoldt_nonneg (n:=n))
    simp only [div_eq_mul_inv] at hh ⊢
    split <;> rename_i h <;> simp only [h,ite_true,ite_false] at hh <;>
      linarith only [hh]
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num)) _)

theorem mangoldt_bound {x : ℕ} (hx : 4294967296 ≤ x) :
    mangoldtSum x ≤ log x - 36/100 := by
  obtain ⟨a,b,c,d,e,f⟩ := totals
  have h₁ := (weigh_estimates hx posWeights (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))).2
  have h₂ := (weigh_estimates hx negWeights (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))).1
  rw [a,b,c] at h₁
  rw [d,e,f] at h₂
  push_cast at h₁ h₂
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hnum : 120000000*mangoldtSum x ≤
      10000000*lead x - (39991188510 - 26071246343 - 9669351)*unitLog +
      (348247161 + 480918657)*err + 348247161*((3/2)/128) := by
    apply (mul_le_mul_iff_left₀ hx0).mp
    linarith only [h₁,h₂,aggregation hx]
  unfold lead unitLog err at hnum
  linarith only [log12,log_two_lt_d9,hnum]

/- For the opposite direction the remainders on the same grid
   have opposite sign. The last interval is paid for by ψ(x/128). -/
lemma loTotals : mass loPos = 19601523 ∧ weightedSize loPos = 515504567 ∧
    weightedLog loPos = 42085678304 ∧ mass loNeg = 9601523 ∧
    weightedSize loNeg = 410929767 ∧ weightedLog loNeg = 25754773424 := by
  decide +kernel

def loCheckAt (i : ℕ) : Bool := decide (rwt i loNeg ≤ rwt i loPos)

set_option maxRecDepth 20000 in
lemma loCheck : (List.range' 12 1524).all loCheckAt = true := by decide +kernel

lemma lo_grid_bound {i : ℕ} (hi : 12 ≤ i) :
    fw i loPos ≤ 10000000*i + fw i loNeg + (if 1536 ≤ i then 410929767 else 0) := by
  obtain ⟨a,_,_,d,e,_⟩ := loTotals
  have ha := fill i loPos
  have hb := fill i loNeg
  rw [a] at ha
  rw [d] at hb
  split
  · have hc := crude i loNeg (by
      intro t ht
      have hh := of_decide_eq_true (List.all_eq_true.mp allGoodWeights t
        (List.mem_append_right _ (List.mem_append_right _ ht)))
      omega)
    rw [d,e] at hc
    omega
  · have hm : i ∈ List.range' 12 1524 :=
      List.mem_range'.mpr ⟨i-12,by omega,by omega⟩
    have hc := of_decide_eq_true (List.all_eq_true.mp loCheck i hm)
    omega

lemma lo_ratio_bound {x n : ℕ} (hn : 0 < n) (hx : n ≤ x) :
    (fw (12*x/n) loPos : ℝ) ≤ 120000000*(x:ℝ)/n + (fw (12*x/n) loNeg : ℝ) +
      (if n ≤ x/128 then 410929767 else 0) := by
  let i := 12*x/n
  have hi : 12 ≤ i := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hg := lo_grid_bound hi
  have hcase : 1536 ≤ i ↔ n ≤ x/128 := by
    unfold i
    rw [Nat.le_div_iff_mul_le hn,Nat.le_div_iff_mul_le (by decide : 0 < 128)]
    omega
  simp only [hcase] at hg
  have hg' : (fw i loPos:ℝ) ≤ 10000000*(i:ℝ) + (fw i loNeg:ℝ) +
      (if n ≤ x/128 then 410929767 else 0) := by
    split <;> rename_i h <;> simp only [h,ite_true,ite_false] at hg <;> exact_mod_cast hg
  have hratio : (i:ℝ) ≤ (12:ℝ)*x/n := by
    have h' := Nat.cast_div_le (α:=ℝ) (m:=12*x) (n:=n)
    simpa [i] using h'
  apply hg'.trans
  apply add_le_add_left
  apply add_le_add_left
  simp only [div_eq_mul_inv] at *
  linarith only [hratio]

lemma lo_aggregation {x : ℕ} (hx : 4294967296 ≤ x) :
    weightedFact x loPos ≤ 120000000*(x:ℝ)*mangoldtSum x + weightedFact x loNeg +
      410929767*((3/2)*(x:ℝ)/128) := by
  have hp : ∀ t ∈ loPos, 12 ≤ t.1 := fun t ht =>
    (of_decide_eq_true (List.all_eq_true.mp allGoodWeights t
      (List.mem_append_right _ (List.mem_append_left _ ht)))).1
  have hn : ∀ t ∈ loNeg, 12 ≤ t.1 := fun t ht =>
    (of_decide_eq_true (List.all_eq_true.mp allGoodWeights t
      (List.mem_append_right _ (List.mem_append_right _ ht)))).1
  have hs : (∑ n ∈ range (x+1), (if n ≤ x/128 then Λ n else 0)) ≤ (3/2)*(x:ℝ)/128 := by
    have hf : (range (x+1)).filter (fun n => n ≤ x/128) = range (x/128+1) := by
      ext n
      simp only [mem_filter,mem_range]
      omega
    rw [← sum_filter,hf]
    exact psi_bound hx
  have hh : weightedFact x loPos ≤ 120000000*(x:ℝ)*mangoldtSum x + weightedFact x loNeg +
      410929767*(∑ n ∈ range (x+1), if n ≤ x/128 then Λ n else 0) := by
    rw [← floor_fact x _ hn,← floor_fact x _ hp,mangoldtSum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro n hmem
    by_cases hz : n = 0
    · subst n
      simp
    have hh := mul_le_mul_of_nonneg_left (lo_ratio_bound (Nat.pos_of_ne_zero hz)
      (Nat.le_of_lt_succ (mem_range.mp hmem))) (vonMangoldt_nonneg (n:=n))
    simp only [div_eq_mul_inv] at hh ⊢
    split <;> rename_i h <;> simp only [h,ite_true,ite_false] at hh <;>
      linarith only [hh]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by norm_num)))

theorem mangoldt_lower {x : ℕ} (hx : 4294967296 ≤ x) :
    log x - 78/100 ≤ mangoldtSum x := by
  obtain ⟨a,b,c,d,e,f⟩ := loTotals
  have h₁ := (weigh_estimates hx loPos
    (fun _ h => List.mem_append_right _ (List.mem_append_left _ h))).1
  have h₂ := (weigh_estimates hx loNeg
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))).2
  rw [a,b,c] at h₁
  rw [d,e,f] at h₂
  push_cast at h₁ h₂
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hnum : 10000000*lead x - (42085678304 + 19601523 - 25754773424)*unitLog -
      (515504567 + 410929767)*err - 410929767*((3/2)/128) ≤ 120000000*mangoldtSum x := by
    apply (mul_le_mul_iff_left₀ hx0).mp
    linarith only [h₁,h₂,lo_aggregation hx]
  have hlo := scale_lower (by decide : 0 < 12)
  rw [logCheck] at hlo
  norm_num at hlo
  unfold lead unitLog err at hnum
  linarith only [hlo,log_two_gt_d9,hnum]

/- At a prime p, the clock T(n)=Σ_{j≤n}Λ(j)/j+0.36 advances by
   log p / p, enough for the main terms. Its lower bound pays for
   the error update at the very same p. -/
noncomputable def clock (n : ℕ) := mangoldtSum n + 36/100

lemma exp_clock_margin : exp (43/100) ≤ 31/20 := by
  have h := Real.exp_bound (x:=43/100) (by norm_num) (n:=4) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith [(abs_le.mp h).2]

lemma clock_envelope {n : ℕ} (hn : 4294967296 ≤ n) :
    log n - 42/100 ≤ clock n ∧ clock n ≤ log n := by
  unfold clock
  constructor <;> linarith [mangoldt_lower hn,mangoldt_bound hn]

lemma log_clock_step {n : ℕ} (hn : 4294967296 ≤ n) :
    log (↑(n+1:ℕ):ℝ) ≤ log n + 1/100 := by
  have hx : (4294967296:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h₁ : (↑(n+1:ℕ):ℝ)/n ≤ 1+1/100 := by
    apply (div_le_iff₀ hp).mpr
    push_cast
    linarith
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < (↑(n+1:ℕ):ℝ)/n by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at h₂
  linarith

lemma clock_update (n : ℕ) :
    clock (n+1) = clock n + Λ (n+1)/(↑(n+1:ℕ):ℝ) := by
  unfold clock mangoldtSum
  rw [sum_range_succ,add_right_comm]

theorem clock_ok : levelOK 4294967296 clock := by
  intro n hn
  obtain ⟨hl,hu⟩ := clock_envelope hn
  have hx : (4294967296:ℝ) ≤ n := by exact_mod_cast hn
  have h' := Real.log_le_log (by norm_num) hx
  rw [logClockN] at h'
  have hp : (0:ℝ) < ↑(n+1:ℕ) := by positivity
  refine ⟨by linarith [Real.log_two_gt_d9],hu,?_,?_⟩
  · rw [clock_update]
    exact le_add_of_nonneg_right (div_nonneg vonMangoldt_nonneg hp.le)
  intro hprime
  refine ⟨1/(↑(n+1:ℕ):ℝ),le_rfl,one_div_le_one_div_of_le (by norm_num) (by push_cast;linarith),?_,?_⟩
  · have hstep := clock_update n
    rw [vonMangoldt_apply_prime hprime] at hstep
    have h₁ := div_le_div_of_nonneg_right (clock_envelope
      (show 4294967296 ≤ n+1 by omega)).2 hp.le
    simp only [div_eq_mul_inv] at *
    linarith only [hstep,h₁]
  · have hh : log (↑(n+1:ℕ):ℝ) + (-clock n) ≤ 43/100 := by linarith [log_clock_step hn]
    have he := (Real.exp_le_exp.mpr hh).trans exp_clock_margin
    rw [Real.exp_add,Real.exp_log hp] at he
    rw [← div_eq_mul_one_div,le_div_iff₀ hp,mul_comm]
    exact he

/- Choose sufficiently many reference primes with a uniform elementary
   Chebyshev bound. Inflating the absolute constant also covers k=1. -/
lemma log_width {k : ℕ} (hk : 0 < k) : 1/2 ≤ log (2*(k:ℝ)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2*k by linarith)]

lemma reference_primes {k : ℕ} (hk : 0 < k) :
    ∃ n : ℕ, 4294967296 ≤ n ∧ k ≤ n.primesLE.card ∧
      (n:ℝ) ≤ 34359738368*k*log (2*(k:ℝ)) ∧ log (n:ℝ) ≤ 37*log (2*(k:ℝ)) := by
  let L := log (2*(k:ℝ))
  have hL : 1/2 ≤ L := log_width hk
  have hL0 : 0 < L := by linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hkL : 1/2 ≤ (k:ℝ)*L := by nlinarith
  let y := 17179869184*(k:ℝ)*L
  let n := ⌈y⌉₊
  have hy : (4294967296:ℝ) ≤ y := by unfold y; linarith
  have h₁ : y ≤ n := Nat.le_ceil y
  have h₂ : (n:ℝ) < y+1 := Nat.ceil_lt_add_one (by linarith)
  have hn : 4294967296 ≤ n := by exact_mod_cast hy.trans h₁
  have hn0 : (0:ℝ) < n := by linarith
  have hu : (n:ℝ) ≤ 34359738368*k*L := by unfold y at *; linarith
  have hlog : log (n:ℝ) ≤ 37*L := by
    have he : log 34359738368 = 35*log 2 := by
      have h := Real.log_pow 2 35
      norm_num at h
      exact h
    have hh := Real.log_le_log hn0 hu
    rw [Real.log_mul (by positivity) hL0.ne',Real.log_mul (by norm_num) hk0.ne',he] at hh
    have hl₁ : log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have hl₂ : log (k:ℝ) ≤ L := Real.log_le_log hk0 (by linarith)
    linarith [Real.log_le_self hL0.le]
  refine ⟨n,hn,?_,hu,hlog⟩
  rw [Nat.primesLE_card_eq_primeCounting]
  have hπ := (Chebyshev.psi_ge_of_seven_le (show 7 ≤ n by omega)).trans
    (Chebyshev.psi_le_primeCounting_mul_log n)
  have hpos : 0 < log n := Real.log_pos (by linarith)
  have hlow : (k:ℝ)*log n ≤ (n:ℝ)*log 2 := by
    unfold y at h₁
    linarith [mul_le_mul_of_nonneg_left hlog hk0.le,
      mul_le_mul_of_nonneg_left (Real.log_two_gt_d9.le) hn0.le]
  exact Nat.cast_le (α:=ℝ) |>.mp ((mul_le_mul_iff_left₀ hpos).mp (hlow.trans hπ))

lemma sift_to_bound {m l : ℕ} (hm : 0 < m)
    (h : ∀ a : ℕ, 0 < sift m.primeFactors a (↑(a+l:ℕ))) :
    jacobsthalBound m l := by
  intro z
  let a := ((z-1) % (m:ℤ)).toNat
  have he : (a:ℤ) = (z-1) - m*((z-1)/m) := by
    unfold a
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),Int.emod_def]
  have hh : 0 < (survivors m.primeFactors a (↑(a+l:ℕ))).card := Nat.cast_pos.mp (h a)
  obtain ⟨n,hn⟩ := card_pos.mp hh
  rw [survivor_iff,Nat.floor_natCast,Nat.floor_natCast] at hn
  obtain ⟨⟨hna,hnb⟩,hcop⟩ := hn
  let i := n-a-1
  have hi : i < l := by unfold i; omega
  have hn' : (n:ℤ) = z+i - m*((z-1)/m) := by unfold i; omega
  refine ⟨i,hi,?_⟩
  change Nat.Coprime (z+i).natAbs m
  by_contra hne
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
  apply hcop p (Nat.mem_primeFactors.mpr ⟨hp,h₂,hm.ne'⟩)
  apply Int.natCast_dvd_natCast.mp
  rw [hn']
  exact dvd_sub (Int.natCast_dvd.mpr h₁)
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h₂) _)

lemma uniform_gap {m g n : ℕ} (hm : 0 < m) (hg : jacobsthalValue m g)
    (hn : 4294967296 ≤ n) (hc : omegaCount m ≤ n.primesLE.card)
    {K : ℝ} (hK : 0 < K)
    (h : ∀ n : ℕ, 4294967296 ≤ n → ∀ v : Finset ℕ, allPrime v →
      v.card ≤ n.primesLE.card → ∀ a b : ℝ, 0 ≤ a →
      K*(n:ℝ)^2*log (n:ℝ)^2 ≤ b-a → 0 < sift v a b) :
    (g:ℝ) ≤ K*(n:ℝ)^2*log (n:ℝ)^2 + 1 := by
  let y := K*(n:ℝ)^2*log (n:ℝ)^2
  have hy : 0 ≤ y := by unfold y; positivity
  have hj : jacobsthalBound m ⌈y⌉₊ := by
    apply sift_to_bound hm
    intro a
    apply h n hn m.primeFactors (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
      (by rwa [← omega_card hm]) _ _ (by positivity)
    rw [Nat.cast_add,add_sub_cancel_left]
    exact Nat.le_ceil y
  have hle : g ≤ ⌈y⌉₊ := le_of_not_gt (fun hh => hg.2 _ hh hj)
  exact (Nat.cast_le.mpr hle).trans (Nat.ceil_lt_add_one hy).le

theorem prove_claim_7 : Audit.A6964.claim_7 := by
  obtain ⟨K,hK,h⟩ := sieve_survives clock_ok
  refine ⟨K*34359738368^2*37^2+16,by positivity,?_⟩
  intro m hm
  have hm' : 0 < m := by omega
  obtain ⟨g,hg,hg'⟩ := kanold hm'
  refine ⟨g,hg,hg',?_⟩
  let k := omegaCount m
  have hk : 0 < k := omega_positive hm
  obtain ⟨n,hn,hc,hn',hn''⟩ := reference_primes hk
  have hgap := uniform_gap hm' hg hn hc hK h
  have hlog : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) hn' 2
  have h₂ := pow_le_pow_left₀ hlog hn'' 2
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ hK.le) h₂
    (sq_nonneg _) (by positivity)
  have h₄ := mul_le_mul
    (pow_le_pow_left₀ zero_le_one (show (1:ℝ) ≤ k by exact_mod_cast hk) 2)
    (pow_le_pow_left₀ (by norm_num) (log_width hk) 4)
    (by positivity) (by positivity)
  unfold k at *
  linarith only [hgap,h₃,h₄]

end Sub.S10789
