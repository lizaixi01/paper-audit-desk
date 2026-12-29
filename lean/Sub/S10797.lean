import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Audit.A6964
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Harmonic.Bounds

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10797

open Finset Real Audit.A6964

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

/- A witness may be constructed in any order. Subperm puts its terms back in
   their original positions, preserving both the sum and all multiplicities. -/
lemma realise {n x : ℕ} {s u : List ℕ} (hx : x ∈ s)
    (hsub : u.Subperm s) (he : u.count x = s.count x) (hz : (u.sum : ZMod n) = 0) :
    fullMultiplicityZeroSum n s := by
  obtain ⟨t, hp, ht⟩ := hsub
  have hpos := List.count_pos_iff.mpr hx
  have htx := (hp.count_eq x).trans he
  refine ⟨t, ht, ?_, ?_, x, hpos, htx⟩
  · intro h
    subst t
    simp at htx
    omega
  · rw [hp.sum_eq]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)

lemma filter_bad {n : ℕ} {s : List ℕ} (p : ℕ → Bool)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s) :
    weakRegular n (s.filter p) ∧ ¬fullMultiplicityZeroSum n (s.filter p) := by
  have hs : (s.filter p).Sublist s := List.filter_sublist
  refine ⟨⟨fun x hx => hw.1 x (hs.subset hx),
    fun x hx => (hs.count_le x).trans (hw.2 x hx)⟩, ?_⟩
  rintro ⟨t, ht, hne, hz, x, hx, he⟩
  have hp := (List.mem_filter.mp (List.count_pos_iff.mp hx)).2
  have heq : (s.filter p).count x = s.count x := List.count_filter hp
  exact hb ⟨t, ht.trans hs, hne, hz, x, heq ▸ hx, he.trans heq⟩

def omitTerm (s : List ℕ) (x : ℕ) := s.filter fun y => !(y == x)

lemma omit_length (s : List ℕ) (x : ℕ) :
    s.count x + (omitTerm s x).length = s.length := by
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  simpa only [List.length_append, omitTerm] using
    (List.filter_append_perm (fun y => y == x) s).length_eq

lemma join_all {n x : ℕ} {s t : List ℕ} (hx : x ∈ s)
    (ht : t.Sublist (omitTerm s x)) (hz : (t.sum : ZMod n) = -((s.count x : ZMod n) * x)) :
    fullMultiplicityZeroSum n s := by
  have htx : t.count x = 0 := List.count_eq_zero_of_not_mem fun h => by
    have := ht.subset h
    simp [omitTerm] at this
  apply realise (u := List.replicate (s.count x) x ++ t) hx
  · apply List.subperm_iff_count.mpr
    intro y
    by_cases h : x = y
    · subst y
      simp [htx]
    · simpa [List.count_replicate, h] using (ht.trans List.filter_sublist).count_le y
  · simp [htx]
  · simp only [List.sum_append, List.sum_replicate, smul_eq_mul, Nat.cast_add, Nat.cast_mul, hz]
    exact add_neg_cancel _

lemma smaller_order {n x : ℕ} [NeZero n] {s : List ℕ} (hx : x ∈ s)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s) :
    s.count x < n / n.gcd x := by
  refine lt_of_le_of_ne (hw.2 x (hw.1 x hx)) ?_
  intro he
  apply hb
  apply join_all hx (List.nil_sublist _)
  rw [he, ← ZMod.addOrderOf_coe x (NeZero.ne n), ← nsmul_eq_mul,
    addOrderOf_nsmul_eq_zero]
  simp

/- Subsequence sums from a finite set of starting points. -/
def cyclicSpread {n : ℕ} (P : Finset (ZMod n)) : List ℕ → Finset (ZMod n)
  | [] => P
  | x :: t =>
    let B := cyclicSpread P t
    B ∪ B.image (fun z => z + (x : ZMod n))

lemma spread_iff {n : ℕ} {P : Finset (ZMod n)} {z : ZMod n} {s : List ℕ} :
    z ∈ cyclicSpread P s ↔ ∃ p ∈ P, ∃ t : List ℕ, t.Sublist s ∧ z = p + t.sum := by
  induction s generalizing z with
  | nil => simp [cyclicSpread]
  | cons x s ih =>
    rw [cyclicSpread, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · obtain ⟨p, hp, t, ht, hz⟩ := ih.mp h
        exact ⟨p, hp, t, ht.cons x, hz⟩
      · obtain ⟨p, hp, t, ht, rfl⟩ := ih.mp hy
        refine ⟨p, hp, x :: t, ht.cons_cons x, ?_⟩
        rw [List.sum_cons, Nat.cast_add]
        ac_rfl
    · rintro ⟨p, hp, u, hu, rfl⟩
      rcases List.sublist_cons_iff.mp hu with h | ⟨t, rfl, ht⟩
      · exact Or.inl (ih.mpr ⟨p, hp, u, h, rfl⟩)
      · refine Or.inr ⟨p + t.sum, ih.mpr ⟨p, hp, t, ht, rfl⟩, ?_⟩
        rw [List.sum_cons, Nat.cast_add]
        ac_rfl

def StableAt {n : ℕ} (A : Finset (ZMod n)) (h : ZMod n) : Prop :=
  ∀ y ∈ A, y + h ∈ A

def AddClosed {n : ℕ} (K : Finset (ZMod n)) : Prop :=
  0 ∈ K ∧ ∀ x ∈ K, ∀ y ∈ K, x+y ∈ K

lemma times_mem {n : ℕ} {K : Finset (ZMod n)} {x : ZMod n}
    (hk : AddClosed K) (hx : x ∈ K) (m : ℕ) : m • x ∈ K := by
  induction m with
  | zero => simpa using hk.1
  | succ m ih =>
    rw [succ_nsmul]
    exact hk.2 _ ih _ hx

lemma opposite_mem {n : ℕ} [NeZero n] {K : Finset (ZMod n)} {x : ZMod n}
    (hk : AddClosed K) (hx : x ∈ K) : -x ∈ K := by
  have he : (n-1) • x = -x := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel (NeZero.pos n),
      nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact he ▸ times_mem hk hx (n-1)

lemma count_bound {n x : ℕ} [NeZero n] {s : List ℕ} {K : Finset (ZMod n)}
    (hw : weakRegular n s) (hx : x ∈ s) (hk : AddClosed K) (h₁ : (x : ZMod n) ∈ K) :
    s.count x ≤ K.card := by
  have ho := hw.2 x (hw.1 x hx)
  rw [← ZMod.addOrderOf_coe x (NeZero.ne n)] at ho
  rw [← Finset.card_range (s.count x)]
  apply Finset.card_le_card_of_injOn (fun i : ℕ => i • (x : ZMod n))
  · exact fun i _ => times_mem hk h₁ i
  · exact nsmul_injOn_Iio_addOrderOf.mono fun _ hi => lt_of_lt_of_le (Finset.mem_range.mp hi) ho

lemma stable_cons {n : ℕ} {H : Finset (ZMod n)} {s : List ℕ} {h : ZMod n}
    (x : ℕ) (hst : StableAt (cyclicSpread H s) h) : StableAt (cyclicSpread H (x :: s)) h := by
  intro z hz
  rw [cyclicSpread] at hz ⊢
  rcases Finset.mem_union.mp hz with hz | hz
  · exact Finset.mem_union_left _ (hst _ hz)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨y+h, hst y hy, add_right_comm _ _ _⟩)

/- Each term outside H contributes at least one new sum. Otherwise the
   translation preserving this tail would also preserve the sums after all remaining terms are added. -/
lemma growth {n : ℕ} {K H : Finset (ZMod n)} {s : List ℕ}
    (hs : ∀ x ∈ s, (x : ZMod n) ∈ K)
    (hp : ∀ h ∈ K, StableAt (cyclicSpread H s) h → h ∈ H) :
    H.card + (s.filter fun y : ℕ => !(decide ((y : ZMod n) ∈ H))).length ≤ (cyclicSpread H s).card := by
  induction s with
  | nil => simp [cyclicSpread]
  | cons x s ih =>
    have h₀ := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      (fun h hk hst => hp h hk (stable_cons x hst))
    have sub : cyclicSpread H s ⊆ cyclicSpread H (x :: s) := by
      rw [cyclicSpread]
      exact Finset.subset_union_left
    by_cases hx : (x : ZMod n) ∈ H
    · simpa [hx] using h₀.trans (Finset.card_le_card sub)
    · have ss : cyclicSpread H s ⊂ cyclicSpread H (x :: s) := by
        refine ⟨sub, fun h => hx (hp _ (hs x List.mem_cons_self) ?_)⟩
        intro y hy
        rw [cyclicSpread]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (h hy))
      have hl := Finset.card_lt_card ss
      simp [hx]
      omega

lemma spread_subset {n : ℕ} {K : Finset (ZMod n)} {s : List ℕ}
    (hk : AddClosed K) (hs : ∀ x ∈ s, (x : ZMod n) ∈ K) :
    cyclicSpread {0} s ⊆ K := by
  induction s with
  | nil => simpa [cyclicSpread] using hk.1
  | cons x s ih =>
    have h := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
    rw [cyclicSpread]
    intro z hz
    rcases Finset.mem_union.mp hz with hm | hm
    · exact h hm
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
      exact hk.2 y (h hy) _ (hs x List.mem_cons_self)

lemma extend_by_stable {n : ℕ} {H : Finset (ZMod n)} {s : List ℕ}
    (h₀ : 0 ∈ H) (hst : ∀ h ∈ H, StableAt (cyclicSpread {0} s) h) :
    cyclicSpread H s = cyclicSpread {0} s := by
  ext z
  constructor
  · intro h
    obtain ⟨p, hp, t, ht, rfl⟩ := spread_iff.mp h
    rw [add_comm]
    exact hst p hp _ (spread_iff.mpr ⟨0, Finset.mem_singleton_self _, t, ht, (zero_add _).symm⟩)
  · intro h
    obtain ⟨p, hp, t, ht, rfl⟩ := spread_iff.mp h
    rw [Finset.mem_singleton] at hp
    subst p
    exact spread_iff.mpr ⟨0, h₀, t, ht, rfl⟩

/- A missing sum a excludes the entire translate a-H. -/
lemma gap {n : ℕ} [NeZero n] {H K A : Finset (ZMod n)} {a : ZMod n}
    (hk : AddClosed K) (hu : H ⊆ K) (hv : A ⊆ K) (ha : a ∈ K) (hm : a ∉ A)
    (hst : ∀ h ∈ H, StableAt A h) : A.card + H.card ≤ K.card := by
  let f : ZMod n → ZMod n := fun h => a - h
  have hj : Function.Injective f := fun _ _ h => sub_right_injective h
  have hd : Disjoint A (H.image f) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    exact hm (by simpa only [f, sub_add_cancel] using hst y hy _ hx)
  have he : A ∪ H.image f ⊆ K := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hv h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      simpa only [f, sub_eq_add_neg] using hk.2 _ ha _ (opposite_mem hk (hu hy))
  have h := Finset.card_le_card he
  rwa [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective H hj] at h

lemma many_inside {n : ℕ} [NeZero n] {K : Finset (ZMod n)} {s : List ℕ} {a : ZMod n}
    (hk : AddClosed K) (hs : ∀ x ∈ s, (x : ZMod n) ∈ K)
    (ha : a ∈ K) (hm : a ∉ cyclicSpread {0} s) (hlen : K.card ≤ s.length + 1) :
    ∃ H : Finset (ZMod n), AddClosed H ∧
      2 * H.card ≤ (s.filter fun y : ℕ => decide ((y : ZMod n) ∈ H)).length + 1 := by
  classical
  let A := cyclicSpread ({0} : Finset (ZMod n)) s
  let H := K.filter (StableAt A)
  have hchar (h : ZMod n) : h ∈ H ↔ h ∈ K ∧ StableAt A h := Finset.mem_filter
  have hv : ∀ h ∈ H, StableAt A h := fun h hh => ((hchar h).mp hh).2
  have hu : H ⊆ K := Finset.filter_subset _ K
  have hc : AddClosed H := by
    constructor
    · exact (hchar _).mpr ⟨hk.1, fun y hy => by simpa using hy⟩
    · intro x hx y hy
      refine (hchar _).mpr ⟨hk.2 x (hu hx) y (hu hy), ?_⟩
      intro z hz
      rw [← add_assoc]
      exact hv y hy _ (hv x hx z hz)
  refine ⟨H, hc, ?_⟩
  have hgap := gap hk hu (spread_subset hk hs) ha hm hv
  have he : cyclicSpread H s = A := extend_by_stable hc.1 hv
  have hlow := growth (H := H) hs (fun h hg ht =>
    (hchar h).mpr ⟨hg, by rwa [he] at ht⟩)
  rw [he] at hlow
  have hsum := (List.filter_append_perm (fun y : ℕ => decide ((y : ZMod n) ∈ H)) s).length_eq
  rw [List.length_append] at hsum
  change A.card + H.card ≤ K.card at hgap
  omega

/- Saturation for a bad weak-regular sequence in any subgroup.
   The period subgroup of its sums either gives all required sums directly
   or contains so many terms that deleting one entire multiplicity permits
   induction in the period subgroup. -/
lemma saturated {n : ℕ} [NeZero n] {K : Finset (ZMod n)} {s : List ℕ}
    (hk : AddClosed K) (hs : ∀ x ∈ s, (x : ZMod n) ∈ K)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s)
    (hlen : K.card ≤ s.length + 1) (a : ZMod n) (ha : a ∈ K) :
    ∃ t : List ℕ, t.Sublist s ∧ (t.sum : ZMod n) = a := by
  suffices a ∈ cyclicSpread {0} s by
    obtain ⟨p, hp, t, ht, he⟩ := spread_iff.mp this
    rw [Finset.mem_singleton] at hp
    exact ⟨t, ht, by simpa [hp] using he.symm⟩
  by_contra hm
  obtain ⟨H, hH, hmany⟩ := many_inside hk hs ha hm hlen
  let f := fun y : ℕ => decide ((y : ZMod n) ∈ H)
  let u := s.filter f
  change 2 * H.card ≤ u.length + 1 at hmany
  have hpos := Finset.card_pos.mpr (show H.Nonempty from ⟨0, hH.1⟩)
  have hu : ∀ x ∈ u, (x : ZMod n) ∈ H :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil u (show u ≠ [] from by
    intro h
    rw [h, List.length_nil] at hmany
    omega)
  obtain ⟨hwu, hbu⟩ := filter_bad f hw hb
  have hc : u.count x ≤ H.card := count_bound hwu hx hH (hu x hx)
  have hcx := List.count_pos_iff.mpr hx
  have he := omit_length u x
  have hlt : (omitTerm u x).length < s.length := by
    have hle : u.length ≤ s.length := List.length_filter_le f s
    omega
  obtain ⟨hwt, hbt⟩ := filter_bad (fun y => !(y == x)) hwu hbu
  have hsub : (omitTerm u x).Sublist u := List.filter_sublist
  have hae : -((u.count x : ZMod n) * x) ∈ H := by
    rw [← nsmul_eq_mul]
    exact opposite_mem hH (times_mem hH (hu x hx) _)
  obtain ⟨t, ht, hz⟩ := saturated (s := omitTerm u x) hH
    (fun y hy => hu y (hsub.subset hy)) hwt hbt (by omega) _ hae
  exact hbu (join_all hx ht hz)
termination_by s.length

lemma numerous {n x : ℕ} [NeZero n] {s : List ℕ} (hx : x ∈ s)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s) :
    s.length + 2 ≤ n + s.count x := by
  by_contra! h
  obtain ⟨hw', hb'⟩ := filter_bad (fun y => !(y == x)) hw hb
  have hlen : (Finset.univ : Finset (ZMod n)).card ≤ (omitTerm s x).length + 1 := by
    rw [Finset.card_univ, ZMod.card]
    have := omit_length s x
    omega
  obtain ⟨t, ht, hz⟩ := saturated (s := omitTerm s x)
    ⟨Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _⟩
    (fun _ _ => Finset.mem_univ _) hw' hb' hlen
    (-((s.count x : ZMod n) * x)) (Finset.mem_univ _)
  exact hb (join_all hx ht hz)

/- Elementary consequences of the ceiling, with no real-number rounding. -/
lemma below_ceiling {m k : ℕ} (hk : k < ceilTwiceSqrt m) : k*k < 4*m := by
  unfold ceilTwiceSqrt at hk
  dsimp only at hk
  split at hk
  · have := Nat.sqrt_le (4*m)
    exact lt_of_lt_of_le (Nat.mul_self_lt_mul_self hk) this
  · rename_i h
    have hle : k ≤ Nat.sqrt (4*m) := by omega
    exact lt_of_le_of_lt (Nat.mul_self_le_mul_self hle)
      (lt_of_le_of_ne (Nat.sqrt_le _) h)

lemma ceiling_estimate (n : ℕ) : 2 * ceilTwiceSqrt (n+1) ≤ n + 6 := by
  by_contra! hn
  let C := ceilTwiceSqrt (n+1)
  change n+6 < 2*C at hn
  have hsm := below_ceiling (m := n+1) (k := C-1) (by change C-1 < C; omega)
  have hle := Nat.mul_self_le_mul_self (show n+5 ≤ 2*(C-1) by omega)
  nlinarith [sq_nonneg ((n : ℤ)-3)]

lemma small_product {n a b : ℕ} (h : a+b < ceilTwiceSqrt (n+1)) : a*b ≤ n := by
  have hsm := below_ceiling h
  rcases le_total a b with hab | hba
  · have ht : a + (b-a) = b := Nat.add_sub_of_le hab
    rw [← ht] at hsm ⊢
    nlinarith
  · have ht : b + (a-b) = a := Nat.add_sub_of_le hba
    rw [← ht] at hsm ⊢
    nlinarith

lemma long_generator {n x : ℕ} [NeZero n] {s : List ℕ} (hx : x ∈ s)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s)
    (hl : 3*n ≤ 2*s.length+4) :
    Nat.Coprime x n ∧ s.count x < n := by
  have hlarge := numerous hx hw hb
  have hs := smaller_order hx hw hb
  have hdiv := Nat.div_mul_le_self n (n.gcd x)
  have hg : 0 < n.gcd x := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
  have hg1 : n.gcd x = 1 := by
    by_contra h
    have : 2 ≤ n.gcd x := by omega
    have := Nat.mul_le_mul_left (n / n.gcd x) this
    omega
  rw [hg1, Nat.div_one] at hs
  exact ⟨Nat.coprime_iff_gcd_eq_one.mpr ((Nat.gcd_comm x n).trans hg1), hs⟩

lemma at_most_two {n : ℕ} [NeZero n] {s : List ℕ}
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s)
    (hl : 3*n ≤ 2*s.length+4)
    {x y z : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (h : x ≠ y) :
    z = x ∨ z = y := by
  by_contra! hn
  have hey : (omitTerm s x).count y = s.count y := List.count_filter (by simp [Ne.symm h])
  have hez : (omitTerm (omitTerm s x) y).count z = s.count z := by
    unfold omitTerm
    rw [List.count_filter (by simp [hn.2]), List.count_filter (by simp [hn.1])]
  have hzle : (omitTerm (omitTerm s x) y).count z ≤ (omitTerm (omitTerm s x) y).length :=
    List.count_le_length
  have h₁ := omit_length s x
  have h₂ := omit_length (omitTerm s x) y
  have ha := numerous hx hw hb
  have hb' := numerous hy hw hb
  have hc := numerous hz hw hb
  omega

lemma two_terms {n : ℕ} [NeZero n] {s : List ℕ} (hn : 3 ≤ n)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s)
    (hl : 3*n ≤ 2*s.length+4) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ s.length ≤ s.count x + s.count y := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s (by intro h; simp [h] at hl; omega)
  have hv := (long_generator hx hw hb hl).2
  have hlen := omit_length s x
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (omitTerm s x) (by
    intro h
    rw [h, List.length_nil] at hlen
    omega)
  simp [omitTerm] at hy
  have h : x ≠ y := Ne.symm hy.2
  refine ⟨x, hx, y, hy.1, h, ?_⟩
  have hsub : s.Subperm (List.replicate (s.count x) x ++ List.replicate (s.count y) y) := by
    apply List.subperm_ext_iff.mpr
    intro z hz
    rcases at_most_two hw hb hl hx hy.1 hz h with rfl | rfl <;> simp [List.count_replicate]
  simpa using hsub.length_le

lemma forbidden_multiple {n x y m : ℕ} {s : List ℕ} (hx : x ∈ s)
    (hxy : x ≠ y) (hb : ¬fullMultiplicityZeroSum n s) (hm : m < n)
    (he : (m : ZMod n) * y = (s.count x : ZMod n) * x) : m < n - s.count y := by
  by_contra! h
  apply hb
  apply join_all (t := List.replicate (n-m) y) hx
  · have hp : (List.replicate (n-m) y).Subperm (omitTerm s x) := by
      apply List.subperm_iff_count.mpr
      intro z
      by_cases hzy : y = z
      · subst z
        have hc : (omitTerm s x).count y = s.count y :=
          List.count_filter (by simp [Ne.symm hxy])
        rw [hc]
        simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte]
        omega
      · simp [List.count_replicate, hzy]
    obtain ⟨t, ht, hs⟩ := hp
    rwa [List.perm_replicate.mp ht] at hs
  · rw [List.sum_replicate, smul_eq_mul, Nat.cast_mul, Nat.cast_sub hm.le, ZMod.natCast_self,
      zero_sub, neg_mul, he]

lemma small_multiple {n x y : ℕ} [NeZero n] {s : List ℕ} (hx : x ∈ s)
    (hxy : x ≠ y) (hb : ¬fullMultiplicityZeroSum n s) (hcy : y.Coprime n) :
    ∃ m < n - s.count y, (m : ZMod n) * y = (s.count x : ZMod n) * x := by
  let v := ZMod.unitOfCoprime y hcy
  let t := ((s.count x : ZMod n) * x) * (↑v⁻¹ : ZMod n)
  have he : (t.val : ZMod n) * y = (s.count x : ZMod n) * x := by
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime y hcy]
    change ((s.count x : ZMod n) * x) * (↑v⁻¹ : ZMod n) * ↑v = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  exact ⟨t.val, forbidden_multiple hx hxy hb (ZMod.val_lt _) he, he⟩

lemma determinant {n x y a b m c : ℕ} (hu : IsUnit (x : ZMod n)) (hv : IsUnit (y : ZMod n))
    (h₁ : (m : ZMod n) * y = -(a : ZMod n) * x)
    (h₂ : (c : ZMod n) * x = -(b : ZMod n) * y) :
    n ∣ a*b - m*c := by
  have he : (a : ZMod n) * b = (m : ZMod n) * c := by
    apply (hu.mul hv).mul_right_cancel
    calc
      _ = (-(a : ZMod n)*x) * (-(b : ZMod n)*y) := by ring
      _ = ((m : ZMod n)*y) * ((c : ZMod n)*x) := by rw [h₁, h₂]
      _ = _ := by ring
  by_cases h : m*c ≤ a*b
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_mul, he, sub_self]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    exact dvd_zero _

lemma coefficient {n x y a m : ℕ} (hv : IsUnit (y : ZMod n))
    (hs : (m : ZMod n) * y = -(a : ZMod n) * x) (h : m = 1) : a.Coprime n := by
  rw [h, Nat.cast_one, one_mul] at hs
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hv
  rw [hs, mul_assoc] at hu
  apply (ZMod.isUnit_iff_coprime _ _).mp
  exact (IsUnit.neg_iff _).mp (IsUnit.of_mul_eq_one _ hu)

lemma positive_coeff {n x y m k : ℕ} (hu : IsUnit (x : ZMod n)) (hk : 0 < k) (hkn : k < n)
    (he : (m : ZMod n)*y = (k : ZMod n)*x) : 0 < m := by
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at he
  have hz := hu.mul_right_cancel (show (k : ZMod n) * x = 0 * (x : ZMod n) by simpa using he.symm)
  exact (not_le.mpr hkn) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).mp hz))

/- The determinant restricts every sufficiently long bad sequence. The final
   two implications retain the information needed at the exceptional orders. -/
lemma obstruction {n : ℕ} [NeZero n] {s : List ℕ} (hn : 3 ≤ n)
    (hw : weakRegular n s) (hb : ¬fullMultiplicityZeroSum n s)
    (hl : 3*n ≤ 2*s.length+4) :
    ∃ a b m c : ℕ, a+b+s.length ≤ 2*n ∧ 0 < m ∧ 0 < c ∧ n+m*c ≤ a*b ∧
      (m=1 → a.Coprime n) ∧ (c=1 → b.Coprime n) := by
  obtain ⟨x, hx, y, hy, hxy, hsum⟩ := two_terms hn hw hb hl
  obtain ⟨hxU, hxlt⟩ := long_generator hx hw hb hl
  obtain ⟨hyU, hylt⟩ := long_generator hy hw hb hl
  obtain ⟨m, hm, hm'⟩ := small_multiple hx hxy hb hyU
  obtain ⟨c, hc, hc'⟩ := small_multiple hy (Ne.symm hxy) hb hxU
  let a := n - s.count x
  let b := n - s.count y
  have hlt : m*c < a*b := by
    rw [mul_comm a]
    exact Nat.mul_lt_mul_of_lt_of_lt hm hc
  have hu := (ZMod.isUnit_iff_coprime x n).mpr hxU
  have hv := (ZMod.isUnit_iff_coprime y n).mpr hyU
  have hm₁ := positive_coeff hu (List.count_pos_iff.mpr hx) hxlt hm'
  have hc₁ := positive_coeff hv (List.count_pos_iff.mpr hy) hylt hc'
  have he₁ : (m : ZMod n) * y = -(a : ZMod n)*x := by
    rw [hm', show a = n - s.count x from rfl, Nat.cast_sub hxlt.le,
      ZMod.natCast_self, zero_sub, neg_neg]
  have he₂ : (c : ZMod n) * x = -(b : ZMod n)*y := by
    rw [hc', show b = n - s.count y from rfl, Nat.cast_sub hylt.le,
      ZMod.natCast_self, zero_sub, neg_neg]
  have hp := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (determinant hu hv he₁ he₂)
  exact ⟨a, b, m, c, by unfold a b; omega, hm₁, hc₁, by omega,
    coefficient hv he₁, coefficient hu he₂⟩

/- This proves the upper bound (1.2) for all cyclic groups, independently
   of the cited result. -/
lemma cyclic_upper (n : ℕ) (hn : 3 ≤ n) :
    invariantBound n (2*n-ceilTwiceSqrt (n+1)+1) := by
  let _ : NeZero n := ⟨by omega⟩
  intro s hl hw
  by_contra hb
  have he := ceiling_estimate n
  obtain ⟨a, b, m, c, hsum, hm, hc, hle, _, _⟩ := obstruction hn hw hb (by omega)
  have hprod := small_product (show a+b < ceilTwiceSqrt (n+1) by omega)
  have := Nat.mul_pos hm hc
  omega

/- Bézout construction in the residue ring. -/
lemma bezout_mod {a b : ℕ} (n : ℕ) (h : a.gcd b = 1) :
    ∃ u v : ZMod n, u*a + v*b = 1 := by
  have hz : IsCoprime (a : ℤ) (b : ℤ) := (Nat.coprime_iff_gcd_eq_one.mpr h).isCoprime
  change IsCoprime (a : ZMod n) (b : ZMod n)
  simpa using hz.map (Int.castRingHom (ZMod n))

lemma short_nonzero {n a : ℕ} (ha : 0 < a) (hl : a < n) : (a : ZMod n) ≠ 0 :=
  fun h => not_le.mpr hl (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp h))

lemma make_generator {n a b i j : ℕ} [NeZero n]
    (he : a*b = n+i*j) (hi : 0 < i) (hlt : b+i < n)
    (hai : a.gcd i = 1) (hbj : b.gcd j = 1) :
    ∃ z : ℕ, z < n ∧ z ≠ 1 ∧ z.Coprime n ∧
      (b : ZMod n)*z = -(i : ZMod n) ∧ (j : ZMod n)*z = -(a : ZMod n) := by
  have hab : (a : ZMod n) * b = (i : ZMod n) * j := by
    simpa only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add] using
      congrArg (fun r : ℕ => (r : ZMod n)) he
  obtain ⟨u, v, huv⟩ := bezout_mod n hbj
  let z : ZMod n := -u*i - v*a
  have hb : b*z = -(i : ZMod n) := by
    dsimp only [z]
    linear_combination -v * hab - i * huv
  have hj : j*z = -(a : ZMod n) := by
    dsimp only [z]
    linear_combination u * hab - a * huv
  have hne : z ≠ 1 := by
    intro hz
    rw [hz, mul_one] at hb
    exact short_nonzero (by omega) hlt (by rw [Nat.cast_add, hb, neg_add_cancel])
  have hu : IsUnit z := by
    obtain ⟨r, s, hrs⟩ := bezout_mod n hai
    apply IsUnit.of_mul_eq_one_right (-(r*j + s*b))
    linear_combination hrs - r*hj - s*hb
  refine ⟨z.val, z.val_lt, ?_, ?_, ?_, ?_⟩
  · intro h; exact hne (by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_one])
  · exact (ZMod.isUnit_iff_coprime _ _).mp (by rwa [ZMod.natCast_zmod_val])
  · rwa [ZMod.natCast_zmod_val]
  · rwa [ZMod.natCast_zmod_val]

def pairList (p q z : ℕ) : List ℕ := List.replicate p 1 ++ List.replicate q z

lemma pair_count (p q z x : ℕ) :
    (pairList p q z).count x = (if 1 = x then p else 0) + (if z = x then q else 0) := by
  simp [pairList, List.count_replicate]

lemma pair_regular {p q n z : ℕ} (hn : 1 < n) (hp : p ≤ n) (hq : q ≤ n)
    (hz : z < n) (hne : z ≠ 1) (hu : z.Coprime n) :
    weakRegular n (pairList p q z) := by
  constructor
  · intro x hx
    have h := List.count_pos_iff.mpr hx
    rw [pair_count] at h
    split_ifs at h <;> omega
  · intro x _
    rw [pair_count]
    by_cases h : x = 1
    · subst x
      simpa [hne] using hp
    · by_cases h' : x = z
      · subst x
        simpa [Ne.symm hne, hu.symm.gcd_eq_one] using hq
      · simp [Ne.symm h, Ne.symm h']

lemma pair_witness {p q n z : ℕ} (_hne : z ≠ 1) (h : fullMultiplicityZeroSum n (pairList p q z)) :
    ∃ x ≤ p, ∃ y ≤ q, (x = p ∨ y = q) ∧ (x : ZMod n) + y*z = 0 := by
  obtain ⟨t, ht, _, hz, u, hu, he⟩ := h
  obtain ⟨l, r, rfl, hl, hr⟩ := List.sublist_append_iff.mp ht
  obtain ⟨x, hx, rfl⟩ := List.sublist_replicate_iff.mp hl
  obtain ⟨y, hy, rfl⟩ := List.sublist_replicate_iff.mp hr
  refine ⟨x, hx, y, hy, ?_, ?_⟩
  · change (pairList x y z).count u = _ at he
    rw [pair_count, pair_count] at he
    rw [pair_count] at hu
    split_ifs at * <;> omega
  · have hcast := (ZMod.natCast_eq_zero_iff _ n).mpr (Nat.dvd_of_mod_eq_zero hz)
    simpa [List.sum_replicate, smul_eq_mul] using hcast

lemma pair_lower {n a b i j : ℕ} (hn : 3 ≤ n) (hi : 0 < i) (hj : 0 < j)
    (he : a*b = n+i*j) (hia : i < a) (han : a < n) (hjb : j < b) (hbn : b < n)
    (hbi : b+i < n) (hai : a.gcd i = 1) (hbj : b.gcd j = 1) :
    ∀ l ≤ 2*n-(a+b), ¬invariantBound n l := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨z, hz, hne, hu, hb, hja⟩ := make_generator he hi hbi hai hbj
  intro l hl hf
  have hl' : l ≤ (pairList (n-a) (n-b) z).length := by
    simp only [pairList, List.length_append, List.length_replicate]
    omega
  obtain ⟨x, hx, y, hy, hs, hsum⟩ :=
    pair_witness hne (hf _ hl' (pair_regular (by omega) (by omega) (by omega) hz hne hu))
  rcases hs with rfl | rfl
  · rw [Nat.cast_sub han.le, ZMod.natCast_self] at hsum
    apply short_nonzero (a := y+j) (n := n) (by omega) (by omega)
    apply ((ZMod.isUnit_iff_coprime _ _).mpr hu).mul_right_cancel
    rw [Nat.cast_add, add_mul, hja, zero_mul]
    linear_combination hsum
  · rw [Nat.cast_sub hbn.le, ZMod.natCast_self] at hsum
    apply short_nonzero (a := x+i) (n := n) (by omega) (by omega)
    rw [Nat.cast_add]
    linear_combination hsum + hb

theorem cyclic_result_2 : Audit.A6964.claim_2 := by
  intro n a b i j hn _ _ hi hj hsum he hia han hjb hbn hbi hai hbj
  refine ⟨cyclic_upper n hn, fun l hl => ?_⟩
  exact pair_lower hn hi hj he hia han hjb hbn hbi hai hbj l (by omega)

/- The ceiling and the product criterion used for the main theorem. -/
lemma ceiling_square (m : ℕ) : 4*m ≤ ceilTwiceSqrt m * ceilTwiceSqrt m := by
  unfold ceilTwiceSqrt
  dsimp only
  split
  · rename_i h
    exact h.ge
  · exact (Nat.lt_succ_sqrt (4*m)).le

lemma ceiling_exact {m k : ℕ} (hk : 0 < k) (h₁ : (k-1)*(k-1) < 4*m)
    (h₂ : 4*m ≤ k*k) : ceilTwiceSqrt m = k := by
  apply le_antisymm
  · by_contra! h; exact not_le.mpr (below_ceiling h) h₂
  · by_contra! h
    have hle := Nat.mul_self_le_mul_self (show ceilTwiceSqrt m ≤ k-1 by omega)
    exact not_le.mpr h₁ ((ceiling_square m).trans hle)

lemma prod_gap (a b : ℕ) : 4*(a*b) ≤ (a+b)*(a+b) := by
  rcases le_total a b with hab | hba
  · have ht : a + (b-a) = b := Nat.add_sub_of_le hab
    rw [← ht]; nlinarith
  · have ht : b + (a-b) = a := Nat.add_sub_of_le hba
    rw [← ht]; nlinarith

lemma sum_tight {a b d : ℕ} (hd : 3 ≤ d) (hs : a+b ≤ 2*d)
    (hp : d*d ≤ a*b+2) :
    (a = d ∧ b = d) ∨ (a+1 = d ∧ b = d+1) ∨ (a = d+1 ∧ b+1 = d) := by
  have he : a+b = 2*d := by
    by_contra h
    have h₁ := (prod_gap a b).trans (Nat.mul_self_le_mul_self (show a+b ≤ 2*d-1 by omega))
    have h₂ : 2*d-1+1 = 2*d := by omega
    nlinarith [congrArg (fun t : ℕ => t*t) h₂]
  by_contra! h
  have ht : a+4 ≤ b ∨ b+4 ≤ a := by omega
  rcases ht with h₁ | h₁
  · have h₂ := Nat.mul_self_le_mul_self (show 4 ≤ b-a by omega)
    have h₃ := congrArg (fun t : ℕ => t*t) (show a+(b-a) = b by omega)
    have h₄ := congrArg (fun t : ℕ => t*t) he
    nlinarith [Nat.mul_sub_left_distrib a b a]
  · have h₂ := Nat.mul_self_le_mul_self (show 4 ≤ a-b by omega)
    have h₃ := congrArg (fun t : ℕ => t*t) (show b+(a-b) = a by omega)
    have h₄ := congrArg (fun t : ℕ => t*t) he
    nlinarith [Nat.mul_sub_left_distrib b a b]

lemma special_ceiling {n d : ℕ} (hd : 3 ≤ d) (he : d*d = n+3) :
    ceilTwiceSqrt (n+1) = 2*d := by
  apply ceiling_exact (by omega)
  · have h := congrArg (fun t : ℕ => t*t) (show 2*d-1+1 = 2*d by omega)
    nlinarith
  · nlinarith

lemma no_common {a n p : ℕ} (hp : 1 < p) (ha : p ∣ a) (hn : p ∣ n) : ¬a.Coprime n := by
  intro hc
  have h := Nat.dvd_gcd ha hn
  rw [hc.gcd_eq_one] at h
  exact (not_le.mpr hp) (Nat.le_of_dvd Nat.one_pos h)

lemma special_upper {n d : ℕ} (hd : 9 ≤ d) (he : d*d = n+3)
    (h₃ : 3 ∣ d) (h₂ : d%2 = 1) :
    invariantBound n (2*n-2*d) := by
  have h₀ : 4*d ≤ n+4 := by nlinarith
  have hn : 3 ≤ n := by omega
  let _ : NeZero n := ⟨by omega⟩
  intro s hl hw
  by_contra hb
  obtain ⟨a, b, m, c, hsum, hm, hc, hle, ha, hb'⟩ := obstruction hn hw hb (by omega)
  have hpos := Nat.mul_pos hm hc
  have hpair := sum_tight (d := d) (a := a) (b := b) (by omega) (by omega) (by omega)
  have hab : a*b ≤ d*d := by
    have hu := (prod_gap a b).trans (Nat.mul_self_le_mul_self (show a+b ≤ 2*d by omega))
    nlinarith
  have hsmall : m=1 ∨ c=1 := by
    by_contra! h
    have := Nat.mul_le_mul (show 2 ≤ m by omega) (show 2 ≤ c by omega)
    omega
  have hn₃ : 3 ∣ n := by have := dvd_mul_of_dvd_left h₃ d; omega
  have hn₂ : 2 ∣ n := by
    have hmod : (d*d)%2 = 1 := by rw [Nat.mul_mod, h₂]
    omega
  rcases hpair with ⟨rfl, rfl⟩ | hpair
  · rcases hsmall with h | h
    · exact no_common (by decide : 1 < 3) h₃ hn₃ (ha h)
    · exact no_common (by decide : 1 < 3) h₃ hn₃ (hb' h)
  · rcases hsmall with h | h
    · exact no_common (by decide : 1 < 2) (by omega) hn₂ (ha h)
    · exact no_common (by decide : 1 < 2) (by omega) hn₂ (hb' h)

/- The boundary order 6 needs its own argument: an element of order 3
   may still occur twice. Opposite residues cannot both occur. -/
lemma six_options {s : List ℕ} (hw : weakRegular 6 s)
    (hb : ¬fullMultiplicityZeroSum 6 s) (hl : 6 ≤ s.length) {x : ℕ} (hx : x ∈ s) :
    2 ≤ s.count x ∧ s.count x < 6 ∧
    (x=1 ∨ x=5 ∨ ((x=2 ∨ x=4) ∧ s.count x=2)) := by
  have hx' := hw.1 x hx
  have h₁ := numerous hx hw hb
  have h₂ := smaller_order hx hw hb
  interval_cases x <;> norm_num at h₂ ⊢ <;> omega

lemma no_opposite {s : List ℕ} (hb : ¬fullMultiplicityZeroSum 6 s)
    {x y : ℕ} (hx : x ∈ s) (hne : x ≠ y) (h : x+y=6) (hc : s.count x ≤ s.count y) :
    False := by
  apply hb
  apply join_all (t := List.replicate (s.count x) y) hx
  · have hp : (List.replicate (s.count x) y).Subperm (omitTerm s x) := by
      apply List.subperm_iff_count.mpr
      intro z
      by_cases hzy : y = z
      · subst z
        have he : (omitTerm s x).count y = s.count y :=
          List.count_filter (by simp [Ne.symm hne])
        rwa [List.count_replicate_self, he]
      · simp [List.count_replicate, hzy]
    obtain ⟨t, ht, hs⟩ := hp
    rwa [List.perm_replicate.mp ht] at hs
  · have he : (x : ZMod 6)+y=0 := by rw [← Nat.cast_add, h, ZMod.natCast_self]
    rw [List.sum_replicate, smul_eq_mul, Nat.cast_mul, eq_neg_iff_add_eq_zero,
      ← mul_add, add_comm (y : ZMod 6), he, mul_zero]

lemma even_six {s : List ℕ} (hb : ¬fullMultiplicityZeroSum 6 s)
    {x y : ℕ} (hx : x ∈ s) (h : x=2 ∨ x=4) (h' : y=1 ∨ y=5)
    (hc : s.count x = 2) (hd : 4 ≤ s.count y) : False := by
  have hcp : y.Coprime 6 := by rcases h' with rfl | rfl <;> decide
  obtain ⟨m, hm, he⟩ := small_multiple hx (show x ≠ y by omega) hb hcp
  rw [hc] at he
  have h₁ : m=0 ∨ m=1 := by omega
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> rcases h₁ with rfl | rfl <;>
    exact (by decide : ¬_) he

lemma six_upper : invariantBound 6 6 := by
  intro s hl hw
  by_contra hb
  have opt := fun x hx => @six_options s hw hb hl x hx
  have opp : ∀ x ∈ s, ∀ y ∈ s, x+y ≠ 6 := by
    intro x hx y hy h
    have hx' := opt x hx
    have hne : x ≠ y := by omega
    rcases le_total (s.count x) (s.count y) with h₁ | h₁
    · exact no_opposite hb hx hne h h₁
    · exact no_opposite hb hy (Ne.symm hne) (by omega) h₁
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s (by intro h; simp [h] at hl)
  have hx' := opt x hx
  have he := omit_length s x
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil (omitTerm s x) (by
    intro h; rw [h, List.length_nil] at he; omega)
  simp [omitTerm] at hy
  have hy' := opt y hy.1
  have hxy := opp x hx y hy.1
  have hsub : s.Subperm (List.replicate (s.count x) x ++ List.replicate (s.count y) y) := by
    apply List.subperm_ext_iff.mpr
    intro z hz
    have hz' := opt z hz
    have hxz := opp x hx z hz
    have hyz := opp y hy.1 z hz
    have : z = x ∨ z = y := by omega
    rcases this with rfl | rfl <;> simp [List.count_replicate]
  have hs : s.length ≤ s.count x + s.count y := by simpa using hsub.length_le
  by_cases h : x=2 ∨ x=4
  · exact even_six (y := y) hb hx h (by omega) (by omega) (by omega)
  · exact even_six (y := x) hb hy.1 (by omega) (by omega) (by omega) (by omega)

/- Split the excess by moving a prime common to a and D to the second
   factor at each step. This includes all powers of each such prime. -/
lemma factor_excess {a b D : ℕ} (hD : 0 < D) (hg : (a.gcd b).Coprime D) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ D = i*j ∧ a.Coprime i ∧ b.Coprime j := by
  by_cases hc : a.Coprime D
  · exact ⟨D, 1, hD, by decide, (mul_one _).symm, hc, Nat.coprime_one_right _⟩
  obtain ⟨p, hp, hpa, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hpb : b.Coprime p := by
    apply Nat.Coprime.symm
    exact hp.coprime_iff_not_dvd.mpr fun h =>
      no_common hp.one_lt (Nat.dvd_gcd hpa h) hpd hg
  have hmul := Nat.mul_div_cancel' hpd
  have hpos := Nat.div_pos (Nat.le_of_dvd hD hpd) hp.pos
  have hlt := Nat.div_lt_self hD hp.one_lt
  obtain ⟨i, j, hi, hj, he, h₁, h₂⟩ :=
    factor_excess (D := D/p) hpos (hg.of_dvd_right (Nat.div_dvd_of_dvd hpd))
  refine ⟨i, p*j, hi, Nat.mul_pos hp.pos hj, ?_, h₁, hpb.mul_right h₂⟩
  rw [he] at hmul
  rw [← hmul]
  ac_rfl
termination_by D

lemma one_kind {n : ℕ} (hn : 3 ≤ n) (l : ℕ) (hl : l < n) : ¬invariantBound n l := by
  intro h
  have hlen : l ≤ (pairList (n-1) 0 0).length := by simp [pairList]; omega
  have hw : weakRegular n (pairList (n-1) 0 0) := by
    constructor
    · intro x hx
      simp [pairList] at hx
      omega
    · intro x _
      rw [pair_count]
      by_cases he : 1 = x
      · subst x
        simp
      · simp [he]
  obtain ⟨t, ht, hne, hz, _⟩ := h _ hlen hw
  simp only [pairList, List.replicate_zero, List.append_nil] at ht
  obtain ⟨u, hu, rfl⟩ := List.sublist_replicate_iff.mp ht
  simp [List.sum_replicate, smul_eq_mul, Nat.mod_eq_of_lt (show u < n by omega)] at hz
  exact hne (by rw [hz, List.replicate_zero])

lemma special_lower {n d : ℕ} (hd : 9 ≤ d) (he : d*d = n+3)
    (h₃ : 3 ∣ d) (h₂ : d%2 = 1) :
    ∀ l < 2*n-2*d, ¬invariantBound n l := by
  have hn : 2*d+1 ≤ n := by nlinarith
  have hg : (d.gcd (d+1)).Coprime (d+3) := by simp
  obtain ⟨i, j, hi, hj, hij, hai, hbj⟩ := factor_excess (by omega) hg
  have hi₂ : 2 ≤ i := by
    by_contra! h
    have : i=1 := by omega
    rw [this, one_mul] at hij
    exact no_common (by decide : 1 < 2) (by omega) (by omega) hbj
  have hj₂ : 2 ≤ j := by
    by_contra! h
    have : j=1 := by omega
    rw [this, mul_one] at hij
    exact no_common (by decide : 1 < 3) h₃ (by omega) hai
  have hil := Nat.mul_le_mul_left i hj₂
  have hjl := Nat.mul_le_mul_right j hi₂
  intro l hl
  exact pair_lower (a := d) (b := d+1) (by omega) hi hj (by nlinarith)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hai.gcd_eq_one hbj.gcd_eq_one l (by omega)

lemma special_value {n : ℕ} (hs : specialOrder n) :
    invariantEquals n (2*n-ceilTwiceSqrt (n+1)) := by
  obtain ⟨t, ht, he⟩ := hs
  let d := 6*t-3
  have h₃ : 3 ∣ d := by unfold d; omega
  have h₂ : d%2 = 1 := by unfold d; omega
  have hd : 3 ≤ d := by unfold d; omega
  have ht' : d*d = n+3 := by
    change n = d^2-3 at he
    rw [pow_two] at he
    have := Nat.mul_self_le_mul_self hd
    omega
  rw [special_ceiling hd ht']
  by_cases h : d=3
  · rw [h] at ht' ⊢
    have : n=6 := by omega
    rw [this]
    exact ⟨six_upper, one_kind (n := 6) (by decide)⟩
  · have hbig : 9 ≤ d := by unfold d at *; omega
    exact ⟨special_upper hbig ht' h₃ h₂, special_lower hbig ht' h₃ h₂⟩

lemma small_factor {n a b D i : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hs : a+b = ceilTwiceSqrt (n+1)) (he : a*b = n+D)
    (hi : i ≤ D) (hc : a.Coprime i) : i < a := by
  have hsmall := small_product (show a+(b-1) < ceilTwiceSqrt (n+1) by omega)
  have hsub : a*(b-1) + a = a*b := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  by_contra! h
  have heq : i = a := by omega
  rw [heq] at hc
  exact ne_of_gt ha ((Nat.coprime_self a).mp hc)

lemma good_pair {n a b D : ℕ} (hn : 5 ≤ n)
    (hs : a+b = ceilTwiceSqrt (n+1)) (he : a*b = n+D) (hD : 0 < D)
    (hg : (a.gcd b).Coprime D) :
    invariantEquals n (2*n-ceilTwiceSqrt (n+1)+1) := by
  have hbound := ceiling_estimate n
  have ha : 1 < a := by
    by_contra! h
    have := Nat.mul_le_mul_right b h
    omega
  have hb : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    omega
  obtain ⟨i, j, hi, hj, hij, h₁, h₂⟩ := factor_excess hD hg
  have hia := small_factor ha hb hs he (show i ≤ D by
    rw [hij]; exact Nat.le_mul_of_pos_right _ hj) h₁
  have hjb := small_factor hb ha (by rwa [add_comm]) (by rwa [mul_comm])
    (show j ≤ D by rw [hij]; exact Nat.le_mul_of_pos_left _ hi) h₂
  exact cyclic_result_2 n a b i j (by omega) (by omega) (by omega) hi hj hs
    (by omega) hia (by omega) hjb (by omega) (by omega) h₁.gcd_eq_one h₂.gcd_eq_one

lemma shift_coprime {a b D r : ℕ} (h : b-a = r) (hc : a.Coprime r ∨ D.Coprime r) :
    (a.gcd b).Coprime D := by
  have hd : a.gcd b ∣ r := h ▸ Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
  rcases hc with ha | hD
  · have hg := (ha.of_dvd_left (Nat.gcd_dvd_left a b)).eq_one_of_dvd hd
    rw [hg]
    exact Nat.coprime_one_left D
  · exact hD.symm.of_dvd_left hd

/- Choose a pair of minimum sum already admitting the required split.
   When the central pair fails, shifting by one or two suffices. -/
lemma even_value {n d : ℕ} (hn : 5 ≤ n) (hns : ¬specialOrder n)
    (hs : 2*d = ceilTwiceSqrt (n+1)) :
    invariantEquals n (2*n-ceilTwiceSqrt (n+1)+1) := by
  have hsq := ceiling_square (n+1)
  rw [← hs] at hsq
  have hp : n+1 ≤ d*d := by nlinarith
  have hd : 3 ≤ d := by
    by_contra! h
    have := Nat.mul_self_le_mul_self (show d ≤ 2 by omega)
    omega
  let D := d*d-n
  have he : d*d = n+D := by unfold D; omega
  have hD : 0 < D := by omega
  by_cases hc : d.Coprime D
  · exact good_pair hn (by omega : d+d = _) he hD (by simpa using hc)
  have hD₂ : 2 ≤ D := by
    by_contra! h
    have : D=1 := by omega
    rw [this] at hc
    exact hc (Nat.coprime_one_right d)
  by_cases h : d%2=0 ∨ D%2=0
  · have hmul : (d-1)*(d+1) = n+(D-1) := by
      have := congrArg (fun t : ℕ => t*(d+1)) (show d-1+1=d by omega)
      nlinarith [show D-1+1 = D by omega]
    apply good_pair hn (by omega : d-1+(d+1)=_) hmul (by omega)
    apply shift_coprime (r := 2) (by omega)
    rcases h with h | h
    · exact Or.inl (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    · exact Or.inr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  · have hD₅ : 5 ≤ D := by
      by_contra! hsmall
      have hD₃ : D=3 := by omega
      have hd₃ : 3 ∣ d := by
        rw [hD₃, Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd] at hc
        exact not_not.mp hc
      apply hns
      refine ⟨(d+3)/6, by omega, ?_⟩
      rw [show 6*((d+3)/6)-3 = d by omega, pow_two]
      omega
    have hmul : (d-2)*(d+2) = n+(D-4) := by
      have := congrArg (fun t : ℕ => t*(d+2)) (show d-2+2=d by omega)
      nlinarith [show D-4+4 = D by omega]
    apply good_pair hn (by omega : d-2+(d+2)=_) hmul (by omega)
    apply shift_coprime (r := 4) (by omega)
    have hu : (d-2).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    exact Or.inl (hu.mul_right hu)

lemma ordinary_value {n : ℕ} (hn : 3 ≤ n) (hns : ¬specialOrder n) :
    invariantEquals n (2*n-ceilTwiceSqrt (n+1)+1) := by
  by_cases hsmall : n < 5
  · have he : ceilTwiceSqrt (n+1) = n+1 := by
      apply ceiling_exact (by omega) <;> interval_cases n <;> decide
    exact ⟨cyclic_upper n hn, fun l hl => one_kind hn l (by omega)⟩
  let d := (ceilTwiceSqrt (n+1)+1)/2
  have hd : 2*d = ceilTwiceSqrt (n+1) ∨ 2*d = ceilTwiceSqrt (n+1)+1 := by
    unfold d; omega
  rcases hd with hd | hd
  · exact even_value (by omega) hns hd
  · have hsq := ceiling_square (n+1)
    have hd' : 0 < d := by omega
    have hprod : n < (d-1)*d := by
      have h₁ := congrArg (fun t : ℕ => t*t) hd
      have h₂ := congrArg (fun t : ℕ => t*d) (show d-1+1=d by omega)
      nlinarith
    have hc : ((d-1).gcd d).Coprime ((d-1)*d-n) := by
      apply shift_coprime (r := 1) (by omega)
      exact Or.inl (Nat.coprime_one_right _)
    exact good_pair (by omega) (by omega : d-1+d = _)
      (show (d-1)*d = n+((d-1)*d-n) by omega) (by omega) hc

theorem cyclic_result_1 : Audit.A6964.claim_1 := by
  intro n hn
  exact ⟨special_value, ordinary_value hn⟩



/- The finite list in the statement is used literally. -/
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

lemma listed_pos (s : ℕ) : 0 < (primesBelow s).prod :=
  List.prod_pos fun _ h => (listed_iff.mp h).2.pos

def shiftTarget (p r l : ℕ) : ℤ :=
  let A := ((p : ℤ) + r) / 2
  if l = p ∨ l = r then -A else A

def canonRem (p r l : ℕ) := (shiftTarget p r l % (l : ℤ)).toNat

lemma rem_iff {p r l d : ℕ} (hl : Nat.Prime l) :
    d ≡ canonRem p r l [MOD l] ↔ (l : ℤ) ∣ (d : ℤ) - shiftTarget p r l := by
  have hz : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have he : (canonRem p r l : ℤ) ≡ shiftTarget p r l [ZMOD (l : ℤ)] := by
    unfold canonRem
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hz)]
    exact Int.mod_modEq _ _
  rw [← Int.natCast_modEq_iff, ← Int.modEq_iff_dvd]
  exact ⟨fun h => (h.trans he).symm, fun h => h.symm.trans he.symm⟩

lemma crt_iff {p r d : ℕ} :
    crtResidue p r d ↔ ∀ l ∈ primesBelow (p+r), d ≡ canonRem p r l [MOD l] := by
  constructor
  · intro h l hl
    obtain ⟨hlt, hpr⟩ := listed_iff.mp hl
    exact (rem_iff hpr).mpr (h l hlt (Nat.prime_def.mp hpr))
  · intro h l hlt hpr
    have hp := Nat.prime_def.mpr hpr
    exact (rem_iff hp).mp (h l (listed_iff.mpr ⟨hlt, hp⟩))

lemma prime_crt (p r : ℕ) :
    ∃ d₀ < (primesBelow (p+r)).prod, crtResidue p r d₀ ∧
      (∀ e < (primesBelow (p+r)).prod, crtResidue p r e → e = d₀) ∧
      ∀ d : ℕ, d % (primesBelow (p+r)).prod = d₀ % (primesBelow (p+r)).prod →
        crtResidue p r d := by
  let L := primesBelow (p+r)
  have co : L.Pairwise (Function.onFun Nat.Coprime id) :=
    (listed_nodup _).pairwise_of_forall_ne fun _ hi _ hj hn =>
      (Nat.coprime_primes (listed_iff.mp hi).2 (listed_iff.mp hj).2).mpr hn
  let z := Nat.chineseRemainderOfList (canonRem p r) id L co
  have hz : z.val < L.prod := by
    simpa using Nat.chineseRemainderOfList_lt_prod (canonRem p r) id L co
      (fun _ hi => (listed_iff.mp hi).2.ne_zero)
  refine ⟨z.val, hz, crt_iff.mpr z.property, ?_, ?_⟩
  · intro e he hc
    have ht : e ≡ z.val [MOD L.prod] := by
      simpa using Nat.chineseRemainderOfList_modEq_unique (canonRem p r) id L co
        (z := e) (crt_iff.mp hc)
    exact ht.eq_of_lt_of_lt he hz
  · intro d hd
    have hd' : d ≡ z.val [MOD L.prod] := hd
    exact crt_iff.mpr fun l hl => (hd'.of_dvd (List.dvd_prod hl)).trans (z.property l hl)

lemma crt_shift {p r A d l : ℕ} (hs : p+r = 2*A) (hc : crtResidue p r d)
    (hlt : l < p+r) (hl : Nat.Prime l) :
    (l : ℤ) ∣ (d : ℤ) - (if l = p ∨ l = r then -(A : ℤ) else (A : ℤ)) := by
  have e : ((p : ℤ) + r) / 2 = A := by omega
  have h := hc l hlt (Nat.prime_def.mp hl)
  dsimp only at h
  rw [e] at h
  exact h

lemma other_prime {p r x : ℕ} (hpr : p < r) (hbig : p+r < p^2)
    (hx : 1 < x) (hx' : x < p+r) (hp : x ≠ p) (hr : x ≠ r) :
    ∃ l : ℕ, Nat.Prime l ∧ l < p+r ∧ l ≠ p ∧ l ≠ r ∧ l ∣ x := by
  by_cases h : Nat.Prime x
  · exact ⟨x, h, hx', hp, hr, dvd_refl _⟩
  have he := Nat.minFac_sq_le_self (by omega : 0 < x) h
  have hv : x.minFac < p := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  exact ⟨x.minFac, Nat.minFac_prime (by omega), by omega, by omega, by omega, Nat.minFac_dvd _⟩

/- For x = A + h in the open interval (0,2A), find a prime witnessing
   both divisibilities at once. This works even for the least residue d. -/
lemma hit_prime {p r A d x : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hpr : p < r) (hs : p+r = 2*A) (hdiv : p ∣ r-1) (hbig : p+r < p^2)
    (hc : crtResidue p r d) (hx : 0 < x) (hx' : x < 2*A) :
    ∃ l : ℕ, Nat.Prime l ∧ l ∣ x * (2*A-x) ∧
      (l : ℤ) ∣ (d : ℤ) + x - A := by
  have hp2 := hp.two_le
  have hr2 := hr.two_le
  have special : ∀ l : ℕ, Nat.Prime l → (l = p ∨ l = r) → l ∣ 2*A-x →
      (l : ℤ) ∣ (d : ℤ) + x - A := by
    intro l hl hcase hlx
    have hv := crt_shift hs hc (show l < p+r by omega) hl
    rw [ite_eq_left hcase] at hv
    have ht := Int.natCast_dvd_natCast.mpr hlx
    have he : (d : ℤ) + x - A = ((d : ℤ) - - (A : ℤ)) - (↑(2*A-x : ℕ) : ℤ) := by omega
    rw [he]
    exact dvd_sub hv ht
  by_cases h1 : x = 1 ∨ x = r
  · have hv : p ∣ 2*A-x := by
      rcases h1 with h1|h1
      · rw [show 2*A-x = p+(r-1) by omega]
        exact dvd_add (dvd_refl _) hdiv
      · rw [show 2*A-x = p by omega]
    exact ⟨p, hp, dvd_mul_of_dvd_right hv _, special p hp (.inl rfl) hv⟩
  by_cases h2 : x = p
  · have hv : r ∣ 2*A-x := by rw [show 2*A-x = r by omega]
    exact ⟨r, hr, dvd_mul_of_dvd_right hv _, special r hr (.inr rfl) hv⟩
  obtain ⟨l, hl, hlt, hlp, hlr, hlx⟩ :=
    other_prime hpr hbig (show 1 < x by omega) (by omega) h2 (by omega)
  have hv := crt_shift hs hc hlt hl
  rw [ite_eq_right (not_or.mpr ⟨hlp, hlr⟩)] at hv
  refine ⟨l, hl, dvd_mul_of_dvd_left hlx _, ?_⟩
  rw [show (d : ℤ) + x - A = (d : ℤ) - A + x by omega]
  exact dvd_add hv (Int.natCast_dvd_natCast.mpr hlx)

lemma adjacent_left {q u : ℕ} (h : Nat.Prime q) (hu : 0 < u)
    (h₀ : q ∣ u-1) (h₁ : q ∣ u) : False := by
  have hd := Nat.dvd_sub h₁ h₀
  rw [show u - (u-1) = 1 by omega] at hd
  exact h.not_dvd_one hd

/- The cited general estimate for the second minimum is unnecessary here.
   If u-1 fails, the obstructing prime has to be 2A+1. This forces v+1
   to be coprime to u, where u = d-A and v = d+A. -/
lemma near_coprime {p r A d u v : ℕ} (hp : 2 < p) (hr : p+1 < r)
    (hs : p+r = 2*A) (hdiv : p ∣ r-1) (hc : crtResidue p r d)
    (hu : u+A = d) (hv : v = d+A) (hu0 : 0 < u) :
    Nat.Coprime (u-1) (u*v) ∨ Nat.Coprime (v+1) (u*v) := by
  by_cases h : Nat.Coprime (u-1) (u*v)
  · exact Or.inl h
  obtain ⟨q,hq,hq₀,hq₁⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hqv := (hq.dvd_mul.mp hq₁).resolve_left (adjacent_left hq hu0 hq₀)
  have hqs : q ∣ p+r+1 := by
    rw [show p+r+1 = v - (u-1) by omega]
    exact Nat.dvd_sub hqv hq₀
  have hn : q ≠ p ∧ q ≠ r := by
    constructor
    · intro e
      subst q
      have hs' : p ∣ p+(r-1) := dvd_add (dvd_refl _) hdiv
      have h2 := Nat.dvd_sub hqs hs'
      rw [show p+r+1-(p+(r-1)) = 2 by omega] at h2
      exact Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) h2) hp
    · intro e
      subst q
      have hm := Nat.dvd_sub hqs (dvd_refl r)
      rw [show p+r+1-r = p+1 by omega] at hm
      exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hm) hr
  have eq : q = p+r+1 := by
    have hq2 := hq.two_le
    have hle := Nat.le_of_dvd (by omega) hqs
    by_contra ne
    have hneq : q ≠ p+r := by
      intro e
      rw [← e] at hqs
      exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr hqs)
    have h1 := crt_shift hs hc (show q < p+r by omega) hq
    rw [ite_eq_right (not_or.mpr hn), show (d : ℤ) - A = u by omega] at h1
    exact adjacent_left hq hu0 hq₀ (Int.natCast_dvd_natCast.mp h1)
  right
  by_contra bad
  obtain ⟨t,ht,ht₁,ht₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have htu : t ∣ u := (ht.dvd_mul.mp ht₂).resolve_right fun htv =>
    ht.not_dvd_one ((Nat.dvd_add_iff_right htv).mpr ht₁)
  have htq : t ∣ q := by
    rw [show q = v+1-u by omega]
    exact Nat.dvd_sub ht₁ htu
  have : t = q := (Nat.dvd_prime hq).mp htq |>.resolve_left ht.ne_one
  subst t
  exact adjacent_left hq hu0 hq₀ htu

lemma next_pair {p r A d : ℕ} (hp : 2 < p) (hr : p+1 < r)
    (hs : p+r = 2*A) (hdiv : p ∣ r-1) (hc : crtResidue p r d)
    (ha : 4 ≤ A) (hd : A^2 ≤ d) :
    coprimePair (d^2-A^2+1) (2*d+1) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show A ≤ d by nlinarith)
  let v := d + A
  have h0 : 2 ≤ u := by nlinarith
  have hv : v = d+A := rfl
  have hn : d^2-A^2 = u*v := by
    apply Nat.sub_eq_of_eq_add
    rw [hv,hu]
    ring
  rw [hn]
  rcases near_coprime hp hr hs hdiv hc (show u+A = d by omega) hv (by omega) with h|h
  · refine ⟨u-1,v+2,by omega,by omega,?_,by omega,?_⟩
    · have hlin : v+3 ≤ 2*u := by nlinarith
      rw [Nat.sub_mul, one_mul]
      have : u*v + 1 + (v+2) ≤ u*(v+2) := by nlinarith
      omega
    · simpa only [Nat.add_sub_cancel] using (Nat.coprime_iff_gcd_eq_one.mp h)
  · refine ⟨v+1,u,by omega,by omega,?_,by omega,?_⟩
    · nlinarith
    · simpa only [Nat.add_sub_cancel] using (Nat.coprime_iff_gcd_eq_one.mp h)

lemma first_minimum {A d : ℕ} (ha : 0 < A) (hd : A^2 ≤ d) :
    isMinimum (positivePair (d^2-A^2+1)) (2*d) := by
  have hd0 : 0 < d := by nlinarith
  have hd2 : A^2 ≤ d^2 := by nlinarith
  have he : d^2-A^2+A^2 = d^2 := Nat.sub_add_cancel hd2
  refine ⟨⟨d,d,hd0,hd0,by nlinarith,by omega⟩,?_⟩
  rintro j hj ⟨a,b,_,_,hab,rfl⟩
  have hi : d^2 + 1 ≤ a*b + d := by omega
  have hj' : a+b+1 ≤ 2*d := by omega
  zify at hi hj'
  nlinarith [sq_nonneg ((a : ℤ) - b)]

lemma in_window {a b A d : ℕ} (hs : 2*d = a+b) (hm : d^2-A^2+1 ≤ a*b) :
    d < a+A := by
  have h1 : d^2 < a*b + A^2 := by omega
  by_contra! hh
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hh
  have hb : b = a + 2*A + 2*u := by omega
  rw [hb, hu] at h1
  nlinarith

lemma no_pair {p r A d : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hpr : p < r) (hs : p+r = 2*A) (hdiv : p ∣ r-1) (hbig : p+r < p^2)
    (hc : crtResidue p r d) (hd : A^2 ≤ d) :
    ¬ coprimePair (d^2-A^2+1) (2*d) := by
  rintro ⟨a,b,_,_,hm,hab,hg⟩
  have hleft := in_window hab hm
  have hright := in_window (a := b) (b := a) (d := d) (A := A) (by omega) (by rwa [mul_comm])
  let x := a+A-d
  have hx : 0 < x := by unfold x; omega
  have hx' : x < 2*A := by unfold x; omega
  have he : a+A = d+x := by unfold x; omega
  obtain ⟨l,hl,hl₁,hl₂⟩ := hit_prime hp hr hpr hs hdiv hbig hc hx hx'
  rw [show (d : ℤ) + x - A = a by omega] at hl₂
  have hla := Int.natCast_dvd_natCast.mp hl₂
  have ht : d^2-A^2 + x*(2*A-x) = a*b := by
    have hle : A^2 ≤ d^2 := by nlinarith
    zify [hle, hx'.le] at he hab ⊢
    linear_combination (a : ℤ) * hab + ((a : ℤ) - d + x - A) * he
  have hln : l ∣ d^2-A^2 :=
    (Nat.dvd_add_iff_left hl₁).mpr (ht.symm ▸ dvd_mul_of_dvd_left hla b)
  rw [Nat.add_sub_cancel] at hg
  have hlg := Nat.dvd_gcd hla hln
  rw [hg] at hlg
  exact hl.not_dvd_one hlg

lemma reached {p r A d : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hp2 : 2 < p) (hpr : p+1 < r) (hs : p+r = 2*A)
    (hdiv : p ∣ r-1) (hbig : p+r < p^2)
    (hc : crtResidue p r d) (ha : 4 ≤ A) (hd : A^2 ≤ d) :
    exceptional (d^2-A^2) := by
  have hfirst := first_minimum (show 0 < A by omega) hd
  have hnext := next_pair hp2 hpr hs hdiv hc ha hd
  have hnone := no_pair hp hr (by omega) hs hdiv hbig hc hd
  have hd4 : 4 ≤ d := by nlinarith
  have hlow : A^2 + 2 ≤ d^2 := by nlinarith
  refine ⟨by omega,2*d,2*d+1,hfirst,⟨hnext,?_⟩,rfl⟩
  intro t ht h
  by_cases e : t = 2*d
  · exact hnone (e ▸ h)
  obtain ⟨a,b,h₁,h₂,hm,hab,_⟩ := h
  exact hfirst.2 t (by omega) ⟨a,b,h₁,h₂,hm,hab⟩

lemma window_decomp {h : ℤ} {A : ℕ} (hh : h ∈ J 0 (A^2)) :
    ∃ x : ℕ, 0 < x ∧ x < 2*A ∧ h = (x : ℤ) - A ∧
      deficit 0 (A^2) h = x * (2*A-x) := by
  have hsq := of_decide_eq_true (List.mem_filter.mp hh).2
  push_cast at hsq
  rw [add_zero] at hsq
  have hu : h < A := by nlinarith
  have hl : -(A : ℤ) < h := by nlinarith
  let x := ((A : ℤ)+h).toNat
  have hx : (x : ℤ) = (A : ℤ)+h := Int.toNat_of_nonneg (by omega)
  have hx' : x < 2*A := by omega
  refine ⟨x, by omega, hx', by omega, ?_⟩
  unfold deficit
  push_cast
  rw [add_zero]
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hsq.le), Int.natCast_mul,
    Int.natCast_sub hx'.le, hx]
  push_cast
  ring

lemma positive_deficits (A : ℕ) :
    0 < ((J 0 (A^2)).map (deficit 0 (A^2))).prod := by
  apply List.prod_pos
  intro n hn
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hn
  obtain ⟨x,hx,hx',_,he⟩ := window_decomp hh
  rw [he]
  exact Nat.mul_pos hx (by omega)

lemma divides_rad {l n : ℕ} (hl : Nat.Prime l) (hn : 0 < n) (hd : l ∣ n) :
    l ∣ rad n := by
  apply List.dvd_prod
  apply List.mem_filter.mpr
  exact ⟨listed_iff.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd),hl⟩,
    by simp [Nat.mod_eq_zero_of_dvd hd]⟩

lemma rad_pos (n : ℕ) : 0 < rad n := by
  apply List.prod_pos
  intro l hl
  exact (listed_iff.mp (List.mem_filter.mp hl).1).2.pos

lemma period_divides (A : ℕ) :
    modOffset 0 (A^2) ∣ (primesBelow (2*A)).prod := by
  let z := ((J 0 (A^2)).map (deficit 0 (A^2))).prod
  let L := (primesBelow (z+1)).filter (fun p => z % p == 0)
  have sub : L ⊆ primesBelow (2*A) := by
    intro l hl
    obtain ⟨hlist,hmod⟩ := List.mem_filter.mp hl
    have hp := (listed_iff.mp hlist).2
    have hd : l ∣ z := Nat.dvd_of_mod_eq_zero (eq_of_beq hmod)
    obtain ⟨y,hy,hly⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hd
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hy
    obtain ⟨x,hx,hx',_,he⟩ := window_decomp hh
    rw [he] at hly
    refine listed_iff.mpr ⟨?_,hp⟩
    rcases hp.dvd_mul.mp hly with h1 | h2
    · exact lt_of_le_of_lt (Nat.le_of_dvd hx h1) hx'
    · have := Nat.le_of_dvd (by omega : 0 < 2*A-x) h2
      omega
  have hn : L.Nodup := (listed_nodup _).filter _
  exact Multiset.prod_dvd_prod_of_le (Multiset.coe_le.mpr (hn.subperm sub))

lemma positive_count {p r A d : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hpr : p < r) (hs : p+r = 2*A) (hdiv : p ∣ r-1) (hbig : p+r < p^2)
    (hc : crtResidue p r d) :
    0 < residueCount 0 (A^2) := by
  let M := modOffset 0 (A^2)
  have hm : 0 < M := rad_pos _
  refine List.length_pos_iff_exists_mem.mpr
    ⟨d % M, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt d hm),?_⟩⟩
  apply List.all_eq_true.mpr
  intro h hh
  obtain ⟨x,hx,hx',hx₀,he⟩ := window_decomp hh
  obtain ⟨l,hl,hld,hlx⟩ := hit_prime hp hr hpr hs hdiv hbig hc hx hx'
  rw [← he] at hld
  have hlm : l ∣ M := divides_rad hl (positive_deficits A)
    (hld.trans (List.dvd_prod (List.mem_map.mpr ⟨h,hh,rfl⟩)))
  have hmod := Nat.modEq_iff_dvd.mp ((Nat.mod_modEq d M).of_dvd hlm)
  have hshift : (l : ℤ) ∣ (↑(d % M) : ℤ) + h := by
    rw [show (↑(d % M) : ℤ) + h = ((d : ℤ) + x - A) - ((d : ℤ) - ↑(d % M)) by omega]
    exact dvd_sub hlx hmod
  have hv : l ∣ ((↑(d % M) : ℤ) + h).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hshift)
  have hd : 0 < deficit 0 (A^2) h := by rw [he]; exact Nat.mul_pos hx (by omega)
  exact decide_eq_true (lt_of_lt_of_le hl.one_lt
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hd) (Nat.dvd_gcd hv hld)))

theorem cyclic_result_4 : Audit.A6964.claim_4 := by
  intro p r hpr hp' hr' hop hor hdiv hbig
  have hp := Nat.prime_def.mpr hp'
  have hr := Nat.prime_def.mpr hr'
  have hp₂ := hp.two_le
  let A := (p+r)/2
  have hs : p+r = 2*A := by unfold A; omega
  have hp₃ : 2 < p := by omega
  have hgap : p+1 < r := by omega
  have ha : 4 ≤ A := by omega
  obtain ⟨d₀,hd₀,hc,hunique,hlift⟩ := prime_crt p r
  refine ⟨d₀,hd₀,hc,hunique,?_,rad_pos _,?_⟩
  · intro d hd hmod
    exact reached hp hr hp₃ hgap hs hdiv hbig (hlift d hmod) ha hd
  · have hpos := positive_count hp hr hpr hs hdiv hbig hc
    have hle := Nat.le_of_dvd (listed_pos (2*A)) (period_divides A)
    rw [← hs] at hle
    exact hle.trans (Nat.le_mul_of_pos_left _ hpos)

lemma admissible_lift {A d z : ℕ} (hz : allowedResidue 0 (A^2) z = true)
    (hm : z ≡ d [MOD modOffset 0 (A^2)]) (h : ℤ) (hh : h ∈ J 0 (A^2)) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ deficit 0 (A^2) h ∧ (p : ℤ) ∣ (d : ℤ) + h := by
  have hg := of_decide_eq_true (List.all_eq_true.mp hz h hh)
  have hnc : ¬ Nat.Coprime ((z : ℤ)+h).natAbs (deficit 0 (A^2) h) :=
    fun e => (ne_of_gt hg) e
  obtain ⟨p,hp,hpz,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpm : p ∣ modOffset 0 (A^2) :=
    divides_rad hp (positive_deficits A) (hpd.trans (List.dvd_prod (List.mem_map.mpr ⟨h,hh,rfl⟩)))
  have hdiff := Nat.modEq_iff_dvd.mp (hm.of_dvd hpm)
  have hshift : (p : ℤ) ∣ (z : ℤ) + h :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpz)
  refine ⟨p,hp,hpd,?_⟩
  rw [show (d : ℤ) + h = ((d : ℤ) - z) + ((z : ℤ) + h) by omega]
  exact dvd_add hdiff hshift

lemma no_minimum_pair {A d z : ℕ} (hd : A^2 ≤ d)
    (hz : allowedResidue 0 (A^2) z = true)
    (hm : z ≡ d [MOD modOffset 0 (A^2)]) :
    ¬ coprimePair (d^2-A^2+1) (2*d) := by
  rintro ⟨a,b,_,_,hprod,hs,hcop⟩
  let h : ℤ := (a : ℤ) - d
  have h1 := in_window hs hprod
  have h2 := in_window (a := b) (b := a) (d := d) (A := A) (by omega) (by rwa [mul_comm])
  have h3 : -(A : ℤ) < h ∧ h < (A : ℤ) := by unfold h; omega
  have h4 : h*h < (↑(A^2) : ℤ) := by
    push_cast
    nlinarith [mul_pos (show 0 < (A : ℤ) + h by omega) (show 0 < (A : ℤ) - h by omega)]
  have hj : h ∈ J 0 (A^2) := by
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_map.mpr
      refine ⟨(h+(↑(A^2+1 : ℕ) : ℤ)).toNat,List.mem_range.mpr ?_,?_⟩
      · have : A ≤ A^2 := by nlinarith
        omega
      · have : A ≤ A^2 := by nlinarith
        omega
    · apply decide_eq_true
      simpa using h4
  obtain ⟨p,hp,hpd,hpa⟩ := admissible_lift hz hm h hj
  rw [show (d : ℤ)+h=(a : ℤ) by unfold h;omega] at hpa
  have ha := Int.natCast_dvd_natCast.mp hpa
  have he : d^2-A^2 + deficit 0 (A^2) h = a*b := by
    have hle : A^2 ≤ d^2 := by nlinarith
    apply Int.ofNat_inj.mp
    unfold deficit
    rw [Int.natCast_add, Int.natCast_sub hle, Int.toNat_of_nonneg (by simpa using sub_nonneg.mpr h4.le)]
    unfold h
    zify at hs
    push_cast
    linear_combination (a : ℤ) * hs
  have hn : p ∣ d^2-A^2 := (Nat.dvd_add_iff_left hpd).mpr (he.symm ▸ dvd_mul_of_dvd_left ha b)
  have hgd := Nat.dvd_gcd ha hn
  rw [Nat.add_sub_cancel] at hcop
  exact hp.not_dvd_one (hcop ▸ hgd)

lemma shifted_pair {A h d : ℕ} (hh : A < h) (hd : h^2 ≤ d)
    (hc : h^2-A^2 ∣ d+h-1) : coprimePair (d^2-A^2+1) (2*d+1) := by
  have hl : h ≤ d := by nlinarith
  have he : d^2 - A^2 = (d+h)*(d-h) + (h^2-A^2) := by
    have : A^2 ≤ d^2 := by nlinarith
    have : A^2 ≤ h^2 := by nlinarith
    zify [show A^2 ≤ d^2 by nlinarith, show A^2 ≤ h^2 by nlinarith, hl]
    ring
  refine ⟨d+h,d-h+1,by omega,by omega,?_,by omega,?_⟩
  · rw [he, Nat.mul_add, Nat.mul_one]
    omega
  · rw [Nat.add_sub_cancel, he]
    apply Nat.coprime_iff_gcd_eq_one.mp
    by_contra bad
    obtain ⟨p,hp,hpa,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have hpd := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hpa (d-h))).mpr hpn
    exact adjacent_left hp (by omega : 0 < d+h) (hpd.trans hc) hpa

lemma progression {A z M : ℕ} (hm : 0 < M) (N : ℕ) :
    ∃ d : ℕ, max 3 (A^2) ≤ d ∧ N < d^2-A^2 ∧ z ≡ d [MOD M] ∧
      coprimePair (d^2-A^2+1) (2*d+1) := by
  let b := A+z+2
  let h := b*M + 1 - z
  have hb : b ≤ b*M := Nat.le_mul_of_pos_right _ hm
  have hh : A < h := by unfold h;unfold b at *;omega
  have hz : z + h = b*M + 1 := by unfold h;unfold b at *;omega
  let e := h^2-A^2
  let T := b + h^2 + N + 3
  let d := z + (e*T-b)*M
  have he : 0 < e := Nat.sub_pos_of_lt (by nlinarith)
  have ht : b + h^2 + N + 3 ≤ e*T := Nat.le_mul_of_pos_left T he
  have htb : b ≤ e*T := by omega
  have hd : h^2 + N + 3 ≤ d := by
    have := Nat.le_mul_of_pos_right (e*T-b) hm
    unfold d
    omega
  have hn : N < d^2-A^2 := by
    have hle : A^2 < h^2 := by nlinarith
    have : d ≤ d^2 := by nlinarith
    omega
  have hc : d+h = 1 + e*T*M := by
    unfold d
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right M htb
    omega
  refine ⟨d,max_le (by omega) (by nlinarith),hn,?_,shifted_pair hh (by omega) ?_⟩
  · exact Nat.modEq_iff_dvd.mpr (by
      unfold d
      push_cast
      rw [add_sub_cancel_left]
      exact dvd_mul_left _ _)
  · rw [hc, Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma infinite_family {A : ℕ} (ha : 0 < A) (hr : 0 < offsetDensity 0 (A^2)) (N : ℕ) :
    ∃ n > N, canonicalExceptionalSquareOrder (A^2) n := by
  have hp : 0 < residueCount 0 (A^2) := by
    by_contra! h
    simp [offsetDensity, show residueCount 0 (A^2) = 0 by omega] at hr
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp hp
  have hz' := (List.mem_filter.mp hz).2
  have hM : 0 < modOffset 0 (A^2) := rad_pos _
  obtain ⟨d,hd,hn,hm,hc⟩ := progression (A := A) (z := z) hM N
  have hd' := (max_le_iff.mp hd).2
  have h3 := (max_le_iff.mp hd).1
  have hfirst := first_minimum ha hd'
  have hnone := no_minimum_pair hd' hz' hm
  have hbig : A^2 + 2 ≤ d^2 := by nlinarith
  refine ⟨d^2-A^2,hn,d,hd,rfl,by omega,2*d,2*d+1,hfirst,⟨hc,?_⟩,rfl⟩
  rintro j hj h
  by_cases he : j = 2*d
  · exact hnone (he ▸ h)
  obtain ⟨a,b,h₁,h₂,h₃,h₄,_⟩ := h
  exact hfirst.2 j (by omega) ⟨a,b,h₁,h₂,h₃,h₄⟩

lemma canonical_ceiling {d c : ℕ} (hd : 3 ≤ d) (hc : 0 < c) (hcd : c ≤ d) :
    ceilTwiceSqrt (d^2-c+1) = 2*d := by
  have hle : c ≤ d^2 := by nlinarith
  apply ceiling_exact (by omega)
  · zify [hle, show 1 ≤ 2*d by omega]
    nlinarith
  · zify [hle]
    nlinarith

lemma injective_offset {d e c b : ℕ} (hd : 3 ≤ d) (he : 3 ≤ e)
    (hc : 0 < c) (hb : 0 < b) (hcd : c ≤ d) (hbe : b ≤ e) (h : d^2-c=e^2-b) :
    c = b := by
  have h1 := canonical_ceiling hd hc hcd
  have h2 := canonical_ceiling he hb hbe
  rw [h] at h1
  have hde : d=e := by omega
  subst e
  have hle : c ≤ d^2 := by nlinarith
  have hle' : b ≤ d^2 := by nlinarith
  omega

lemma invariant_family {A d : ℕ} (ha : 0 < A) (h : max 3 (A^2) ≤ d) :
    invariantEquals (d^2-A^2) (2*(d^2-A^2)-2*d+1) := by
  obtain ⟨hd,hA⟩ := max_le_iff.mp h
  have h₃ : 3 ≤ d^2-A^2 := by
    have : A^2 + 3 ≤ d^2 := by nlinarith
    omega
  have hns : ¬specialOrder (d^2-A^2) := by
    rintro ⟨t,ht,he⟩
    have h₁ : 3 ≤ 6*t-3 := by omega
    have hh := injective_offset hd h₁ (by positivity) (by decide : 0 < 3) hA h₁ he
    rcases le_or_gt A 1 with hm | hm <;> nlinarith
  have ht := (cyclic_result_1 _ h₃).2 hns
  rwa [canonical_ceiling hd (by positivity) hA] at ht

lemma disjoint_family {A B n : ℕ} (ha : 0 < A) (hb : 0 < B) (hne : A^2 ≠ B^2) :
    ¬ (canonicalExceptionalSquareOrder (A^2) n ∧ canonicalExceptionalSquareOrder (B^2) n) := by
  rintro ⟨⟨d,hd,rfl,_⟩,⟨e,he,heq,_⟩⟩
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  obtain ⟨he₁,he₂⟩ := max_le_iff.mp he
  exact hne (injective_offset hd₁ he₁ (by positivity) (by positivity) hd₂ he₂ heq)

def Pair (r p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime r ∧ p < r ∧ p % 2 = 1 ∧ r % 2 = 1 ∧ p ∣ r-1 ∧ p+r < p^2

lemma pair_injective {r r' p p' : ℕ} (h : Pair r p) (h' : Pair r' p')
    (he : ((p+r)/2)^2 = ((p'+r')/2)^2) : r = r' := by
  obtain ⟨hp,_,hpr,ho,hr,hd,hs⟩ := h
  obtain ⟨hp',_,hpr',ho',hr',hd',hs'⟩ := h'
  have hhalf : (p+r)/2 = (p'+r')/2 := by
    rcases lt_trichotomy ((p+r)/2) ((p'+r')/2) with hlt|hEq|hgt
    · exact (ne_of_lt (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)) he).elim
    · exact hEq
    · exact (ne_of_gt (Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)) he).elim
  have ht : p+r = p'+r' := by omega
  by_cases eq : p = p'
  · omega
  have d1 : p ∣ p+r-1 := by
    rw [show p+r-1 = p+(r-1) by omega]
    exact dvd_add (dvd_refl p) hd
  have d2 : p' ∣ p+r-1 := by
    rw [ht,show p'+r'-1 = p'+(r'-1) by omega]
    exact dvd_add (dvd_refl p') hd'
  have hpos := hp.two_le
  have hcop := (Nat.coprime_primes hp hp').mpr eq
  have hle := Nat.le_of_dvd (by omega : 0 < p+r-1) (hcop.mul_dvd_of_dvd_of_dvd d1 d2)
  have hlt : p*p' < p+r := by omega
  rcases le_total p p' with hl | hl
  · have : p*p ≤ p*p' := Nat.mul_le_mul_left p hl
    rw [sq] at hs
    omega
  · have : p'*p' ≤ p*p' := Nat.mul_le_mul_right p' hl
    rw [sq] at hs'
    omega

lemma pair_density {r p : ℕ} (h : Pair r p) : 0 < offsetDensity 0 (((p+r)/2)^2) := by
  obtain ⟨hp,hr,hpr,ho,hor,hd,hs⟩ := h
  obtain ⟨_,_,_,_,_,hm,hcount⟩ := cyclic_result_4 p r hpr (Nat.prime_def.mp hp) (Nat.prime_def.mp hr)
    ho hor hd hs
  have hrho : 0 < residueCount 0 (((p+r)/2)^2) := by
    by_contra! h
    rw [show residueCount 0 (((p+r)/2)^2) = 0 by omega, zero_mul] at hcount
    omega
  exact div_pos (Nat.cast_pos.mpr hrho) (Nat.cast_pos.mpr hm)

def Square (c : ℕ) : Prop :=
  0 < c ∧ (∃ a : ℕ, a^2 = c) ∧ 0 < offsetDensity 0 c

open scoped ComplexConjugate

noncomputable def root6 (T : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / T)

noncomputable def wave6 (T : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ S, a m * (root6 T ^ m) ^ k

lemma primitive6 {T : ℕ} (ht : 0 < T) : IsPrimitiveRoot (root6 T) T :=
  Complex.isPrimitiveRoot_exp T ht.ne'

lemma one6 {T : ℕ} (ht : 0 < T) (n : ℕ) :
    root6 T ^ n * conj (root6 T ^ n) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
    Complex.norm_eq_one_of_pow_eq_one (primitive6 ht).pow_eq_one ht.ne']
  simp

lemma ortho6 {T : ℕ} (ht : 0 < T) (m n : ℕ) (hm : m < T) (hn : n < T) :
    (∑ k ∈ range T, (root6 T ^ m * conj (root6 T ^ n)) ^ k) =
      if m = n then (T : ℂ) else 0 := by
  split_ifs with he
  · subst n
    rw [one6 ht]
    simp
  · have hne : root6 T ^ m * conj (root6 T ^ n) ≠ 1 := by
      intro hh
      have he' := hh.trans (one6 ht n).symm
      have hconj : conj (root6 T ^ n) ≠ 0 := by
        intro hc
        have := one6 ht n
        rw [hc,mul_zero] at this
        exact zero_ne_one this
      exact he ((primitive6 ht).pow_inj hm hn (mul_right_cancel₀ hconj he'))
    have hp := (primitive6 ht).pow_eq_one
    rw [geom_sum_eq hne,mul_pow,←map_pow,pow_right_comm (root6 T) n,
      pow_right_comm (root6 T) m,hp]
    simp

lemma parseval6 {T : ℕ} (ht : 0 < T) (S : Finset ℕ) (hs : ∀ m ∈ S, m < T)
    (a : ℕ → ℂ) :
    ∑ k ∈ range T, ‖wave6 T S a k‖^2 = (T : ℝ) * ∑ m ∈ S, ‖a m‖^2 := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    ←Complex.normSq_eq_norm_sq,←Complex.mul_conj,wave6,map_sum,map_mul,map_pow,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_comm]
  have iden : ∀ n ∈ S, (∑ k ∈ range T, a n * (root6 T ^ n) ^ k *
      (conj (a m) * (conj (root6 T) ^ m) ^ k)) =
      if n = m then (T : ℂ) * (a m * conj (a m)) else 0 := by
    intro n hn
    calc
      _ = (a n * conj (a m)) * (∑ k ∈ range T, (root6 T ^ n * conj (root6 T ^ m)) ^ k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [mul_pow,map_pow]
          ring
      _ = _ := by
          rw [ortho6 ht n m (hs n hn) (hs m hm)]
          split_ifs with h <;> simp [h,mul_comm]
  rw [Finset.sum_congr rfl iden]
  simp [hm]

lemma sample_one6 (w : ℕ → ℂ) (k L : ℕ) :
    (L : ℝ) * ‖w k‖^2 ≤
      2 * ∑ u ∈ range L, ‖w (k+u)‖^2 +
      2 * (L : ℝ)^2 * ∑ u ∈ range L, ‖w (k+u+1) - w (k+u)‖^2 := by
  let d : ℕ → ℂ := fun u => w (k+u+1) - w (k+u)
  have h1 (v : ℕ) (hv : v ∈ range L) : ‖w k‖^2 ≤ 2 * ‖w (k+v)‖^2 +
      2 * (L : ℝ) * ∑ u ∈ range L, ‖d u‖^2 := by
    have hv' := (mem_range.mp hv).le
    have htel : ∑ u ∈ range v, d u = w (k+v) - w k := by
      simpa only [d,←Nat.add_assoc,Nat.add_zero] using
        Finset.sum_range_sub (fun u => w (k+u)) v
    have hnorm : ‖w (k+v)-w k‖ ≤ ∑ u ∈ range L, ‖d u‖ := by
      rw [←htel]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hv') (fun _ _ _ => norm_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range L) (fun _ => (1 : ℝ)) (fun u => ‖d u‖)
    simp only [one_pow,one_mul,Finset.sum_const,card_range,nsmul_eq_mul,mul_one] at hcs
    have hdiff := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs
    have htri : ‖w k‖ ≤ ‖w (k+v)‖ + ‖w (k+v) - w k‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (w (k+v)) (w (k+v)-w k)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖w (k+v)‖ - ‖w (k+v) - w k‖)]
  have h := Finset.sum_le_sum h1
  simp only [Finset.sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul,
    ←Finset.mul_sum] at h
  change (L : ℝ) * ‖w k‖^2 ≤ 2 * ∑ u ∈ range L, ‖w (k+u)‖^2 +
    2 * (L : ℝ)^2 * ∑ u ∈ range L, ‖d u‖^2
  linarith

lemma sample_many6 {ι : Type*} (w : ℕ → ℂ) (T L : ℕ) (I : Finset ι)
    (k : ι → ℕ)
    (hinj : Set.InjOn (fun x : ι × ℕ => k x.1 + x.2) ↑(I ×ˢ range L))
    (hsub : ∀ i ∈ I, k i + L ≤ T) :
    (L : ℝ) * ∑ i ∈ I, ‖w (k i)‖^2 ≤
      2 * ∑ u ∈ range T, ‖w u‖^2 +
      2 * (L : ℝ)^2 * ∑ u ∈ range T, ‖w (u+1) - w u‖^2 := by
  have haux (f : ℕ → ℂ) :
      ∑ i ∈ I, ∑ u ∈ range L, ‖f (k i + u)‖^2 ≤ ∑ u ∈ range T, ‖f u‖^2 := by
    rw [←Finset.sum_product I (range L) (fun x => ‖f (k x.1 + x.2)‖^2)]
    refine Finset.sum_le_sum_of_injOn (g := fun n => ‖f n‖^2) _ hinj ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    intro u hu
    obtain ⟨⟨i,v⟩,hi,rfl⟩ := Finset.mem_image.mp hu
    have := Finset.mem_product.mp hi
    exact Finset.mem_range.mpr ((Nat.add_lt_add_left (Finset.mem_range.mp this.2) _).trans_le
      (hsub _ this.1))
  have h := Finset.sum_le_sum (s := I) (fun i _ => sample_one6 w (k i) L)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (haux w) (by positivity))
    (mul_le_mul_of_nonneg_left (haux fun u => w (u+1) - w u) (by positivity)))

lemma slope6 {D L m : ℕ} (hd : 0 < D) (hl : 0 < L) (hm : 8*m ≤ D) :
    (L : ℝ) * ‖root6 (D*L) ^ m - 1‖ ≤ 2 := by
  let x := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (↑(D*L : ℕ) : ℂ))
  have hx : (L : ℝ) * ‖x‖ ≤ 1 := by
    dsimp only [x]
    rw [norm_mul,Complex.norm_natCast,norm_div,norm_mul,norm_mul,Complex.norm_two,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,mul_one,
      Complex.norm_natCast,Nat.cast_mul,←mul_div_assoc,←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have hm' : 8*(m : ℝ) ≤ D := by exact_mod_cast hm
    have hπ := mul_le_mul_of_nonneg_left Real.pi_le_four (Nat.cast_nonneg (α := ℝ) m)
    calc
      _ = (m * (2*π)) * (L : ℝ) := by ring
      _ ≤ (D : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := (one_mul _).symm
  have hle : ‖x‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg x)
    (by exact_mod_cast hl : (1 : ℝ) ≤ L)).trans hx
  rw [root6,←Complex.exp_nat_mul]
  change (L : ℝ) * ‖Complex.exp x - 1‖ ≤ 2
  exact (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hle)
    (by positivity : (0 : ℝ) ≤ L)).trans (by linarith)

lemma sample_wave6 {ι : Type*} {D L : ℕ} (hd : 0 < D) (hl : 0 < L)
    (I : Finset ι) (k : ι → ℕ)
    (hinj : Set.InjOn (fun x : ι × ℕ => k x.1 + x.2) ↑(I ×ˢ range L))
    (hsub : ∀ i ∈ I, k i + L ≤ D * L)
    (S : Finset ℕ) (hs : ∀ m ∈ S, 8 * m ≤ D) (a : ℕ → ℂ) :
    ∑ i ∈ I, ‖wave6 (D*L) S a (k i)‖^2 ≤
      10 * (D : ℝ) * ∑ m ∈ S, ‖a m‖^2 := by
  have ht : 0 < D * L := by positivity
  have hlt (m : ℕ) (hm : m ∈ S) : m < D * L :=
    lt_of_lt_of_le (by have := hs m hm; omega : m < D) (Nat.le_mul_of_pos_right _ hl)
  let b : ℕ → ℂ := fun m => a m * (root6 (D*L) ^ m - 1)
  have hdiff (u : ℕ) : wave6 (D*L) S a (u+1) - wave6 (D*L) S a u =
      wave6 (D*L) S b u := by
    simp only [wave6,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [b]
    rw [pow_succ]
    ring
  have hb : (L : ℝ)^2 * ∑ m ∈ S, ‖b m‖^2 ≤ 4 * ∑ m ∈ S, ‖a m‖^2 := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have h := pow_le_pow_left₀ (by positivity) (slope6 hd hl (hs m hm)) 2
    dsimp only [b]
    rw [norm_mul,mul_pow]
    calc
      _ = ((L : ℝ) * ‖root6 (D*L) ^ m - 1‖)^2 * ‖a m‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num at h; exact h) (sq_nonneg _)
  have h := sample_many6 (wave6 (D*L) S a) (D*L) L I k hinj hsub
  simp only [hdiff,parseval6 ht S hlt,Nat.cast_mul] at h
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < L by positivity)
  linarith [mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ D*L by positivity)]

def slot6 (D L p j : ℕ) : ℕ := D * (L / p) * j

lemma slot_mul6 {D L p : ℕ} (j : ℕ) (h : p ∣ L) :
    slot6 D L p j * p = D * L * j := by
  rw [slot6,mul_right_comm _ j p, mul_assoc D _ p,Nat.div_mul_cancel h]

lemma slot_sep6 {D L p j q i : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hd : p*q ≤ D) (hpl : p ∣ L) (hql : q ∣ L) (hlt : j*q < i*p) :
    slot6 D L p j + L ≤ slot6 D L q i := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
  calc
    _ = D*L*(j*q) + L*(p*q) := by rw [add_mul,←mul_assoc _ p q,slot_mul6 _ hpl]; ring
    _ ≤ D*L*(j*q+1) := by
      rw [mul_add,mul_one,mul_comm D L]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _
    _ ≤ D*L*(i*p) := Nat.mul_le_mul_left _ hlt
    _ = _ := by rw [mul_comm p q,←mul_assoc _ q p,slot_mul6 _ hql]; ring

lemma slot_eq6 {D L p j q i u v : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hj : j ∈ Ico 1 p) (hd : p*q ≤ D) (hpl : p ∣ L) (hql : q ∣ L)
    (hu : u < L) (hv : v < L) (he : slot6 D L p j + u = slot6 D L q i + v) :
    p = q ∧ j = i ∧ u = v := by
  rcases lt_trichotomy (j*q) (i*p) with h|h|h
  · have := slot_sep6 hp.pos hq.pos hd hpl hql h
    omega
  · have hdv : p ∣ j*q := h.symm ▸ dvd_mul_left p i
    have hnp : ¬p ∣ j := fun hh => (Nat.not_lt_of_ge (Nat.le_of_dvd
      (mem_Ico.mp hj).1 hh)) (mem_Ico.mp hj).2
    have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hdv).resolve_left hnp)
    subst q
    have hji := Nat.eq_of_mul_eq_mul_right hp.pos h
    subst i
    exact ⟨rfl,rfl,by omega⟩
  · have := slot_sep6 hq.pos hp.pos (show q*p ≤ D by rwa [mul_comm]) hql hpl h
    omega

lemma slot_bound6 {D L p j : ℕ} (hp : 0 < p) (hj : j < p) (hd : p ≤ D)
    (hpl : p ∣ L) : slot6 D L p j + L ≤ D*L := by
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [add_mul,slot_mul6 _ hpl]
  calc
    _ ≤ D*L*(j+1) := by
      rw [mul_add,mul_one,mul_comm D L]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _
    _ ≤ D*L*p := Nat.mul_le_mul_left _ hj

lemma wave_slot6 {D L p : ℕ} (hd : 0 < D) (hl : 0 < L) (hp : 0 < p) (hpl : p ∣ L)
    (S : Finset ℕ) (a : ℕ → ℂ) (j : ℕ) :
    wave6 (D*L) S a (slot6 D L p j) = wave6 p S a j := by
  have he : root6 (D*L) ^ slot6 D L p j = root6 p ^ j := by
    rw [root6,root6,←Complex.exp_nat_mul,←Complex.exp_nat_mul]
    congr 1
    have iden : (slot6 D L p j : ℂ) * p = ↑(D*L : ℕ) * (j : ℂ) := by
      exact_mod_cast slot_mul6 (D:=D) j hpl
    rw [←mul_div_assoc,←mul_div_assoc,div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.mul_pos hd hl).ne') (Nat.cast_ne_zero.mpr hp.ne')]
    linear_combination 2 * π * Complex.I * iden
  apply Finset.sum_congr rfl
  intro m _
  rw [pow_right_comm (root6 (D*L)) m,pow_right_comm (root6 p) m,he]

lemma sieve_wave6 {D : ℕ} (hd : 0 < D) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hb : ∀ p ∈ P, ∀ q ∈ P, p*q ≤ D)
    (S : Finset ℕ) (hs : ∀ m ∈ S, 8*m ≤ D) (a : ℕ → ℂ) :
    (∑ p ∈ P, ∑ j ∈ Ico 1 p, ‖wave6 p S a j‖^2) ≤
      10 * (D : ℝ) * ∑ m ∈ S, ‖a m‖^2 := by
  let L := ∏ p ∈ P, p
  have hl : 0 < L := Finset.prod_pos fun p h => (hp p h).pos
  have hpl (p : ℕ) (h : p ∈ P) : p ∣ L := Finset.dvd_prod_of_mem (fun n => n) h
  let I : Finset (Σ _ : ℕ, ℕ) := P.sigma fun p => Ico 1 p
  let k : (Σ _ : ℕ, ℕ) → ℕ := fun x => slot6 D L x.1 x.2
  have hinj : Set.InjOn (fun x : (Σ _ : ℕ, ℕ) × ℕ => k x.1 + x.2) ↑(I ×ˢ range L) := by
    rintro ⟨⟨p,j⟩,u⟩ h1 ⟨⟨q,i⟩,v⟩ h2 he
    simp only [Finset.mem_coe,I,Finset.mem_product,Finset.mem_sigma,Finset.mem_range] at h1 h2
    obtain ⟨⟨hP,hj⟩,hu⟩ := h1
    obtain ⟨⟨hQ,_⟩,hv⟩ := h2
    obtain ⟨rfl,rfl,rfl⟩ := slot_eq6 (i:=i) (hp p hP) (hp q hQ) hj (hb p hP q hQ)
      (hpl _ hP) (hpl _ hQ) hu hv he
    rfl
  have hsub : ∀ x ∈ I, k x + L ≤ D*L := by
    rintro ⟨p,j⟩ h
    obtain ⟨hP,hj⟩ := Finset.mem_sigma.mp h
    have hpd := (Nat.le_mul_of_pos_right p (hp p hP).pos).trans (hb p hP p hP)
    exact slot_bound6 (hp p hP).pos (Finset.mem_Ico.mp hj).2 hpd (hpl _ hP)
  refine le_trans ?_ (sample_wave6 hd hl I k hinj hsub S hs a)
  rw [Finset.sum_sigma']
  apply le_of_eq
  apply Finset.sum_congr rfl
  rintro ⟨p,j⟩ h
  have hP := (Finset.mem_sigma.mp h).1
  exact congrArg (fun z : ℂ => ‖z‖^2) (wave_slot6 hd hl (hp p hP).pos (hpl p hP) S a j).symm

noncomputable def mass6 (p : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ m ∈ S, if m % p = u then a m else 0

noncomputable def centered6 (p : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (u : ℕ) : ℝ :=
  mass6 p S a u - (∑ m ∈ S, a m) / p

noncomputable def energy6 (p : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ u ∈ range p, (centered6 p S a u)^2

lemma energy_pos6 (p : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) : 0 ≤ energy6 p S a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mass_sum6 {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (a : ℕ → ℝ) :
    ∑ u ∈ range p, mass6 p S a u = ∑ m ∈ S, a m := by
  unfold mass6
  rw [Finset.sum_comm]
  simp [Nat.mod_lt _ hp]

lemma centered_sum6 {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (a : ℕ → ℝ) :
    ∑ u ∈ range p, centered6 p S a u = 0 := by
  simp only [centered6,Finset.sum_sub_distrib,mass_sum6 hp,Finset.sum_const,card_range,
    nsmul_eq_mul,mul_div_cancel₀ _ (show (p : ℝ) ≠ 0 by positivity),sub_self]

lemma decomp6 {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (a : ℕ → ℝ) :
    (p : ℝ) * energy6 p S a = p * ∑ u ∈ range p, (mass6 p S a u)^2 -
      (∑ m ∈ S, a m)^2 := by
  unfold energy6 centered6
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
    ←Finset.mul_sum,mass_sum6 hp,Finset.sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

lemma mass_wave6 {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (a : ℕ → ℝ) (j : ℕ) :
    wave6 p (range p) (fun u => (mass6 p S a u : ℂ)) j =
      wave6 p S (fun m => (a m : ℂ)) j := by
  unfold wave6 mass6
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have hroot : root6 p ^ (m % p) = root6 p ^ m := by
    have h := pow_mod_orderOf (root6 p) m
    rwa [←(primitive6 hp).eq_orderOf] at h
  simp [apply_ite Complex.ofReal,ite_mul,Nat.mod_lt _ hp,hroot]

lemma spectral6 {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ Ico 1 p, ‖wave6 p S (fun m => (a m : ℂ)) j‖^2) = (p : ℝ) * energy6 p S a := by
  have h := parseval6 hp (range p) (fun m hm => mem_range.mp hm)
    (fun u => (mass6 p S a u : ℂ))
  simp only [mass_wave6 hp,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [Finset.sum_range_eq_add_Ico _ hp] at h
  have hz : wave6 p S (fun m => (a m : ℂ)) 0 = ((∑ m ∈ S, a m : ℝ) : ℂ) := by
    simp [wave6]
  rw [hz,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [decomp6 hp]
  linarith

lemma sieve_energy6 {D Q : ℕ} (hd : 0 < D) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, Q ≤ p)
    (hb : ∀ p ∈ P, ∀ q ∈ P, p*q ≤ D) (S : Finset ℕ)
    (hs : ∀ m ∈ S, 8*m ≤ D) (a : ℕ → ℝ) :
    (Q : ℝ) * ∑ p ∈ P, energy6 p S a ≤
      10 * (D : ℝ) * ∑ m ∈ S, a m ^ 2 := by
  have h := sieve_wave6 hd P hp hb S hs (fun m => (a m : ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (g := fun p =>
    ∑ j ∈ Ico 1 p, ‖wave6 p S (fun m => (a m : ℂ)) j‖^2) ?_) h
  intro p hP
  rw [spectral6 (hp p hP).pos]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hq p hP)) (energy_pos6 _ _ _)

noncomputable def reciprocal6 (p u : ℕ) : ℕ := ((u : ZMod p)⁻¹).val

lemma nonzero_unit6 {p m : ℕ} (hp : Nat.Prime p) (hm : (m : ZMod p) ≠ 0) :
    IsUnit (m : ZMod p) := by
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp.coprime_iff_not_dvd]
  exact mt (ZMod.natCast_eq_zero_iff m p).mpr hm

lemma permute6 {p : ℕ} (hp : Nat.Prime p) (f : ℕ → ℝ) :
    ∑ u ∈ range p, f (reciprocal6 p u) = ∑ u ∈ range p, f u := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hmem (u : ℕ) (_ : u ∈ range p) : reciprocal6 p u ∈ range p :=
    Finset.mem_range.mpr (ZMod.val_lt _)
  have htwice (u : ℕ) (hu : u ∈ range p) : reciprocal6 p (reciprocal6 p u) = u := by
    have hi : ((u : ZMod p)⁻¹)⁻¹ = (u : ZMod p) := by
      by_cases hx : (u : ZMod p) = 0
      · simp [hx,ZMod.inv_zero]
      · exact ZMod.inv_eq_of_mul_eq_one _ _ _ (ZMod.inv_mul_of_unit _ (nonzero_unit6 hp hx))
    rw [reciprocal6,reciprocal6,ZMod.natCast_zmod_val,hi,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)]
  exact Finset.sum_bij' (fun u _ => reciprocal6 p u) (fun u _ => reciprocal6 p u)
    hmem hmem htwice htwice (fun _ _ => rfl)

lemma reciprocal_criterion6 {p : ℕ} (hp : Nat.Prime p) (m n : ℕ) :
    n%p = reciprocal6 p (m%p) ↔ (m*n)%p = 1 ∨ (m%p = 0 ∧ n%p = 0) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hval : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp.one_lt]
  have hiff : (m*n)%p = 1 ↔ (m : ZMod p) * n = 1 := by
    rw [←ZMod.val_natCast, Nat.cast_mul,←hval,(ZMod.val_injective p).eq_iff]
  rw [hiff,reciprocal6,←ZMod.val_natCast,←ZMod.val_natCast,ZMod.natCast_zmod_val,
    (ZMod.val_injective p).eq_iff,ZMod.val_eq_zero,ZMod.val_eq_zero]
  by_cases hm : (m : ZMod p) = 0
  · simp [hm,ZMod.inv_zero]
  · simp only [hm,false_and,or_false]
    constructor
    · intro he
      rw [he,ZMod.mul_inv_of_unit _ (nonzero_unit6 hp hm)]
    · exact fun h => (ZMod.inv_eq_of_mul_eq_one p _ _ h).symm

noncomputable def hyper6 (p : ℕ) (S T : Finset ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ m ∈ S, ∑ n ∈ T, if (m*n)%p = 1 then a m * b n else 0

lemma hyper_full6 {p : ℕ} (hp : Nat.Prime p) (S T : Finset ℕ) (a b : ℕ → ℝ) :
    ∑ u ∈ range p, mass6 p S a u * mass6 p T b (reciprocal6 p u) =
      hyper6 p S T a b + mass6 p S a 0 * mass6 p T b 0 := by
  simp only [mass6,hyper6,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_range,Nat.mod_lt _ hp.pos,
    ite_true]
  simp only [mul_ite,mul_zero,reciprocal_criterion6 hp]
  by_cases hm : m%p = 0
  · have hmn : (m*n)%p = 0 := by rw [Nat.mul_mod,hm,zero_mul,Nat.zero_mod]
    simp [hmn,hm]
  · simp [hm]

lemma hyper_centered6 {p : ℕ} (hp : Nat.Prime p) (S T : Finset ℕ) (a b : ℕ → ℝ) :
    ∑ u ∈ range p, centered6 p S a u * centered6 p T b (reciprocal6 p u) =
      hyper6 p S T a b + mass6 p S a 0 * mass6 p T b 0 -
        (∑ m ∈ S, a m) * (∑ n ∈ T, b n) / p := by
  have hp' := hp.pos
  simp only [centered6,sub_mul,mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,
    hyper_full6 hp,permute6 hp,mass_sum6 hp.pos,Finset.sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

noncomputable def extenergy6 (p : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  energy6 p S a + (mass6 p S a 0)^2

lemma extenergy_pos6 (p : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) : 0 ≤ extenergy6 p S a :=
  add_nonneg (energy_pos6 _ _ _) (sq_nonneg _)

lemma extenergy_le6 {p Q : ℕ} (hp : Nat.Prime p) (hQ : 0 < Q) (hq : Q ≤ p)
    (S : Finset ℕ) (a : ℕ → ℝ) :
    extenergy6 p S a ≤ 3 * energy6 p S a + 2 * ((∑ m ∈ S, a m) / Q)^2 := by
  have h1 : (centered6 p S a 0)^2 ≤ energy6 p S a :=
    Finset.single_le_sum (f:=fun u => (centered6 p S a u)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr hp.pos)
  have h2 : ((∑ m ∈ S, a m) / p)^2 ≤ ((∑ m ∈ S, a m) / Q)^2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hq) 2)
  unfold extenergy6
  unfold centered6 at h1
  linarith [sq_nonneg (mass6 p S a 0 - 2 * ((∑ m ∈ S, a m) / p))]

lemma sieve_extenergy6 {D Q : ℕ} (hd : 0 < D) (hQ : 0 < Q) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, Q ≤ p)
    (hb : ∀ p ∈ P, ∀ q ∈ P, p*q ≤ D) (hc : P.card ≤ 2*Q)
    (S : Finset ℕ) (hs : ∀ m ∈ S, 8*m ≤ D) (hS : S.card ≤ D) (a : ℕ → ℝ) :
    (Q : ℝ) * ∑ p ∈ P, extenergy6 p S a ≤
      34 * (D : ℝ) * ∑ m ∈ S, a m ^ 2 := by
  have he := sieve_energy6 hd P hp hq hb S hs a
  have hc' : (P.card : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast hc
  have h1 := Finset.sum_le_sum (s:=P) (fun p hP => extenergy_le6 (hp p hP) hQ (hq p hP) S a)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h1
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) a
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h4 : (Q : ℝ) * (P.card * (2 * ((∑ m ∈ S, a m) / Q)^2)) ≤
      4 * D * ∑ m ∈ S, a m ^ 2 := by
    calc
      _ ≤ (Q : ℝ) * (2*Q * (2 * ((∑ m ∈ S, a m) / Q)^2)) := by gcongr
      _ = 4 * (∑ m ∈ S, a m)^2 := by field_simp; ring
      _ ≤ _ := by linarith
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) Q)]

noncomputable def bdiff6 (p : ℕ) (S T : Finset ℕ) (a b : ℕ → ℝ) : ℝ :=
  hyper6 p S T a b - (∑ m ∈ S, a m) * (∑ n ∈ T, b n) / p

lemma bilinear_single6 {p : ℕ} (hp : Nat.Prime p) (S T : Finset ℕ) (a b : ℕ → ℝ) :
    (bdiff6 p S T a b)^2 ≤ 2 * extenergy6 p S a * extenergy6 p T b := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (range p) (centered6 p S a)
    (fun u => centered6 p T b (reciprocal6 p u))
  rw [hyper_centered6 hp,permute6 hp (fun u => (centered6 p T b u)^2)] at hc
  change (_ : ℝ)^2 ≤ energy6 p S a * energy6 p T b at hc
  unfold bdiff6 extenergy6
  have h1 := mul_nonneg (energy_pos6 p S a) (sq_nonneg (mass6 p T b 0))
  have h2 := mul_nonneg (energy_pos6 p T b) (sq_nonneg (mass6 p S a 0))
  linarith [sq_nonneg (hyper6 p S T a b + 2 * mass6 p S a 0 * mass6 p T b 0 -
    (∑ m ∈ S, a m) * (∑ n ∈ T, b n) / p)]

lemma bilinear_sum6 (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (S T : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ p ∈ P, |bdiff6 p S T a b|)^2 ≤
      2 * (∑ p ∈ P, extenergy6 p S a) * ∑ p ∈ P, extenergy6 p T b := by
  have h : ∑ p ∈ P, |bdiff6 p S T a b| ≤
      ∑ p ∈ P, √(2 * extenergy6 p S a) * √(extenergy6 p T b) := by
    apply Finset.sum_le_sum
    intro p hP
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt (by exact mul_nonneg (by norm_num) (extenergy_pos6 _ _ _)),
      Real.sq_sqrt (extenergy_pos6 _ _ _)]
    exact bilinear_single6 (hp p hP) _ _ _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P
    (fun p => √(2 * extenergy6 p S a)) (fun p => √(extenergy6 p T b))
  have hsq (p : ℕ) : 0 ≤ 2 * extenergy6 p S a := mul_nonneg (by norm_num) (extenergy_pos6 _ _ _)
  simp only [Real.sq_sqrt (hsq _),Real.sq_sqrt (extenergy_pos6 _ _ _),←Finset.mul_sum] at hcs
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h 2).trans hcs

lemma bilinear_box6 {D E Q : ℕ} (hd : 0 < D) (he : 0 < E) (hQ : 0 < Q)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, Q ≤ p)
    (hb : ∀ p ∈ P, ∀ q ∈ P, p*q ≤ D) (hb' : ∀ p ∈ P, ∀ q ∈ P, p*q ≤ E)
    (hc : P.card ≤ 2*Q)
    (S T : Finset ℕ) (hs : ∀ m ∈ S, 8*m ≤ D) (ht : ∀ n ∈ T, 8*n ≤ E)
    (hS : S.card ≤ D) (hT : T.card ≤ E) (a b : ℕ → ℝ) :
    (Q : ℝ) * ∑ p ∈ P, |bdiff6 p S T a b| ≤ 50 * √D * √E *
      √(∑ m ∈ S, a m ^ 2) * √(∑ n ∈ T, b n ^ 2) := by
  have h1 := sieve_extenergy6 hd hQ P hp hq hb hc S hs hS a
  have h2 := sieve_extenergy6 he hQ P hp hq hb' hc T ht hT b
  have hs0 : 0 ≤ ∑ m ∈ S, a m ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht0 : 0 ≤ ∑ n ∈ T, b n ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha0 : 0 ≤ ∑ p ∈ P, extenergy6 p S a := Finset.sum_nonneg fun _ _ => extenergy_pos6 _ _ _
  have hb0 : 0 ≤ ∑ p ∈ P, extenergy6 p T b := Finset.sum_nonneg fun _ _ => extenergy_pos6 _ _ _
  apply (sq_le_sq₀ (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hs0,Real.sq_sqrt ht0]
  calc
    _ ≤ (Q : ℝ)^2 * (2 * (∑ p ∈ P, extenergy6 p S a) * ∑ p ∈ P, extenergy6 p T b) :=
      mul_le_mul_of_nonneg_left (bilinear_sum6 P hp S T a b) (sq_nonneg _)
    _ = 2 * ((Q : ℝ) * ∑ p ∈ P, extenergy6 p S a) *
        ((Q : ℝ) * ∑ p ∈ P, extenergy6 p T b) := by ring
    _ ≤ 2 * (34 * (D : ℝ) * ∑ m ∈ S, a m ^ 2) * (34 * (E : ℝ) * ∑ n ∈ T, b n ^ 2) := by
      gcongr
    _ ≤ _ := by linarith [show 0 ≤ (D : ℝ)*E*(∑ m ∈ S, a m ^ 2)*(∑ n ∈ T, b n ^ 2) by positivity]

noncomputable def defect6 (P : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ p ∈ P, Real.log p * ((if r % p = 1 then 1 else 0) - 1 / (p : ℝ))

lemma swap_defect6 (P S T : Finset ℕ) (a b : ℕ → ℝ) :
    ∑ m ∈ S, ∑ n ∈ T, a m * b n * defect6 P (m*n) =
      ∑ p ∈ P, Real.log p * bdiff6 p S T a b := by
  simp only [defect6,Finset.mul_sum]
  conv_rhs =>
    enter [2,p]
    rw [bdiff6,hyper6,Finset.sum_mul,Finset.sum_div]
    simp only [Finset.mul_sum,Finset.sum_div,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s:=P)]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> ring

noncomputable def en6 (S : Finset ℕ) (a : ℕ → ℝ) : ℝ := √(∑ m ∈ S, a m ^ 2)

lemma en_pos6 (S : Finset ℕ) (a : ℕ → ℝ) : 0 ≤ en6 S a := Real.sqrt_nonneg _

lemma en_mono6 {S T : Finset ℕ} (h : S ⊆ T) (a : ℕ → ℝ) : en6 S a ≤ en6 T a :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _))

lemma en_split6 (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (a : ℕ → ℝ) :
    (en6 (S.filter P) a)^2 + (en6 (S.filter (fun m => ¬ P m)) a)^2 = (en6 S a)^2 := by
  have hn (t : Finset ℕ) : 0 ≤ ∑ m ∈ t, a m ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [en6,Real.sq_sqrt (hn _)]
  exact Finset.sum_filter_add_sum_filter_not S P (fun m => a m ^ 2)

lemma en_pair6 (S T : Finset ℕ) (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (a b : ℕ → ℝ) :
    en6 (S.filter P) a * en6 (T.filter R) b +
    en6 (S.filter (fun m => ¬ P m)) a * en6 (T.filter (fun n => ¬ R n)) b ≤
    en6 S a * en6 T b := by
  apply (sq_le_sq₀ (add_nonneg (mul_nonneg (en_pos6 _ _) (en_pos6 _ _))
    (mul_nonneg (en_pos6 _ _) (en_pos6 _ _))) (mul_nonneg (en_pos6 _ _) (en_pos6 _ _))).mp
  rw [mul_pow (en6 S a),←en_split6 S P a,←en_split6 T R b]
  linarith [sq_nonneg (en6 (S.filter P) a * en6 (T.filter (fun n => ¬ R n)) b -
    en6 (S.filter (fun m => ¬ P m)) a * en6 (T.filter R) b)]

noncomputable def cut6 (S T : Finset ℕ) (H : ℕ → ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ S, ∑ n ∈ T, if n ≤ H m then f m n else 0

lemma cut_split6 (S T : Finset ℕ) (H : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (c : ℕ) :
    cut6 S T H f =
      cut6 (S.filter (fun m => H m < c)) (T.filter (fun n => n < c)) H f +
      cut6 (S.filter (fun m => ¬ H m < c)) (T.filter (fun n => ¬ n < c)) H f +
      ∑ m ∈ S.filter (fun m => ¬ H m < c), ∑ n ∈ T.filter (fun n => n < c), f m n := by
  unfold cut6
  rw [←Finset.sum_filter_add_sum_filter_not S (fun m => H m < c),add_assoc,
    ←Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    have h := (Finset.mem_filter.mp hm).2
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> first | rfl | omega
  · apply Finset.sum_congr rfl
    intro m hm
    have h := (Finset.mem_filter.mp hm).2
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp_all only [add_zero,zero_add]
    omega

lemma triangle6 {C : ℝ} (hc : 0 ≤ C) (a b : ℕ → ℝ) (H : ℕ → ℕ)
    (f : ℕ → ℕ → ℝ) (d : ℕ) (S T : Finset ℕ) (u : ℕ)
    (ht : ∀ n ∈ T, u ≤ n ∧ n < u + 2^d)
    (hbox : ∀ s ⊆ S, ∀ t ⊆ T, |∑ m ∈ s, ∑ n ∈ t, f m n| ≤ C * en6 s a * en6 t b) :
    |cut6 S T H f| ≤ (d+1 : ℝ) * C * en6 S a * en6 T b := by
  induction d generalizing S T u with
  | zero =>
    have h : cut6 S T H f = ∑ m ∈ S.filter (fun m => u ≤ H m), ∑ n ∈ T, f m n := by
      unfold cut6
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs with hh
      · apply Finset.sum_congr rfl
        intro n hn
        have := ht n hn
        simp only [pow_zero] at this
        rw [ite_eq_left (by omega : n ≤ H m)]
      · apply Finset.sum_eq_zero
        intro n hn
        have := ht n hn
        rw [ite_eq_right (by omega : ¬ n ≤ H m)]
    rw [h,Nat.cast_zero,zero_add,one_mul]
    exact (hbox _ (Finset.filter_subset _ _) _ (Finset.Subset.refl _)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (en_mono6
        (Finset.filter_subset _ _) _) hc) (en_pos6 _ _))
  | succ d ih =>
    let c := u + 2^d
    let P : ℕ → Prop := fun m => H m < c
    let R : ℕ → Prop := fun n => n < c
    let s := S.filter P
    let t := T.filter R
    let s' := S.filter (fun m => ¬ P m)
    let t' := T.filter (fun n => ¬ R n)
    have hs : s ⊆ S := Finset.filter_subset _ _
    have ht₁ : t ⊆ T := Finset.filter_subset _ _
    have hs' : s' ⊆ S := Finset.filter_subset _ _
    have ht' : t' ⊆ T := Finset.filter_subset _ _
    have h1 := ih s t u (fun n hn => ⟨(ht n (ht₁ hn)).1,(Finset.mem_filter.mp hn).2⟩)
      (fun _ hx _ hy => hbox _ (hx.trans hs) _ (hy.trans ht₁))
    have h2 := ih s' t' c (by
        intro n hn
        have hlo : ¬ n < c := (Finset.mem_filter.mp hn).2
        have hhi := (ht n (ht' hn)).2
        rw [pow_succ] at hhi
        dsimp [c] at *
        omega)
      (fun _ hx _ hy => hbox _ (hx.trans hs') _ (hy.trans ht'))
    have h3 := (hbox _ hs' _ ht₁).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (en_mono6 hs' a) hc) (en_mono6 ht₁ b)
      (en_pos6 _ _) (mul_nonneg hc (en_pos6 _ _)))
    have ep : en6 s a * en6 t b + en6 s' a * en6 t' b ≤ en6 S a * en6 T b :=
      en_pair6 S T P R a b
    rw [cut_split6 S T H f c,Nat.cast_succ]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add h1 h2) h3).trans ?_
    linarith [mul_le_mul_of_nonneg_left ep (show 0 ≤ ((d : ℝ)+1)*C by positivity)]

lemma defect_box6 {D E Q : ℕ} (hd : 0 < D) (he : 0 < E) (hQ : 0 < Q)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, Q ≤ p)
    (hb : ∀ p ∈ P, ∀ q ∈ P, p*q ≤ D) (hb' : ∀ p ∈ P, ∀ q ∈ P, p*q ≤ E)
    (hc : P.card ≤ 2*Q) {w : ℝ} (hw : 0 ≤ w) (hlog : ∀ p ∈ P, Real.log p ≤ w)
    (S T : Finset ℕ) (hs : ∀ m ∈ S, 8*m ≤ D) (ht : ∀ n ∈ T, 8*n ≤ E)
    (hS : S.card ≤ D) (hT : T.card ≤ E) (a b : ℕ → ℝ) :
    |∑ m ∈ S, ∑ n ∈ T, a m * b n * defect6 P (m*n)| ≤
      (50 * w * √D * √E / Q) * en6 S a * en6 T b := by
  rw [swap_defect6]
  have h := bilinear_box6 hd he hQ P hp hq hb hb' hc S T hs ht hS hT a b
  have h1 : |∑ p ∈ P, Real.log p * bdiff6 p S T a b| ≤ w * ∑ p ∈ P, |bdiff6 p S T a b| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hP
    rw [abs_mul,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (hp p hP).one_lt.le))]
    exact mul_le_mul_of_nonneg_right (hlog p hP) (abs_nonneg _)
  apply h1.trans
  unfold en6
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_left h hw]

lemma defect_cut6 {D E Q : ℕ} (hd : 0 < D) (he : 0 < E) (hQ : 0 < Q)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, Q ≤ p)
    (hb : ∀ p ∈ P, ∀ q ∈ P, p*q ≤ D) (hb' : ∀ p ∈ P, ∀ q ∈ P, p*q ≤ E)
    (hc : P.card ≤ 2*Q) {w : ℝ} (hw : 0 ≤ w) (hlog : ∀ p ∈ P, Real.log p ≤ w)
    (S T : Finset ℕ) (hs : ∀ m ∈ S, 8*m ≤ D) (ht : ∀ n ∈ T, 8*n ≤ E)
    (hS : S.card ≤ D) (hT : T.card ≤ E) (a b : ℕ → ℝ)
    (H : ℕ → ℕ) {d : ℕ} (ht' : ∀ n ∈ T, n < 2^d) :
    |cut6 S T H (fun m n => a m * b n * defect6 P (m*n))| ≤
      (d+1 : ℝ) * (50 * w * √D * √E / Q) * en6 S a * en6 T b := by
  refine triangle6 (by positivity) a b H _ d S T 0 (fun n hn =>
      ⟨Nat.zero_le _,by simpa using ht' n hn⟩) ?_
  intro s hss t htt
  exact defect_box6 hd he hQ P hp hq hb hb' hc hw hlog s t
    (fun _ hm => hs _ (hss hm)) (fun _ hn => ht _ (htt hn))
    ((Finset.card_le_card hss).trans hS) ((Finset.card_le_card htt).trans hT) a b

lemma en_cap6 {S : Finset ℕ} {M : ℕ} (hS : S.card ≤ M) {a : ℕ → ℝ} {A : ℝ}
    (ha : 0 ≤ A) (h : ∀ m ∈ S, |a m| ≤ A) : en6 S a ≤ √M * A := by
  unfold en6
  rw [←Real.sqrt_sq ha,←Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _m ∈ S, A^2 := by
      apply Finset.sum_le_sum
      intro m hm
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h m hm) _
    _ = (S.card : ℝ) * A^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (sq_nonneg _)

lemma card_interval6 {S : Finset ℕ} {M : ℕ} (h : ∀ m ∈ S, 0 < m ∧ m ≤ M) : S.card ≤ M := by
  have hsub : S ⊆ Icc 1 M := fun m hm => Finset.mem_Icc.mpr (h _ hm)
  exact (Finset.card_le_card hsub).trans (by simp)

lemma shell_arith6 {M L K Q N : ℕ} (hm : K^2 ≤ M) (hl : K^2 ≤ L) (hp : M*L ≤ N)
    (hq : K ≤ Q) (hn : K^2*Q^2 ≤ N) :
    √(↑(16*(M+Q^2) : ℕ)) * √(↑(16*(L+Q^2) : ℕ)) * √M * √L * (K : ℝ)
      ≤ 32 * N * Q := by
  have h1 : K^2*(M+Q^2)*(L+Q^2) ≤ 4*N*Q^2 := by
    have hk := Nat.pow_le_pow_left hq 2
    have hpl : K^2*L ≤ N := (Nat.mul_le_mul_right _ hm).trans hp
    have hpm : K^2*M ≤ N := (Nat.mul_le_mul_right _ hl).trans ((Nat.mul_comm L M).le.trans hp)
    linarith [Nat.mul_le_mul hk hp,Nat.mul_le_mul_right (Q^2) hpl,
      Nat.mul_le_mul_right (Q^2) hpm,Nat.mul_le_mul_right (Q^2) hn]
  have h2 := Nat.mul_le_mul h1 hp
  have h3 : (K : ℝ)^2 * (M + (Q:ℝ)^2) * (L + (Q:ℝ)^2) * (M*(L:ℝ)) ≤ 4*N*(Q:ℝ)^2*N :=
    by exact_mod_cast h2
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast
  linarith

lemma shell_bound6 {M L K Q N d : ℕ} (hk : 0 < K)
    (hm : K^2 ≤ M) (hl : K^2 ≤ L) (hml : M*L ≤ N)
    (hQ : K ≤ Q) (hn : K^2*Q^2 ≤ N) (hd : N < 2^d)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, Q ≤ p ∧ p ≤ 2*Q)
    {w : ℝ} (hw : 0 ≤ w) (hlog : ∀ p ∈ P, Real.log p ≤ w)
    (S T : Finset ℕ) (hs : ∀ m ∈ S, M ≤ m ∧ m < 2*M) (ht : ∀ n ∈ T, 0 < n ∧ n ≤ L)
    (a b : ℕ → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : ∀ m ∈ S, |a m| ≤ A) (hB : ∀ n ∈ T, |b n| ≤ B) (H : ℕ → ℕ) :
    |cut6 S T H (fun m n => a m * b n * defect6 P (m*n))| * K ≤
      1600 * (d+1 : ℝ) * w * A * B * N := by
  let D := 16 * (M + Q^2)
  let E := 16 * (L + Q^2)
  have hq0 := hk.trans_le hQ
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by unfold E; positivity
  have hS : S.card ≤ M := by
    have hsub : S ⊆ Ico M (2*M) := fun m hm => mem_Ico.mpr (hs m hm)
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  have hT := card_interval6 ht
  have hP := card_interval6 (fun p h => ⟨(hp p h).pos,(hq p h).2⟩)
  have hpp (p : ℕ) (hu : p ∈ P) (q : ℕ) (hv : q ∈ P) : p*q ≤ 4*Q^2 := by
    exact (Nat.mul_le_mul (hq p hu).2 (hq q hv).2).trans (by nlinarith)
  have hL : L ≤ N := (Nat.le_mul_of_pos_left _ (by exact (pow_pos hk 2).trans_le hm)).trans hml
  have hcut := defect_cut6 hD hE hq0 P hp (fun p h => (hq p h).1)
    (fun p hu q hv => (hpp p hu q hv).trans (by unfold D; omega))
    (fun p hu q hv => (hpp p hu q hv).trans (by unfold E; omega))
    hP hw hlog S T (fun m h => by have := hs m h; unfold D; omega)
    (fun n h => by have := ht n h; unfold E; omega)
    (by unfold D; omega) (by unfold E; omega) a b H
    (d:=d) (fun n h => ((ht n h).2.trans hL).trans_lt hd)
  have hE1 := en_cap6 hS ha hA
  have hE2 := en_cap6 hT hb hB
  have hcut' := hcut.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE1 (by positivity))
    hE2 (en_pos6 _ _) (by positivity))
  refine (mul_le_mul_of_nonneg_right hcut' (Nat.cast_nonneg K)).trans ?_
  have har : √D * √E * √M * √L * (K : ℝ) ≤ 32 * N * Q := shell_arith6 hm hl hml hQ hn
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_left har (show 0 ≤ ((d:ℝ)+1)*w*A*B by positivity)]

lemma dyad6 {C : ℝ} {U d : ℕ} (S : Finset ℕ) (f : ℕ → ℝ)
    (hs : ∀ m ∈ S, U ≤ m ∧ m < U*2^d)
    (hbox : ∀ M ≥ U, ∀ s ⊆ S, (∀ m ∈ s, M ≤ m ∧ m < 2*M) → |∑ m ∈ s, f m| ≤ C) :
    |∑ m ∈ S, f m| ≤ d * C := by
  induction d generalizing S with
  | zero =>
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      have := hs m hm
      rw [pow_zero,mul_one] at this
      omega
    simp [he]
  | succ d ih =>
    let M := U*2^d
    let t := S.filter (fun n => n < M)
    let v := S.filter (fun n => ¬ n < M)
    have ht : t ⊆ S := Finset.filter_subset _ _
    have hv : v ⊆ S := Finset.filter_subset _ _
    have h1 := ih t (fun n h => ⟨(hs n (ht h)).1,(Finset.mem_filter.mp h).2⟩)
      (fun m hm s h => hbox m hm s (h.trans ht))
    have h2 := hbox M (Nat.le_mul_of_pos_right _ (by positivity)) v hv (by
      intro n h
      have hhi := (hs n (hv h)).2
      rw [pow_succ,←mul_assoc] at hhi
      have hlo : ¬ n < M := (Finset.mem_filter.mp h).2
      unfold M at *
      omega)
    rw [←Finset.sum_filter_add_sum_filter_not S (fun n => n < M),Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma cut_trim6 {M N : ℕ} (hm : 0 < M) (S T : Finset ℕ) (hs : ∀ m ∈ S, M ≤ m)
    (f : ℕ → ℕ → ℝ) :
    cut6 S T (fun m => N / m) f =
      cut6 S (T.filter (fun n => n ≤ N/M)) (fun m => N/m) f := by
  unfold cut6
  apply Finset.sum_congr rfl
  intro m h
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  have hh := Nat.div_le_div_left (a:=N) (hs m h) hm
  dsimp only
  split_ifs <;> first | rfl | omega

lemma type_two6 {K Q N d : ℕ} (hk : 0 < K) (hQ : K ≤ Q) (hn : K^2*Q^2 ≤ N)
    (hd : N < 2^d) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ P, Q ≤ p ∧ p ≤ 2*Q)
    {w : ℝ} (hw : 0 ≤ w) (hlog : ∀ p ∈ P, Real.log p ≤ w)
    (S T : Finset ℕ) (hs : ∀ m ∈ S, K^2 ≤ m ∧ m ≤ N) (ht : ∀ n ∈ T, K^2 ≤ n)
    (a b : ℕ → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : ∀ m ∈ S, |a m| ≤ A) (hB : ∀ n ∈ T, |b n| ≤ B) :
    |cut6 S T (fun m => N/m) (fun m n => a m * b n * defect6 P (m*n))| * K ≤
      1600 * d * (d+1 : ℝ) * w * A * B * N := by
  let f := fun m n => a m * b n * defect6 P (m*n)
  let C := 1600 * (d+1 : ℝ) * w * A * B * N
  have hc : 0 ≤ C := by unfold C; positivity
  have hkl : 0 < K^2 := pow_pos hk 2
  have hs' (m : ℕ) (h : m ∈ S) : K^2 ≤ m ∧ m < K^2*2^d := by
    exact ⟨(hs m h).1, ((hs m h).2.trans_lt hd).trans_le (Nat.le_mul_of_pos_left _ hkl)⟩
  suffices h : |cut6 S T (fun m => N/m) f| ≤ d * (C / (K : ℝ)) by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at h
    exact h.trans (by unfold C; ring_nf; exact le_rfl)
  refine dyad6 S _ hs' ?_
  intro M hm s hss hsm
  change |cut6 s T (fun m => N/m) f| ≤ C / (K : ℝ)
  rw [cut_trim6 (hkl.trans_le hm) s T (fun m h => (hsm m h).1) f,le_div_iff₀ (by positivity)]
  by_cases hL : K^2 ≤ N/M
  · exact shell_bound6 hk hm hL (Nat.mul_div_le N M) hQ hn hd P hp hq hw hlog s _ hsm
      (fun n h => ⟨hkl.trans_le (ht _ (Finset.mem_filter.mp h).1),(Finset.mem_filter.mp h).2⟩)
      a b ha hb (fun m h => hA _ (hss h)) (fun n h => hB _ (Finset.mem_filter.mp h).1) _
  · have he : T.filter (fun n => n ≤ N/M) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n h
      exact hL ((ht n (Finset.mem_filter.mp h).1).trans (Finset.mem_filter.mp h).2)
    simpa [he,cut6] using hc

lemma row_count6 {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hm' : m < p) (X : ℕ) :
    ∑ n ∈ Icc 1 X, (if (m*n)%p = 1 then (1 : ℝ) else 0) =
      (↑((X+1) / p : ℕ) : ℝ) + if reciprocal6 p m % p < (X+1)%p then 1 else 0 := by
  have h := Nat.count_modEq_card (X+1) hp.pos (reciprocal6 p m)
  rw [Nat.count_eq_card_filter_range] at h
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) h
  simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hcast
  have hr : reciprocal6 p m < p := by
    let : Fact (Nat.Prime p) := ⟨hp⟩
    exact ZMod.val_lt _
  have hh (n : ℕ) : n ≡ reciprocal6 p m [MOD p] ↔ (m*n)%p = 1 := by
    change n%p = reciprocal6 p m % p ↔ _
    rw [Nat.mod_eq_of_lt hr]
    simpa [Nat.mod_eq_of_lt hm',hm.ne'] using reciprocal_criterion6 hp m n
  have iden : (∑ n ∈ range (X+1), if (m*n)%p = 1 then (1 : ℝ) else 0) =
      (↑((range (X+1)).filter (fun n => n ≡ reciprocal6 p m [MOD p])).card : ℝ) := by
    simp only [hh,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < X+1),Finset.Ico_add_one_right_eq_Icc] at iden
  simpa using iden.trans hcast

lemma row_single6 {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) (hm' : m < p) (X : ℕ) :
    |∑ n ∈ Icc 1 X, ((if (m*n)%p = 1 then 1 else 0) - 1 / (p : ℝ))| ≤ 2 := by
  have hp0 := hp.pos
  rw [Finset.sum_sub_distrib,row_count6 hp hm hm',Finset.sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,←mul_div_assoc,mul_one]
  have h1 : ((↑((X+1) / p : ℕ) : ℝ) * p) ≤ X + 1 := by
    exact_mod_cast Nat.div_mul_le_self (X+1) p
  have h2 : (X : ℝ) + 1 ≤ ↑((X+1)/p : ℕ) * (p : ℝ) + p := by
    have h := Nat.div_add_mod (X+1) p
    rw [mul_comm] at h
    exact_mod_cast (show X+1 ≤ (X+1)/p * p + p by have := Nat.mod_lt (X+1) hp0; omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le',←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    split_ifs <;> linarith
  · rw [sub_le_iff_le_add',←sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    split_ifs <;> linarith

lemma row_defect6 {m : ℕ} (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hm : 0 < m) (hm' : ∀ p ∈ P, m < p) {w : ℝ} (hlog : ∀ p ∈ P, Real.log p ≤ w)
    (X : ℕ) :
    |∑ n ∈ Icc 1 X, defect6 P (m*n)| ≤ P.card * (2*w) := by
  unfold defect6
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ P, 2 * w := by
      apply Finset.sum_le_sum
      intro p h
      rw [←Finset.mul_sum,abs_mul,abs_of_nonneg (Real.log_nonneg (by
        exact_mod_cast (hp p h).one_lt.le)),mul_comm]
      have h0 := Real.log_nonneg (by exact_mod_cast (hp p h).one_lt.le : 1 ≤ (p : ℝ))
      exact mul_le_mul (row_single6 (hp p h) hm (hm' p h) X) (hlog p h) h0 (by norm_num)
    _ = _ := by simp

lemma log_nat_pos6 (n : ℕ) : 0 ≤ Real.log n := by
  by_cases h : n = 0
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

lemma log_nat_mono6 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  by_cases ha : a = 0
  · simpa [ha] using log_nat_pos6 b
  · exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h)

lemma log_prefix6 (f : ℕ → ℝ) {B : ℝ} (h : ∀ x, |∑ n ∈ Icc 1 x, f n| ≤ B) (X : ℕ) :
    |∑ n ∈ Icc 1 X, Real.log n * f n| ≤ 2 * Real.log X * B := by
  have h1 (Y : ℕ) :
      |(∑ n ∈ Icc 1 Y, Real.log n * f n) - Real.log Y * ∑ n ∈ Icc 1 Y, f n| ≤
        Real.log Y * B := by
    induction Y with
    | zero => simp
    | succ Y ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ Y+1),Finset.sum_Icc_succ_top (by omega : 1 ≤ Y+1)]
      rw [show (∑ n ∈ Icc 1 Y, Real.log n * f n) + Real.log ↑(Y+1 : ℕ) * f (Y+1) -
          Real.log ↑(Y+1 : ℕ) * ((∑ n ∈ Icc 1 Y, f n) + f (Y+1)) =
          ((∑ n ∈ Icc 1 Y, Real.log n * f n) - Real.log Y * ∑ n ∈ Icc 1 Y, f n) -
          (Real.log ↑(Y+1 : ℕ) - Real.log Y) * ∑ n ∈ Icc 1 Y, f n by ring]
      have hm := sub_nonneg.mpr (log_nat_mono6 (Nat.le_succ Y))
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hm]
      linarith [mul_le_mul_of_nonneg_left (h Y) hm]
  have h2 := abs_sub_le (∑ n ∈ Icc 1 X, Real.log n * f n)
    (Real.log X * ∑ n ∈ Icc 1 X, f n) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (log_nat_pos6 X)] at h2
  linarith [h1 X,mul_le_mul_of_nonneg_left (h X) (log_nat_pos6 X)]

open ArithmeticFunction

noncomputable def low6 (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

noncomputable def high6 (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then 0 else f n, by simp⟩

lemma low_high6 (U : ℕ) (f : ArithmeticFunction ℝ) : low6 U f + high6 U f = f := by
  apply ArithmeticFunction.ext
  intro n
  change (if n ≤ U then f n else 0) + (if n ≤ U then 0 else f n) = f n
  split_ifs <;> simp

lemma low_eval6 (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    low6 U f n = if n ≤ U then f n else 0 := rfl

lemma high_eval6 (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    high6 U f n = if n ≤ U then 0 else f n := rfl

lemma vaughan6 (U : ℕ) :
    vonMangoldt + (low6 U moebius * low6 U vonMangoldt) * (zeta : ArithmeticFunction ℝ) =
      low6 U vonMangoldt + low6 U moebius * ArithmeticFunction.log +
        high6 U moebius * ((zeta : ArithmeticFunction ℝ) * high6 U vonMangoldt) := by
  have h : low6 U moebius + high6 U moebius = (moebius : ArithmeticFunction ℝ) := low_high6 _ _
  have h1 : (low6 U moebius + high6 U moebius) * (zeta : ArithmeticFunction ℝ) = 1 := by
    rw [h,coe_moebius_mul_coe_zeta]
  have h2 := congrArg (fun f : ArithmeticFunction ℝ => f * high6 U vonMangoldt) h1
  rw [one_mul] at h2
  rw [←vonMangoldt_mul_zeta]
  conv_lhs => lhs; rw [←low_high6 U vonMangoldt]
  conv_rhs => lhs; rhs; rhs; lhs; rw [←low_high6 U vonMangoldt]
  linear_combination -h2

lemma mu_abs6 (n : ℕ) : |(moebius : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [intCoe_apply]
  exact_mod_cast (abs_moebius_le_one (n:=n))

lemma mu_low_abs6 (U n : ℕ) : |low6 U moebius n| ≤ 1 := by
  rw [low_eval6]
  split_ifs
  · exact mu_abs6 _
  · simp

lemma mu_high_abs6 (U n : ℕ) : |high6 U moebius n| ≤ 1 := by
  rw [high_eval6]
  split_ifs
  · simp
  · exact mu_abs6 _

lemma low_pair_abs6 (U n : ℕ) :
    |(low6 U moebius * low6 U vonMangoldt) n| ≤ Real.log n := by
  rw [ArithmeticFunction.mul_apply,←vonMangoldt_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : ∑ x ∈ n.divisorsAntidiagonal, vonMangoldt x.2 =
      ∑ m ∈ n.divisors, vonMangoldt m := Nat.sum_divisorsAntidiagonal' (fun _ y => vonMangoldt y)
  rw [←he]
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul,low_eval6 U vonMangoldt]
  split_ifs
  · rw [abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (mu_low_abs6 _ _)
  · simp

lemma low_pair_supp6 (U n : ℕ) (hn : U^2 < n) :
    (low6 U moebius * low6 U vonMangoldt) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  have h := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [low_eval6,low_eval6]
  split_ifs with h1 h2
  · have hh := Nat.mul_le_mul h1 h2
    rw [sq] at hn
    omega
  all_goals simp

noncomputable def tail_lambda6 (U : ℕ) : ArithmeticFunction ℝ :=
  (zeta : ArithmeticFunction ℝ) * high6 U vonMangoldt

lemma tail_abs6 (U n : ℕ) : |tail_lambda6 U n| ≤ Real.log n := by
  rw [tail_lambda6,coe_zeta_mul_apply,←vonMangoldt_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [high_eval6]
  split_ifs
  · simp
  · exact (abs_of_nonneg vonMangoldt_nonneg).le

lemma tail_supp6 (U n : ℕ) (h : n ≤ U) : tail_lambda6 U n = 0 := by
  rw [tail_lambda6,coe_zeta_mul_apply]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hi
  exact ite_eq_left ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans h)

noncomputable def average6 (N : ℕ) (P : Finset ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ r ∈ Icc 1 N, f r * defect6 P r

lemma average_add6 (N : ℕ) (P : Finset ℕ) (a b : ArithmeticFunction ℝ) :
    average6 N P (a+b) = average6 N P a + average6 N P b := by
  unfold average6
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [←add_mul]
  rfl

lemma sum_quotient6 (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ r ∈ Icc 1 N, ∑ x ∈ r.divisorsAntidiagonal, f x.1 x.2 =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N/m), f m n := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ => ⟨x.1*x.2,(x.1,x.2)⟩) (fun y _ => ⟨y.2.1,y.2.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m,n⟩ h
    simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    have h0 : 0 < m*n := Nat.mul_pos h.1.1 h.2.1
    exact ⟨⟨h0,by simpa [mul_comm] using (Nat.le_div_iff_mul_le h.1.1).mp h.2.2⟩,
      trivial,h0.ne'⟩
  · rintro ⟨r,m,n⟩ h
    simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hr,hr'⟩,h,_⟩ := h
    subst r
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hr)
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hr)
    exact ⟨⟨hm,(Nat.le_mul_of_pos_right _ hn).trans hr'⟩,hn,
      (Nat.le_div_iff_mul_le hm).mpr (by rwa [mul_comm])⟩
  · rintro ⟨m,n⟩ _
    rfl
  · rintro ⟨r,m,n⟩ h
    simp only [Finset.mem_sigma,Nat.mem_divisorsAntidiagonal] at h
    rw [h.2.1]
  · intro _ _
    rfl

lemma average_conv6 (N : ℕ) (P : Finset ℕ) (a b : ArithmeticFunction ℝ) :
    average6 N P (a*b) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N/m), a m * b n * defect6 P (m*n) := by
  rw [average6,←sum_quotient6]
  apply Finset.sum_congr rfl
  intro r _
  rw [ArithmeticFunction.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x h
  rw [(Nat.mem_divisorsAntidiagonal.mp h).1]

lemma average_low6 {U N : ℕ} (hu : U ≤ N) (P : Finset ℕ) (a b : ArithmeticFunction ℝ)
    (ha : ∀ m > U, a m = 0) :
    average6 N P (a*b) =
      ∑ m ∈ Icc 1 U, a m * ∑ n ∈ Icc 1 (N/m), b n * defect6 P (m*n) := by
  rw [average_conv6]
  simp only [Finset.mul_sum,←mul_assoc]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hu) ?_
  intro m hm hx
  have hlo := (Finset.mem_Icc.mp hm).1
  have hhi : U < m := by simp only [Finset.mem_Icc] at hx; omega
  simp [ha m hhi]

lemma average_high6 (U N : ℕ) (P : Finset ℕ) (a b : ArithmeticFunction ℝ)
    (ha : ∀ m ≤ U, a m = 0) (hb : ∀ n ≤ U, b n = 0) :
    average6 N P (a*b) = cut6 (Icc (U+1) N) (Icc (U+1) N) (fun m => N/m)
      (fun m n => a m * b n * defect6 P (m*n)) := by
  rw [average_conv6,cut6]
  have hsub : Icc (U+1) N ⊆ Icc 1 N := Finset.Icc_subset_Icc (by omega) le_rfl
  have hrow (m : ℕ) :
      ∑ n ∈ Icc (U+1) N, (if n ≤ N/m then a m * b n * defect6 P (m*n) else 0) =
        ∑ n ∈ Icc 1 (N/m), a m * b n * defect6 P (m*n) := by
    rw [←Finset.sum_filter]
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(mem_Icc.mp (hsub h)).1,h'⟩
    · intro n hn hx
      have hn' := (Finset.mem_Icc.mp hn).2
      have hN := hn'.trans (Nat.div_le_self _ _)
      have hsmall : n ≤ U := by simp only [mem_filter,mem_Icc] at hx; omega
      simp [hb n hsmall]
  simp only [hrow]
  symm
  apply Finset.sum_subset hsub
  intro m hm hx
  have hN := (Finset.mem_Icc.mp hm).2
  have hsmall : m ≤ U := by simp only [Finset.mem_Icc] at hx; omega
  simp [ha m hsmall]

lemma defect_abs6 (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {w : ℝ}
    (hlog : ∀ p ∈ P, Real.log p ≤ w) (r : ℕ) : |defect6 P r| ≤ P.card * (2*w) := by
  unfold defect6
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ P, 2*w := by
      apply Finset.sum_le_sum
      intro p h
      rw [abs_mul,abs_of_nonneg (log_nat_pos6 _),mul_comm]
      refine mul_le_mul ?_ (hlog p h) (log_nat_pos6 _) (by norm_num)
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hp p h).one_lt.le
      have hd := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp'
      have hn := div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (Nat.cast_nonneg (α:=ℝ) p)
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    _ = _ := by simp

lemma prefix_abs6 (U : ℕ) (f : ℕ → ℝ) (B : ℝ) (h : ∀ m ∈ Icc 1 U, |f m| ≤ B) :
    |∑ m ∈ Icc 1 U, f m| ≤ U * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
  simp

lemma avg_low_lambda6 {U N : ℕ} (hu : U ≤ N) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {w : ℝ} (hw : Real.log N ≤ w) (hlog : ∀ p ∈ P, Real.log p ≤ w) :
    |average6 N P (low6 U vonMangoldt)| ≤ U * (w * (P.card * (2*w))) := by
  have h : average6 N P (low6 U vonMangoldt) =
      ∑ m ∈ Icc 1 U, low6 U vonMangoldt m * defect6 P m := by
    unfold average6
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hu) ?_
    intro m hm hx
    have hlo := (Finset.mem_Icc.mp hm).1
    have hhi : ¬m ≤ U := by simp only [Finset.mem_Icc] at hx; omega
    simp [low_eval6,hhi]
  rw [h]
  apply prefix_abs6
  intro m hm
  have hmu := (Finset.mem_Icc.mp hm).2
  rw [low_eval6,ite_eq_left hmu,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_mul (vonMangoldt_le_log.trans ((log_nat_mono6 (hmu.trans hu)).trans hw))
    (defect_abs6 P hp hlog m) (abs_nonneg _) ((log_nat_pos6 N).trans hw)

lemma avg_low_log6 {U N : ℕ} (hu : U ≤ N) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hu' : ∀ p ∈ P, U < p) {w : ℝ} (hw : Real.log N ≤ w) (hlog : ∀ p ∈ P, Real.log p ≤ w) :
    |average6 N P (low6 U moebius * ArithmeticFunction.log)| ≤
      U * (2 * w * (P.card * (2*w))) := by
  rw [average_low6 hu P _ _ (by intro m hm; simp [low_eval6,hm.not_ge])]
  apply prefix_abs6
  intro m hm
  obtain ⟨hm0,hmu⟩ := Finset.mem_Icc.mp hm
  have hrow := row_defect6 P hp hm0 (fun p h => hmu.trans_lt (hu' p h)) hlog
  have h := log_prefix6 (fun n => defect6 P (m*n)) hrow (N/m)
  have hw0 := (log_nat_pos6 N).trans hw
  simp only [ArithmeticFunction.log_apply,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mu_low_abs6 U m)).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((log_nat_mono6 (Nat.div_le_self N m)).trans hw) (by norm_num)) (by positivity)

lemma avg_low_pair6 {U N : ℕ} (hu : U^2 ≤ N) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hu' : ∀ p ∈ P, U^2 < p) {w : ℝ} (hw : Real.log N ≤ w) (hlog : ∀ p ∈ P, Real.log p ≤ w) :
    |average6 N P ((low6 U moebius * low6 U vonMangoldt) * (zeta : ArithmeticFunction ℝ))| ≤
      (↑(U^2 : ℕ) : ℝ) * (w * (P.card * (2*w))) := by
  rw [average_low6 hu P _ _ (low_pair_supp6 U)]
  apply prefix_abs6
  intro m hm
  obtain ⟨hm0,hmu⟩ := Finset.mem_Icc.mp hm
  have hrow := row_defect6 P hp hm0 (fun p h => hmu.trans_lt (hu' p h)) hlog (N/m)
  have he : (∑ n ∈ Icc 1 (N/m), (zeta : ArithmeticFunction ℝ) n * defect6 P (m*n)) =
      ∑ n ∈ Icc 1 (N/m), defect6 P (m*n) := by
    apply Finset.sum_congr rfl
    intro n h
    rw [natCoe_apply,zeta_apply_ne (Nat.ne_of_gt (Finset.mem_Icc.mp h).1),Nat.cast_one,one_mul]
  rw [he,abs_mul]
  exact mul_le_mul ((low_pair_abs6 _ _).trans ((log_nat_mono6 (hmu.trans hu)).trans hw))
    hrow (abs_nonneg _) ((log_nat_pos6 N).trans hw)

lemma type_one6 {U N : ℕ} (hu0 : 0 < U) (hu : U^2 ≤ N)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hu' : ∀ p ∈ P, U^2 < p) {w : ℝ} (hw : Real.log N ≤ w) (hlog : ∀ p ∈ P, Real.log p ≤ w) :
    |average6 N P vonMangoldt| ≤ 8 * (U:ℝ)^2 * P.card * w^2 +
      |average6 N P (high6 U moebius * tail_lambda6 U)| := by
  have hul : U ≤ U^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hu0
  have hv := congrArg (average6 N P) (vaughan6 U)
  simp only [average_add6] at hv
  have ha := avg_low_lambda6 (hul.trans hu) P hp hw hlog
  have hb := avg_low_log6 (hul.trans hu) P hp (fun p h => hul.trans_lt (hu' p h)) hw hlog
  have hc := avg_low_pair6 hu P hp hu' hw hlog
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  have hu' : (U : ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast hul
  have ht := mul_le_mul_of_nonneg_right hu' (show 0 ≤ (P.card:ℝ)*w^2 by positivity)
  have hh := abs_le.mp (le_rfl : |average6 N P (high6 U moebius * tail_lambda6 U)| ≤ _)
  unfold tail_lambda6 at *
  push_cast at hc1 hc2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma type_two_lambda6 {K Q N d : ℕ} (hk : 0 < K) (hQ : K ≤ Q) (hn : K^2*Q^2 ≤ N)
    (hd : N < 2^d) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ P, Q ≤ p ∧ p ≤ 2*Q)
    {w : ℝ} (hw : Real.log N ≤ w) (hlog : ∀ p ∈ P, Real.log p ≤ w) :
    |average6 N P (high6 (K^2) moebius * tail_lambda6 (K^2))| * K ≤
      1600 * d * (d+1 : ℝ) * w^2 * N := by
  let S := Icc (K^2+1) N
  have hs : ∀ m ∈ S, K^2 ≤ m ∧ m ≤ N := fun m hm =>
    ⟨(Nat.le_succ _).trans (Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2⟩
  have hw0 := (log_nat_pos6 N).trans hw
  rw [average_high6 (K^2) N P _ _ (fun m hm => by rw [high_eval6,ite_eq_left hm])
    (tail_supp6 (K^2))]
  have h := type_two6 hk hQ hn hd P hp hq hw0 hlog S S hs (fun m h => (hs m h).1)
    (high6 (K^2) moebius) (tail_lambda6 (K^2)) zero_le_one hw0
    (fun m _ => mu_high_abs6 _ _) (fun n h =>
      (tail_abs6 _ _).trans ((log_nat_mono6 (hs n h).2).trans hw))
  exact h.trans (by ring_nf; exact le_rfl)

lemma average_dyad6 {K Q N d : ℕ} (hk : 0 < K) (hQ : K^4 < Q) (hn : K^2*Q^2 ≤ N)
    (hd : N < 2^d) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ P, Q ≤ p ∧ p ≤ 2*Q)
    {w : ℝ} (hw : Real.log N ≤ w) (hlog : ∀ p ∈ P, Real.log p ≤ w) :
    |average6 N P vonMangoldt| * K ≤ 2000 * ((d:ℝ)+1)^2 * w^2 * N := by
  have hkq : K ≤ Q := (Nat.le_self_pow (by decide : 4 ≠ 0) K).trans hQ.le
  have hu : (K^2)^2 ≤ N := by
    exact (Nat.mul_le_mul_left (K^2) (Nat.pow_le_pow_left hkq 2)).trans hn |>.trans'
      (by rw [sq (K^2)])
  have hu' (p : ℕ) (h : p ∈ P) : (K^2)^2 < p := by
    rw [←pow_mul]
    exact hQ.trans_le (hq _ h).1
  have h1 := type_one6 (pow_pos hk 2) hu P hp hu' hw hlog
  have h2 := type_two_lambda6 hk hkq hn hd P hp hq hw hlog
  have hc : P.card ≤ 2*Q := card_interval6 (fun p h => ⟨(hp p h).pos,(hq p h).2⟩)
  have hkq' : K^3 ≤ Q := (Nat.pow_le_pow_right hk (by decide : 3 ≤ 4)).trans hQ.le
  have hr : (K^2)^2 * P.card * K ≤ 2*N := by
    calc
      _ ≤ (K^2)^2 * (2*Q) * K := by gcongr
      _ = 2*(K^2*(K^3*Q)) := by ring
      _ ≤ 2*(K^2*(Q*Q)) := by gcongr
      _ ≤ 2*N := Nat.mul_le_mul_left _ (by rwa [←sq])
  have hr' : ((↑(K^2 : ℕ) : ℝ)^2 * P.card * K) ≤ 2*(N:ℝ) := by exact_mod_cast hr
  refine (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg K)).trans ?_
  linarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg w),
    show (0:ℝ) ≤ (N:ℝ)*w^2 by positivity,
    show (0:ℝ) ≤ (N:ℝ)*w^2*d by positivity,
    show (0:ℝ) ≤ (N:ℝ)*w^2*(d:ℝ)^2 by positivity]

noncomputable def discrepancy6 (N p : ℕ) : ℝ :=
  Real.log p * ∑ r ∈ Icc 1 N, vonMangoldt r *
    ((if r % p = 1 then 1 else 0) - 1 / (p:ℝ))

lemma average_swap6 (N : ℕ) (P : Finset ℕ) :
    average6 N P vonMangoldt = ∑ p ∈ P, discrepancy6 N p := by
  simp only [average6,defect6,discrepancy6,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma mean_estimate6 {K N d : ℕ} (hk : 0 < K) (hd : N < 2^d)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ P, K^4 < p ∧ K^2*p^2 ≤ N) :
    |average6 N P vonMangoldt| * K ≤
      2000 * d * ((d:ℝ)+1)^2 * (Real.log N)^2 * N := by
  have hle (p : ℕ) (h : p ∈ P) : p ≤ N := by
    have h' := (hq p h).2
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans
      ((Nat.le_mul_of_pos_left _ (pow_pos hk 2)).trans h')
  have hb (p : ℕ) (h : p ∈ P) : K^4+1 ≤ p ∧ p < (K^4+1)*2^d :=
    ⟨(hq p h).1, ((hle p h).trans_lt hd).trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
  let C := 2000 * ((d:ℝ)+1)^2 * (Real.log N)^2 * N
  have hc : 0 ≤ C := by unfold C; positivity
  rw [average_swap6]
  suffices hh : |∑ p ∈ P, discrepancy6 N p| ≤ d * (C / (K:ℝ)) by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at hh
    exact hh.trans (by unfold C; ring_nf; exact le_rfl)
  refine dyad6 P (discrepancy6 N) hb ?_
  intro Q hQ s hs hbox
  rcases s.eq_empty_or_nonempty with h|⟨p,hp'⟩
  · rw [h,Finset.sum_empty,abs_zero]
    exact div_nonneg hc (Nat.cast_nonneg _)
  have hn : K^2*Q^2 ≤ N := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hbox p hp').1 2)).trans
    (hq p (hs hp')).2
  rw [←average_swap6,le_div_iff₀ (by positivity)]
  exact average_dyad6 hk hQ hn hd s (fun q h => hp q (hs h))
    (fun q h => ⟨(hbox q h).1,(hbox q h).2.le⟩) le_rfl
    (fun q h => log_nat_mono6 (hle q (hs h)))

noncomputable def harmonic6 (s : Finset ℕ) (Z : ℕ) : ℝ :=
  ∑ n ∈ survivors s 0 Z, 1 / (n : ℝ)

lemma survivor_iff6 {s : Finset ℕ} {n Z : ℕ} :
    n ∈ survivors s 0 Z ↔ (0 < n ∧ n ≤ Z) ∧ ∀ p ∈ s, ¬p ∣ n := by
  simp [survivor_iff]

lemma harmonic_insert6 {s : Finset ℕ} {q : ℕ} (hq : Nat.Prime q) (Z : ℕ) :
    (1 - 1/(q:ℝ)) * harmonic6 s Z ≤ harmonic6 (insert q s) Z := by
  let A := survivors s 0 Z
  let B := A.filter (q ∣ ·)
  have hb : A.filter (fun n => ¬ q ∣ n) = survivors (insert q s) 0 Z := by
    ext n
    simp only [A,mem_filter,survivor_iff,forall_mem_insert]
    tauto
  have hj : ∑ n ∈ B, 1/(n:ℝ) ≤ (1/(q:ℝ)) * harmonic6 s Z := by
    unfold harmonic6
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun n => n / q) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro x hx y hy he
      have dx := (Finset.mem_filter.mp hx).2
      have dy := (Finset.mem_filter.mp hy).2
      exact (Nat.div_mul_cancel dx).symm.trans
        ((congrArg (fun u => u*q) he).trans (Nat.div_mul_cancel dy))
    · intro x hx
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h,hd⟩ := Finset.mem_filter.mp hn
      obtain ⟨⟨h0,hz⟩,hh⟩ := survivor_iff6.mp h
      refine survivor_iff6.mpr ⟨⟨Nat.div_pos (Nat.le_of_dvd h0 hd) hq.pos,
        (Nat.div_le_self _ _).trans hz⟩,?_⟩
      intro p hp hv
      exact hh p hp ((Nat.div_mul_cancel hd) ▸ dvd_mul_of_dvd_left hv q)
    · intro n hn
      have hd := (Finset.mem_filter.mp hn).2
      rw [div_mul_div_comm,one_mul,←Nat.cast_mul, Nat.mul_div_cancel' hd]
  have he := Finset.sum_filter_add_sum_filter_not A (q ∣ ·) (fun n => 1/(n:ℝ))
  rw [hb] at he
  change (∑ n ∈ B, 1/(n:ℝ)) + harmonic6 (insert q s) Z = harmonic6 s Z at he
  linarith

lemma harmonic_density6 {s : Finset ℕ} (hs : allPrime s) (Z : ℕ) :
    density s * Real.log Z ≤ harmonic6 s Z := by
  induction s using Finset.induction_on with
  | empty =>
    have h : survivors ∅ 0 Z = Icc 1 Z := by
      ext n
      simp only [survivor_iff6,Finset.mem_Icc,notMem_empty,IsEmpty.forall_iff,implies_true,
        and_true]
      omega
    rw [density,prod_empty,one_mul,harmonic6,h]
    have h₀ := log_le_harmonic_floor Z (by positivity)
    simpa only [Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      one_div] using h₀
  | @insert q s hn ih =>
    have hq := hs q (Finset.mem_insert_self _ _)
    have hpos : 0 ≤ 1 - 1/(q:ℝ) := by
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (by exact_mod_cast hq.one_lt.le : (1:ℝ) ≤ q)
      linarith
    rw [density_insert hn,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun p h => hs p (Finset.mem_insert_of_mem h)))
      hpos).trans (harmonic_insert6 hq Z)

lemma full_density6 (Z : ℕ) : density Z.primesLE * Real.log Z ≤ 1 := by
  refine (harmonic_density6 (fun p h => (Nat.mem_primesLE.mp h).2) Z).trans ?_
  unfold harmonic6
  have hsub : survivors Z.primesLE 0 Z ⊆ {1} := by
    intro n hn
    obtain ⟨⟨h0,hz⟩,h⟩ := survivor_iff6.mp hn
    apply Finset.mem_singleton.mpr
    by_contra hne
    have hm : n.minFac ∈ Z.primesLE :=
      Nat.mem_primesLE.mpr ⟨(Nat.minFac_le h0).trans hz,Nat.minFac_prime hne⟩
    exact h _ hm (Nat.minFac_dvd n)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (by simp)

lemma erase_density6 (Z p : ℕ) : density (Z.primesLE.erase p) * Real.log Z ≤ 2 := by
  have h := full_density6 Z
  by_cases hp : p ∈ Z.primesLE
  · have h1 : density Z.primesLE = (1 - 1/(p:ℝ)) * density (Z.primesLE.erase p) := by
      simpa only [Finset.insert_erase hp] using density_insert (Finset.notMem_erase p Z.primesLE)
    have h2 : (1/2:ℝ) ≤ 1 - 1/(p:ℝ) := by
      have h3 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
        (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le : (2:ℝ) ≤ p)
      linarith
    have hd : 0 < density (Z.primesLE.erase p) :=
      density_pos (fun q hq => (Nat.mem_primesLE.mp (Finset.mem_erase.mp hq).2).2)
    rw [h1] at h
    linarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hd.le (log_nat_pos6 Z))]
  · rw [Finset.erase_eq_of_notMem hp]
    linarith

def primeclass6 (N d : ℕ) : Finset ℕ := N.primesLE.filter (fun r => d ∣ r-1)

noncomputable def theta_ap6 (N d : ℕ) : ℝ := ∑ r ∈ primeclass6 N d, Real.log r

lemma class_mem6 {N d r : ℕ} :
    r ∈ primeclass6 N d ↔ (r ≤ N ∧ Nat.Prime r) ∧ d ∣ r-1 := by
  rw [primeclass6,mem_filter,Nat.mem_primesLE]

lemma class_parameters6 {N d r : ℕ} (hd : 0 < d) (hr : r ∈ primeclass6 N d) :
    0 < (r-1)/d ∧ (r-1)/d ≤ N/d ∧ d*((r-1)/d)+1 = r := by
  obtain ⟨⟨hle,hp⟩,hdv⟩ := class_mem6.mp hr
  have h0 := hp.one_lt
  refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega : 0 < r-1) hdv) hd,
    Nat.div_le_div_right (by omega),?_⟩
  rw [Nat.mul_div_cancel' hdv]
  omega

lemma class_inj6 {N d : ℕ} (hd : 0 < d) (a : ℕ) :
    Set.InjOn (fun r => a + (r-1)/d) ↑(primeclass6 N d) := by
  intro r hr s hs he
  have h := Nat.add_left_cancel he
  exact (class_parameters6 hd hr).2.2.symm.trans
    ((congrArg (fun u : ℕ => d*u+1) h).trans (class_parameters6 hd hs).2.2)

lemma class_trivial6 (N : ℕ) {d : ℕ} (hd : 0 < d) : (primeclass6 N d).card ≤ N/d := by
  have hh : (primeclass6 N d).card ≤ (Icc 1 (N/d)).card := by
    refine Finset.card_le_card_of_injOn _ ?_ (class_inj6 (N:=N) hd 0)
    intro r hr
    obtain ⟨h1,h2,_⟩ := class_parameters6 hd hr
    exact Finset.mem_Icc.mpr (by dsimp; omega)
  simpa using hh

lemma class_theta6 (N d : ℕ) : theta_ap6 N d ≤ (primeclass6 N d).card * Real.log N := by
  unfold theta_ap6
  simpa using Finset.sum_le_sum (s:=primeclass6 N d) (f:=fun r : ℕ => Real.log r)
    (g:=fun _ => Real.log N) (fun _ h => log_nat_mono6 (class_mem6.mp h).1.1)

lemma class_theta_pos6 (N d : ℕ) : 0 ≤ theta_ap6 N d :=
  Finset.sum_nonneg (fun r _ => log_nat_pos6 r)

lemma residue_shift6 (Z : ℕ) {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    ∃ a : ℕ, ∀ q ∈ Z.primesLE.erase p, p^e * a ≡ 1 [MOD q] := by
  let S := Z.primesLE.erase p
  let M := ∏ q ∈ S, q
  have hm : 0 < M := Finset.prod_pos fun _ h => (Nat.mem_primesLE.mp (Finset.mem_erase.mp h).2).2.pos
  let : NeZero M := ⟨hm.ne'⟩
  have hco : Nat.Coprime (p^e) M := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hq
    exact (Nat.coprime_primes hp (Nat.mem_primesLE.mp hh).2).mpr (Ne.symm hne)
  let a := ((↑(p^e : ℕ) : ZMod M)⁻¹).val
  have h : p^e * a ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    rw [Nat.cast_mul,Nat.cast_one]
    dsimp only [a]
    rw [ZMod.natCast_zmod_val,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hco)]
  exact ⟨a,fun q hq => h.of_dvd (Finset.dvd_prod_of_mem (fun n => n) hq)⟩

lemma class_sift6 (N Z : ℕ) {d : ℕ} (hd : IsPrimePow d) :
    ∃ p a : ℕ, ((primeclass6 N d).card : ℝ) ≤ Z +
      sift (Z.primesLE.erase p) a (↑(a+N/d : ℕ) : ℝ) := by
  have hd0 := hd.pos
  obtain ⟨p,e,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp hd
  obtain ⟨a,ha⟩ := residue_shift6 Z hp e
  let R := primeclass6 N (p^e)
  have hlo : (R.filter (fun r => r ≤ Z)).card ≤ Z := by
    apply card_interval6
    intro r h
    obtain ⟨hr,hz⟩ := Finset.mem_filter.mp h
    exact ⟨(class_mem6.mp hr).1.2.pos,hz⟩
  have hhi : (R.filter (fun r => ¬ r ≤ Z)).card ≤
      (survivors (Z.primesLE.erase p) a (↑(a+N/(p^e) : ℕ) : ℝ)).card := by
    refine Finset.card_le_card_of_injOn (fun r => a + (r-1)/(p^e)) ?_
      ((class_inj6 (N:=N) hd0 a).mono (Finset.filter_subset _ _))
    intro r h
    obtain ⟨hr,hz⟩ := Finset.mem_filter.mp h
    obtain ⟨h0,hle,he⟩ := class_parameters6 hd0 hr
    simp only [Finset.mem_coe,survivor_iff,Nat.floor_natCast]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    intro q hq hv
    have hcong : p^e * (a + (r-1)/(p^e)) ≡ r [MOD q] := by
      rw [mul_add,add_comm]
      exact (Nat.ModEq.refl _).add (ha q hq) |>.trans (by rw [he])
    have hqr := (hcong.dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_right hv _)
    obtain ⟨hqz,hqp⟩ := Nat.mem_primesLE.mp (Finset.mem_erase.mp hq).2
    exact hz (((Nat.prime_dvd_prime_iff_eq hqp (class_mem6.mp hr).1.2).mp hqr).symm.le.trans hqz)
  refine ⟨p,a,?_⟩
  unfold sift
  exact_mod_cast ((Finset.card_filter_add_card_filter_not (s:=R) (fun r => r ≤ Z)).symm.le.trans
    (Nat.add_le_add hlo hhi))

lemma control_class6 {C H : ℝ} (hc : 0 < C) (hh : 0 < H)
    {N Z d : ℕ} (hz : 4294967296 ≤ Z) (hp : IsPrimePow d)
    (hcontrol : ∀ v : Finset ℕ, allPrime v → v.card ≤ Z.primesLE.card →
        control C H (clock Z) v) :
    C * ((primeclass6 N d).card : ℝ) * Real.log Z ≤
      2 * (N / (d:ℝ)) + (C + H * uErr 1) * (Z * Real.log Z) := by
  obtain ⟨p,a,ha⟩ := class_sift6 N Z hp
  let v := Z.primesLE.erase p
  have hprime : allPrime v := fun q hq => (Nat.mem_primesLE.mp (Finset.mem_erase.mp hq).2).2
  have hcard : v.card ≤ Z.primesLE.card := Finset.card_le_card (Finset.erase_subset _ _)
  have hle : (a:ℝ) ≤ ↑(a+N/d : ℕ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have h := (hcontrol v hprime hcard a ↑(a+N/d : ℕ) (by positivity) hle 1 le_rfl).1
  have hF : upperF 1 = 1 := by simpa using upper_first (x:=1) le_rfl (by norm_num)
  have hz0 : 0 < Z := by omega
  have ht : Real.exp (clock Z) ≤ Z :=
    (Real.exp_le_exp.mpr (clock_ok _ hz).2.1).trans (Real.exp_log (by positivity : 0 < (Z:ℝ))).le
  rw [Nat.cast_add,add_sub_cancel_left,hF,mul_one,one_mul] at h
  rw [Nat.cast_add] at ha
  have h1 : C * ((primeclass6 N d).card : ℝ) ≤ C * Z +
      (N / (d:ℝ)) * density v + H * Z * uErr 1 := by
    have h2 := mul_le_mul_of_nonneg_right (Nat.cast_div_le (m:=N) (n:=d) (α:=ℝ)) (density_pos hprime).le
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hh.le) (uErr_pos 1).le
    change ((primeclass6 N d).card : ℝ) ≤ Z + sift v a (↑a + ↑(N/d : ℕ)) at ha
    linarith [mul_le_mul_of_nonneg_left ha hc.le]
  have h4 : density v * Real.log Z ≤ 2 := erase_density6 _ _
  linarith [mul_le_mul_of_nonneg_right h1 (log_nat_pos6 Z),
    mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (N : ℝ) / d)]

lemma class_uniform6 :
    ∃ B : ℝ, 0 < B ∧ ∀ Z ≥ 4294967296, ∀ d : ℕ, IsPrimePow d →
      d ≤ 2 * Z^2 → theta_ap6 (Z^4) d ≤ B * (↑(Z^4 : ℕ) / (d:ℝ)) := by
  obtain ⟨C,H,D,hc,hh,_,hctrl⟩ := sieve_levels clock_ok
  have hu := uErr_pos 1
  refine ⟨8 * (1+C+H*uErr 1) / C,by positivity,?_⟩
  intro Z hz d hd hmax
  have hdp := hd.pos
  have h := control_class6 hc hh (N:=Z^4) hz hd (fun v hv hcard => (hctrl _ hz v hv hcard).2)
  have h1 : Z * Real.log Z ≤ 2 * (↑(Z^4 : ℕ) / (d:ℝ)) := by
    calc
      _ ≤ (Z:ℝ) * Z := mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) (by positivity)
      _ ≤ _ := by
        rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
        have hh' : (d:ℝ) ≤ 2*(Z:ℝ)^2 := by exact_mod_cast hmax
        push_cast
        linarith [mul_le_mul_of_nonneg_left hh' (sq_nonneg (Z:ℝ))]
  have h2 := class_theta6 (Z^4) d
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h2
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_left h2 hc.le,
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C+H*uErr 1)]

noncomputable def shift_weight6 (N d : ℕ) : ℝ := Λ d * theta_ap6 N d

lemma shift_nonneg6 (N d : ℕ) : 0 ≤ shift_weight6 N d :=
  mul_nonneg vonMangoldt_nonneg (class_theta_pos6 N d)

lemma psi_eq6 (N : ℕ) :
    Chebyshev.psi N = ∑ r ∈ Icc 1 N, Λ r := by
  rw [Chebyshev.psi,Nat.floor_natCast,←Finset.Icc_add_one_left_eq_Ioc]
  rfl

lemma psi_nonneg6 (N : ℕ) : 0 ≤ Chebyshev.psi N := by
  rw [psi_eq6]
  exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg

lemma class_lambda6 (N : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    theta_ap6 N p ≤ ∑ r ∈ Icc 1 N, Λ r * (if r % p = 1 then 1 else 0) := by
  let f : ℕ → ℝ := fun r => Λ r * (if r % p = 1 then 1 else 0)
  have he : theta_ap6 N p = ∑ r ∈ primeclass6 N p, f r := by
    apply Finset.sum_congr rfl
    intro r h
    obtain ⟨⟨_,hr⟩,hdv⟩ := class_mem6.mp h
    have h1 := (Nat.modEq_iff_dvd' hr.one_lt.le).mpr hdv
    have h2 : r % p = 1 := (show r%p = 1%p from h1.symm).trans (Nat.mod_eq_of_lt hp.one_lt)
    dsimp only [f]
    rw [ite_eq_left h2,mul_one,vonMangoldt_apply_prime hr]
  rw [he]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r h
    obtain ⟨⟨hr,hp⟩,_⟩ := class_mem6.mp h
    exact Finset.mem_Icc.mpr ⟨hp.pos,hr⟩
  · intro i _ _
    exact mul_nonneg vonMangoldt_nonneg (by split_ifs <;> simp)

lemma weight_disc6 (N : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    shift_weight6 N p ≤ discrepancy6 N p + Chebyshev.psi N * (Λ p / (p:ℝ)) := by
  rw [shift_weight6,discrepancy6,psi_eq6,vonMangoldt_apply_prime hp]
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left (class_lambda6 N hp) (log_nat_pos6 p)]

lemma middle_bound6 {N Z K d : ℕ} (hk : 0 < K) (hd : N < 2^d)
    (hz : 4294967296 ≤ Z^2) (hn : N = Z^4)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ P, K^4 < p ∧ K^2*p^2 ≤ N) :
    (∑ p ∈ P, shift_weight6 N p) ≤ Chebyshev.psi N * (Real.log N / 2) +
      (2000 * d * ((d:ℝ)+1)^2 * (Real.log N)^2 * N) / K := by
  have hsub : P ⊆ range (Z^2+1) := by
    intro p h
    have hle : p^2 ≤ (Z^2)^2 := by
      rw [←pow_mul,←hn]
      exact (Nat.le_mul_of_pos_left _ (pow_pos hk 2)).trans (hq p h).2
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    by_contra! hh
    exact hle.not_gt (Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0))
  have hM : (∑ p ∈ P, Λ p / (p:ℝ)) ≤ Real.log N / 2 := by
    calc
      _ ≤ mangoldtSum (Z^2) := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
      _ ≤ _ := by
        have h := mangoldt_bound hz
        rw [hn,Nat.cast_pow,Real.log_pow]
        rw [Nat.cast_pow,Real.log_pow] at h
        norm_num at *
        linarith
  have hm := mean_estimate6 hk hd P hp hq
  rw [average_swap6] at hm
  have hdisc := (le_abs_self _).trans ((le_div_iff₀ (by positivity : (0:ℝ) < K)).mpr hm)
  have hsum := Finset.sum_le_sum (s:=P) (fun p h => weight_disc6 N (hp p h))
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  linarith [mul_le_mul_of_nonneg_left hM (psi_nonneg6 N)]

lemma composite_tail6 {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ C * √x)
    (d X : ℕ) (hx : 0 < X) (S : Finset ℕ)
    (hs : ∀ n ∈ S, ¬Nat.Prime n ∧ X^2 < n ∧ n ≤ (2^d*X)^2) :
    ∑ n ∈ S, Λ n / (n:ℝ) ≤ 4*C/X := by
  induction d generalizing X S with
  | zero =>
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n h
      have := hs n h
      rw [pow_zero,one_mul] at this
      omega
    rw [he,Finset.sum_empty]
    positivity
  | succ d ih =>
    let s := S.filter (fun n => n ≤ (2*X)^2)
    let t := S.filter (fun n => ¬ n ≤ (2*X)^2)
    have h1 : ∑ n ∈ s, Λ n ≤ C * (2 * X) := by
      have hsub : s ⊆ (Ioc 0 ((2*X)^2)).filter (fun n => ¬Nat.Prime n) := by
        intro n hn
        obtain ⟨h,h'⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(pow_pos hx 2).trans (hs _ h).2.1,h'⟩,(hs _ h).1⟩
      have h := hC (↑((2*X)^2 : ℕ) : ℝ)
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,Nat.cast_pow,
        Real.sqrt_sq (by positivity),Nat.cast_mul,Nat.cast_ofNat] at h
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans h
    have h2 : ∑ n ∈ s, Λ n / (n:ℝ) ≤ 2*C/X := by
      calc
        _ ≤ ∑ n ∈ s, Λ n / ((X:ℝ)^2) := by
          apply Finset.sum_le_sum
          intro n hn
          apply div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity)
          exact_mod_cast (hs n (Finset.mem_filter.mp hn).1).2.1.le
        _ ≤ (C * (2*X)) / (X:ℝ)^2 := by
          rw [←Finset.sum_div]
          exact div_le_div_of_nonneg_right h1 (by positivity)
        _ = _ := by field_simp
    have ht (n : ℕ) (hn : n ∈ t) : ¬Nat.Prime n ∧ (2*X)^2 < n ∧ n ≤ (2^d*(2*X))^2 := by
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hn
      have h3 := (hs _ h).2.2
      rw [pow_succ 2 d,mul_assoc] at h3
      exact ⟨(hs _ h).1,lt_of_not_ge h',h3⟩
    have h4 := ih (2*X) (by positivity) t ht
    rw [Nat.cast_mul,Nat.cast_ofNat] at h4
    rw [←Finset.sum_filter_add_sum_filter_not S (fun n => n ≤ (2*X)^2)]
    refine (add_le_add h2 h4).trans ?_
    apply le_of_eq
    field_simp
    ring

lemma composite_bound6 {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ C * √x)
    {K N d : ℕ} (hk : 0 < K) (hd : N < 2^d)
    (S : Finset ℕ) (hs : ∀ n ∈ S, ¬Nat.Prime n ∧ K^4 < n ∧ n ≤ N) :
    ∑ n ∈ S, shift_weight6 N n ≤ 4*C / (K:ℝ)^2 * (N * Real.log N) := by
  have h : ∀ n ∈ S, ¬Nat.Prime n ∧ (K^2)^2 < n ∧ n ≤ (2^d*K^2)^2 := by
    intro n hn
    obtain ⟨h1,h2,h3⟩ := hs n hn
    exact ⟨h1,by rw [←pow_mul];exact h2,(h3.trans hd.le).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos hk 2)).trans (Nat.le_self_pow (by decide) _))⟩
  have ht := composite_tail6 hc hC d (K^2) (by positivity) S h
  rw [Nat.cast_pow] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht
    (mul_nonneg (Nat.cast_nonneg N) (log_nat_pos6 N)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  have h0 := (pow_pos hk 4).trans (hs n hn).2.1
  have h1 := (Nat.cast_le (α:=ℝ)).mpr (class_trivial6 N h0)
  have h2 := (class_theta6 N n).trans (mul_le_mul_of_nonneg_right (h1.trans Nat.cast_div_le)
    (log_nat_pos6 N))
  exact (mul_le_mul_of_nonneg_left h2 vonMangoldt_nonneg).trans (by
    apply le_of_eq
    simp only [div_eq_mul_inv]
    ring)

lemma weight_swap6 (N : ℕ) (S : Finset ℕ) :
    ∑ d ∈ S, shift_weight6 N d =
      ∑ r ∈ N.primesLE, Real.log r * ∑ d ∈ S.filter (fun d => d ∣ r-1), Λ d := by
  simp only [shift_weight6,theta_ap6,primeclass6,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> ring

lemma shift_divisors6 {N r : ℕ} (hr : r ∈ N.primesLE) :
    (range (N+1)).filter (fun d => d ∣ r-1) = (r-1).divisors := by
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hr
  have h0 : 0 < r-1 := Nat.sub_pos_of_lt hp.one_lt
  ext d
  rw [Finset.mem_filter,Finset.mem_range,Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2,h0.ne'⟩, fun h => ⟨by have := Nat.le_of_dvd h0 h.1;omega,h.1⟩⟩

lemma weight_total6 (N : ℕ) :
    ∑ d ∈ range (N+1), shift_weight6 N d =
      ∑ r ∈ N.primesLE, Real.log r * Real.log ↑(r-1 : ℕ) := by
  rw [weight_swap6]
  apply Finset.sum_congr rfl
  intro r h
  rw [shift_divisors6 h,vonMangoldt_sum]

lemma theta_eq6 (N : ℕ) : Chebyshev.theta N = ∑ r ∈ N.primesLE, Real.log r := by
  rw [Chebyshev.theta_eq_sum_primesLE,Nat.floor_natCast]

lemma theta_ub6 (N : ℕ) : Chebyshev.theta N ≤ 6*(N:ℝ) := by
  refine (Chebyshev.theta_le_psi _).trans
    ((Chebyshev.psi_le_const_mul_self (by positivity)).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := Real.log_pow 2 2
  norm_num at h
  linarith [Real.log_two_lt_d9]

lemma psi_lb6 {N : ℕ} (hn : 7 ≤ N) : (N:ℝ)/2 ≤ Chebyshev.psi N := by
  refine le_trans ?_ (Chebyshev.psi_ge_of_seven_le hn)
  linarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg N)]

lemma theta_high6 {Z : ℕ} (hz : 1000 ≤ Z) :
    (8/9:ℝ)*Chebyshev.psi (↑(Z^4 : ℕ)) ≤
      Chebyshev.theta (↑(Z^4 : ℕ)) - Chebyshev.theta (↑(Z^3 : ℕ)) := by
  have hz' : (1000:ℝ) ≤ Z := by exact_mod_cast hz
  have h7 : 7 ≤ Z^4 := (show 7 ≤ Z by omega).trans (Nat.le_self_pow (by decide) _)
  have h1 := psi_lb6 h7
  have h2 := theta_ub6 (Z^3)
  have h3 := Chebyshev.psi_sub_theta_le
    (show 1 ≤ (↑(Z^4 : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ Z^4 by omega))
  push_cast at h1 h2 h3 ⊢
  have hs : √((Z:ℝ)^4) = (Z:ℝ)^2 := by
    rw [show (Z:ℝ)^4 = ((Z:ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [hs,Real.log_pow,Nat.cast_ofNat] at h3
  have hb := mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg Z)) (sq_nonneg (Z:ℝ))
  have h4 := mul_le_mul_of_nonneg_left hz' (show (0:ℝ) ≤ (Z:ℝ)^3 by positivity)
  linarith [show (0:ℝ) ≤ (Z:ℝ)^3 by positivity]

lemma total_lb6 {Z : ℕ} (hz : 1000 ≤ Z) :
    (2/3:ℝ) * Chebyshev.psi (↑(Z^4 : ℕ)) * Real.log ↑(Z^4 : ℕ) ≤
      ∑ d ∈ range (Z^4+1), shift_weight6 (Z^4) d := by
  have hi := theta_high6 hz
  rw [theta_eq6,theta_eq6] at hi
  have hsub : (Z^3).primesLE ⊆ (Z^4).primesLE :=
    Nat.primesLE_mono (Nat.pow_le_pow_right (by omega) (by decide))
  rw [←Finset.sum_sdiff_eq_sub hsub] at hi
  rw [weight_total6]
  calc
    _ = (8/9:ℝ) * Chebyshev.psi (↑(Z^4 : ℕ)) * Real.log ↑(Z^3 : ℕ) := by
      push_cast
      rw [Real.log_pow,Real.log_pow]
      norm_num
      ring
    _ ≤ (∑ r ∈ (Z^4).primesLE \ (Z^3).primesLE, Real.log r) * Real.log ↑(Z^3 : ℕ) :=
      mul_le_mul_of_nonneg_right hi (log_nat_pos6 _)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset
        (s:=(Z^4).primesLE) (t:=(Z^3).primesLE)) (fun r _ _ => mul_nonneg
          (log_nat_pos6 _) (log_nat_pos6 _)))
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hr
      have hp := (Nat.mem_primesLE.mp h).2
      have hz' : Z^3 < r := lt_of_not_ge (fun hh => h' (Nat.mem_primesLE.mpr ⟨hh,hp⟩))
      exact mul_le_mul_of_nonneg_left (log_nat_mono6 (by omega)) (log_nat_pos6 _)

def shifted_good6 (N : ℕ) : Finset ℕ :=
  N.primesLE.filter (fun r => ∃ p ∈ N.primesLE, p ∣ r-1 ∧ p+r < p^2)

lemma good_bound6 {N Z : ℕ} (hn : N = Z^4)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p ∈ N.primesLE ∧ 2*Z^2 < p) :
    ∑ d ∈ S, shift_weight6 N d ≤ (shifted_good6 N).card * (Real.log N)^2 := by
  rw [weight_swap6]
  let f := fun r : ℕ => Real.log r * ∑ d ∈ S.filter (fun d => d ∣ r-1), Λ d
  have he : ∑ r ∈ N.primesLE, f r = ∑ r ∈ shifted_good6 N, f r := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hx
    have h0 : S.filter (fun d => d ∣ r-1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hP,hdv⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpp,hbig⟩ := hs p hP
      have hpN := (Nat.mem_primesLE.mp hpp).1
      have hrN := (Nat.mem_primesLE.mp hr).1
      have hs' := Nat.pow_lt_pow_left hbig (by decide : 2 ≠ 0)
      have hpr : p+r < p^2 := by
        have h4 : (2*Z^2)^2 = 4*N := by rw [hn];ring
        omega
      exact hx (Finset.mem_filter.mpr ⟨hr,p,hpp,hdv,hpr⟩)
    simp [f,h0]
  change (∑ r ∈ N.primesLE, f r) ≤ _
  rw [he]
  calc
    _ ≤ ∑ _r ∈ shifted_good6 N, (Real.log N)^2 := by
      apply Finset.sum_le_sum
      intro r hr
      have h := (Finset.mem_filter.mp hr).1
      have hle := (Nat.mem_primesLE.mp h).1
      have hsub : S.filter (fun d => d ∣ r-1) ⊆ (r-1).divisors := by
        intro d hd
        have hp := (Nat.mem_primesLE.mp h).2.one_lt
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,by omega⟩
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n => Λ n) hsub
        (fun _ _ _ => vonMangoldt_nonneg)
      rw [vonMangoldt_sum] at h2
      rw [sq]
      exact mul_le_mul (log_nat_mono6 hle) (h2.trans (log_nat_mono6 (by omega)))
        (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg) (log_nat_pos6 _)
    _ = _ := by simp

lemma band_bound6 {B : ℝ} {Z : ℕ} (hd : ∀ d : ℕ, IsPrimePow d → d ≤ 2*Z^2 →
    theta_ap6 (Z^4) d ≤ B*(↑(Z^4 : ℕ)/(d:ℝ)))
    (S : Finset ℕ) (hs : ∀ d ∈ S, d ≤ 2*Z^2) :
    ∑ d ∈ S, shift_weight6 (Z^4) d ≤ B * ↑(Z^4 : ℕ) * ∑ d ∈ S, Λ d / (d:ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d h
  by_cases hpp : IsPrimePow d
  · refine (mul_le_mul_of_nonneg_left (hd d hpp (hs _ h)) vonMangoldt_nonneg).trans ?_
    apply le_of_eq
    simp only [div_eq_mul_inv]
    ring
  · simp [shift_weight6,vonMangoldt_eq_zero_iff.mpr hpp]

lemma small_bound6 {B : ℝ} (hb : 0 < B) {Z K : ℕ} (hk : 4294967296 ≤ K)
    (hmax : K^4 ≤ 2*Z^2) (hd : ∀ d : ℕ, IsPrimePow d → d ≤ 2*Z^2 →
    theta_ap6 (Z^4) d ≤ B*(↑(Z^4 : ℕ)/(d:ℝ))) :
    ∑ d ∈ range (K^4+1), shift_weight6 (Z^4) d ≤
      B * ↑(Z^4 : ℕ) * (4 * Real.log K) := by
  have h4 := hk.trans (Nat.le_self_pow (by decide : 4 ≠ 0) K)
  refine (band_bound6 hd _ (fun d h => (Nat.le_of_lt_succ (Finset.mem_range.mp h)).trans hmax)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := mangoldt_bound h4
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h
  exact h.trans (by linarith)

lemma near_bound6 {B : ℝ} (hb : 0 < B) {Z K R : ℕ} (hk : 4294967296 ≤ K)
    (hr : 4294967296 ≤ R) (he : K*R = Z^2)
    (hd : ∀ d : ℕ, IsPrimePow d → d ≤ 2*Z^2 → theta_ap6 (Z^4) d ≤ B*(↑(Z^4 : ℕ)/(d:ℝ))) :
    ∑ d ∈ Ioc R (2*Z^2), shift_weight6 (Z^4) d ≤
      B * ↑(Z^4 : ℕ) * (Real.log K + 2) := by
  have hk0 : 0 < K := by omega
  have hr0 : 0 < R := by omega
  have hR : R ≤ 2*Z^2 := by
    have := Nat.le_mul_of_pos_left R hk0
    omega
  refine (band_bound6 hd _ (fun _ h => (Finset.mem_Ioc.mp h).2)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he' : mangoldtSum R + ∑ d ∈ Ioc R (2*Z^2), Λ d / (d:ℝ) = mangoldtSum (2*Z^2) := by
    rw [←Finset.Ico_add_one_add_one_eq_Ioc]
    exact Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hR 1)
  have hh := mangoldt_bound (hr.trans hR)
  have helog : Real.log ↑(2*Z^2 : ℕ) = Real.log 2 + (Real.log K + Real.log R) := by
    rw [←he]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity)]
  rw [helog] at hh
  linarith [mangoldt_lower hr,Real.log_two_lt_d9]

lemma weight_union6 (N : ℕ) (S T : Finset ℕ) :
    (∑ d ∈ S ∪ T, shift_weight6 N d) ≤
      ∑ d ∈ S, shift_weight6 N d + ∑ d ∈ T, shift_weight6 N d := by
  rw [←Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => shift_nonneg6 _ _)

lemma weight_cover6 (N K R Z : ℕ)
    (A P E T G : Finset ℕ) (ha : A = range (K^4+1))
    (hp : P = R.primesLE.filter (fun p => K^4 < p))
    (he : E = Ioc R (2*Z^2))
    (ht : T = (Ioc (K^4) N).filter (fun n => ¬ Nat.Prime n))
    (hg : G = N.primesLE.filter (fun p => 2*Z^2 < p)) :
    (∑ d ∈ range (N+1), shift_weight6 N d) ≤
      (∑ d ∈ A, shift_weight6 N d) + (∑ d ∈ P, shift_weight6 N d) +
      (∑ d ∈ E, shift_weight6 N d) + (∑ d ∈ T, shift_weight6 N d) +
      (∑ d ∈ G, shift_weight6 N d) := by
  have hsub : range (N+1) ⊆ A ∪ P ∪ E ∪ T ∪ G := by
    intro n hn
    have hn' := Finset.mem_range.mp hn
    simp only [ha,hp,he,ht,hg,Finset.mem_union,Finset.mem_range,Finset.mem_filter,
      Nat.mem_primesLE,Finset.mem_Ioc]
    by_cases h : Nat.Prime n <;> simp only [h,and_true,not_true,and_false,not_false_eq_true] <;>
      omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => shift_nonneg6 _ _)).trans ?_
  exact (weight_union6 _ _ _).trans (add_le_add_left
    ((weight_union6 _ _ _).trans (add_le_add_left
      ((weight_union6 _ _ _).trans (add_le_add_left (weight_union6 _ _ _) _)) _)) _)

lemma good_prelim6 {B C : ℝ} (hb : 0 < B) (hc : 0 ≤ C)
    (hC : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ C * √x)
    {N Z K R d : ℕ} (hk : 4294967296 ≤ K) (hz : K^2 ≤ Z)
    (hr : 4294967296 ≤ R) (he : K*R = Z^2) (hn : N = Z^4) (hd : N < 2^d)
    (hB : ∀ a : ℕ, IsPrimePow a → a ≤ 2*Z^2 → theta_ap6 N a ≤ B*(↑N/(a:ℝ))) :
    (N:ℝ)*Real.log N/12 ≤
      B*N*(5*Real.log K+2) +
      (2000 * d * ((d:ℝ)+1)^2 * (Real.log N)^2 * N) / K +
      4*C / (K:ℝ)^2 * (N * Real.log N) +
      (shifted_good6 N).card * (Real.log N)^2 := by
  let P := R.primesLE.filter (fun p => K^4 < p)
  let T := (Ioc (K^4) N).filter (fun n => ¬ Nat.Prime n)
  let G := N.primesLE.filter (fun p => 2*Z^2 < p)
  have hk0 : 0 < K := by omega
  have hz' := (hk.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans hz
  have hz'' := hz'.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hh : K^4 ≤ 2*Z^2 := by
    have h := Nat.pow_le_pow_left hz 2
    rw [←pow_mul] at h
    norm_num at h
    omega
  have hP1 (p : ℕ) (h : p ∈ P) : Nat.Prime p :=
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp h).1).2
  have hP2 (p : ℕ) (h : p ∈ P) : K^4 < p ∧ K^2*p^2 ≤ N := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    refine ⟨h2,?_⟩
    rw [←mul_pow,hn,show Z^4 = (Z^2)^2 by ring,←he]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mem_primesLE.mp h1).1) _
  have hT (n : ℕ) (h : n ∈ T) : ¬Nat.Prime n ∧ K^4 < n ∧ n ≤ N :=
    ⟨(Finset.mem_filter.mp h).2, Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1⟩
  have hG (p : ℕ) (h : p ∈ G) : p ∈ N.primesLE ∧ 2*Z^2 < p := Finset.mem_filter.mp h
  have hP := middle_bound6 hk0 hd hz'' hn P hP1 hP2
  have hT' := composite_bound6 hc hC hk0 hd T hT
  have hG' := good_bound6 hn G hG
  have hcv := weight_cover6 N K R Z (range (K^4+1)) P (Ioc R (2*Z^2)) T G rfl rfl rfl rfl rfl
  have hpsi := psi_lb6 (show 7 ≤ N by
    rw [hn]
    exact (show 7 ≤ Z by omega).trans (Nat.le_self_pow (by decide) _))
  have hpsi' := mul_le_mul_of_nonneg_right hpsi (log_nat_pos6 N)
  subst N
  have ha := small_bound6 hb hk hh hB
  have hE := near_bound6 hb hk hr he hB
  have hlo := total_lb6 (show 1000 ≤ Z by omega)
  linarith only [ha,hE,hP,hT',hG',hcv,hpsi',hlo]

lemma absorb6 {N K d : ℕ} {B C : ℝ}
    (hk : 0 < K) (hn : 1 < N)
    (h1 : B*(5*Real.log K + 2) ≤ Real.log N / 48)
    (h2 : 96000 * d * ((d:ℝ)+1)^2 * Real.log N ≤ K)
    (h3 : 192*C ≤ (K:ℝ)^2)
    (h : (N:ℝ)*Real.log N/12 ≤
      B*N*(5*Real.log K+2) +
      (2000 * d * ((d:ℝ)+1)^2 * (Real.log N)^2 * N) / K +
      4*C / (K:ℝ)^2 * (N * Real.log N) +
      (shifted_good6 N).card * (Real.log N)^2) :
    (N:ℝ) ≤ 48 * (shifted_good6 N).card * Real.log N := by
  have hlog := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hNL := mul_nonneg (Nat.cast_nonneg N) hlog.le
  have hB := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
  have hC : 4*C / (K:ℝ)^2 * (N * Real.log N) ≤ (N:ℝ)*Real.log N / 48 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right h3 hNL]
  have hE : (2000 * d * ((d:ℝ)+1)^2 * (Real.log N)^2 * N) / K ≤
      (N:ℝ)*Real.log N / 48 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right h2 hNL]
  apply le_of_mul_le_mul_right _ hlog
  linarith only [h,hB,hC,hE]

lemma first_error6 {B : ℝ} (hb : 0 < B) {u k : ℕ} (hu : 100*B ≤ u) (hk : 2 ≤ k) :
    B*(5*Real.log ↑(2^k : ℕ) + 2) ≤ Real.log ↑(((2^k)^u)^4 : ℕ)/48 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ (k:ℝ) * Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  push_cast
  simp only [Real.log_pow,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left hl hb.le,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ (k:ℝ) * Real.log 2 by linarith)]

lemma second_error6 {u k : ℕ} (hk : 1 ≤ k)
    (h : 96000 * (4*(u:ℝ)+2)^4 * (k:ℝ)^4 ≤ (2:ℝ)^k) :
    96000 * (↑(k*u*4+1 : ℕ) : ℝ) * ((↑(k*u*4+1 : ℕ) : ℝ)+1)^2 *
        Real.log ↑(((2^k)^u)^4 : ℕ) ≤ ↑(2^k : ℕ) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let V := (4*(u:ℝ)+2)*k
  have hv : 0 ≤ V := by unfold V; positivity
  have h1 : (↑(k*u*4+1 : ℕ) : ℝ) + 1 ≤ V := by
    unfold V
    push_cast
    linarith
  have h2 : Real.log ↑(((2^k)^u)^4 : ℕ) ≤ V := by
    unfold V
    push_cast
    simp only [Real.log_pow,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (show 0 ≤ (u:ℝ)*k by positivity)]
  have h3 : (↑(k*u*4+1 : ℕ) : ℝ) ≤ V := by linarith
  have hlog := log_nat_pos6 (((2^k)^u)^4)
  calc
    _ ≤ 96000 * V * V^2 * V := by gcongr
    _ = 96000 * (4*(u:ℝ)+2)^4 * (k:ℝ)^4 := by unfold V;ring
    _ ≤ _ := by push_cast;exact h

lemma eventual_scale6 (u : ℕ) (C : ℝ) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀, 4294967296 ≤ 2^k ∧
      96000 * (4*(u:ℝ)+2)^4 * (k:ℝ)^4 ≤ (2:ℝ)^k ∧ 192*C ≤ (↑(2^k : ℕ) : ℝ)^2 := by
  let W := 96000 * (4*(u:ℝ)+2)^4
  have hw : 0 < W := by unfold W; positivity
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (by norm_num : (1:ℝ) < 2)).eventually_le_const (show (0:ℝ) < 1/W by positivity)
  have h2 := Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 2 by norm_num)) (192*C)
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine ⟨max 32 m,by omega,?_⟩
  intro k hk
  obtain ⟨h₁,h₂⟩ := hm k (by omega)
  have h3 : 4294967296 ≤ (2:ℕ)^k :=
    Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 32 ≤ k by omega)
  refine ⟨h3,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) hw,one_mul,mul_comm] at h₁
    exact h₁
  · push_cast
    exact h₂.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))

lemma geometric_good6 :
    ∃ A k₀ : ℕ, 1 < A ∧ 2 ≤ k₀ ∧ ∀ k ≥ k₀,
      (↑(A^k : ℕ) : ℝ) ≤ 48 * (shifted_good6 (A^k)).card * Real.log ↑(A^k : ℕ) := by
  obtain ⟨B,hb,hB⟩ := class_uniform6
  obtain ⟨C₀,hC₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := max C₀ 0
  have hc : 0 ≤ C := le_max_right _ _
  have hC (x : ℝ) : Chebyshev.psi x - Chebyshev.theta x ≤ C * √x :=
    (hC₀ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  obtain ⟨v,hv⟩ := exists_nat_gt (100*B)
  let u := v+2
  have hu : 2 ≤ u := by unfold u;omega
  have hu' : 100*B ≤ u := by unfold u;push_cast;linarith
  obtain ⟨k₀,hk₀,hscale⟩ := eventual_scale6 u C
  refine ⟨2^(u*4),k₀,one_lt_pow₀ (by decide) (by omega),hk₀,?_⟩
  intro k hk
  let K := 2^k
  let Z := K^u
  let R := K^(u*2-1)
  obtain ⟨hK,hE,hT⟩ := hscale k hk
  have hK0 : 0 < K := by unfold K; positivity
  have hK' : K ≤ Z := Nat.le_self_pow (by omega) _
  have hZ : K^2 ≤ Z := Nat.pow_le_pow_right hK0 hu
  have hR : 4294967296 ≤ R := hK.trans (Nat.le_self_pow (by omega) _)
  have he : K*R = Z^2 := by
    rw [mul_comm]
    unfold R Z
    rw [←pow_succ,←pow_mul K u 2,show (u*2-1)+1=u*2 by omega]
  have hz : 4294967296 ≤ Z := hK.trans hK'
  have hZ4 : 1 < Z^4 := (show 1 < Z by omega).trans_le (Nat.le_self_pow (by decide) _)
  have hN : (2^(u*4))^k = Z^4 := by
    unfold Z K
    rw [←pow_mul,←pow_mul,←pow_mul]
    congr 1
    ring
  have hd : Z^4 < 2^(k*u*4+1) := by
    unfold Z K
    rw [←pow_mul,←pow_mul]
    rw [←mul_assoc]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  rw [hN]
  exact absorb6 hK0 hZ4 (first_error6 hb hu' (hk₀.trans hk))
    (second_error6 (by omega) hE) hT
    (good_prelim6 hb hc hC hK hZ hR he rfl hd (hB Z hz))

theorem shifted_positive_proportion6 :
    ∃ c X₀ : ℝ, 0 < c ∧ 1 < X₀ ∧ ∀ X ≥ X₀,
      ∃ N : ℕ, (N:ℝ) ≤ X ∧ c * (X / Real.log X) ≤ (shifted_good6 N).card := by
  obtain ⟨A,k₀,ha,hk₀,h⟩ := geometric_good6
  have ha' : (1:ℝ) < A := by exact_mod_cast ha
  have hA : 0 < (A:ℝ) := by linarith
  have h0 : 1 < (A:ℝ)^k₀ := one_lt_pow₀ ha' (by omega)
  refine ⟨1 / (48 * (A:ℝ)), (A:ℝ)^k₀,by positivity,h0,?_⟩
  intro X hx
  have hx' := h0.trans_le hx
  have hlog := Real.log_pos hx'
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hx'.le ha'
  have hle : k₀ ≤ k := by
    have hlt := (pow_lt_pow_iff_right₀ ha').mp (hx.trans_lt hk')
    omega
  have hN : (↑(A^k : ℕ) : ℝ) ≤ X := by rw [Nat.cast_pow];exact hk
  have hln := Real.log_le_log (by positivity) hN
  have h1 := (h k hle).trans (mul_le_mul_of_nonneg_left hln (by positivity))
  rw [pow_succ] at hk'
  rw [Nat.cast_pow] at h1
  refine ⟨A^k,hN,?_⟩
  rw [div_mul_div_comm,one_mul,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h1 hA.le]

lemma pair_exists6 {N r : ℕ} (hr : r ∈ shifted_good6 N) : ∃ p : ℕ, Pair r p := by
  obtain ⟨hr,p,hp,hd,hs⟩ := Finset.mem_filter.mp hr
  have hr' := (Nat.mem_primesLE.mp hr).2
  have hp' := (Nat.mem_primesLE.mp hp).2
  have hlt : p < r := by
    have hr0 := hr'.one_lt
    have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hr'.one_lt) hd
    omega
  have ho := hp'.eq_two_or_odd.resolve_left (by rintro h; subst p; norm_num at hs;omega)
  have hpr := hp'.two_le
  exact ⟨p,hp',hr',hlt,ho,hr'.eq_two_or_odd.resolve_left (by omega),hd,hs⟩

lemma good_injection6 {Y : ℝ} (hy : 0 ≤ Y) {N : ℕ} (hN : (N:ℝ) ≤ Real.sqrt Y) :
    (shifted_good6 N).card ≤ squareOffsetCount Y := by
  classical
  let Q := (Finset.range (⌊Y⌋₊+1)).filter Square
  have pairs : ∀ r : ℕ, ∃ p : ℕ, r ∈ shifted_good6 N → Pair r p := by
    intro r
    by_cases h : r ∈ shifted_good6 N
    · obtain ⟨p,hp⟩ := pair_exists6 h
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun hr => (h hr).elim⟩
  choose p hp using pairs
  change (shifted_good6 N).card ≤ Q.card
  apply Finset.card_le_card_of_injOn (fun r => ((p r+r)/2)^2)
  · intro r hr
    have hh := hp r hr
    have hp' := pair_density hh
    have hpr := hh.2.2.1
    have hp0 := hh.1.pos
    have hlt := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hr).1).1
    have h₁ : (((p r+r)/2 : ℕ) : ℝ) ≤ Real.sqrt Y :=
      (Nat.cast_le.mpr (by omega : (p r+r)/2 ≤ N)).trans hN
    have h₂ : ((p r+r)/2)^2 ≤ ⌊Y⌋₊ := by
      apply Nat.le_floor
      push_cast
      exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans (Real.sq_sqrt hy).le
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₂),
      pow_pos (by omega) _,⟨(p r+r)/2,rfl⟩,hp'⟩
  · intro a ha b hb he
    exact pair_injective (hp a ha) (hp b hb) he

lemma offset_bound6 :
    ∃ C Y0 : ℝ, 0 < C ∧ 1 < Y0 ∧ ∀ Y ≥ Y0,
      C*(Real.sqrt Y/Real.log Y) ≤ (squareOffsetCount Y : ℝ) := by
  obtain ⟨c,X₀,hc,hx,h⟩ := shifted_positive_proportion6
  refine ⟨2*c,X₀^2,by positivity,by nlinarith,?_⟩
  intro Y hy
  have hy0 : 0 ≤ Y := (sq_nonneg X₀).trans hy
  have hx' : X₀ ≤ Real.sqrt Y := by
    have h₁ := Real.sqrt_le_sqrt hy
    rwa [Real.sqrt_sq (by linarith : 0 ≤ X₀)] at h₁
  obtain ⟨N,hN,hgood⟩ := h (Real.sqrt Y) hx'
  have hcard : ((shifted_good6 N).card : ℝ) ≤ (squareOffsetCount Y : ℝ) :=
    Nat.cast_le.mpr (good_injection6 hy0 hN)
  rw [Real.log_sqrt hy0] at hgood
  exact le_trans (by rw [div_div_eq_mul_div];ring_nf;exact le_rfl) (hgood.trans hcard)

theorem prove_claim_6 : Audit.A6964.claim_6 := by
  refine ⟨offset_bound6,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩ hpos
    exact ⟨infinite_family ha hpos, fun _ hd _ => invariant_family ha hd⟩
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ _ _ hne n
    exact disjoint_family ha hb hne

end Sub.S10797
