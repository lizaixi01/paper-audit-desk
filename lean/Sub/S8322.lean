import Mathlib
import Audit.A7056

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8322

open Audit.A7056

open Filter Topology Finset MeasureTheory
abbrev Word := List (ℕ × ℝ)
variable {L : Word} {z x : ℝ} {a : ℕ}

def admissible (L : Word) := ∀ p∈L, 1 ≤ p.1 ∧ p.2≠0
def control (z : ℝ) (L : Word) := ∀ y∈cumProds (weights L), |z*y| ≤ 1

theorem tailOk (h : admissible ((a,x)::L)) : admissible L :=
  fun _ hp => h _ (List.mem_cons_of_mem _ hp)

theorem headOk (h : admissible ((a,x)::L)) : 1 ≤ a ∧ x≠0 := h _ (List.mem_cons_self)

theorem scaleCum (x y : ℝ) (w : List ℝ) :
    cumProdsFrom (x*y) w=(cumProdsFrom y w).map (x*·) := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih => rw [cumProdsFrom,cumProdsFrom,List.map_cons,mul_assoc,ih]

theorem controlCons : control z ((a,x)::L) ↔ |z*x|≤1 ∧ control (z*x) L := by
  have eq : cumProds (weights ((a,x)::L))=x::(cumProds (weights L)).map (x*·) := by
    unfold weights cumProds
    rw [List.map_cons,cumProdsFrom,←scaleCum x 1,mul_one,one_mul]
  unfold control
  rw [eq,List.forall_mem_cons]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,mul_assoc]

theorem controlZero (L : Word) : control 0 L := fun _ _ => by simp

noncomputable def scale (L : Word) : ℝ := (weights L).prod

theorem scaleCons : scale ((a,x)::L)=x*scale L := rfl
theorem scaleNe (h : admissible L) : scale L≠0 := by
  induction L with
  | nil => exact one_ne_zero
  | cons b L ih =>
    obtain ⟨a,x⟩ := b
    rw [scaleCons]
    exact mul_ne_zero (headOk h).2 (ih (tailOk h))

theorem difference (a : ℕ) (x : ℝ) (L : Word) (n : ℕ) :
    SSum ((a,x)::L) (n+1) - SSum ((a,x)::L) n =
    x^(n+1)/((n:ℝ)+1)^a * SSum L (n+1) := by
  rw [SSum,SSum,sum_range_succ,add_sub_cancel_left,Nat.cast_add,Nat.cast_one]

theorem absDifference (a : ℕ) (x : ℝ) (L : Word) (n : ℕ) :
    absSSum ((a,x)::L) (n+1) = absSSum ((a,x)::L) n +
    |x|^(n+1)/((n:ℝ)+1)^a * absSSum L (n+1) := by
  rw [absSSum,absSSum,sum_range_succ,Nat.cast_add,Nat.cast_one]

theorem absBound (L : Word) (n : ℕ) : |SSum L n| ≤ absSSum L n := by
  induction L generalizing n with
  | nil => simp [SSum,absSSum]
  | cons b L ih =>
    obtain ⟨a,x⟩ := b
    rw [SSum,absSSum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((i+1:ℕ):ℝ)^a)]
    exact mul_le_mul_of_nonneg_left (ih _) (by positivity)

theorem absPos (L : Word) (n : ℕ) : 0 ≤ absSSum L n := (abs_nonneg _).trans (absBound _ _)

-- A finite polynomial test for moments. Only two averages over the
-- unit interval are needed. Keeping the test finite allows arbitrary
-- real weights, including products outside the unit disk.
def Moment (z : ℝ) (m : ℕ → ℝ) :=
  ∀ (n : ℕ) (f : ℕ → ℝ) (b : ℝ),
    (∀ t : ℝ, |z*t| ≤ 1 → b ≤ ∑ i∈range n, f i*t^i) →
    b ≤ ∑ i∈range n, f i*m i

theorem integrateTest {n : ℕ} {f : ℕ → ℝ} {b : ℝ}
    (test : ∀ t : ℝ, |z*t| ≤ 1 → b ≤ ∑ i∈range n, f i*t^i)
    (g : ℝ → ℝ) (cg : Continuous g) (bound : ∀ u∈Set.Icc (0:ℝ) 1, |z*g u|≤1) :
    b ≤ ∑ i∈range n, f i*(∫ u in (0:ℝ)..1, g u ^ i) := by
  have ok (i : ℕ) (_ : i∈range n) :
      IntervalIntegrable (fun u => f i*(g u)^i) volume 0 1 :=
    (continuous_const.mul (cg.pow i)).intervalIntegrable _ _
  have hi : IntervalIntegrable (fun u => ∑ i∈range n, f i*(g u)^i) volume 0 1 :=
    (continuous_finsetSum _ (fun i _ => continuous_const.mul (cg.pow i))).intervalIntegrable _ _
  have le := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c:=b)) hi (fun u hu => test _ (bound u hu))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul,
    intervalIntegral.integral_finsetSum ok] at le
  simpa only [intervalIntegral.integral_const_mul] using le

theorem attenuate {m : ℕ → ℝ} (h : Moment z m) : Moment z (fun i => m i/((i:ℝ)+1)) := by
  intro n f b test
  simp only [←mul_div_assoc,mul_div_right_comm (f _) (m _)]
  apply h n (fun i => f i/((i:ℝ)+1)) b
  intro t ht
  have le := integrateTest test (fun u => u*t) (continuous_id.mul continuous_const)
    (by
      intro u hu
      rw [mul_left_comm,abs_mul,abs_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_left ht hu.1).trans (by simpa using hu.2))
  apply le.trans_eq
  refine sum_congr rfl ?_
  intro i _
  simp only [mul_pow,intervalIntegral.integral_mul_const,integral_pow,
    zero_pow (Nat.succ_ne_zero _),one_pow,sub_zero]
  ring

theorem attenuatePow {m : ℕ → ℝ} (h : Moment z m) (a : ℕ) :
    Moment z (fun i => m i/((i:ℝ)+1)^a) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    simpa only [pow_succ,div_div] using attenuate ih

theorem segmentPow (i : ℕ) (t : ℝ) :
    (∫ u in (0:ℝ)..1, ((t-1)*u+1)^i)=(∑ j∈range (i+1), t^j)/((i:ℝ)+1) := by
  by_cases h : t=1
  · subst t
    simp [intervalIntegral.integral_const,show (i:ℝ)+1≠0 by positivity]
  have ht := sub_ne_zero.mpr h
  rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x^i) ht 1,integral_pow,
    geom_sum_eq h,smul_eq_mul,mul_one,sub_add_cancel,mul_zero,zero_add,one_pow]
  ring

noncomputable def transpose (n : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  ∑ i∈range n, if j ≤ i then f i/((i:ℝ)+1) else 0

theorem reorder (n : ℕ) (f m : ℕ → ℝ) :
    (∑ i∈range n, f i*((∑ j∈range (i+1), m j)/((i:ℝ)+1))) =
    ∑ j∈range n, transpose n f j*m j := by
  unfold transpose
  simp only [sum_mul]
  rw [sum_comm (s:=range n) (t:=range n)]
  apply sum_congr rfl
  intro i hi
  have le := mem_range.mp hi
  have cut : (range n).filter (fun j => j ≤ i)=range (i+1) := by
    ext j;rw [mem_filter,mem_range,mem_range];omega
  simp only [ite_mul,zero_mul]
  rw [←sum_filter,cut,←mul_sum]
  ring

theorem average {m : ℕ → ℝ} (h : Moment z m) (p : |z|≤1) :
    Moment z (fun i => (∑ j∈range (i+1),m j)/((i:ℝ)+1)) := by
  intro n f b test
  rw [reorder]
  apply h
  intro t ht
  have le := integrateTest test (fun u => (t-1)*u+1) (by fun_prop)
    (by
      intro u hu
      have e : z*((t-1)*u+1)=u*(z*t)+(1-u)*z := by ring
      rw [e]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul (1-u) z,abs_of_nonneg hu.1,abs_of_nonneg (sub_nonneg.mpr hu.2)]
      exact (add_le_add (mul_le_mul_of_nonneg_left ht hu.1)
        (mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hu.2))).trans (by linarith))
  simp only [segmentPow] at le
  exact le.trans_eq (reorder n f (fun j => t^j))

noncomputable def moments : Word → ℕ → ℝ
  | [], i => (0:ℝ)^i
  | (a,x)::L, i => x^i/((i:ℝ)+1)^a * (SSum L (i+1)/scale L)

theorem normalize (h : admissible L) (n : ℕ) :
    SSum L (n+1)/scale L=∑ i∈range (n+1),moments L i := by
  cases L with
  | nil =>
    have eq : scale []=1 := rfl
    rw [sum_range_succ']
    simp [SSum,moments,eq]
  | cons b L =>
    obtain ⟨a,x⟩ := b
    have nz := (headOk h).2
    have u := scaleNe (tailOk h)
    rw [SSum,scaleCons,sum_div]
    refine sum_congr rfl ?_
    intro i _
    rw [moments,pow_succ,Nat.cast_add,Nat.cast_one]
    field_simp

theorem onSegment (h : admissible L) (bounds : control z L) :
    Moment z (moments L) := by
  induction L generalizing z with
  | nil =>
    intro n f b test
    exact test 0 (by simp)
  | cons b L ih =>
    obtain ⟨a,x⟩ := b
    obtain ⟨pa,_⟩ := headOk h
    obtain ⟨p,con⟩ := controlCons.mp bounds
    have m := attenuatePow (average (ih (tailOk h) con) p) (a-1)
    intro n f d test
    have bound : ∀ t : ℝ, |z*x*t|≤1 →
        d ≤ ∑ i∈range n, (f i*x^i)*t^i := by
      intro t ht
      rw [mul_assoc] at ht
      simpa only [mul_pow,mul_assoc] using test (x*t) ht
    apply (m _ _ _ bound).trans_eq
    refine sum_congr rfl ?_
    intro i _
    dsimp only
    rw [moments,normalize (tailOk h),div_div,
      ←pow_succ' ((i:ℝ)+1) (a-1),Nat.sub_add_cancel pa]
    ring

-- Odd geometric finite sums are uniformly positive on the entire
-- real line. On the unit interval in modulus every finite sum has
-- nonnegative sign. Transfer both facts through the moment test.
theorem oddGeom (t : ℝ) (n : ℕ) : 1/2 ≤ ∑ i∈range (2*n+1),t^i := by
  rcases le_or_gt 0 t with p|p
  · apply le_trans _ (single_le_sum (f:=fun i => t^i) (fun _ _ => by positivity)
      (show 0∈range (2*n+1) by simp))
    norm_num
  have neg : t-1<0 := by linarith
  rw [geom_sum_eq (by linarith : t≠1),le_div_iff_of_neg neg]
  have e : t^(2*n+1) = -(-t)^(2*n+1) := by
    rw [Odd.neg_pow (by exact ⟨n,rfl⟩ : Odd (2*n+1)),neg_neg]
  have pt := neg_pos.mpr p
  rcases le_total (-t) 1 with low|high
  · linarith [pow_nonneg pt.le (2*n+1)]
  · have big := pow_le_pow_right₀ high (show 1≤2*n+1 by omega)
    rw [pow_one] at big
    linarith

theorem normalizedOdd (h : admissible L) (n : ℕ) :
    1/2 ≤ SSum L (2*n+1)/scale L := by
  rw [normalize h]
  simpa only [one_mul] using onSegment h (controlZero L) (2*n+1) (fun _ => 1) (1/2)
    (fun t _ => by simpa only [one_mul] using oddGeom t n)

theorem normalizedNonneg (h : admissible L) (bound : control 1 L) (n : ℕ) :
    0 ≤ SSum L (n+1)/scale L := by
  rw [normalize h]
  have test (t : ℝ) (low : |1*t| ≤ 1) : 0 ≤ ∑ i∈range (n+1),(1:ℝ)*t^i := by
    rw [one_mul] at low
    simp only [one_mul]
    rcases (le_abs_self t).trans low |>.eq_or_lt with eq|lt
    · subst t;simp;positivity
    · have le : |t|^(n+1) ≤ 1 := pow_le_one₀ (abs_nonneg t) low
      rw [←abs_pow] at le
      rw [geom_sum_eq lt.ne]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr ((le_abs_self _).trans le)) (sub_nonpos.mpr lt.le)
  simpa only [one_mul] using onSegment h bound _ _ _ test

-- Finite differences propagate subexponential growth to every
-- suffix, multiplying the allowed radius by the next weight.
def mild (z : ℝ) (L : Word) :=
  ∀ y : ℝ, |y| < |z| → Tendsto (fun n => y^n*SSum L n) atTop (𝓝 0)

theorem convMild (h : Conv L) : mild 1 L := by
  obtain ⟨u,hu⟩ := h
  intro y hy
  rw [abs_one] at hy
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hy).mul hu

theorem radius (h : admissible L) (m : mild z L) : |z|≤1 := by
  by_contra! gt
  have decay : Tendsto (fun n => SSum L n/scale L) atTop (𝓝 0) := by
    simpa using (m 1 (by simpa)).div_const (scale L)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (decay.eventually_lt_const (show (0:ℝ)<1/2 by norm_num))
  exact (hn _ (show n ≤ 2*n+1 by omega)).not_ge (normalizedOdd h n)

theorem powerDecay {w : ℝ} (small : |w|<1) (a : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^a*w^n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Function.comp_def,abs_mul,abs_pow,Nat.abs_cast]
    using tendsto_pow_const_mul_const_pow_of_lt_one a (abs_nonneg w) small

theorem tailMild (h : admissible ((a,x)::L)) (m : mild z ((a,x)::L)) :
    mild (z*x) L := by
  intro y hy
  have nx := (headOk h).2
  have small : |y/x| < |z| := by
    rw [abs_div,div_lt_iff₀ (abs_pos.mpr nx),←abs_mul]
    exact hy
  obtain ⟨r,lo,hi⟩ := exists_between small
  have pr := (abs_nonneg _).trans_lt lo
  let w := y/x/r
  have pw : |w|<1 := by
    rw [show w=y/x/r from rfl,abs_div,abs_of_pos pr,div_lt_iff₀ pr,one_mul]
    exact lo
  have cv := m r (by rwa [abs_of_pos pr])
  have delta := (cv.comp (tendsto_add_atTop_nat 1)).sub (cv.const_mul r)
  have vanish := ((powerDecay pw a).comp (tendsto_add_atTop_nat 1)).mul delta
  rw [zero_mul] at vanish
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply vanish.congr'
  refine Eventually.of_forall (fun n => ?_)
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  rw [show r*(r^n*SSum ((a,x)::L) n)=r^(n+1)*SSum ((a,x)::L) n by rw [pow_succ'];ring,
    ←mul_sub,difference]
  have eq : y=w*r*x := by unfold w;field_simp
  conv_rhs => rw [eq,mul_pow,mul_pow]
  field_simp

theorem controls (h : admissible L) (m : mild z L) : control z L := by
  induction L generalizing z with
  | nil => simp [control,cumProds,cumProdsFrom,weights]
  | cons b L ih =>
    obtain ⟨a,x⟩ := b
    have tail := tailMild h m
    exact controlCons.mpr ⟨radius (tailOk h) tail,ih (tailOk h) tail⟩

-- Scale the positive finite sums by the preceding cumulative
-- product. This absorbs possible growth of individual tail weights.
noncomputable def mass (z : ℝ) (L : Word) (n : ℕ) := |z|^n*absSSum L n
noncomputable def rate (z : ℝ) (L : Word) (n : ℕ) :=
  mass z L (n+1)/((n:ℝ)+1)
noncomputable def sqRate (z : ℝ) (L : Word) (n : ℕ) :=
  rate z L n/((n:ℝ)+1)
theorem massNN (z L n) : 0 ≤ mass z L n := mul_nonneg (by positivity) (absPos _ _)
theorem rateNN (z L n) : 0 ≤ rate z L n := div_nonneg (massNN _ _ _) (by positivity)
theorem sqNN (z L n) : 0 ≤ sqRate z L n := div_nonneg (rateNN _ _ _) (by positivity)

theorem massStep (ha : 1 ≤ a) (z x : ℝ) (L : Word) (n : ℕ) :
    mass z ((a,x)::L) (n+1) ≤ |z| * mass z ((a,x)::L) n + rate (z*x) L n := by
  unfold rate mass
  rw [absDifference,mul_add,abs_mul,mul_pow]
  apply add_le_add
  · exact le_of_eq (by rw [pow_succ'];ring)
  · rw [show |z|^(n+1)*(|x|^(n+1)/((n:ℝ)+1)^a*absSSum L (n+1))=
          (|z|^(n+1)*|x|^(n+1)*absSSum L (n+1))/((n:ℝ)+1)^a by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (absPos _ _)) (by positivity)
      (by simpa using pow_le_pow_right₀ (by simp : 1 ≤ (n:ℝ)+1) ha)

theorem rateDecay (h : admissible L) (pz : |z|≤1) (bounds : control z L) :
    Tendsto (rate z L) atTop (𝓝 0) := by
  induction L generalizing z with
  | nil =>
    have top : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
    apply squeeze_zero (rateNN z []) _ (top.const_div_atTop 1)
    intro n
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (n:ℝ)+1)
    simp only [mass,absSSum,mul_one]
    exact pow_le_one₀ (abs_nonneg _) pz
  | cons b L ih =>
    obtain ⟨a,x⟩ := b
    obtain ⟨p,rest⟩ := controlCons.mp bounds
    have parent := ih (tailOk h) p rest
    have major (n) : mass z ((a,x)::L) n ≤ ∑ i∈range n, rate (z*x) L i := by
      induction n with
      | zero => simp [mass,absSSum]
      | succ n prev =>
        rw [sum_range_succ]
        exact (massStep (headOk h).1 z x L n).trans
          (add_le_add ((mul_le_of_le_one_left (massNN _ _ _) pz).trans prev) le_rfl)
    apply squeeze_zero (rateNN _ _) _ (parent.cesaro.comp (tendsto_add_atTop_nat 1))
    intro n
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (major _) (by positivity)

noncomputable def avg (z : ℝ) (L : Word) (n : ℕ) := mass z L n/((n:ℝ)+1)

theorem budget (ha : 1 ≤ a) (z x : ℝ) (L : Word) (n : ℕ) :
    (1-|z|)*avg z ((a,x)::L) n + sqRate z ((a,x)::L) n/2 ≤
      avg z ((a,x)::L) n - avg z ((a,x)::L) (n+1) + sqRate (z*x) L n := by
  let u := (a,x)::L
  have raw := div_le_div_of_nonneg_right (massStep ha z x L n) (by positivity : 0 ≤ (n:ℝ)+1)
  rw [add_div,mul_div_assoc] at raw
  have step : avg z u (n+1) + sqRate z u n/2 ≤ mass z u (n+1)/((n:ℝ)+1) := by
    unfold avg sqRate rate
    push_cast
    field_simp
    nlinarith [mul_nonneg (massNN z u (n+1)) (Nat.cast_nonneg (α:=ℝ) n)]
  change (1-|z|)*avg z u n+sqRate z u n/2 ≤ avg z u n-avg z u (n+1)+sqRate (z*x) L n
  have eq : mass z u (n+1)/((n:ℝ)+1) ≤ |z| *avg z u n+sqRate (z*x) L n := raw
  linarith only [step,eq]

theorem avgNN (z L n) : 0 ≤ avg z L n := div_nonneg (massNN _ _ _) (by positivity)

theorem rates (h : admissible L) (pz : |z|≤1) (bounds : control z L) :
    Summable (sqRate z L) ∧ (|z|<1 → Summable (rate z L)) := by
  induction L generalizing z with
  | nil =>
    constructor
    · have base := (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (show 1<2 by norm_num))
      apply Summable.of_nonneg_of_le (sqNN z []) _ base
      intro n
      unfold sqRate rate mass
      simp only [div_div,absSSum,mul_one,Nat.cast_add,Nat.cast_one,sq]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) pz) (by positivity)
    · intro strict
      apply Summable.of_nonneg_of_le (rateNN z []) _
        ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (abs_nonneg z) strict))
      intro n
      unfold rate mass
      simp only [absSSum,mul_one]
      exact div_le_self (by positivity) (by simp)
  | cons b L ih =>
    obtain ⟨a,x⟩ := b
    obtain ⟨p,rest⟩ := controlCons.mp bounds
    have child := (ih (tailOk h) p rest).1
    let u := (a,x)::L
    let D := fun i => (1-|z|)*avg z u i+sqRate z u i/2
    have first (i) : 0 ≤ (1-|z|)*avg z u i := mul_nonneg (sub_nonneg.mpr pz) (avgNN _ _ _)
    have second (i) : 0 ≤ sqRate z u i/2 := div_nonneg (sqNN _ _ _) (by norm_num)
    have total : Summable D := by
      apply summable_of_sum_range_le (fun i => add_nonneg (first i) (second i))
        (c:=avg z u 0 + ∑' i, sqRate (z*x) L i)
      intro n
      apply (sum_le_sum (s:=range n) (fun i _ => budget (headOk h).1 z x L i)).trans
      rw [sum_add_distrib,sum_range_sub']
      exact add_le_add (sub_le_self _ (avgNN _ _ _))
        (child.sum_le_tsum _ (fun _ _ => sqNN _ _ _))
    constructor
    · apply Summable.of_nonneg_of_le (sqNN z u) _ (total.mul_left 2)
      intro i
      unfold D
      linarith only [first i]
    · intro strict
      have den := sub_pos.mpr strict
      have small : Summable (avg z u) := by
        apply Summable.of_nonneg_of_le (avgNN z u) _ (total.div_const (1-|z|))
        intro i
        apply (le_div_iff₀ den).mpr
        unfold D
        rw [mul_comm]
        exact le_add_of_nonneg_right (second i)
      apply Summable.of_nonneg_of_le (rateNN z u) _
        (((summable_nat_add_iff 1).mpr small).mul_left 2)
      intro i
      unfold rate avg
      push_cast
      field_simp
      nlinarith [mul_nonneg (massNN z u (i+1)) (Nat.cast_nonneg (α:=ℝ) i)]

theorem absSufficient (h : admissible ((a,x)::L)) (b : control x L)
    (hx : |x| ≤ 1) (strict : |x|<1 ∨ 1 < a) : AbsConv ((a,x)::L) := by
  obtain ⟨slow,fast⟩ := rates (tailOk h) hx b
  rw [AbsConv]
  have nn (n : ℕ) : 0 ≤ |x|^(n+1)/((n+1:ℕ):ℝ)^a*absSSum L (n+1) :=
    mul_nonneg (by positivity) (absPos _ _)
  rcases strict with lt|gt
  · apply Summable.of_nonneg_of_le nn _ (fast lt)
    intro n
    rw [div_mul_eq_mul_div,rate,mass,Nat.cast_add,Nat.cast_one]
    apply div_le_div_of_nonneg_left (massNN x L _) (by positivity)
    simpa using pow_le_pow_right₀ (by simp : 1 ≤ (n:ℝ)+1) (headOk h).1
  · apply Summable.of_nonneg_of_le nn _ slow
    intro n
    rw [div_mul_eq_mul_div,sqRate,rate,div_div,←sq,mass,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_left (massNN x L _) (by positivity)
      (pow_le_pow_right₀ (by simp) gt)

-- The signed boundary case follows from summable first differences
-- of the normalized tail sums.
noncomputable def v (L : Word) (i : ℕ) := SSum L (i+1)/((i:ℝ)+1)
noncomputable def increment (L : Word) (i : ℕ) :=
  |SSum L (i+1)-SSum L i|/((i:ℝ)+1)

theorem vSmall (h : admissible L) (b : control 1 L) : Tendsto (v L) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _ (rateDecay h (by simp : |(1:ℝ)| ≤ 1) b)
  intro n
  simp only [v,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),
    rate,mass,abs_one,one_pow,one_mul]
  exact div_le_div_of_nonneg_right (absBound _ _) (by positivity)

theorem summableInc (h : admissible L) (b : control 1 L) : Summable (increment L) := by
  unfold increment
  cases L with
  | nil => simp [SSum]
  | cons p L =>
    obtain ⟨a,x⟩ := p
    obtain ⟨le,rest⟩ := controlCons.mp b
    rw [one_mul] at le rest
    apply Summable.of_nonneg_of_le (fun _ => div_nonneg (abs_nonneg _) (by positivity)) _
      (rates (tailOk h) le rest).1
    intro n
    rw [difference,abs_mul,abs_div,abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)^a),sqRate,rate,mass]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (massNN x L (n+1)) (mul_le_mul_of_nonneg_left (absBound _ _) (by positivity))
      (by positivity) (by simpa using pow_le_pow_right₀ (by simp : 1 ≤ (n:ℝ)+1) (headOk h).1)

theorem variation (h : admissible L) (b : control 1 L) :
    Summable (fun i => |v L (i+1)-v L i|) := by
  have weighted := (rates h (by simp : |(1:ℝ)| ≤ 1) b).1
  have shifted := (summable_nat_add_iff 1).mpr (summableInc h b)
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (shifted.add weighted)
  intro i
  have e : v L (i+1)-v L i=(SSum L (i+1+1)-SSum L (i+1))/((i:ℝ)+1+1) -
      SSum L (i+1)/(((i:ℝ)+1)*((i:ℝ)+1+1)) := by
    unfold v;push_cast;field_simp;ring
  rw [e]
  apply (abs_sub _ _).trans
  simp only [increment,Nat.cast_add,Nat.cast_one,abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+1+1),
    abs_of_nonneg (by positivity : 0 ≤ ((i:ℝ)+1)*((i:ℝ)+1+1)),
    sqRate,rate,mass,abs_one,one_pow,one_mul,div_div]
  exact add_le_add le_rfl (div_le_div₀ (absPos _ _) (absBound _ _)
    (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) i]))

theorem alternating (h : admissible L) (b : control 1 L) : Conv ((1,-1)::L) := by
  let F := fun n : ℕ => (-1:ℝ)^(n+1)*v L n
  have small : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def,F,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      using (tendsto_zero_iff_abs_tendsto_zero _).mp (vSmall h b)
  have summ : Summable (fun n => F n+F (n+1)) := by
    apply Summable.of_abs
    refine (variation h b).congr ?_
    intro i
    rw [show F i+F (i+1)=(-1:ℝ)^(i+1+1)*(v L (i+1)-v L i) by unfold F;ring,
      abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have eq (n : ℕ) : SSum ((1,-1)::L) n = ∑ i∈range n, F i := by
    rw [SSum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_add,Nat.cast_one,pow_one]
    unfold F v;ring
  have identity (n : ℕ) : ∑ i∈range n, (F i+F (i+1)) =
      2*SSum ((1,-1)::L) n-F 0+F n := by
    have tel := sum_range_sub F n
    rw [sum_sub_distrib] at tel
    rw [sum_add_distrib,eq]
    linarith
  obtain ⟨val,conv⟩ := summ
  refine ⟨(val+F 0-0)/2,?_⟩
  apply (((conv.tendsto_sum_nat.add_const (F 0)).sub small).div_const 2).congr'
  exact Eventually.of_forall (fun n => by dsimp;rw [identity];ring)

theorem absImplies (h : AbsConv ((a,x)::L)) : Conv ((a,x)::L) := by
  rw [AbsConv] at h
  have sum : Summable (fun j : ℕ => x^(j+1)/((j+1:ℕ):ℝ)^a * SSum L (j+1)) := by
    apply Summable.of_abs
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ h
    intro i
    rw [abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((i+1:ℕ):ℝ)^a)]
    exact mul_le_mul_of_nonneg_left (absBound _ _) (by positivity)
  obtain ⟨t,lim⟩ := sum
  exact ⟨t,lim.tendsto_sum_nat⟩

theorem harmonicObstacle (f : ℕ → ℝ) (lower : ∀ n : ℕ, 1/2 ≤ f (2*n)) :
    ¬Summable (fun i : ℕ => f i/((i:ℝ)+1)) := by
  intro sum
  have sub := sum.comp_injective (i:=fun n : ℕ => 2*n)
    (by intro x y h;change 2*x=2*y at h;omega)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (sub.mul_left 4)
  intro i
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  nlinarith [lower i,Nat.cast_nonneg (α:=ℝ) i]

theorem notPositive (h : admissible L) (b : control 1 L) : ¬Conv ((1,1)::L) := by
  rintro ⟨d,lim⟩
  let f := fun i => SSum L (i+1)/scale L
  have nn (i : ℕ) : 0 ≤ f i/((i:ℝ)+1) := div_nonneg (normalizedNonneg h b _) (by positivity)
  apply harmonicObstacle f (normalizedOdd h)
  apply (summable_iff_not_tendsto_nat_atTop_of_nonneg nn).mpr
  apply not_tendsto_atTop_of_tendsto_nhds (a:=d/scale L)
  apply (lim.div_const (scale L)).congr'
  apply Eventually.of_forall
  intro n
  change SSum ((1,1)::L) n/scale L = _
  rw [SSum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  rw [Nat.cast_add,Nat.cast_one,one_pow,pow_one]
  ring

theorem notAbsolute (h : admissible L) (e : |x|=1) : ¬AbsConv ((1,x)::L) := by
  intro sum
  rw [AbsConv] at sum
  let f := fun i => absSSum L (i+1)/|scale L|
  have lower (n : ℕ) : 1/2 ≤ f (2*n) := by
    have a := normalizedOdd h n
    apply le_trans (a.trans (le_abs_self _))
    rw [abs_div]
    exact div_le_div_of_nonneg_right (absBound _ _) (abs_nonneg _)
  apply harmonicObstacle f lower
  refine (sum.div_const |scale L|).congr ?_
  intro i
  rw [e,one_pow,pow_one,Nat.cast_add,Nat.cast_one]
  unfold f
  ring

theorem unitControl (e : |x|=1) : control x L ↔ (∀ y∈cumProds (weights L), |y|≤1) := by
  simp [control,abs_mul,e]

theorem necessary (h : admissible ((a,x)::L)) (conv : Conv ((a,x)::L)) :
    |x|≤1 ∧ control x L := by
  simpa only [one_mul] using controlCons.mp (controls h (convMild conv))

theorem absoluteCriterion (h : admissible ((a,x)::L)) :
    AbsConv ((a,x)::L) ↔ cond1 ((a,x)::L) ∨ cond2 ((a,x)::L) := by
  rw [cond1,cond2]
  constructor
  · intro abs
    obtain ⟨le,b⟩ := necessary h (absImplies abs)
    rcases le.eq_or_lt with e|lt
    · have two : 1 < a := by
        by_contra! small
        have eq := le_antisymm small (headOk h).1
        subst a
        exact notAbsolute (tailOk h) e abs
      exact Or.inr ⟨two,e,(unitControl e).mp b⟩
    · exact Or.inl ⟨lt,b⟩
  · rintro (⟨lt,b⟩|⟨gt,e,b⟩)
    · exact absSufficient h b lt.le (Or.inl lt)
    · exact absSufficient h ((unitControl e).mpr b) e.le (Or.inr gt)

theorem conditionalCriterion (h : admissible ((a,x)::L)) :
    Conv ((a,x)::L) ∧ ¬AbsConv ((a,x)::L) ↔ cond3 ((a,x)::L) := by
  rw [cond3]
  constructor
  · rintro ⟨conv,no⟩
    obtain ⟨le,b⟩ := necessary h conv
    have e := le_of_not_gt (show ¬|x|<1 from fun low => no (absSufficient h b le (Or.inl low)))
    have one := le_antisymm le e
    have u : 1=a := le_antisymm (headOk h).1
      (le_of_not_gt (fun gt => no (absSufficient h b le (Or.inr gt))))
    subst a
    have tail := (unitControl one).mp b
    have p : x≠1 := by
      intro eq;subst x
      exact notPositive (tailOk h) b conv
    have minus : x= -1 := by
      by_cases pos : 0≤x
      · exact (p ((abs_of_nonneg pos).symm.trans one)).elim
      · rw [abs_of_neg (lt_of_not_ge pos)] at one;linarith
    exact ⟨rfl,minus,tail⟩
  · rintro ⟨rfl,rfl,b⟩
    have t := tailOk h
    exact ⟨alternating t ((unitControl (x:=(1:ℝ)) abs_one).mpr b),
      notAbsolute t (by norm_num)⟩

theorem prove_claim_1 : Audit.A7056.claim_1 := by
  intro L len positive nonzero
  have h : admissible L := fun p hp => ⟨positive p hp,nonzero p hp⟩
  cases L with
  | nil => simp at len
  | cons b L =>
    obtain ⟨a,x⟩ := b
    exact ⟨absoluteCriterion h,conditionalCriterion h⟩

end Sub.S8322
