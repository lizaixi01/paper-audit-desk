import Mathlib
import Audit.A2728

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8508

open Audit.A2728

open Finset Filter Topology
open scoped Classical
variable {N M n m p r : ℕ} {A G : EPSet} {C L u : ℝ}

noncomputable def lambdaOver (d : ℕ) : ℝ := ArithmeticFunction.vonMangoldt d / (d:ℝ)

def elementaryBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → |(∑ d ∈ Icc 1 n,lambdaOver d)-Real.log n| ≤ C

variable {Q k : ℕ} {x L₀ δ η c : ℝ}

noncomputable def avg (N : ℕ) (g : ℕ → ℝ) := ∑ n ∈ Icc 1 N, g n / n

lemma avgMono {f g : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → f n ≤ g n) : avg N f ≤ avg N g :=
  sum_le_sum fun n hn => div_le_div_of_nonneg_right (h n (mem_Icc.mp hn).1) (by positivity)

lemma avgAdd (N : ℕ) (f g : ℕ → ℝ) :
    avg N (fun n => f n+g n) = avg N f + avg N g := by
  simp only [avg,add_div,sum_add_distrib]

lemma avgMul (N : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    avg N (fun n => c*g n) = c*avg N g := by
  simp only [avg,mul_sum,mul_div_assoc]

lemma avgSum {α : Type} (N : ℕ) (T : Finset α) (g : α → ℕ → ℝ) :
    avg N (fun n => ∑ t ∈ T,g t n) = ∑ t ∈ T,avg N (g t) := by
  simp only [avg,sum_div]
  rw [sum_comm]

lemma avgOne (N : ℕ) : avg N (fun _ => 1) = (harmonic N:ℝ) := by
  simp [avg,harmonic_eq_sum_Icc]

lemma hNonneg (N : ℕ) : 0 ≤ (harmonic N:ℝ) := by
  rw [← avgOne]
  exact sum_nonneg fun i _ => by positivity

lemma avgConst (N : ℕ) (b : ℝ) : avg N (fun _ => b) = b * harmonic N := by
  simpa only [avgOne,mul_one] using avgMul N b (fun _ => 1)

-- Removing a specified divisor costs at most its reciprocal.
lemma avgDivide (N : ℕ) (hp : 0 < p) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hm : ∀ m, 0 < m → g (p*m) ≤ g m) :
    avg N (fun n => if p ∣ n then g n else 0) ≤ 1/(p:ℝ)*avg N g := by
  have he : (Icc 1 N).filter (fun n => p ∣ n) = (Icc 1 (N/p)).image (p*·) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨h,h'⟩,m,rfl⟩
      exact ⟨m,⟨Nat.pos_of_mul_pos_left h,(Nat.le_div_iff_mul_le hp).mpr
        (by rw [mul_comm]; exact h')⟩,rfl⟩
    rintro ⟨m,⟨hm,hm'⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hp hm,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hm'⟩,
      dvd_mul_right _ _⟩
  unfold avg
  simp_rw [ite_div,zero_div]
  rw [← sum_filter,he,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h),mul_sum]
  refine (sum_le_sum (s:=Icc 1 (N/p)) (g:=fun m => 1/(p:ℝ)*(g m/m)) ?_).trans ?_
  · intro m hm'
    rw [Nat.cast_mul,div_mul_eq_div_div_swap,one_div,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (hm m (mem_Icc.mp hm').1) (by positivity)) (by positivity)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => mul_nonneg (by positivity)
    (div_nonneg (hg m) (by positivity)))
  exact Icc_subset_Icc le_rfl (Nat.div_le_self _ _)

lemma avgDivisor (N : ℕ) (hp : 0 < p) (b : ℝ) (hb : 0 ≤ b) :
    avg N (fun n => if p ∣ n then b else 0) ≤ (b/p)*harmonic N := by
  refine (avgDivide N hp (fun _ => b) (fun _ => hb) (fun _ _ => le_rfl)).trans_eq ?_
  rw [avgConst]
  ring

noncomputable def hit (A : EPSet) (n : ℕ) : ℝ := if n ∈ A then 1 else 0

lemma hitPos (A : EPSet) (n : ℕ) : 0 ≤ hit A n := by unfold hit; split <;> norm_num
lemma hitLe (A : EPSet) (n : ℕ) : hit A n ≤ 1 := by unfold hit; split <;> norm_num

-- Repeat a complete period many times to pass from harmonic estimates
-- to ordinary counts.
lemma repeatPeriod (hQ : 0 < Q) (hper : ∀ n ∈ A, ∀ j : ℕ, n+j*Q ∈ A) (j : ℕ) :
    ((epSeg Q A).card:ℝ) * harmonic j ≤ Q * avg (j*Q) (hit A) := by
  induction j with
  | zero => simp [avg]
  | succ j ih =>
    let T := Ioc (j*Q) ((j+1)*Q)
    let f (n : ℕ) := hit A n / n
    let S := epSeg Q A
    have hu : Icc 1 (j*Q) ∪ T = Icc 1 ((j+1)*Q) := by
      ext n; unfold T
      simp only [mem_union,mem_Icc,mem_Ioc,Nat.succ_mul]; omega
    have hd : Disjoint (Icc 1 (j*Q)) T :=
      disjoint_left.mpr fun _ a b => (mem_Ioc.mp b).1.not_ge (mem_Icc.mp a).2
    have hs : S.image (fun n => n+j*Q) ⊆ T := by
      intro n hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
      obtain ⟨ha,_⟩ := mem_filter.mp ha
      rw [Nat.floor_natCast] at ha
      obtain ⟨hl,hg⟩ := mem_Icc.mp ha
      exact mem_Ioc.mpr (by rw [Nat.succ_mul]; omega)
    have hlo : S.card * (1/(((j:ℝ)+1)*Q)) ≤ ∑ n ∈ T, f n := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
        (fun n _ _ => div_nonneg (hitPos _ _) (by positivity)))
      rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h),← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨he,hm⟩ := mem_filter.mp hn
      have htn := mem_Ioc.mp (hs (mem_image_of_mem (fun a => a+j*Q) hn))
      have h1 : 0 < n+j*Q := Nat.zero_lt_of_lt htn.1
      unfold f hit
      rw [ite_eq_left (hper n hm j)]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast htn.2)
    have hx := mul_le_mul_of_nonneg_left hlo (show (0:ℝ) ≤ Q by positivity)
    have he : (Q:ℝ)*(S.card*(1/(((j:ℝ)+1)*Q))) = S.card*((j:ℝ)+1)⁻¹ := by field_simp
    rw [he] at hx
    rw [harmonic_succ]
    push_cast
    unfold avg
    rw [← hu,sum_union hd,mul_add,mul_add]
    exact add_le_add ih hx

lemma periodCount (hQ : 0 < Q) (hper : ∀ n ∈ A, ∀ j : ℕ, n+j*Q ∈ A)
    (hC : 0 ≤ C) (h : ∀ N, avg N (hit A) ≤ C*harmonic N) :
    ((epSeg Q A).card:ℝ) ≤ C*Q := by
  by_contra! bad
  let b := ((epSeg Q A).card:ℝ) - C*Q
  have hb : 0 < b := sub_pos.mpr bad
  obtain ⟨j,hj,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_gt_atTop (Q*C*(1+Real.log Q)/b)))).exists
  have hlow : Real.log j ≤ harmonic j := by simpa using log_le_harmonic_floor j (by positivity)
  have hup := harmonic_le_one_add_log (j*Q)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hup
  have h0 := (repeatPeriod hQ hper j).trans
    (mul_le_mul_of_nonneg_left (h _) (by positivity))
  have hx := (div_lt_iff₀ hb).mp hl
  unfold b at hx
  change _ < Real.log j * _ at hx
  linarith only [hx,h0,mul_le_mul_of_nonneg_left hup (show (0:ℝ) ≤ Q*C by positivity),
    mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α:=ℝ) (epSeg Q A).card)]

lemma multipleBound {a x d : ℝ} (hC : 0 ≤ C)
    (hh : epHigh (epRaw (epMult (epInterval a x))) d)
    (h : ∀ N, avg N (hit (epMult (epInterval a x))) ≤ C*harmonic N) :
    d ≤ 2*C := by
  let Q := (⌊x⌋₊).factorial
  have hq : 0 < Q := Nat.factorial_pos _
  have hq' : (0:ℝ) < Q := by exact_mod_cast hq
  by_contra! bad
  obtain ⟨y,hy,hl⟩ := hh.2 ((d-2*C)/2) (by linarith) Q
  let B := (⌊y/Q⌋₊+1)*Q
  have hy0 := hq'.trans_le hy
  have hB : 0 < B := Nat.mul_pos (Nat.succ_pos _) hq
  have hlB : y ≤ B := by
    unfold B
    rw [Nat.cast_mul,Nat.cast_succ,← div_le_iff₀ hq']
    exact (Nat.lt_floor_add_one _).le
  have huB : (B:ℝ) ≤ 2*y := by
    have h1 := (le_div_iff₀ hq').mp (Nat.floor_le (div_nonneg hy0.le hq'.le))
    unfold B
    rw [Nat.cast_mul,Nat.cast_succ]
    linarith
  let T := epMult (epInterval a x)
  have hper : ∀ n ∈ T, ∀ j : ℕ, n+j*B ∈ T := by
    rintro _ ⟨m,hm,k,hk,rfl⟩ j
    have hd : m ∣ Q := Nat.dvd_factorial hm.1 (Nat.le_floor hm.2.2)
    obtain ⟨t,ht⟩ := dvd_trans hd (dvd_mul_left Q (⌊y/Q⌋₊+1))
    change B = m*t at ht
    exact ⟨m,hm,k+j*t,by omega,by rw [ht]; ring⟩
  have hs : epSeg y T ⊆ epSeg B T :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.floor_mono hlB))
  have hlt := (le_div_iff₀ hy0).mp hl
  have hh' := (Nat.cast_le.mpr (card_le_card hs)).trans (periodCount hB hper hC h)
  linarith only [hh',hlt,mul_le_mul_of_nonneg_left huB hC,
    mul_lt_mul_of_pos_right bad hy0]

noncomputable def upto (x : ℝ) := Icc 1 ⌊x⌋₊
noncomputable def primeUpto (x : ℝ) := (upto x).filter Nat.Prime
noncomputable def restTerm (d : ℕ) :=
  (if Nat.Prime d then 0 else ArithmeticFunction.vonMangoldt d) / (d:ℝ)

def linearEst : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |mangoldt_reciprocal_partial_sum x - Real.log x| ≤ C

def logEst : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑' p : ℕ, (prime_layer ∩ real_initial_segment x).indicator
        (fun p : ℕ => (1:ℝ)/(p:ℝ)) p) - Real.log (Real.log x)| ≤ C

structure WindowBounds (C : ℝ) : Prop where
  pos : 0 < C
  linear : ∀ x : ℝ, 1 ≤ x → |(∑ d ∈ upto x, lambdaOver d) - Real.log x| ≤ C
  logs : ∀ x : ℝ, 2 ≤ x → |(∑ p ∈ primeUpto x, 1/(p:ℝ)) - Real.log (Real.log x)| ≤ C
  extra : ∀ x : ℝ, (∑ d ∈ upto x, restTerm d) ≤ C

lemma windowBounds (h₁ : linearEst) (h₂ : logEst) : ∃ C, WindowBounds C := by
  obtain ⟨D,hD,h1⟩ := h₁
  obtain ⟨E,hE,h2⟩ := h₂
  have hs : Summable restTerm := by
    unfold restTerm
    simpa [ArithmeticFunction.vonMangoldt.residueClass,ZMod.natCast_eq_zero_iff] using
      (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (a:=(0:ZMod 1)))
  have hr (d : ℕ) : 0 ≤ restTerm d := by
    unfold restTerm
    exact div_nonneg (by split; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg)
      (by positivity)
  let C := 1+D+E+∑' d,restTerm d
  have hR : 0 ≤ ∑' d, restTerm d := tsum_nonneg hr
  refine ⟨C,by unfold C; positivity,?_,?_,?_⟩
  · intro x hx
    have he : mangoldt_reciprocal_partial_sum x = ∑ d ∈ upto x,lambdaOver d := by
      unfold mangoldt_reciprocal_partial_sum
      rw [tsum_eq_sum (s:=upto x)]
      · refine sum_congr rfl fun d hd => ?_
        rw [ite_eq_left (by simpa [upto,mem_Icc,Nat.le_floor_iff (zero_le_one.trans hx)] using hd)]
        rfl
      intro d hd
      rw [ite_eq_right (by simpa [upto,mem_Icc,Nat.le_floor_iff (zero_le_one.trans hx)] using hd)]
    rw [← he]
    exact (h1 _ hx).trans (by unfold C; linarith)
  · intro x hx
    have hset (p : ℕ) : p ∈ primeUpto x ↔ p ∈ prime_layer ∩ real_initial_segment x := by
      simp only [primeUpto,upto,mem_filter,mem_Icc,Nat.le_floor_iff (by linarith : 0 ≤ x),
        prime_layer,real_initial_segment,Set.mem_inter_iff,Set.mem_ofPred_eq]
      tauto
    have hh := h2 x hx
    rw [tsum_eq_sum (s:=primeUpto x) (fun p hp => Set.indicator_of_notMem
        (mt (hset p).mpr hp) _),sum_congr rfl (fun p hp => Set.indicator_of_mem
        ((hset p).mp hp) _)] at hh
    exact hh.trans (by unfold C; linarith)
  intro x
  exact (hs.sum_le_tsum _ (fun i _ => hr i)).trans (by unfold C; linarith)

lemma vmPos (d : ℕ) : 0 ≤ lambdaOver d :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

lemma segLog {d : ℕ} {y : ℝ} (hd : 0 < d) :
    d ∈ upto (Real.exp y) ↔ Real.log d ≤ y := by
  rw [upto,mem_Icc,and_iff_right (show 1 ≤ d from hd),Nat.le_floor_iff (Real.exp_pos _).le,
    Real.log_le_iff_le_exp (by positivity)]

noncomputable def band (L a : ℝ) := (primeUpto (Real.exp L)).filter (fun p : ℕ => a < Real.log p)

lemma bandInfo {a : ℝ} : p ∈ band L a ↔ p.Prime ∧ a < Real.log p ∧ Real.log p ≤ L := by
  simp only [band,primeUpto,mem_filter]
  exact ⟨fun h => ⟨h.1.2,h.2,(segLog h.1.2.pos).mp h.1.1⟩,
    fun h => ⟨⟨(segLog h.1.pos).mpr h.2.2,h.1⟩,h.2.1⟩⟩

lemma primeDiff {a : ℝ} (ha : a ≤ L) :
    primeUpto (Real.exp L) = primeUpto (Real.exp a) ∪ band L a ∧
    Disjoint (primeUpto (Real.exp a)) (band L a) := by
  constructor
  · ext p
    simp only [primeUpto,mem_filter,mem_union,bandInfo]
    constructor
    · rintro ⟨hu,hp⟩
      by_cases h : Real.log p ≤ a
      · exact Or.inl ⟨(segLog hp.pos).mpr h,hp⟩
      exact Or.inr ⟨hp,lt_of_not_ge h,(segLog hp.pos).mp hu⟩
    rintro (⟨hu,hp⟩|⟨hp,_,h⟩)
    · exact ⟨(segLog hp.pos).mpr (((segLog hp.pos).mp hu).trans ha),hp⟩
    exact ⟨(segLog hp.pos).mpr h,hp⟩
  refine disjoint_left.mpr fun p hp hb => ?_
  obtain ⟨hp',h,_⟩ := bandInfo.mp hb
  exact h.not_ge ((segLog hp'.pos).mp (mem_filter.mp hp).1)

lemma bandPrimeSum (hC : WindowBounds C) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hL : 0 < L) (hbig : Real.log 2 ≤ δ*L) :
    ∑ p ∈ band L (δ*L), 1/(p:ℝ) ≤ -Real.log δ+2*C := by
  have h := mul_le_of_le_one_left hL.le hd
  have h1 := (abs_le.mp (hC.logs (Real.exp (δ*L))
    ((Real.log_le_iff_le_exp (by norm_num)).mp hbig))).1
  have h2 := (abs_le.mp (hC.logs (Real.exp L)
    ((Real.log_le_iff_le_exp (by norm_num)).mp (hbig.trans h)))).2
  obtain ⟨hu,hdis⟩ := primeDiff h
  rw [hu,sum_union hdis,Real.log_exp] at h2
  rw [Real.log_exp,Real.log_mul hδ.ne' hL.ne'] at h1
  linarith

lemma bandLinear (hC : WindowBounds C) {a : ℝ} (ha : 0 ≤ a) (h : a ≤ L) :
    ∑ p ∈ band L a, lambdaOver p ≤ L-a+2*C := by
  have hsub : upto (Real.exp a) ⊆ upto (Real.exp L) :=
    Icc_subset_Icc le_rfl (Nat.floor_mono (Real.exp_le_exp.mpr h))
  have hs : band L a ⊆ upto (Real.exp L) \ upto (Real.exp a) := by
    intro p hp
    obtain ⟨hp,h1,h2⟩ := bandInfo.mp hp
    exact mem_sdiff.mpr ⟨(segLog hp.pos).mpr h2,fun ht => h1.not_ge ((segLog hp.pos).mp ht)⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => vmPos p)).trans ?_
  have h1 := (abs_le.mp (hC.linear _ (Real.one_le_exp_iff.mpr ha))).1
  have h2 := (abs_le.mp (hC.linear _ (Real.one_le_exp_iff.mpr (ha.trans h)))).2
  rw [Real.log_exp] at h1 h2
  linarith only [h1,h2,sum_sdiff (f:=lambdaOver) hsub]

lemma shortWindow (hC : WindowBounds C) {T : Finset ℕ} {a b w : ℝ} (ha : 0 < a)
    (hw : 0 ≤ w) (ht : ∀ p ∈ T, p.Prime ∧ a < Real.log p ∧
      b-w < Real.log p ∧ Real.log p ≤ b) :
    ∑ p ∈ T, 1/(p:ℝ) ≤ (w+2*C)/a := by
  have hc := hC.pos
  rcases T.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,sum_empty]; positivity
  obtain ⟨_,hl,_,hu⟩ := ht p hp
  let z := max 0 (b-w)
  have hz : z ≤ b := max_le (by linarith) (by linarith)
  have hs : T ⊆ band b z := by
    intro q hq
    obtain ⟨hq,h1,h2,h3⟩ := ht q hq
    exact bandInfo.mpr ⟨hq,max_lt (ha.trans h1) h2,h3⟩
  rw [le_div_iff₀ ha,sum_mul]
  calc
    _ ≤ ∑ p ∈ T, lambdaOver p := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq,h1,_⟩ := ht q hq
      rw [lambdaOver,ArithmeticFunction.vonMangoldt_apply_prime hq,div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right h1.le (by positivity)
    _ ≤ ∑ p ∈ band b z,lambdaOver p :=
      sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => vmPos i)
    _ ≤ b-z+2*C := bandLinear hC (le_max_left _ _) hz
    _ ≤ _ := by have : b-w ≤ z := le_max_right _ _; linarith

-- Keep the distinct prime divisors in a logarithmic band. Contributions
-- from smaller primes and from repeated factors have a small average.
noncomputable def present (L a : ℝ) (n : ℕ) :=
  (band L a).filter (fun p => p ∣ n)
noncomputable def omitted (L a : ℝ) := upto (Real.exp L) \ band L a
noncomputable def loss (L a : ℝ) (n : ℕ) :=
  ∑ d ∈ omitted L a, if d ∣ n then ArithmeticFunction.vonMangoldt d else 0
noncomputable def logTotal (S : Finset ℕ) := ∑ p ∈ S, Real.log (p:ℕ)

lemma presentMono {a : ℝ} (h : m ∣ n) : present L a m ⊆ present L a n :=
  fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,dvd_trans (mem_filter.mp hp).2 h⟩

lemma lossPos (L a : ℝ) (n : ℕ) : 0 ≤ loss L a n := by
  refine sum_nonneg fun i _ => ?_
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  exact le_rfl

lemma lossMono {a : ℝ} (h : m ∣ n) : loss L a m ≤ loss L a n := by
  refine sum_le_sum fun d _ => ?_
  by_cases hd : d ∣ m
  · rw [ite_eq_left hd,ite_eq_left (dvd_trans hd h)]
  rw [ite_eq_right hd]
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  exact le_rfl

lemma logSplit {a : ℝ} (hm : 0 < m) (hL : Real.log m ≤ L) :
    loss L a m + logTotal (present L a m) = Real.log m := by
  let f (d : ℕ) := if d ∣ m then ArithmeticFunction.vonMangoldt d else 0
  have hs : band L a ⊆ upto (Real.exp L) := fun p hp =>
    (mem_filter.mp (mem_filter.mp hp).1).1
  have he : logTotal (present L a m) = ∑ p ∈ band L a, f p := by
    unfold logTotal present
    rw [sum_filter]
    exact sum_congr rfl fun p hp => by
      unfold f; rw [ArithmeticFunction.vonMangoldt_apply_prime (bandInfo.mp hp).1]
  have hd : (upto (Real.exp L)).filter (· ∣ m) = m.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors]
    refine ⟨fun h => ⟨h.2,hm.ne'⟩,fun h => ⟨?_,h.1⟩⟩
    have hh := Nat.pos_of_dvd_of_pos h.1 hm
    exact (segLog hh).mpr ((Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.le_of_dvd hm h.1 : (d:ℝ) ≤ m)).trans hL)
  rw [he]
  have hu := sum_sdiff (f:=f) hs
  refine hu.trans ?_
  unfold f
  rw [← sum_filter,hd,ArithmeticFunction.vonMangoldt_sum]

lemma lossBudget (hC : WindowBounds C) {a : ℝ} (ha : 0 ≤ a) :
    (∑ d ∈ omitted L a, lambdaOver d) ≤ a+2*C := by
  have hs : omitted L a ⊆ upto (Real.exp L) := sdiff_subset
  have hi (d) (hd : d ∈ omitted L a) :
      lambdaOver d ≤ restTerm d + (if d ∈ upto (Real.exp a) then lambdaOver d else 0) := by
    by_cases hp : Nat.Prime d
    · have he : d ∈ upto (Real.exp a) := by
        apply (segLog hp.pos).mpr
        by_contra! hgt
        exact (mem_sdiff.mp hd).2 (bandInfo.mpr
          ⟨hp,hgt,(segLog hp.pos).mp (hs hd)⟩)
      simp [restTerm,hp,he]
    have hh : restTerm d = lambdaOver d := by simp [restTerm,lambdaOver,hp]
    rw [hh]
    exact le_add_of_nonneg_right (by split; exact vmPos d; exact le_rfl)
  have h := sum_le_sum hi
  rw [sum_add_distrib,← sum_filter] at h
  have hlo : (∑ d ∈ omitted L a,restTerm d) ≤ C := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs ?_) (hC.extra _)
    intro d _ _
    exact div_nonneg (by split; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg)
      (by positivity)
  have he := (abs_le.mp (hC.linear _ (Real.one_le_exp_iff.mpr ha))).2
  rw [Real.log_exp] at he
  have hsub : (omitted L a).filter (· ∈ upto (Real.exp a)) ⊆ upto (Real.exp a) :=
    fun _ h => (mem_filter.mp h).2
  linarith only [h,hlo,he,sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => vmPos i)]

lemma lossBad (hC : WindowBounds C) (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    avg N (hit {n | b ≤ loss L a n}) ≤ (a+2*C)/b * harmonic N := by
  have hu : avg N (loss L a) ≤ (a+2*C)*harmonic N := by
    unfold loss
    rw [avgSum]
    have h (d) (hd : d ∈ omitted L a) :=
      avgDivisor N (show 0 < d from (mem_Icc.mp (mem_sdiff.mp hd).1).1)
        (ArithmeticFunction.vonMangoldt d) ArithmeticFunction.vonMangoldt_nonneg
    have hh := sum_le_sum h
    rw [← sum_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (lossBudget hC ha) (hNonneg N))
  apply le_of_mul_le_mul_left _ hb
  rw [← avgMul,← mul_assoc,mul_div_cancel₀ _ hb.ne']
  refine (avgMono ?_).trans hu
  intro n _
  unfold hit
  split
  · rwa [mul_one]
  rw [mul_zero]
  exact lossPos _ _ _

-- An exponential moment controls the number of available primes.
lemma presentMoment {a : ℝ} (N : ℕ) :
    avg N (fun n => (1.1:ℝ)^(present L a n).card) ≤
      Real.exp (0.1*(∑ p ∈ band L a, 1/(p:ℝ))) * harmonic N := by
  let B := band L a
  let g (S : Finset ℕ) (n : ℕ) : ℝ :=
    if (∏ p ∈ S, p) ∣ n then 0.1^S.card else 0
  have ht (n : ℕ) (hn : 0 < n) :
      (1.1:ℝ)^(present L a n).card ≤ ∑ S ∈ B.powerset,g S n := by
    have he : (1.1:ℝ)^(present L a n).card = ∑ S ∈ (present L a n).powerset,g S n := by
      have hsum := prod_one_add (f:=fun _ : ℕ => (0.1:ℝ)) (present L a n)
      rw [prod_const,show (1:ℝ)+0.1=1.1 by norm_num] at hsum
      refine hsum.trans (sum_congr rfl ?_)
      intro S hS
      have hs : S ⊆ n.primeFactors := by
        intro p hp
        obtain ⟨hu,hd⟩ := mem_filter.mp (mem_powerset.mp hS hp)
        exact (bandInfo.mp hu).1.mem_primeFactors hd hn.ne'
      have hd := dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) hs) (Nat.prod_primeFactors_dvd n)
      unfold g
      rw [ite_eq_left hd,prod_const]
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun _ h => mem_powerset.mpr ((mem_powerset.mp h).trans (filter_subset _ _))
    intro S _ _
    unfold g
    split <;> positivity
  refine (avgMono ht).trans ?_
  rw [avgSum]
  have hS (S) (hs : S ∈ B.powerset) :
      avg N (g S) ≤ (∏ p ∈ S, 0.1/(p:ℝ))*harmonic N := by
    have hp : 0 < ∏ p ∈ S,p :=
      prod_pos fun p h => (bandInfo.mp (mem_powerset.mp hs h)).1.pos
    rw [prod_div_distrib,prod_const,← Nat.cast_prod]
    exact avgDivisor N hp _ (by positivity)
  have hu := sum_le_sum hS
  rw [← sum_mul,← prod_one_add] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ (hNonneg _))
  rw [mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun p _ => by positivity)
    (fun p _ => by rw [mul_one_div,add_comm]; exact Real.add_one_le_exp _)

lemma crowdBound (hC : WindowBounds C) (N r : ℕ) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hL : 0 < L) (hbig : Real.log 2 ≤ δ*L) :
    avg N (hit {n | r < (present L (δ*L) n).card}) ≤
      Real.exp (0.1*(-Real.log δ+2*C))/(1.1:ℝ)^r*harmonic N := by
  have h := (presentMoment (a:=δ*L) (L:=L) N).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (bandPrimeSum hC hδ hd hL hbig) (by norm_num))) (hNonneg _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (1.1:ℝ)^r by positivity)
  rw [← avgMul,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  refine (avgMono ?_).trans h
  intro n _
  unfold hit
  split
  · rename_i hn
    rw [mul_one]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hn)
  rw [mul_zero]; positivity

-- Single out one large prime. Once the subset of the remaining primes
-- is fixed, that prime must belong to a short logarithmic interval.
def fits (L w : ℝ) (S : Finset ℕ) (p : ℕ) :=
  L-logTotal S-w < Real.log p ∧ Real.log p ≤ L-logTotal S

def candidate (L a w : ℝ) (r p : ℕ) : EPSet :=
  {n | (present L a n).card ≤ r ∧
    ∃ S ⊆ present L a n, p ∉ S ∧ fits L w S p}

def narrow (L a b w : ℝ) (r : ℕ) : EPSet :=
  {n | ∃ p ∈ band L b, p ∣ n ∧ n ∈ candidate L a w r p}

lemma candidateRemove {a w : ℝ} (hp : Nat.Prime p) (m r : ℕ) :
    hit (candidate L a w r p) (p*m) ≤ hit (candidate L a w r p) m := by
  by_cases h : p*m ∈ candidate L a w r p
  · have hm : m ∈ candidate L a w r p := by
      obtain ⟨hc,S,hs,hp',hfit⟩ := h
      refine ⟨(card_le_card (presentMono (dvd_mul_left m p))).trans hc,S,?_,hp',hfit⟩
      intro q hq
      obtain ⟨hb,hd⟩ := mem_filter.mp (hs hq)
      have hpr := (bandInfo.mp hb).1
      refine mem_filter.mpr ⟨hb,(hpr.dvd_mul.mp hd).resolve_left ?_⟩
      intro hd'
      have e := ((Nat.dvd_prime hp).mp hd').resolve_left hpr.one_lt.ne'
      exact hp' (e ▸ hq)
    simp [hit,h,hm]
  rw [hit,ite_eq_right h]
  exact hitPos _ _

lemma candidateCount (hC : WindowBounds C) {a b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w)
    (r n : ℕ) :
    (∑ p ∈ band L b, 1/(p:ℝ)*hit (candidate L a w r p) n) ≤
      2^r*((w+2*C)/b) := by
  have hc := hC.pos
  let B := present L a n
  by_cases ht : B.card ≤ r
  · let f (p : ℕ) (S : Finset ℕ) : ℝ := if fits L w S p then 1/(p:ℝ) else 0
    have pos (p S) : 0 ≤ f p S := by unfold f; split <;> positivity
    have bound (p) (_ : p ∈ band L b) :
        1/(p:ℝ)*hit (candidate L a w r p) n ≤ ∑ S ∈ B.powerset, f p S := by
      unfold hit
      split
      · rename_i h
        obtain ⟨_,S,hs,_,hfit⟩ := h
        have he := single_le_sum (f:=f p) (fun i _ => pos p i)
          (show S ∈ B.powerset from mem_powerset.mpr hs)
        simpa [f,hfit] using he
      rw [mul_zero]
      exact sum_nonneg (fun i _ => pos p i)
    have each (S : Finset ℕ) (_ : S ∈ B.powerset) :
        ∑ p ∈ band L b, f p S ≤ (w+2*C)/b := by
      unfold f
      rw [← sum_filter]
      apply shortWindow hC (b:=L-logTotal S) hb hw
      intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact ⟨(bandInfo.mp hp).1,(bandInfo.mp hp).2.1,h⟩
    refine (sum_le_sum bound).trans ?_
    rw [sum_comm]
    refine (sum_le_sum each).trans ?_
    rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) (by positivity)
  have h (p : ℕ) : n ∉ candidate L a w r p := fun h => ht h.1
  simp only [hit,ite_eq_right (h _),mul_zero,sum_const_zero]
  positivity

lemma narrowBound (hC : WindowBounds C) {a b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w)
    (N r : ℕ) :
    avg N (hit (narrow L a b w r)) ≤ 2^r*((w+2*C)/b)*harmonic N := by
  let g (p n : ℕ) := if p ∣ n then hit (candidate L a w r p) n else 0
  have h (n) (_ : 0 < n) : hit (narrow L a b w r) n ≤ ∑ p ∈ band L b, g p n := by
    have pos (p : ℕ) (_ : p ∈ band L b) : 0 ≤ g p n := by
      unfold g; split; exact hitPos _ _; exact le_rfl
    unfold hit
    split
    · rename_i h
      obtain ⟨p,hp,hd,hc⟩ := h
      simpa [g,hd,hit,hc] using single_le_sum pos hp
    exact sum_nonneg pos
  have h1 (p) (hp : p ∈ band L b) :
      avg N (g p) ≤ avg N (fun n => 1/(p:ℝ)*hit (candidate L a w r p) n) := by
    rw [avgMul]
    have hp' := (bandInfo.mp hp).1
    exact avgDivide N hp'.pos _ (hitPos _) (fun m _ => candidateRemove hp' m r)
  refine (avgMono h).trans ?_
  rw [avgSum]
  refine (sum_le_sum h1).trans ?_
  rw [← avgSum,← avgConst]
  exact avgMono fun n _ => candidateCount hC hb hw r n

lemma narrowFromDivisor {a b w : ℝ} {d r : ℕ} (hd : 0 < d) (hdn : d ∣ n)
    (hl : L-w < Real.log d) (hu : Real.log d ≤ L)
    (ha : a ≤ b) (hw : w ≤ L/2) (h1 : loss L a n < w) (h2 : loss L b n < L/2)
    (h3 : (present L a n).card ≤ r) : n ∈ narrow L a b (2*w) r := by
  have h4 := logSplit (a:=a) hd hu
  have h5 := logSplit (a:=b) hd hu
  have h6 := (lossMono hdn).trans_lt h1
  have h7 := (lossMono hdn).trans_lt h2
  have hne : (present L b d).Nonempty := by
    by_contra! he
    rw [he,logTotal,sum_empty] at h5
    linarith
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hp,hdp⟩ := mem_filter.mp hp
  obtain ⟨hp',hb,hpL⟩ := bandInfo.mp hp
  have hpa : p ∈ present L a d :=
    mem_filter.mpr ⟨bandInfo.mpr ⟨hp',ha.trans_lt hb,hpL⟩,hdp⟩
  refine ⟨p,hp,dvd_trans hdp hdn,h3,(present L a d).erase p,
    (erase_subset _ _).trans (presentMono hdn),notMem_erase _ _,?_⟩
  have he : logTotal ((present L a d).erase p) + Real.log p = logTotal (present L a d) :=
    sum_erase_add _ (fun q : ℕ => Real.log q) hpa
  unfold fits
  constructor <;> linarith only [he,h4,h6,hl,hu,lossPos L a d]

noncomputable def layerEvent (x ε : ℝ) := epMult (epInterval (x^(1-ε)) x)

lemma eventDichotomy {ε : ℝ} (hx : 1 < x) (he : ε ≤ η) (hh : η ≤ 1/2)
    (hc : δ ≤ c) (r n : ℕ) :
    hit (layerEvent x ε) n ≤
      hit {n | η*Real.log x ≤ loss (Real.log x) (δ*Real.log x) n} n +
      hit {n | Real.log x/2 ≤ loss (Real.log x) (c*Real.log x) n} n +
      hit {n | r < (present (Real.log x) (δ*Real.log x) n).card} n +
      hit (narrow (Real.log x) (δ*Real.log x) (c*Real.log x) (2*(η*Real.log x)) r) n := by
  let L := Real.log x
  have hL := Real.log_pos hx
  have hU : hit (layerEvent x ε) n ≤ 1 := hitLe _ _
  have bound (U V W Z : EPSet)
      (h : n ∈ layerEvent x ε → n ∈ U ∨ n ∈ V ∨ n ∈ W ∨ n ∈ Z) :
      hit (layerEvent x ε) n ≤ hit U n + hit V n + hit W n + hit Z n := by
    have hu := hitPos U n
    have hv := hitPos V n
    have hw := hitPos W n
    have hz := hitPos Z n
    by_cases hh : n ∈ layerEvent x ε
    · rcases h hh with ht|ht|ht|ht
      · rw [show hit U n = 1 by simp [hit,ht]]; linarith
      · rw [show hit V n = 1 by simp [hit,ht]]; linarith
      · rw [show hit W n = 1 by simp [hit,ht]]; linarith
      rw [show hit Z n = 1 by simp [hit,ht]]; linarith
    rw [hit,ite_eq_right hh]
    linarith
  apply bound
  rintro ⟨d,⟨hd,hl,hu⟩,m,_,h⟩
  simp only [Set.mem_ofPred_eq]
  by_cases h1 : η*L ≤ loss L (δ*L) n
  · exact Or.inl h1
  by_cases h2 : L/2 ≤ loss L (c*L) n
  · exact Or.inr (Or.inl h2)
  by_cases h3 : r < (present L (δ*L) n).card
  · exact Or.inr (Or.inr (Or.inl h3))
  have hx0 := zero_lt_one.trans hx
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hl
  rw [Real.log_rpow hx0] at hlog
  have hdl : L-η*L < Real.log d := by unfold L; linarith [mul_le_mul_of_nonneg_right he hL.le]
  exact Or.inr (Or.inr (Or.inr (narrowFromDivisor hd (show d ∣ n by rw [h]; exact dvd_mul_left _ _)
    hdl (Real.log_le_log (by positivity) hu) (mul_le_mul_of_nonneg_right hc hL.le)
    (by linarith [mul_le_mul_of_nonneg_right hh hL.le])
    (lt_of_not_ge h1) (lt_of_not_ge h2) (le_of_not_gt h3))))

lemma eventBound (hC : WindowBounds C) {ε : ℝ} (hx : 1 < x)
    (hδ : 0 < δ) (hd : δ ≤ η) (he : ε ≤ η) (hh : η ≤ 1/2) (hc : η ≤ c)
    (hbig : Real.log 2 ≤ δ*Real.log x) (hcost : 2*C ≤ δ*Real.log x) (r N : ℕ) :
    avg N (hit (layerEvent x ε)) ≤
      (2*δ/η + 4*c + Real.exp (0.1*(-Real.log δ+2*C))/(1.1:ℝ)^r +
        3*2^r*η/c)*harmonic N := by
  let L := Real.log x
  have hL := Real.log_pos hx
  have hη := hδ.trans_le hd
  have hc' := hη.trans_le hc
  have hh0 := hNonneg N
  have h1 := lossBad (L:=L) hC N (by positivity : 0 ≤ δ*L) (by positivity : 0 < η*L)
  have h2 := lossBad (L:=L) hC N (by positivity : 0 ≤ c*L) (by positivity : 0 < L/2)
  have h3 := crowdBound hC N r hδ (hd.trans (hh.trans (by norm_num))) hL hbig
  have h4 := narrowBound (L:=L) (a:=δ*L) hC (by positivity : 0 < c*L)
    (by positivity : 0 ≤ 2*(η*L)) N r
  have hl : 0 < L := hL
  have hs1 : (δ*L+2*C)/(η*L) ≤ 2*δ/η := by
    field_simp
    change 2*C ≤ δ*L at hcost
    linarith
  have hs2 : (c*L+2*C)/(L/2) ≤ 4*c := by
    field_simp
    change 2*C ≤ δ*L at hcost
    linarith [mul_le_mul_of_nonneg_right (hd.trans hc) hl.le]
  have hs4 : 2^r*((2*(η*L)+2*C)/(c*L)) ≤ 3*2^r*η/c := by
    have h : 2*C ≤ η*L := hcost.trans (mul_le_mul_of_nonneg_right hd hl.le)
    rw [show 3*2^r*η/c = 2^r*(3*η/c) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    field_simp
    linarith
  refine (avgMono (N:=N) (fun n _ => eventDichotomy hx he hh (hd.trans hc) r n)).trans ?_
  rw [avgAdd,avgAdd,avgAdd,add_mul,add_mul,add_mul]
  exact add_le_add (add_le_add (add_le_add
    (h1.trans (mul_le_mul_of_nonneg_right hs1 hh0)) (h2.trans (mul_le_mul_of_nonneg_right hs2 hh0))) h3)
    (h4.trans (mul_le_mul_of_nonneg_right hs4 hh0))

-- The lower cutoff is 16^(-k), the window width is of order 12^(-k),
-- and there are at most 8^k subsets outside the exceptional sets.
noncomputable def momentRatio : ℝ := Real.exp (0.4*Real.log 2) / 1.1^3

lemma ratioSmall : 0 ≤ momentRatio ∧ momentRatio < 1 := by
  unfold momentRatio
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (5:ℕ) ≠ 0)).mp
  rw [← Real.exp_nat_mul,show (↑(5:ℕ):ℝ)*(0.4*Real.log 2) = (↑(2:ℕ):ℝ)*Real.log 2
    by push_cast; ring,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

noncomputable def cost (C : ℝ) (k : ℕ) : ℝ :=
  6*(3/4)^k + Real.exp (C/5)*momentRatio^k + 3*(8/9)^k

lemma costFormula (C : ℝ) (k : ℕ) :
    2*(1/16:ℝ)^k/(1/12)^k + 4*(3/4)^k +
      Real.exp (0.1*(-Real.log ((1/16:ℝ)^k)+2*C))/(1.1:ℝ)^(3*k) +
      3*2^(3*k)*(1/12)^k/(3/4)^k = cost C k := by
  have h1 : (1/16:ℝ)^k/(1/12)^k = (3/4)^k := by rw [← div_pow]; norm_num
  have h2 : (2:ℝ)^(3*k)*(1/12)^k/(3/4)^k = (8/9)^k := by
    rw [pow_mul,← mul_pow,← div_pow]
    norm_num
  have ht : Real.log (1/16:ℝ) = -4*Real.log 2 := by
    rw [one_div,Real.log_inv,show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    push_cast
    ring
  have h3 : Real.exp (0.1*(-Real.log ((1/16:ℝ)^k)+2*C))/(1.1:ℝ)^(3*k) =
      Real.exp (C/5)*momentRatio^k := by
    rw [Real.log_pow,ht,show 0.1*(-((k:ℝ)*(-4*Real.log 2))+2*C)=
      C/5+k*(0.4*Real.log 2) by ring,Real.exp_add,Real.exp_nat_mul,
      pow_mul,mul_div_assoc,momentRatio,div_pow]
  rw [h3,mul_div_assoc,h1,mul_assoc (3:ℝ),mul_div_assoc (3:ℝ),h2]
  unfold cost
  ring

lemma costZero (C : ℝ) : Tendsto (cost C) atTop (𝓝 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one ratioSmall.1 ratioSmall.2
  have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num)
  unfold cost
  simpa using (((h1.const_mul 6).add (h2.const_mul (Real.exp (C/5)))).add (h3.const_mul 3))

lemma preLimit (hC : WindowBounds C) (hk : 1 ≤ k) {ε : ℝ} (hx : 1 < x)
    (he : ε ≤ (1/12:ℝ)^k) (hbig : Real.log 2 ≤ (1/16:ℝ)^k*Real.log x)
    (hcost : 2*C ≤ (1/16:ℝ)^k*Real.log x) :
    ∀ N, avg N (hit (layerEvent x ε)) ≤ cost C k * harmonic N := by
  intro N
  rw [← costFormula]
  exact eventBound hC hx (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
    he ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/12) (by norm_num) hk).trans (by norm_num))
    (pow_le_pow_left₀ (by norm_num) (by norm_num) k) hbig hcost (3*k) N

lemma multiplesLimit (h₁ : linearEst) (h₂ : logEst) : claim_22 := by
  intro ε hε
  obtain ⟨C,hC⟩ := windowBounds h₁ h₂
  choose u hu using fun x => EprHighBound (layerEvent x (ε x))
  refine ⟨u,fun x _ => (hu x).1,?_⟩
  rw [Metric.tendsto_nhds]
  intro b hb
  obtain ⟨k,hk,hb'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((costZero C).eventually (gt_mem_nhds (half_pos hb)))).exists
  have hδ : (0:ℝ) < (1/16:ℝ)^k := by positivity
  have hη : (0:ℝ) < (1/12:ℝ)^k := by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),hε.eventually (gt_mem_nhds hη),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.log 2 / (1/16:ℝ)^k)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*C / (1/16:ℝ)^k))]
    with x hx he h1 h2
  have h0 : 0 ≤ u x := by
    by_contra! hn
    obtain ⟨Y,hY⟩ := (hu x).1.1 (-u x / 2) (by linarith)
    have hp : (0:ℝ) < max Y 1 := zero_lt_one.trans_le (le_max_right _ _)
    have ha := (EprRawB _ hp).1.trans (hY _ (le_max_left _ _))
    linarith
  have hw : 0 ≤ cost C k := by unfold cost; have := ratioSmall.1; positivity
  have h := multipleBound hw (hu x).1 (preLimit hC hk hx he.le
    ((div_le_iff₀' hδ).mp h1) ((div_le_iff₀' hδ).mp h2))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  linarith only [h,hb']

theorem prove_claim_22 : Audit.A2728.claim_22 :=
  multiplesLimit mertens_von_mangoldt_reciprocal mertens_prime_reciprocal

end Sub.S8508
