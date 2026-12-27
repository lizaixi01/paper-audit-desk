import Mathlib
import Audit.A8402

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10382

open Filter Finset Colex Audit.A8402
open scoped Classical symmDiff

noncomputable def rate4 (n r : ℕ) : ℝ := (n:ℝ)^n / ((r:ℝ)^r * ((n-r:ℕ):ℝ)^(n-r))

theorem posRate4 {n r : ℕ} (hr : 0 < r) (h : r < n) : 0 < rate4 n r := by
  have := Nat.sub_pos_of_lt h
  have := hr.trans h
  unfold rate4
  positivity

noncomputable def wt4 (p q N i : ℕ) : ℝ :=
  (p:ℝ)^i * (q:ℝ)^(N-i) * N.choose i

theorem ratio4 {i N : ℕ} (p q : ℕ) (hi : i<N) :
    wt4 p q N (i+1) * ((i+1:ℕ):ℝ) * q = wt4 p q N i * ((N-i:ℕ):ℝ) * p := by
  have e : (N.choose (i+1):ℝ) * ((i+1:ℕ):ℝ) =
      (N.choose i:ℝ) * ((N-i:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq N i
  unfold wt4
  rw [mul_assoc (_*_) (N.choose (i+1):ℝ), e, pow_succ,
    show (q:ℝ)^(N-i) = (q:ℝ)^(N-(i+1))*q by
      rw [← pow_succ,show N-(i+1)+1=N-i by omega]]
  ring

theorem peak4 {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    ∀ i ≤ (p+q)*k, wt4 p q ((p+q)*k) i ≤ wt4 p q ((p+q)*k) (p*k) := by
  let N := (p+q)*k
  have hN : N=p*k+q*k := add_mul _ _ _
  have left (i : ℕ) (h : i<p*k) : wt4 p q N i ≤ wt4 p q N (i+1) := by
    have u : (i+1)*q ≤ (N-i)*p := by
      calc
        _ ≤ p*k*q := Nat.mul_le_mul_right q h
        _ = q*k*p := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    apply le_of_mul_le_mul_right _ (show 0 < ((i+1:ℕ):ℝ)*q by positivity)
    rw [← mul_assoc (wt4 _ _ _ (i+1)),ratio4 p q (show i<N by omega),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast u) (by unfold wt4; positivity)
  have right (i : ℕ) (h : p*k ≤ i) (hi : i<N) : wt4 p q N (i+1) ≤ wt4 p q N i := by
    have u : (N-i)*p ≤ (i+1)*q := by
      calc
        _ ≤ q*k*p := Nat.mul_le_mul_right p (by omega)
        _ = p*k*q := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    apply le_of_mul_le_mul_right _ (show 0 < ((i+1:ℕ):ℝ)*q by positivity)
    rw [← mul_assoc (wt4 _ _ _ (i+1)),ratio4 p q hi,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast u) (by unfold wt4; positivity)
  intro i hi
  change i ≤ N at hi
  rcases le_total i (p*k) with l|l
  · clear hi
    induction l using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i h ih => exact (left i h).trans ih
  induction i,l using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih => exact (right i h hi).trans (ih (by omega))

-- Weighted subset counting. The largest binomial mass occurs at p*k.
theorem volume4 (I : Word) (n p k : ℕ) (e : I.card = n*k)
    (hp : 0 < p) (hl : p ≤ n-p) :
    ((ball I (p*k)).card:ℝ) ≤ rate4 n p ^ k ∧
    rate4 n p ^ k ≤ ((n*k:ℕ)+1:ℝ)*((n*k).choose (p*k):ℝ) := by
  let q := n-p
  have hq : 0 < q := hp.trans_le hl
  have en : n=p+q := by unfold q;omega
  let N := n*k
  let m := p*k
  have eq : N = m+q*k := by unfold N m; exact (congrArg (· * k) en).trans (add_mul _ _ _)
  let f := fun i : ℕ => (p:ℝ)^i*(q:ℝ)^(N-i)
  have ge : 0 < f m := by unfold f; positivity
  have form : rate4 n p ^ k = (n:ℝ)^N / f m := by
    unfold rate4 f
    rw [div_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,show N-m=q*k by omega]
  have all : (∑ i ∈ range (N+1), wt4 p q N i) = (n:ℝ)^N := by
    rw [show (n:ℝ)=(p:ℝ)+q by exact_mod_cast en,add_pow]
    rfl
  rw [form]
  constructor
  · have dom (x) (h : x ∈ ball I m) : f m ≤ f x.card := by
      have a := (mem_filter.mp h).2
      have pq : (p:ℝ) ≤ q := by exact_mod_cast hl
      unfold f
      rw [show N-x.card = (m-x.card)+(N-m) by omega,pow_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by
        rw [show (p:ℝ)^m=(p:ℝ)^x.card*p^(m-x.card) by rw [← pow_add, Nat.add_sub_of_le a]]
        gcongr) (by positivity)
    apply (le_div_iff₀ ge).mpr
    calc
      _ = ∑ _x ∈ ball I m, f m := by simp [m]
      _ ≤ ∑ x ∈ ball I m, f x.card := sum_le_sum dom
      _ ≤ ∑ x ∈ I.powerset, f x.card :=
        sum_le_sum_of_subset_of_nonneg (ballSub _ _) (by intros; unfold f; positivity)
      _ = _ := by
        rw [sum_powerset_apply_card f,e,← all]
        refine sum_congr rfl ?_
        intro i _
        rw [nsmul_eq_mul,mul_comm]
        rfl
  · apply (div_le_iff₀ ge).mpr
    have h := peak4 hp hq k
    rw [← en] at h
    have b := sum_le_card_nsmul (range (N+1)) (wt4 p q N) (wt4 p q N m)
      (fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [all,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at b
    refine b.trans (le_of_eq ?_)
    change ((N:ℝ)+1) * (f m * (N.choose m:ℝ)) = ((N:ℝ)+1) * (N.choose m:ℝ) * f m
    ring

theorem linearE4 {D U : ℝ} (hD : 0 < D) (h : D < U) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, ((n*k:ℕ)+1:ℝ) * D^k ≤ U^k := by
  have hU := hD.trans h
  have e := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt 1
    (show ‖D‖ < U by rwa [Real.norm_eq_abs,abs_of_pos hD])
  filter_upwards [e.bound (show 0 < ((n:ℝ)+1)⁻¹ by positivity),
    eventually_ge_atTop 1] with k hk kp
  simp only [pow_one,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (k:ℝ)*D^k by positivity),
    abs_of_pos (pow_pos hU k)] at hk
  have l := (le_inv_mul_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hk
  rw [← mul_assoc] at l
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hD k).le) l
  have : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  push_cast
  linarith

theorem gap4 {D F : ℝ} (h : 1 < D) (g : D^(1.46601:ℝ) < F) :
    ∃ U : ℝ, 1 < U ∧ ∃ m : ℕ, ∀ k ≥ m, ((1264*k:ℕ)+1:ℝ) * D^k ≤ U^k ∧
      ((695*k:ℕ)+1:ℝ) * (U^k)^(1.46601:ℝ) ≤ F^k := by
  have pos := zero_lt_one.trans h
  have c : Continuous (fun x : ℝ => x ^ (1.46601:ℝ)) := Real.continuous_rpow_const (by norm_num)
  have p := (c.tendsto D).eventually (gt_mem_nhds g)
  have t : ∀ᶠ x in nhdsWithin D (Set.Ioi D), D < x := self_mem_nhdsWithin
  obtain ⟨U,lt,hu⟩ := (t.and (p.filter_mono nhdsWithin_le_nhds)).exists
  have pu := pos.trans lt
  refine ⟨U,h.trans lt,?_⟩
  have both := (linearE4 pos lt 1264).and (linearE4 (Real.rpow_pos_of_pos pu (1.46601:ℝ)) hu 695)
  obtain ⟨m,hm⟩ := eventually_atTop.1 both
  refine ⟨m,fun k le => ⟨(hm k le).1,?_⟩⟩
  rw [← Real.rpow_natCast_mul pu.le,mul_comm (k:ℝ),Real.rpow_mul_natCast pu.le]
  exact (hm k le).2

-- Exact integer comparisons before taking logarithms.
theorem rateUp4 (n r d m p : ℕ) (hr : 0 < r) (h : r < n) (hd : 0 < d)
    (cmp : n^n * d ≤ 2^m * p * (r^r * (n-r)^(n-r))) :
    rate4 n r ≤ (2:ℝ)^m * ((p:ℝ) / d) := by
  have hn : 0 < n-r := by omega
  rw [rate4,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast cmp

theorem rateLow4 (n r d m p : ℕ) (hr : 0 < r) (h : r < n) (hd : 0 < d)
    (cmp : 2^m * p * (r^r * (n-r)^(n-r)) ≤ n^n * d) :
    (2:ℝ)^m * ((p:ℝ) / d) ≤ rate4 n r := by
  have hn : 0 < n-r := by omega
  rw [rate4,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast cmp

-- Powering the small mantissas places them near 2. Bound log z by z-1
-- and its lower counterpart 1-1/z; no floating point operations are used.
theorem logUp4 {x y : ℝ} {m : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ 2^m*y) (k : ℕ) (a : ℝ) (b : y^k ≤ 2*a) :
    (k:ℝ)*Real.log x ≤ ((k:ℝ)*m+1)*Real.log 2 + a - 1 := by
  have l := Real.log_le_log hx h
  rw [Real.log_mul (by positivity) hy.ne', Real.log_pow] at l
  have t := Real.log_le_sub_one_of_pos (show 0 < y^k/2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at t
  linarith only [t, b, mul_le_mul_of_nonneg_left l (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

theorem logLow4 {x y : ℝ} {m : ℕ} (hy : 0 < y) (h : 2^m*y ≤ x)
    (k : ℕ) (a : ℝ) (b : 2 ≤ a * y^k) :
    ((k:ℝ)*m+1)*Real.log 2 + 1 - a ≤ (k:ℝ)*Real.log x := by
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hy.ne', Real.log_pow] at l
  have t := Real.log_le_sub_one_of_pos (show 0 < 2/y^k by positivity)
  rw [Real.log_div (by norm_num) (by positivity), Real.log_pow] at t
  have w := (div_le_iff₀ (show 0 < y^k by positivity)).mpr b
  linarith only [t, w, mul_le_mul_of_nonneg_left l (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

theorem tripleBound4 (x y z : ℝ) (m n t : ℕ)
    (hm : m = 568) (hn : n = 882) (ht : t = 459)
    (a : (2:ℝ)^m * ((19993705:ℕ) / ((10000000:ℕ):ℝ)) ≤ x)
    (b : y ≤ (2:ℝ)^n * ((10897763:ℕ) / ((10000000:ℕ):ℝ)))
    (c : (2:ℝ)^t * ((10309374:ℕ) / ((10000000:ℕ):ℝ)) ≤ z)
    (ha : x ≤ (2:ℝ)^(m+1)) (hb : (2:ℝ)^(m+2) ≤ y) :
    x ≤ (2:ℝ)^(m+1) ∧ 1 < y/x ∧ (y/x)^(1.46601:ℝ) < z := by
  have pa : 0 < x := lt_of_lt_of_le (by positivity) a
  have pb : 0 < y := lt_of_lt_of_le (by positivity) hb
  have pc : 0 < z := lt_of_lt_of_le (by positivity) c
  refine ⟨ha,(one_lt_div pa).mpr ?_,?_⟩
  · exact ha.trans_lt ((pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.lt_succ_self (m+1))).trans_le hb)
  have la := logLow4 (by positivity) a 1 1.000315 (by norm_num)
  have lb := logUp4 pb (by positivity) b 8 0.994647 (by norm_num)
  have lc := logLow4 (by positivity) c 23 0.992402 (by norm_num)
  apply (Real.log_lt_log_iff (by positivity) pc).mp
  rw [Real.log_rpow (by positivity),Real.log_div pb.ne' pa.ne']
  rw [hm] at la
  rw [hn] at lb
  rw [ht] at lc
  push_cast at la lb lc
  linarith only [la,lb,lc,Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem exactRate4 : rate4 1264 119 ≤ (2:ℝ)^569 ∧ 1 < rate4 1264 238 / rate4 1264 119 ∧
    (rate4 1264 238 / rate4 1264 119) ^ (1.46601:ℝ) < rate4 695 119 := by
  have a := rateLow4 1264 119 10000000 568 19993705 (by decide) (by decide) (by decide) (by decide +kernel)
  have b := rateUp4 1264 238 10000000 882 10897763 (by decide) (by decide) (by decide) (by decide +kernel)
  have c := rateLow4 695 119 10000000 459 10309374 (by decide) (by decide) (by decide) (by decide +kernel)
  have ha : rate4 1264 119 ≤ (2:ℝ)^569 := by
    simpa only [Nat.cast_one,div_one,mul_one] using
      rateUp4 1264 119 1 569 1 (by decide) (by decide) (by decide) (by decide +kernel)
  have hb : (2:ℝ)^570 ≤ rate4 1264 238 := by
    simpa only [Nat.cast_one,div_one,mul_one] using
      rateLow4 1264 238 1 570 1 (by decide) (by decide) (by decide) (by decide +kernel)
  exact tripleBound4 _ _ _ 568 882 459 rfl rfl rfl a b c ha hb


theorem doubleBall4 (k n t u : ℕ) (ht : 0 < t) (hu : t+t=u) (hn : u ≤ n-u) :
    doubling (ball (range (n*k)) (t*k)) ≤
      ((n*k:ℕ)+1:ℝ) * (rate4 n u / rate4 n t)^k := by
  let I := range (n*k)
  let A := ball I (t*k)
  have sub : plus A A ⊆ ball I (u*k) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := plusMem.mp hz
    apply mem_filter.mpr
    have ux := (mem_filter.mp hx).2
    have v := (mem_filter.mp hy).2
    have b : x ∆ y ⊆ x ∪ y := by intro j hj; simp only [mem_symmDiff] at hj; simp;tauto
    exact ⟨plusIn (ballSub I _) (ballSub I _) hz,
      ((card_le_card b).trans (card_union_le x y)).trans (by rw [← hu,add_mul];omega)⟩
  have s := (volume4 I n u k (card_range _) (by omega) (by omega)).1
  have a : ((plus A A).card:ℝ) ≤ rate4 n u ^ k :=
    le_trans (by exact_mod_cast card_le_card sub) s
  have b := (volume4 I n t k (card_range _) (by omega) (by omega)).2
  have low : (n*k).choose (t*k) ≤ A.card := by
    rw [← show I.card=n*k from card_range _] 
    rw [← card_powersetCard]
    apply card_le_card
    intro x hx
    obtain ⟨l,z⟩ := mem_powersetCard.mp hx
    exact mem_filter.mpr ⟨mem_powerset.mpr l,z.le⟩
  have p : 0 < rate4 n t := posRate4 (n:=n) (r:=t) (by omega) (by omega)
  have q : 0 < rate4 n u := posRate4 (n:=n) (r:=u) (by omega) (by omega)
  have pA : 0 < (A.card:ℝ) := by exact_mod_cast lt_of_lt_of_le (Nat.choose_pos (Nat.mul_le_mul_right k (by omega : t ≤ n))) low
  have b' : rate4 n t ^ k ≤ ((n*k:ℕ)+1:ℝ)*A.card :=
    b.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast low) (by positivity))
  change ((plus A A).card:ℝ) / A.card ≤ _
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ pA (by positivity)]
  exact (mul_le_mul a b' (by positivity) (by positivity)).trans_eq (by ring)

theorem increase4 (k : ℕ) (K c : ℝ) (g : Gbound smd K c)
    (h : ((1264*k:ℕ)+1:ℝ) * (rate4 1264 238 / rate4 1264 119)^k ≤ K)
    (p : rate4 1264 119 ≤ (2:ℝ)^569)
    (low : ∀ k : ℕ, (ball (range (1264*k)) (119*k)).card ≤ 2^(569*k) →
      ∀ K c : ℝ, doubling (ball (range (1264*k)) (119*k)) ≤ K →
        Gbound smd K c → ((695*k).choose (119*k) : ℝ) ≤ c) :
    ((695*k).choose (119*k) : ℝ) ≤ c := by
  have a := (volume4 (range (1264*k)) 1264 119 k (card_range _) (by omega) (by omega)).1
  have b : rate4 1264 119 ^ k ≤ (2:ℝ)^(569*k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (posRate4 (by omega) (by omega)).le p k
  refine low k (by exact_mod_cast a.trans b) K c ?_ g
  exact (doubleBall4 k 1264 119 238 (by omega) (by omega) (by omega)).trans h

theorem geometric4 (D F : ℝ) (h : 1 < D) (g : D^(1.46601:ℝ) < F)
    (hF : ∀ k : ℕ, F^k ≤ ((695*k:ℕ)+1:ℝ)*((695*k).choose (119*k):ℝ))
    (lo : ∀ k : ℕ, ∀ K c : ℝ, Gbound smd K c → ((1264*k:ℕ)+1:ℝ)*D^k ≤ K →
       ((695*k).choose (119*k):ℝ) ≤ c) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 ≤ K → lower (Gbound smd K) (c*K^(1.46601:ℝ)) := by
  obtain ⟨U,hu,m,b⟩ := gap4 h g
  have pu := zero_lt_one.trans hu
  refine ⟨((U^(m+1))^(1.46601:ℝ))⁻¹,by positivity,?_⟩
  intro K hK t ht
  obtain ⟨k,a,w⟩ := exists_nat_pow_near hK hu
  have top : K^(1.46601:ℝ) ≤ (U^(k+1))^(1.46601:ℝ) :=
    Real.rpow_le_rpow (zero_le_one.trans hK) w.le (by norm_num)
  rw [inv_mul_le_iff₀ (by positivity)]
  rcases le_or_gt m k with le|lt
  · have l := lo k K t ht ((b k le).1.trans a)
    have u := hF k
    have v : (U^k)^(1.46601:ℝ) ≤ t :=
      (le_of_mul_le_mul_left (((b k le).2).trans u) (by positivity)).trans l
    have e : (U^(k+1))^(1.46601:ℝ) = U^(1.46601:ℝ) * (U^k)^(1.46601:ℝ) := by
      rw [pow_succ',Real.mul_rpow pu.le (by positivity)]
    rw [e] at top
    refine top.trans (mul_le_mul ?_ v (by positivity) (by positivity))
    exact Real.rpow_le_rpow pu.le (le_self_pow₀ hu.le (by omega)) (by norm_num)
  · have one : 1 ≤ t := by
      have hh : (↑(1264*0:ℕ)+1:ℝ) * D^0 ≤ K := by
        rw [pow_zero,Nat.mul_zero,Nat.cast_zero,zero_add,mul_one]
        exact hK
      have g0 := lo 0 K t ht hh
      simpa using g0
    refine top.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) one))
    exact Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hu.le (by omega)) (by norm_num)

theorem lower4
    (low : ∀ k : ℕ, (ball (range (1264*k)) (119*k)).card ≤ 2^(569*k) →
      ∀ K c : ℝ, doubling (ball (range (1264*k)) (119*k)) ≤ K →
        Gbound smd K c → ((695*k).choose (119*k) : ℝ) ≤ c) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 ≤ K → lower (Gbound smd K) (c*K^(1.46601:ℝ)) := by
  have gp : ∀ x y z : ℝ, x = rate4 1264 119 → y = rate4 1264 238 → z = rate4 695 119 →
      (x ≤ (2:ℝ)^569 ∧ 1 < y/x ∧ (y/x)^(1.46601:ℝ) < z) →
      ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 ≤ K → lower (Gbound smd K) (c*K^(1.46601:ℝ)) := by
    rintro x y z hx hy hz ⟨p,hg,gf⟩
    refine geometric4 (y/x) z hg gf ?_ ?_
    · intro k
      rw [hz]
      exact (volume4 (range (695*k)) 695 119 k (card_range _) (by omega) (by omega)).2
    intro k K c g h
    rw [hx,hy] at h
    rw [hx] at p
    exact increase4 k K c g h p low
  exact gp _ _ _ rfl rfl rfl exactRate4

variable {I J x y z D: Word} {A B H S: Family} {r d i j: ℕ}
def four (A: Family) := plus (plus (plus A A) A) A
def base (A: Family) (j: ℕ) := A ∩ (range j).powerset
def lastPart (A: Family) (j: ℕ) := A.filter (fun x => ∀ i ∈ x, j ≤ (i))

-- Embed supports as indicator functions to apply the Plünnecke–Ruzsa bound in Mathlib.
def signal (x: Word) : ℕ → ZMod 2 := fun k => if k ∈ x then 1 else 0

theorem signalInj : Function.Injective signal := by
  intro x y e
  ext k
  have u := congrFun e k
  by_cases h: k ∈ x <;> by_cases t: k ∈ y <;> simp [signal,h,t] at *

open scoped Pointwise in
theorem signalPlus (A B: Family) :
    (plus A B).image signal=A.image signal+B.image signal := by
  have add (x y: Word) : signal (x ∆ y)=signal x+signal y := by
    ext k
    by_cases h: k ∈ x <;> by_cases t: k ∈ y <;> simp [mem_symmDiff,signal,h,t]
    decide
  ext z
  constructor
  · intro u
    obtain ⟨x,p,rfl⟩ := mem_image.mp u
    obtain ⟨a,l,b,m,rfl⟩ := plusMem.mp p
    exact mem_add.mpr ⟨_,mem_image_of_mem _ l,_,mem_image_of_mem _ m,(add a b).symm⟩
  intro u
  obtain ⟨_,p,_,q,rfl⟩ := mem_add.mp u
  obtain ⟨x,l,rfl⟩ := mem_image.mp p
  obtain ⟨y,m,rfl⟩ := mem_image.mp q
  exact mem_image.mpr ⟨_,plusMem.mpr ⟨_,l,_,m,rfl⟩,add x y⟩

open scoped Pointwise in
theorem fiveBound {K: ℝ} (a: A.Nonempty) (h: doubling A ≤ K) :
    ((plus (four A) A).card:ℝ) ≤ K^5*A.card := by
  let U := A.image signal
  have p := pluennecke_ruzsa_inequality_nsmul_add (a.image signal) U 5
  have q := (NNRat.cast_le (K:=ℝ)).mpr p
  have e : 5 • U=(plus (four A) A).image signal := by
    rw [show 5=(1+1+1+1+1:ℕ) by rfl,succ_nsmul,succ_nsmul,succ_nsmul,succ_nsmul,one_nsmul]
    simp only [four,signalPlus,U]
  rw [e] at q
  unfold U at q
  rw [←signalPlus,card_image_of_injective _ signalInj,card_image_of_injective _ signalInj,
    card_image_of_injective _ signalInj] at q
  push_cast at q
  exact q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold doubling; positivity) h _) (by positivity))

variable {n k: ℕ} {K: ℝ}

theorem baseLast (s: down A) (j: ℕ) :
    A.card ≤ (base A j).card*(lastPart A j).card := by
  rw [←card_product]
  apply card_le_card_of_injOn (fun x => (x ∩ range j,x \ range j))
  · intro x u
    exact mem_product.mpr
      ⟨mem_inter.mpr ⟨s x u _ inter_subset_left,mem_powerset.mpr inter_subset_right⟩,
        mem_filter.mpr ⟨s x u _ sdiff_subset,fun _ p => not_lt.mp (fun z => (Finset.mem_sdiff.mp p).2 (mem_range.mpr z))⟩⟩
  intro x _ y _ e
  simp only [Prod.mk.injEq] at e
  ext i
  by_cases t: i ∈ range j
  · simpa [t] using (show i ∈ x ∩ range j ↔ i ∈ y ∩ range j by rw [e.1])
  simpa [t] using (show i ∈ x \ range j ↔ i ∈ y \ range j by rw [e.2])

theorem prodInFive (u: (range j).powerset ⊆ four A) :
    2^j*(lastPart A j).card ≤ (plus (four A) A).card := by
  have h: (range j).powerset.card=2^j := by simp
  rw [←h,←card_product]
  apply card_le_card_of_injOn (fun p => p.1 ∪ p.2)
  · rintro ⟨x,y⟩ t
    obtain ⟨a,b⟩ := mem_product.mp t
    obtain ⟨m,l⟩ := mem_filter.mp b
    exact plusMem.mpr ⟨_,u a,_,m,symmDiff_eq_union (disjoint_left.mpr
      (fun _ p q => not_lt.mpr (l _ q) (mem_range.mp (mem_powerset.mp a p))))⟩
  have inv (x y: Word) (t: (x,y) ∈ (range j).powerset ×ˢ lastPart A j) :
      ((x ∪ y) ∩ range j,(x ∪ y) \ range j)=(x,y) := by
    obtain ⟨a,b⟩ := mem_product.mp t
    have p := mem_powerset.mp a
    have q := (mem_filter.mp b).2
    apply Prod.ext <;> ext i <;> simp only [Finset.mem_sdiff,mem_inter,mem_union,mem_range]
    · have xh: i ∈ x → i < j := fun h => mem_range.mp (p h)
      have yh: i ∈ y → j ≤ (i) := q i
      grind
    have xh: i ∈ x → i < j := fun h => mem_range.mp (p h)
    have yh: i ∈ y → j ≤ (i) := q i
    grind
  rintro ⟨x,y⟩ a ⟨z,w⟩ b e
  exact (inv x y a).symm.trans ((congrArg (fun p => (p ∩ range j,p \ range j)) e).trans (inv z w b))

theorem plusDown (a: down A) (b: down B) : down (plus A B) := by
  rw [prove_claim_14 A B a b]
  intro x u y v
  obtain ⟨⟨z,w⟩,p,rfl⟩ := mem_image.mp u
  obtain ⟨l,k⟩ := mem_product.mp p
  refine mem_image.mpr ⟨(y ∩ z,y ∩ w),mem_product.mpr
    ⟨a z l _ inter_subset_right,b w k _ inter_subset_right⟩,?_⟩
  ext i
  have m: i ∈ y → i ∈ z ∨ i ∈ w := fun q => mem_union.mp (v q)
  simp only [mem_union,mem_inter]
  tauto
-- A word supported beyond the first j coordinates can be shifted to cover
-- any specified subset there of at most its weight. The set z records shifts already made.
theorem moveToStart (s: smd (range n) A) (jn: j ≤ n)
    (t: z ∪ x ∈ A) (hz: z ⊆ range j) (hx: ∀ i ∈ x, j ≤ (i))
    (hy: y ⊆ range j) (h: y.card ≤ x.card) (d: Disjoint y z) : z ∪ y ∈ A := by
  induction y using Finset.induction_on generalizing x z with
  | empty => simpa using s.1 _ t z subset_union_left
  | @insert i y iy ih =>
    rw [card_insert_of_notMem iy] at h
    obtain ⟨k,p⟩ := card_pos.mp (show 0 < x.card by omega)
    have hi := mem_range.mp (hy (mem_insert_self _ _))
    have lk := hx k p
    have q := s.2 _ t k (mem_union_right _ p) i (mem_range.mpr (hi.trans_le jn)) (by omega)
      (fun u => (mem_union.mp u).elim (disjoint_left.mp d (mem_insert_self _ _))
        (fun r => not_lt.mpr (hx _ r) hi))
    have kz: k ∉ z := fun u => not_lt.mpr lk (mem_range.mp (hz u))
    have e: insert i ((z ∪ x).erase k)=insert i z ∪ x.erase k := by
      ext w
      simp only [mem_insert,mem_erase,mem_union]
      grind
    rw [e] at q
    have dh: Disjoint y (insert i z) := by
      refine disjoint_left.mpr fun w a b => ?_
      rcases mem_insert.mp b with rfl|b
      · exact iy a
      exact disjoint_left.mp d (mem_insert_of_mem a) b
    have r := ih q (insert_subset (mem_range.mpr hi) hz) (fun _ m => hx _ (mem_of_mem_erase m))
      ((subset_insert _ _).trans hy) (by rw [card_erase_of_mem p];omega) dh
    simpa only [insert_union,union_insert] using r

theorem saturation (s: smd (range n) A) (jn: j ≤ n)
    (p: x ∈ lastPart A j) (a: B ⊆ (range j).powerset) (b: B ⊆ A)
    (h: (2:ℝ)^(3*j) ≤ (2+Real.sqrt 5)^x.card*B.card*B.card*B.card) :
    range j ∈ four A := by
  rw [←card_range j] at h
  obtain ⟨y,q,v⟩ := weakRadius a a a h
  rw [card_range] at v
  have yj := mem_powerset.mp (plusIn (plusIn a a) a q)
  obtain ⟨t,r⟩ := mem_filter.mp p
  have m : range j \ y ∈ A := by
    simpa using moveToStart (z:=∅) (x:=x) (y:=range j \ y) s jn (by simpa using t)
      (empty_subset _) r sdiff_subset (by rw [card_sdiff_of_subset yj,card_range];omega) (by simp)
  have q' : y ∈ plus (plus A A) A := by
    obtain ⟨u,g,w,l,rfl⟩ := plusMem.mp q
    obtain ⟨i,d,k,e,rfl⟩ := plusMem.mp g
    exact plusMem.mpr ⟨_,plusMem.mpr ⟨_,b d,_,b e,rfl⟩,_,b l,rfl⟩
  refine plusMem.mpr ⟨_,q',_,m,?_⟩
  rw [symmDiff_eq_union (disjoint_left.mpr fun _ u w => (Finset.mem_sdiff.mp w).2 u),
    union_sdiff_of_subset yj]

-- Choose the largest initial segment contained in 4A. Maximality will bound all tail weights.
theorem boundary (a: A.Nonempty) (s: down A) (n: ℕ) :
    ∃ j ≤ n, (range j).powerset ⊆ four A ∧ (j < n → range (j+1) ∉ four A) := by
  obtain ⟨x,t⟩ := a
  have u := s _ t _ (empty_subset x)
  have e: (∅:Word) ∈ four A :=
    plusMem.mpr ⟨_,plusMem.mpr ⟨_,plusMem.mpr ⟨_,u,_,u,rfl⟩,_,u,rfl⟩,_,u,by simp⟩
  let V := (range (n+1)).filter (fun j => range j ∈ four A)
  have ne: V.Nonempty := ⟨0,mem_filter.mpr ⟨by simp,by simpa using e⟩⟩
  let j := V.max' ne
  obtain ⟨m,q⟩ := mem_filter.mp (show j ∈ V from max'_mem V ne)
  have p := mem_range.mp m
  refine ⟨j,by omega,fun _ t => (plusDown (plusDown (plusDown s s) s) s) _ q _ (mem_powerset.mp t),?_⟩
  intro l r
  have g: j+1 ≤ j := le_max' _ _ (show j+1 ∈ V from
    mem_filter.mpr ⟨mem_range.mpr (by omega),r⟩)
  omega

theorem density (s: down A) (a: A.Nonempty) (hk: 1 ≤ K) (hd: doubling A ≤ K)
    (p: (range j).powerset ⊆ four A) :
    (2:ℝ)^j ≤ K^5*(base A j).card := by
  have h := fiveBound a hd
  have t : (2:ℝ)^j*(lastPart A j).card ≤ (plus (four A) A).card := by
    exact_mod_cast prodInFive p
  have g : (A.card:ℝ) ≤ (base A j).card*(lastPart A j).card := by exact_mod_cast baseLast s j
  have k : 0 ≤ K := by linarith
  obtain ⟨x,u⟩ := a
  have z : (lastPart A j).Nonempty := ⟨∅,mem_filter.mpr ⟨s _ u _ (empty_subset x),by simp⟩⟩
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (lastPart A j).card by exact_mod_cast card_pos.mpr z)).mp
  rw [mul_assoc (K^5)]
  exact (t.trans h).trans (mul_le_mul_of_nonneg_left g (by positivity))

theorem weightRate (hk: 1 ≤ K) (s: smd (range n) A) (a: A ⊆ (range n).powerset)
    (q: j < n → range (j+1) ∉ four A) (h: (2:ℝ)^j ≤ K^5*(base A j).card)
    (t: x ∈ lastPart A j) :
    (2+Real.sqrt 5)^x.card ≤ 40*K^15 := by
  have pk: 1 ≤ K^15 := one_le_pow₀ hk
  by_cases v: x=∅
  · rw [v,card_empty,pow_zero]
    linarith
  obtain ⟨m,l⟩ := mem_filter.mp t
  obtain ⟨i,c⟩ := nonempty_iff_ne_empty.mpr v
  have jn := lt_of_le_of_lt (l i c) (mem_range.mp (mem_powerset.mp (a m) c))
  have b : base A j ⊆ (range (j+1)).powerset := by
    intro y u
    exact mem_powerset.mpr ((mem_powerset.mp (mem_inter.mp u).2).trans
      (range_mono (Nat.le_succ j)))
  have w: x.erase j ∈ lastPart A (j+1) := by
    refine mem_filter.mpr ⟨s.1 _ m _ (erase_subset _ _),fun i p => ?_⟩
    obtain ⟨k,r⟩ := mem_erase.mp p
    exact lt_of_le_of_ne (l i r) k.symm
  have g := lt_of_not_ge (fun y => q jn
    (saturation s jn w b (fun _ u => (mem_inter.mp u).1) y))
  have g' : (2+Real.sqrt 5)^(x.erase j).card < 8*K^15 := by
    have bp : 0 < (base A j).card := card_pos.mpr
      ⟨∅,mem_inter.mpr ⟨s.1 _ m _ (empty_subset x),by simp⟩⟩
    apply (mul_lt_mul_iff_left₀ (show (0:ℝ) < ((base A j).card:ℝ)^3 by positivity)).mp
    have v := pow_le_pow_left₀ (by positivity) h 3
    rw [mul_comm 3,pow_mul,pow_succ] at g
    convert g.trans_le (show ((2:ℝ)^j*2)^3 ≤ 8*K^15*((base A j).card:ℝ)^3 by
      linear_combination 8*v) using 1
    ring
  have r: 2+Real.sqrt 5 ≤ 5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have u : x.card ≤ (x.erase j).card+1 := by
    by_cases e: j ∈ x
    · rw [card_erase_of_mem e];omega
    simp [e]
  calc
    _ ≤ (2+Real.sqrt 5)^((x.erase j).card+1) := pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg 5]) u
    _ ≤ 8*K^15*5 := by rw [pow_succ];exact mul_le_mul g'.le r (by positivity) (by positivity)
    _ = _ := by ring

theorem weightNine (hk: 1 ≤ K) (h: (2+Real.sqrt 5)^r ≤ 40*K^15) :
    (9:ℝ)^r ≤ 1600*K^23 := by
  have l: (423:ℝ)/100 ≤ 2+Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
  have m: (9:ℝ)^15 ≤ (2+Real.sqrt 5)^23 :=
    (show (9:ℝ)^15 ≤ (423/100:ℝ)^23 by norm_num).trans (pow_le_pow_left₀ (by norm_num) l _)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 15 ≠ 0)).mp
  calc
    _ = ((9:ℝ)^15)^r := by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ ((2+Real.sqrt 5)^23)^r := pow_le_pow_left₀ (by positivity) m _
    _ = ((2+Real.sqrt 5)^r)^23 := by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ (40*K^15)^23 := pow_le_pow_left₀ (by positivity) h _
    _ ≤ (1600*K^23)^15 := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm 15 23]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

-- For a fixed union, the first word is determined on the initial segment. Count the
-- two remaining parts by three choices at each occupied tail coordinate.
theorem tailIn (s: down A) (a: x ∈ A) (j: ℕ) : x \ range j ∈ lastPart A j :=
  mem_filter.mpr ⟨s x a _ sdiff_subset,fun _ p => not_lt.mp
    (fun t => (Finset.mem_sdiff.mp p).2 (mem_range.mpr t))⟩

theorem tailCount (s: down A) (z: Word) (j: ℕ) :
    ((A ×ˢ lastPart A j).filter fun p => p.1 ∪ p.2=z).card ≤ 3^(z \ range j).card := by
  apply le_trans _ (countPairs (lastPart A j) (lastPart A j) (z \ range j))
  apply card_le_card_of_injOn (fun p => (p.1 \ range j,p.2))
  · rintro ⟨x,y⟩ e
    obtain ⟨u,rfl⟩ := mem_filter.mp e
    obtain ⟨a,b⟩ := mem_product.mp u
    refine mem_filter.mpr ⟨mem_product.mpr ⟨tailIn s a _,b⟩,?_⟩
    ext i
    have q : i ∈ y → j ≤ (i) := (mem_filter.mp b).2 i
    simp only [mem_union,Finset.mem_sdiff,mem_range]
    grind
  rintro ⟨x,y⟩ a ⟨v,w⟩ b e
  obtain ⟨a,m⟩ := mem_filter.mp a
  obtain ⟨b,l⟩ := mem_filter.mp b
  simp only [Prod.mk.injEq] at e
  refine Prod.ext ?_ e.2
  ext i
  by_cases p: i ∈ range j
  · have h := mem_range.mp p
    have f: i ∉ y := fun u => not_lt.mpr ((mem_filter.mp (mem_product.mp a).2).2 i u) h
    have g: i ∉ w := fun u => not_lt.mpr ((mem_filter.mp (mem_product.mp b).2).2 i u) h
    simpa [f,g] using (show i ∈ x ∪ y ↔ i ∈ v ∪ w by rw [m,l])
  simpa [p] using (show i ∈ x \ range j ↔ i ∈ v \ range j by rw [e.1])

theorem tailBudget (s: down A) (w: ∀ x ∈ lastPart A j, x.card ≤ r) :
    A.card*(lastPart A j).card ≤ (plus A A).card*9^r := by
  let T := lastPart A j
  have eq : A.card*T.card=∑ z ∈ joins A T, ((A ×ˢ T).filter fun p => p.1 ∪ p.2=z).card := by
    simpa using (sum_fiberwise_of_maps_to (g:=fun p: Word × Word => p.1 ∪ p.2)
      (s:=A ×ˢ T) (t:=joins A T) (fun _ m => mem_image_of_mem _ m) (fun _ => 1: Word × Word → ℕ)).symm
  have u: joins A T ⊆ plus A A := by
    rw [prove_claim_14 _ _ s s]
    intro z h
    obtain ⟨⟨x,y⟩,k,rfl⟩ := mem_image.mp h
    obtain ⟨p,q⟩ := mem_product.mp k
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨p,(mem_filter.mp q).1⟩,rfl⟩
  apply le_trans _ (Nat.mul_le_mul_right _ (card_le_card u))
  rw [eq,show (joins A T).card*9^r=∑ _ ∈ joins A T, (9:ℕ)^r by simp]
  refine sum_le_sum fun z h => (tailCount s z j).trans ?_
  obtain ⟨⟨x,y⟩,k,rfl⟩ := mem_image.mp h
  obtain ⟨p,q⟩ := mem_product.mp k
  have e: (x ∪ y) \ range j ⊆ (x \ range j) ∪ y := by
    intro i
    simp only [Finset.mem_sdiff,mem_union]
    tauto
  have l := ((card_le_card e).trans (card_union_le _ _)).trans
    (Nat.add_le_add (w _ (tailIn s p _)) (w _ q))
  rw [show 9^r=3^(r+r) by rw [←two_mul,pow_mul];rfl]
  exact Nat.pow_le_pow_right (by decide) l

theorem tailSmall (hk: 1 ≤ K) (s: smd (range n) A) (a: A ⊆ (range n).powerset)
    (ne: A.Nonempty) (hd: doubling A ≤ K)
    (q: j < n → range (j+1) ∉ four A) (h: (2:ℝ)^j ≤ K^5*(base A j).card) :
    ((lastPart A j).card:ℝ) ≤ 1600*K^24 := by
  have e : (lastPart A j).Nonempty := by
    obtain ⟨x,t⟩ := ne
    exact ⟨_,tailIn s.1 t _⟩
  obtain ⟨x,t,w⟩ := exists_max_image _ card e
  have b := weightNine hk (weightRate hk s a q h t)
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have l := (div_le_iff₀ ap).mp hd
  apply (mul_le_mul_iff_right₀ ap).mp
  calc
    _ ≤ ((plus A A).card:ℝ)*9^x.card := by exact_mod_cast tailBudget s.1 w
    _ ≤ K*A.card*(1600*K^23) := mul_le_mul l b (by positivity) (by positivity)
    _ = _ := by ring

theorem baseDown (s: down A) (j: ℕ) : down (base A j) := by
  intro x t y u
  obtain ⟨a,b⟩ := mem_inter.mp t
  exact mem_inter.mpr ⟨s _ a _ u,mem_powerset.mpr (u.trans (mem_powerset.mp b))⟩

theorem shrinkPrefix (s: down A) (j m: ℕ) :
    (base A j).card ≤ (base A m).card*2^(j-m) := by
  apply (baseLast (baseDown s j) m).trans
  apply Nat.mul_le_mul
  · exact card_le_card fun _ t => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp t).1).1,(mem_inter.mp t).2⟩
  have h : lastPart (base A j) m ⊆ (range j \ range m).powerset := by
    intro x u
    obtain ⟨t,l⟩ := mem_filter.mp u
    exact mem_powerset.mpr fun i p => Finset.mem_sdiff.mpr
      ⟨mem_powerset.mp (mem_inter.mp t).2 p,fun q => not_lt.mpr (l i p) (mem_range.mp q)⟩
  apply (card_le_card h).trans
  rw [card_powerset]
  rcases le_total m j with l|l
  · rw [card_sdiff_of_subset (range_mono l),card_range,card_range]
  rw [sdiff_eq_empty_iff_subset.mpr (range_mono l),card_empty,Nat.sub_eq_zero_of_le l]

theorem prefixSize (hk: 1 ≤ K) (h: (2:ℝ)^j ≤ K^5*(base A j).card) :
    (2:ℝ)^(j-Nat.log 2 A.card) ≤ 2*K^5 := by
  let m := Nat.log 2 A.card
  rcases le_total j m with l|l
  · rw [Nat.sub_eq_zero_of_le l,pow_zero]
    linarith [one_le_pow₀ (n:=5) hk]
  have u : (base A j).card ≤ 2^(m+1) :=
    (card_le_card inter_subset_left).trans (Nat.lt_pow_succ_log_self (by decide) A.card).le
  have b : ((base A j).card:ℝ) ≤ 2^(m+1) := by exact_mod_cast u
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2^m by positivity)).mp
  rw [←pow_add,Nat.sub_add_cancel l]
  exact h.trans ((mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ K^5)).trans_eq (by ring))

theorem prefixEstimate5 (a : A ⊆ (range n).powerset) (ne : A.Nonempty)
    (s : smd (range n) A) (hd : doubling A ≤ K) (hk : 1 ≤ K) :
    (1/3200:ℝ) * A.card ≤ K^29 * (base A (Nat.log 2 A.card)).card := by
  obtain ⟨j,_,p,q⟩ := boundary ne s.1 n
  have h := density s.1 ne hk hd p
  have t := tailSmall hk s a ne hd q h
  let m := Nat.log 2 A.card
  have b : ((base A j).card:ℝ) ≤ (base A m).card*2^(j-m) := by exact_mod_cast shrinkPrefix s.1 j m
  have v := b.trans (mul_le_mul_of_nonneg_left (prefixSize hk h) (by positivity))
  have w : (A.card:ℝ) ≤ (base A j).card*(lastPart A j).card := by exact_mod_cast baseLast s.1 j
  have u := mul_le_mul_of_nonneg_left (w.trans (mul_le_mul v t (by positivity) (by positivity)))
    (by norm_num : (0:ℝ) ≤ 1/3200)
  refine u.trans_eq ?_
  change _ = K^29*((base A m).card:ℝ)
  ring
theorem near22 (hk : 1 ≤ K) (a : (2:ℝ)^j ≤ K^5*(base A j).card)
    (v : plus (plus A A) A ⊆ ball (range n) r) :
    (2:ℝ)^j ≤ 2 * K^15 * 2^r := by
  have pk : 0 < K := by linarith
  by_cases small : j ≤ r
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) small).trans
      (le_mul_of_one_le_left (by positivity) (by linarith [one_le_pow₀ (n:=15) hk]))
  let t := j-r-1
  have ht : t+1+r=j := by unfold t; omega
  have b : base A j ⊆ (range j).powerset := inter_subset_right
  have l : ¬ (2:ℝ)^(3*j) ≤ (2+Real.sqrt 5)^t * (base A j).card * (base A j).card * (base A j).card := by
    intro e
    obtain ⟨x,h,w⟩ := weakRadius (r:=t) b b b (by rw [card_range]; exact e)
    have u : x ∈ plus (plus A A) A := by
      obtain ⟨y,hy,z,hz,rfl⟩ := plusMem.mp h
      obtain ⟨g,hg,d,hd,rfl⟩ := plusMem.mp hy
      exact plusMem.mpr ⟨_,plusMem.mpr ⟨_,(mem_inter.mp hg).1,_,(mem_inter.mp hd).1,rfl⟩,_,
        (mem_inter.mp hz).1,rfl⟩
    have c := (mem_filter.mp (v u)).2
    rw [card_range] at w
    omega
  have pos : (0:ℝ) < (base A j).card :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) a) (by positivity)
  have e : (2:ℝ)^t ≤ K^15 := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < ((base A j).card:ℝ)^3 by positivity)).mp
    calc
      _ ≤ (2+Real.sqrt 5)^t * ((base A j).card:ℝ)^3 := by
        gcongr
        exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      _ ≤ (2:ℝ)^(3*j) := by convert (lt_of_not_ge l).le using 1; ring
      _ ≤ K^15 * ((base A j).card:ℝ)^3 := by
        rw [mul_comm 3,pow_mul]
        exact (pow_le_pow_left₀ (by positivity) a 3).trans_eq (by ring)
  calc
    (2:ℝ)^j = 2 * 2^t * 2^r := by rw [←ht,pow_add,pow_succ,mul_comm _ (2:ℝ)]
    _ ≤ _ := by gcongr

theorem narrow22 (hk : 1 ≤ K) (a : A ⊆ (range n).powerset) (ne : A.Nonempty)
    (s : smd (range n) A) (h : doubling A ≤ K) (v : plus (plus A A) A ⊆ ball (range n) r) :
    (A.card:ℝ) ≤ 3200 * K^39 * 2^r := by
  obtain ⟨j,_,u,q⟩ := boundary ne s.1 n
  have d := density s.1 ne hk h u
  have b : ((base A j).card:ℝ) ≤ 2^j := by
    have t : (base A j).card ≤ (range j).powerset.card := card_le_card inter_subset_right
    rw [card_powerset,card_range] at t
    exact_mod_cast t
  have p := b.trans (near22 hk d v)
  have z := tailSmall hk s a ne h q d
  calc
    _ ≤ ((base A j).card:ℝ) * (lastPart A j).card := by exact_mod_cast baseLast s.1 j
    _ ≤ (2 * K^15 * 2^r) * (1600 * K^24) := mul_le_mul p z (by positivity) (by positivity)
    _ = _ := by ring

theorem transfer22 (hk : 1 ≤ K) (a : A ⊆ (range n).powerset) (ne : A.Nonempty)
    (h : doubling A ≤ K) (v : plus (plus A A) A ⊆ ball (range n) r) :
    (A.card:ℝ) ≤ 3200 * K^39 * 2^r := by
  refine reduceThree a a a
    (fun X Y Z => X=Y → Y=Z → X.Nonempty → doubling X ≤ K →
      plus (plus X X) X ⊆ ball (range n) r → (X.card:ℝ) ≤ 3200*K^39*2^r)
      ?_ ?_ rfl rfl ne h v
  · intro X Y Z sx _ _ J j c ih
    rintro rfl rfl pn x t
    have e := compSz sx j
    have p : (comp (range n) J X).Nonempty := card_pos.mp (e.symm ▸ card_pos.mpr pn)
    have l := (prove_claim_12 _ J j X sx pn).trans x
    have q := compMono (range n) J t
    rw [ballPacked _ _ _ j c] at q
    rw [← e]
    exact ih rfl rfl p l ((tripleComp j sx sx sx).trans q)
  intro X Y Z sx _ _ sd _ _ _ _ pn x t
  exact narrow22 hk sx pn sd x t

def tails22 (A : Family) (J : Word) := A.image (fun x => x \ J)

theorem cover22 {b : ℝ} (a : A ⊆ I.powerset) (t : ((tails22 A J).card:ℝ) ≤ b) :
    coverBy I A J.powerset b := by
  refine ⟨tails22 A J,?_,t,?_⟩
  · intro z h
    obtain ⟨x,u,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp (a u)))
  intro x u
  refine plusMem.mpr ⟨x \ J,mem_image_of_mem _ u,x ∩ J,mem_powerset.mpr inter_subset_right,?_⟩
  rw [symmDiff_eq_union (disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (mem_inter.mp k).2)]
  ext i
  simp only [mem_union,Finset.mem_sdiff,mem_inter]
  tauto

theorem tailProd22 (d : down A) (b : B ⊆ J.powerset) :
    B.card*(tails22 A J).card ≤ (plus B A).card := by
  rw [←card_product]
  apply card_le_card_of_injOn (fun p => p.1 ∪ p.2)
  · rintro ⟨x,y⟩ h
    obtain ⟨u,v⟩ := mem_product.mp h
    obtain ⟨z,t,e⟩ := mem_image.mp v
    change z \ J = y at e
    subst y
    exact plusMem.mpr ⟨_,u,_,d _ t _ sdiff_subset,
      symmDiff_eq_union (disjoint_left.mpr fun _ g k => (Finset.mem_sdiff.mp k).2 (mem_powerset.mp (b u) g))⟩
  have inv (x y: Word) (t: (x,y) ∈ B ×ˢ tails22 A J) :
      ((x ∪ y) ∩ J,(x ∪ y) \ J)=(x,y) := by
    obtain ⟨m,l⟩ := mem_product.mp t
    have f := mem_powerset.mp (b m)
    obtain ⟨v,h,e⟩ := mem_image.mp l
    change v \ J = y at e
    subst y
    apply Prod.ext <;> ext i <;> simp only [Finset.mem_sdiff,mem_inter,mem_union] <;>
      have tr : i ∈ x → i ∈ J := fun z => f z <;> tauto
  rintro ⟨x,y⟩ p ⟨z,w⟩ q e
  exact (inv x y p).symm.trans ((congrArg (fun m => (m ∩ J,m \ J)) e).trans (inv z w q))

theorem kOne22 (d : down A) (ne : A.Nonempty) : 1 ≤ doubling A := by
  obtain ⟨x,hx⟩ := id ne
  have z : (∅:Word) ∈ A := d _ hx _ (empty_subset x)
  have sub : A ⊆ plus A A := fun _ p => plusMem.mpr ⟨_,p,_,z,by simp⟩
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  rw [doubling,le_div_iff₀ ap,one_mul]
  exact_mod_cast card_le_card sub

theorem large22 (hk : 1 ≤ K) (a : A ⊆ I.powerset) (ne : A.Nonempty)
    (h : doubling A ≤ K) (v : plus (plus A A) A ⊆ ball I r) :
    (A.card:ℝ) ≤ 3200 * K^39 * 2^r := by
  let n := I.sup id+1
  have p : I ⊆ range n := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have sub : I.powerset ⊆ (range n).powerset := powerset_mono.mpr p
  have q : ball I r ⊆ ball (range n) r := filter_subset_filter _ sub
  exact transfer22 hk (a.trans sub) ne h (v.trans q)

theorem coverDown22 (a : A ⊆ I.powerset) (ne : A.Nonempty) (d : down A) :
    ∃ J ⊆ I, 2^J.card ≤ A.card ∧ coverBy I A J.powerset (3200*(doubling A)^46) := by
  let K := doubling A
  have hk := kOne22 d ne
  have pk : 1 ≤ K := hk
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have z : (∅:Word) ∈ A := by obtain ⟨x,t⟩ := ne; exact d _ t _ (empty_subset x)
  let T := plus (plus A A) A
  have e : T.Nonempty :=
    ⟨_,plusMem.mpr ⟨_,plusMem.mpr ⟨_,z,_,z,rfl⟩,_,z,rfl⟩⟩
  have inT : T ⊆ I.powerset := plusIn (plusIn a a) a
  obtain ⟨x,h,g⟩ := exists_max_image _ card e
  have u := large22 pk a ne le_rfl (show T ⊆ ball I x.card from
    fun y v => mem_filter.mpr ⟨inT v,g y v⟩)
  let m := Nat.log 2 A.card
  obtain ⟨J,j,l⟩ := exists_subset_card_eq (show min x.card m ≤ x.card from min_le_left _ _)
  have jc : 2^J.card ≤ A.card :=
    (Nat.pow_le_pow_right (by decide) (l.le.trans (min_le_right _ _))).trans
      (Nat.pow_log_le_self _ (Nat.ne_of_gt (card_pos.mpr ne)))
  refine ⟨J,j.trans (mem_powerset.mp (inT h)),jc,cover22 a ?_⟩
  have u' : (A.card:ℝ) ≤ 3200 * K^39 * 2^J.card := by
    rw [l]
    rcases le_total x.card m with le|le
    · rwa [min_eq_left le]
    rw [min_eq_right le]
    have b : (A.card:ℝ) ≤ 2^(m+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) A.card).le
    rw [pow_succ,mul_comm] at b
    exact b.trans (mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ (n:=39) pk]) (by positivity))
  have sub : J.powerset ⊆ T := fun _ t =>
    plusDown (plusDown d d) d _ h _ ((mem_powerset.mp t).trans j)
  have s : plus J.powerset A ⊆ plus (four A) A := by
    intro y m
    obtain ⟨p,hp,q,hq,rfl⟩ := plusMem.mp m
    exact plusMem.mpr ⟨p,plusMem.mpr ⟨_,sub hp,_,z,by simp⟩,_,hq,rfl⟩
  have w := (tailProd22 d (Subset.refl J.powerset)).trans (card_le_card s)
  rw [card_powerset] at w
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2^J.card by positivity)).mp
  calc
    _ ≤ ((plus (four A) A).card:ℝ) := by exact_mod_cast w
    _ ≤ K^5 * A.card := fiveBound ne le_rfl
    _ ≤ K^5 * (3200 * K^39 * 2^J.card) := mul_le_mul_of_nonneg_left u' (by positivity)
    _ = 2^J.card * (3200 * K^44) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pk (by decide : 44 ≤ 46)) (by norm_num))
      (by positivity)

def pos5 (I : Word) (i : ℕ) := (I.filter fun j => j < i).card

def num5 (I : Word) (i : ℕ) := if i ∈ I then pos5 I i else I.card + i

theorem numLt5 (p : i ∈ I) : num5 I i < I.card := by
  rw [num5,ite_eq_left p]
  exact card_lt_card ⟨filter_subset _ _,fun a => lt_irrefl i (mem_filter.mp (a p)).2⟩

theorem numStrict5 (p : i ∈ I) (q : j ∈ I) (h : i < j) :
    num5 I i < num5 I j := by
  rw [num5,num5,ite_eq_left p,ite_eq_left q]
  refine card_lt_card ⟨?_,fun a => lt_irrefl i (mem_filter.mp (a (mem_filter.mpr ⟨p,h⟩))).2⟩
  intro k b
  exact mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.trans h⟩

theorem numInj5 (I : Word) : Function.Injective (num5 I) := by
  intro i j e
  by_cases p : i ∈ I
  · by_cases q : j ∈ I
    · rcases lt_trichotomy i j with h|h|h
      · exact ((numStrict5 p q h).ne e).elim
      · exact h
      · exact ((numStrict5 q p h).ne e.symm).elim
    have l := numLt5 p
    rw [e,num5,ite_eq_right q] at l
    omega
  by_cases q : j ∈ I
  · have l := numLt5 q
    rw [←e,num5,ite_eq_right p] at l
    omega
  simpa [num5,p,q] using e

theorem numRange5 (I : Word) : I.image (num5 I) = range I.card := by
  apply eq_of_subset_of_card_le
  · intro y t
    obtain ⟨i,h,rfl⟩ := mem_image.mp t
    exact mem_range.mpr (numLt5 h)
  rw [card_image_of_injective _ (numInj5 I),card_range]

def ren5 (I : Word) (A : Family) := A.image (fun x => x.image (num5 I))

theorem renSize5 (I : Word) (A : Family) : (ren5 I A).card = A.card :=
  card_image_of_injective _ (image_injective (numInj5 I))

theorem renSub5 (a : A ⊆ I.powerset) : ren5 I A ⊆ (range I.card).powerset := by
  intro x t
  obtain ⟨y,h,rfl⟩ := mem_image.mp t
  exact mem_powerset.mpr ((image_subset_image (f:=num5 I) (mem_powerset.mp (a h))).trans
    (numRange5 I).le)

theorem renDbl5 (I : Word) (A : Family) : doubling (ren5 I A) ≤ doubling A := by
  have sub : plus (ren5 I A) (ren5 I A) ⊆ ren5 I (plus A A) := by
    intro z h
    obtain ⟨u,a,v,b,rfl⟩ := plusMem.mp h
    obtain ⟨x,p,rfl⟩ := mem_image.mp a
    obtain ⟨y,q,rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨_,plusMem.mpr ⟨_,p,_,q,rfl⟩,image_symmDiff x y (numInj5 I)⟩
  rw [doubling,doubling,renSize5]
  have t := card_le_card sub
  rw [renSize5] at t
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr t) (by positivity)

theorem renSmd5 (a : A ⊆ I.powerset) (s : smd I A) :
    smd (range I.card) (ren5 I A) := by
  constructor
  · intro x hx y h
    obtain ⟨z,t,rfl⟩ := mem_image.mp hx
    let w := z.filter fun i => num5 I i ∈ y
    refine mem_image.mpr ⟨w,s.1 _ t _ (filter_subset _ _),?_⟩
    ext i
    constructor
    · intro b
      obtain ⟨u,p,rfl⟩ := mem_image.mp b
      exact (mem_filter.mp p).2
    intro b
    obtain ⟨u,p,rfl⟩ := mem_image.mp (h b)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨p,b⟩,rfl⟩
  intro x hx j hj i hi lt ne
  obtain ⟨y,p,rfl⟩ := mem_image.mp hx
  obtain ⟨u,m,rfl⟩ := mem_image.mp hj
  rw [←numRange5] at hi
  obtain ⟨v,t,rfl⟩ := mem_image.mp hi
  have l : v < u := by
    by_contra! h
    rcases h.eq_or_lt with e|e
    · exact lt.ne (congrArg (num5 I) e.symm)
    exact not_lt.mpr (numStrict5 (mem_powerset.mp (a p) m) t e).le lt
  have w := s.2 y p u m v t l (fun h => ne (mem_image_of_mem _ h))
  exact mem_image.mpr ⟨_,w,by simp only [image_insert,image_erase (numInj5 I)]⟩

theorem firstBound5 (I : Word) (m : ℕ) : (firstD I m).card ≤ m := by
  have h : (firstD I m).image (num5 I) ⊆ range m := by
    intro x a
    obtain ⟨i,b,rfl⟩ := mem_image.mp a
    obtain ⟨u,v⟩ := mem_filter.mp b
    rw [num5,ite_eq_left u]
    exact mem_range.mpr v
  simpa only [card_range,card_image_of_injective _ (numInj5 I)] using card_le_card h

theorem baseCard5 (a : A ⊆ I.powerset) (m : ℕ) :
    (base (ren5 I A) m).card ≤ (A ∩ (firstD I m).powerset).card := by
  have h : base (ren5 I A) m ⊆ ren5 I (A ∩ (firstD I m).powerset) := by
    intro z t
    obtain ⟨u,v⟩ := mem_inter.mp t
    obtain ⟨x,b,rfl⟩ := mem_image.mp u
    refine mem_image_of_mem _ (mem_inter.mpr ⟨b,mem_powerset.mpr ?_⟩)
    intro j hj
    have p := mem_powerset.mp (a b) hj
    have e : num5 I j < m := mem_range.mp (mem_powerset.mp v (mem_image_of_mem _ hj))
    rw [num5,ite_eq_left p] at e
    exact mem_filter.mpr ⟨p,e⟩
  exact (card_le_card h).trans_eq (renSize5 _ _)

theorem firstCore5 (a : A ⊆ I.powerset) (ne : A.Nonempty) (s : smd I A) :
    (1/3200:ℝ) * A.card ≤ (doubling A)^29 *
      ((A ∩ (firstD I (Nat.log 2 A.card)).powerset).card:ℝ) := by
  have hk := kOne22 s.1 ne
  have v : (ren5 I A).Nonempty := ne.image _
  have b := prefixEstimate5 (renSub5 a) v (renSmd5 a s) (renDbl5 I A) hk
  rw [renSize5] at b
  exact b.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (baseCard5 a _)) (by positivity))

theorem firstCover4 (a : A ⊆ I.powerset) (ne : A.Nonempty) (s : smd I A) :
    coverBy I A (firstD I (Nat.log 2 A.card)).powerset (3200*(doubling A)^30) := by
  let m := Nat.log 2 A.card
  let J := firstD I m
  let B := A ∩ J.powerset
  have sub : plus B A ⊆ plus A A := by
    intro x t
    obtain ⟨y,u,z,v,rfl⟩ := plusMem.mp t
    exact plusMem.mpr ⟨_,(mem_inter.mp u).1,_,v,rfl⟩
  have h : B.card * (tails22 A J).card ≤ (plus A A).card :=
    (tailProd22 s.1 (inter_subset_right : B ⊆ J.powerset)).trans (card_le_card sub)
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have eq : ((plus A A).card:ℝ) = doubling A * A.card :=
    (div_mul_cancel₀ _ ap.ne').symm
  have v : (A.card:ℝ) ≤ 3200 * doubling A ^ 29 * B.card := by
    have w : (1/3200:ℝ) * A.card ≤ doubling A ^ 29 * B.card := firstCore5 a ne s
    linarith
  have hk := kOne22 s.1 ne
  apply cover22 a
  apply (mul_le_mul_iff_right₀ ap).mp
  calc
    _ ≤ 3200 * doubling A ^ 29 * B.card * (tails22 A J).card :=
      mul_le_mul_of_nonneg_right v (by positivity)
    _ = 3200 * doubling A ^ 29 * (B.card * (tails22 A J).card:ℝ) := by ring
    _ ≤ 3200 * doubling A ^ 29 * ((plus A A).card:ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
    _ = _ := by rw [eq]; ring


theorem linear4 (J : Word) : linear J.powerset := by
  refine ⟨by simp, ?_⟩
  exact plusIn (Subset.refl _) (Subset.refl _)

theorem stepCover4 {p : ℕ} (h : 1 ≤ doubling A) (u : doubling A ≤ K)
    (j : J ⊆ I) (l : 2^J.card ≤ A.card)
    (cov : coverBy I A J.powerset (3200*(doubling A)^p)) :
    ∃ V ⊆ I.powerset, linear V ∧ V.card ≤ A.card ∧ coverBy I A V (3200*K^p) := by
  obtain ⟨T,t,sz,c⟩ := cov
  exact ⟨J.powerset,powerset_mono.mpr j,linear4 J,(card_powerset J).le.trans l,
    T,t,sz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) u _) (by norm_num)),c⟩

theorem upper4 : ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1 ≤ K →
    Gbound smd K (C*K^(30:ℕ)) ∧ Gbound lowerSet K (C*K^(46:ℕ)) := by
  refine ⟨3200,by norm_num,?_⟩
  intro K _
  constructor
  · intro I A a ne s u
    have e := Nat.pow_log_le_self 2 (Nat.ne_of_gt (card_pos.mpr ne))
    have l := Nat.pow_le_pow_right (by decide : 0 < 2) (firstBound5 I (Nat.log 2 A.card))
    exact stepCover4 (kOne22 s.1 ne) u (filter_subset _ _) (l.trans e) (firstCover4 a ne s)
  intro I A a ne d u
  obtain ⟨J,j,l,cov⟩ := coverDown22 a ne d
  exact stepCover4 (kOne22 d ne) u j l cov

theorem flat4 (r : ℕ) (u : H ⊆ I.powerset) (a : affine H) :
    ∃ J ⊆ I, J.powerset.card = H.card ∧
      (plus J.powerset (ball I r)).card ≤ (plus H (ball I r)).card := by
  refine reduceThree u u u
    (fun X _ _ => affine X → ∃ J ⊆ I, J.powerset.card = X.card ∧
      (plus J.powerset (ball I r)).card ≤ (plus X (ball I r)).card) ?_ ?_ a
  · intro X _ _ p _ _ D d l ih h
    obtain ⟨J,j,e,t⟩ := ih (compressedAffine d p h)
    have step := (prove_claim_11 I D d X p (ball I r) (ballSub _ _)).2
    rw [ballPacked _ _ D d l] at step
    exact ⟨J,j,e.trans (compSz p d),t.trans step⟩
  intro X _ _ p _ _ s _ _ h
  have e := closureAll h s.1
  have v : X.biUnion id ⊆ I := mem_powerset.mp (p (by rw [e]; simp))
  exact ⟨_,v,congrArg card e.symm,by rw [←e]⟩

theorem sizeCover4 {T V : Family} (l : linear V) (c : A ⊆ plus T V) :
    (plus V A).card ≤ V.card * T.card := by
  have sub : plus V A ⊆ plus V T := by
    intro z h
    obtain ⟨v,p,x,t,rfl⟩ := plusMem.mp h
    obtain ⟨y,w,u,q,rfl⟩ := plusMem.mp (c t)
    exact plusMem.mpr ⟨_,l.2 (plusMem.mpr ⟨_,p,_,q,rfl⟩),_,w,
      by rw [symmDiff_right_comm,symmDiff_assoc]⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_product V T))

theorem layers4 {Y : Word} (y : Y ⊆ I \ J) (r : ℕ) :
    Y.card.choose r ≤ (tails22 (ball I r) J).card := by
  rw [←card_powersetCard]
  apply card_le_card
  intro x hx
  obtain ⟨p,c⟩ := mem_powersetCard.mp hx
  have sub := p.trans y
  have m : x ∈ ball I r := mem_filter.mpr ⟨mem_powerset.mpr (sub.trans sdiff_subset),c.le⟩
  refine mem_image.mpr ⟨x,m,?_⟩
  ext i
  exact Finset.mem_sdiff.trans ⟨fun t => t.1,fun h => ⟨h,(Finset.mem_sdiff.mp (sub h)).2⟩⟩

theorem ballLower4 (k : ℕ)
    (hs : (ball (range (1264*k)) (119*k)).card ≤ 2^(569*k))
    (K c : ℝ) (hk : doubling (ball (range (1264*k)) (119*k)) ≤ K)
    (g : Gbound smd K c) : ((695*k).choose (119*k) : ℝ) ≤ c := by
  let I := range (1264*k)
  let r := 119*k
  let A := ball I r
  have s : smd I A := (prove_claim_10 I A (ballSub _ _)).2.2.1.mp (ballPacked _ _)
  have ne : A.Nonempty := ⟨∅,by simp [A,ball]⟩
  obtain ⟨V,p,l,sz,T,_,t,cov⟩ := g I A (ballSub _ _) ne s hk
  have af : affine V := by
    refine ⟨⟨_,l.1⟩,?_⟩
    intro z h
    obtain ⟨x,u,y,v,rfl⟩ := plusMem.mp h
    exact l.2 (plusMem.mpr ⟨_,l.2 u,_,v,rfl⟩)
  obtain ⟨J,j,e,h⟩ := flat4 r p af
  have jl : J.card ≤ 569*k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [←card_powerset,e]
    exact sz.trans hs
  have w : 695*k ≤ (I \ J).card := by
    rw [card_sdiff_of_subset j]
    have := card_range (1264*k)
    unfold I
    omega
  obtain ⟨Y,y,d⟩ := exists_subset_card_eq w
  have b := layers4 y r
  rw [d] at b
  have u := tailProd22 s.1 (Subset.refl J.powerset)
  rw [e] at u
  have f := (u.trans h).trans (sizeCover4 l cov)
  have a := (Nat.le_of_mul_le_mul_left f (card_pos.mpr af.1))
  exact (Nat.cast_le.mpr (b.trans a)).trans t

-- [REPAIR] Proof completion L541-549: take n=1264k and radius 119k. Use exact integer comparisons and logarithmic bounds, absorb the polynomial factors, then interpolate consecutive powers to obtain 1.46601 for every K≥1. No reliance on numerical maximization.
-- [REPAIR] L118-122,L185-192,L512-514: nonempty sets as required by doubling. Initial segments use the given order of arbitrary finite coordinates. Count translates directly, preserving the stated exponent.
theorem prove_claim_4 : Audit.A8402.claim_4 := by
  obtain ⟨c,hc,v⟩ := lower4 ballLower4
  obtain ⟨C,hC,u⟩ := upper4
  exact ⟨c,C,hc,hC,fun K h => ⟨v K h,(u K h).1⟩⟩

-- [REPAIR] L195-201,L530-549: prove the upper bound for all downsets as required by L196, despite the SMD restriction in the related statement L200. Use the non-strict radius form and a direct estimate. The same exact lower bound above covers every K≥1.
theorem prove_claim_6 : Audit.A8402.claim_6 := by
  obtain ⟨c,hc,v⟩ := lower4 ballLower4
  obtain ⟨C,hC,u⟩ := upper4
  refine ⟨c,C,hc,hC,fun K h => ⟨?_,(u K h).2⟩⟩
  intro t g
  exact v K h t (fun I A a ne s d => g I A a ne s.1 d)

end Sub.S10382
