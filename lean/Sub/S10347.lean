import Mathlib
import Audit.A7770

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10347

open MeasureTheory Finset Filter Audit.A7770

theorem smallPhi7770 (R : ℕ) : ∃ M : ℕ, 0 < M ∧ R * Nat.totient M ≤ M := by
  obtain ⟨K,hK⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (R : ℝ))).exists
  let F := K.factorial
  let M := F * F
  have hF : 0 < F := Nat.factorial_pos K
  have hM : 0 < M := Nat.mul_pos hF hF
  refine ⟨M, hM, ?_⟩
  have hd (i : ℕ) (hi : i ∈ range K) : i+1 ∣ F :=
    Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi)
  have sub : (range K).image Nat.succ ⊆ M.divisors := by
    intro d h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (hd i hi) F, hM.ne'⟩
  have total : ∑ i ∈ range K, (M / (i+1)).totient ≤ M := by
    calc
      _ = ∑ d ∈ (range K).image Nat.succ, (M / d).totient :=
        (sum_image Nat.succ_injective.injOn).symm
      _ ≤ ∑ d ∈ M.divisors, (M / d).totient :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = M := (Nat.sum_div_divisors M Nat.totient).trans (Nat.sum_totient M)
  suffices (R : ℝ) * M.totient ≤ (M : ℝ) by exact_mod_cast this
  calc
    _ ≤ (∑ i ∈ range K, (1 / (i + 1) : ℝ)) * M.totient :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ = ∑ i ∈ range K, ((M / (i+1)).totient : ℝ) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have div : i+1 ∣ M := dvd_mul_of_dvd_left (hd i hi) F
      have div' : i+1 ∣ M / (i+1) :=
        (Nat.dvd_div_iff_mul_dvd div).mpr (mul_dvd_mul (hd i hi) (hd i hi))
      have eq : M.totient = (i+1) * (M / (i+1)).totient := by
        rw [← Nat.totient_mul_of_dvd div', Nat.mul_div_cancel' div]
      rw [eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc,
        one_div, inv_mul_cancel₀ (by positivity), one_mul]
    _ ≤ (M : ℝ) := by exact_mod_cast total


-- Few positive integers up to N are coprime to a suitable fixed M.
-- Record the quotient and the reduced residue simultaneously.
theorem count7770 {M : ℕ} (hm : 0 < M) (N : ℕ) :
    ((Icc 1 N).filter fun x => M.Coprime x).card ≤ (N/M+1)*M.totient := by
  let T := (range (N/M+1)) ×ˢ ((range M).filter (M.Coprime ·))
  rw [show (N/M+1)*M.totient = T.card by simp [T,Nat.totient_eq_card_coprime]]
  refine card_le_card_of_injOn (fun x => (x/M,x%M)) ?_ ?_
  · intro x hx
    obtain ⟨h,c⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp h).2)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
        Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm,← Nat.gcd_rec];exact c)⟩⟩
  intro x _ y _ e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact (Nat.mod_add_div x M).symm.trans (by rw [a,b,Nat.mod_add_div])

-- Every speed ≤ K n is a bounded multiple of an element in one small set.
-- Remove its gcd with M times a factorial. Either the quotient is ≤ n/4,
-- or the gcd divides the factorial, leaving the quotient coprime to M.
theorem groups7770 (K : ℕ) (hk : 0 < K) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    ∃ S : Finset ℕ, 2*S.card ≤ n ∧ (∀ r ∈ S, 0 < r) ∧
      ∀ x : ℕ, 0 < x → x ≤ K*n → ∃ r ∈ S, ∃ d : ℕ, d ≤ B ∧ x = d*r := by
  obtain ⟨M,hm,low⟩ := smallPhi7770 (8*K)
  let B := M * (4*K).factorial
  have bp : 0 < B := Nat.mul_pos hm (Nat.factorial_pos _)
  refine ⟨B,bp,?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn
  let A := (Icc 1 (n/4))
  let D := (Icc 1 (K*n)).filter fun x => M.Coprime x
  refine ⟨A ∪ D,?_,?_,?_⟩
  · have small : 4*D.card ≤ n := by
      apply (Nat.mul_le_mul_left_iff (Nat.mul_pos hk hm)).mp
      calc
        K*M*(4*D.card) ≤ K*M*(4*((K*n/M+1)*M.totient)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (count7770 hm _))
        _ = ((K*n/M+1)*M)*(4*K*M.totient) := by ring
        _ ≤ (2*(K*n))*(4*K*M.totient) := by
          apply Nat.mul_le_mul_right
          have h := Nat.mul_div_le (K*n) M
          have i : M ≤ K*n := hn.trans (Nat.le_mul_of_pos_left n hk)
          rw [add_mul,one_mul,mul_comm (K*n/M)]
          omega
        _ = K*n*(8*K*M.totient) := by ring
        _ ≤ K*n*M := Nat.mul_le_mul_left _ low
        _ = K*M*n := by ring
    have ca : A.card = n/4 := by simp [A]
    have := card_union_le A D
    omega
  · intro r hr
    rcases mem_union.mp hr with h|h
    · exact (mem_Icc.mp h).1
    exact (mem_Icc.mp (mem_filter.mp h).1).1
  intro x hx xb
  let d := x.gcd B
  let r := x / d
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ hx
  have eq : d*r = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have rp : 0 < r := Nat.pos_of_mul_pos_left (eq.symm ▸ hx : 0 < d*r)
  refine ⟨r,?_,d,Nat.gcd_le_right _ bp,eq.symm⟩
  by_cases v : 4*K ≤ d
  · apply mem_union_left
    refine mem_Icc.mpr ⟨rp,(Nat.le_div_iff_mul_le (by decide)).mpr ?_⟩
    apply (Nat.mul_le_mul_left_iff hk).mp
    calc
      K*(r*4) = 4*K*r := by ring
      _ ≤ d*r := Nat.mul_le_mul_right r v
      _ ≤ K*n := eq.le.trans xb
  apply mem_union_right
  have q : M ∣ B/d := by
    rw [show B/d = M*((4*K).factorial/d) from Nat.mul_div_assoc M
      (Nat.dvd_factorial dp (by omega))]
    exact dvd_mul_right _ _
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨rp,(Nat.div_le_self _ _).trans xb⟩,
    ((Nat.coprime_div_gcd_div_gcd dp).of_dvd_right q).symm⟩


theorem smallBall7770 {r : ℕ} (hr : 0 < r) {e : ℝ} (he : 0 ≤ e) (hle : 2*e ≤ 1) :
    volume.real (rankOne (r:ℤ) e) = 2*e := by
  have h : (r:ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold rankOne
  rw [(Measure.measurePreserving_zsmul volume h).measureReal_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,mBall e he,min_eq_right hle]

theorem nested7770 (r d B : ℕ) (hb : d ≤ B) (a e : ℝ)
    (_he : 0 ≤ e) (eq : (B:ℝ)*e = a) :
    rankOne (r:ℤ) e ⊆ rankOne ((d:ℤ)*r) a := by
  intro x hx
  change (r:ℤ) • x ∈ Metric.closedBall (0 : Clock) e at hx
  change ((d:ℤ)*r) • x ∈ Metric.closedBall (0 : Clock) a
  rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
  rw [mul_smul,Nat.cast_smul_eq_nsmul]
  exact (norm_nsmul_le).trans ((mul_le_mul (by exact_mod_cast hb) hx
    (norm_nonneg _) (Nat.cast_nonneg B)).trans eq.le)

-- Count the common central portion once per distinct reduced speed,
-- even when the original list contains repeated speeds.
theorem save7770 {n B : ℕ} (v : Speeds n) (hn : 1 ≤ n)
    (hv : ∀ i, 0 < v i) (S : Finset ℕ) (small : 2*S.card ≤ n)
    (pos : ∀ r ∈ S, 0 < r)
    (group : ∀ i, ∃ r ∈ S, ∃ d : ℕ, d ≤ B ∧ v i = (d:ℤ)*r)
    (e : ℝ) (he : 0 ≤ e) (hle : 2*e ≤ 1) (eq : (B:ℝ)*e = clearance v) :
    1 + (n:ℝ)*e ≤ 2 * n * clearance v := by
  let a := clearance v
  have ha : 0 ≤ a := (mul_nonneg (Nat.cast_nonneg B) he).trans eq.le
  choose r hr d hd h using group
  let core (q : ℕ) := rankOne (q:ℤ) e
  let piece (i : Fin n) := rankOne (v i) a \ core (r i)
  have bound (i : Fin n) : volume.real (piece i) ≤ 2*a - 2*e := by
    have m : MeasurableSet (core (r i)) :=
      (continuous_const_smul ((r i):ℤ) : Continuous fun x : Clock => ((r i):ℤ) • x).measurable
        Metric.isClosed_closedBall.measurableSet
    have sub : core (r i) ⊆ rankOne (v i) a := by
      rw [h i]
      exact nested7770 _ _ B (hd i) a e he eq
    rw [show piece i = _ from rfl,measureReal_sdiff sub m]
    exact sub_le_sub (rankOneVolume _ (hv i).ne' a ha)
      (smallBall7770 (pos _ (hr i)) he hle).ge
  have cov : (Set.univ : Set Clock) ⊆ (⋃ i, piece i) ∪ (⋃ q ∈ S, core q) := by
    intro x _
    obtain ⟨i,hi⟩ := mAt v hn x
    by_cases t : x ∈ core (r i)
    · exact Or.inr (Set.mem_biUnion (hr i) t)
    left
    refine Set.mem_iUnion.mpr ⟨i,?_,t⟩
    change v i • x ∈ Metric.closedBall (0 : Clock) a
    rw [Metric.mem_closedBall,dist_zero_right,←hi]
    exact mBelow v hn x
  have cover : (1:ℝ) ≤ n*(2*a-2*e)+S.card*(2*e) := by
    calc
      (1:ℝ) = volume.real (Set.univ : Set Clock) := by
        rw [measureReal_def,AddCircle.measure_univ];simp
      _ ≤ _ := measureReal_mono cov
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := add_le_add (measureReal_iUnion_fintype_le _) (measureReal_biUnion_finset_le _ _)
      _ ≤ (∑ _i : Fin n, (2*a-2*e)) + ∑ _q ∈ S, (2*e) :=
        add_le_add (sum_le_sum fun i _ => bound i)
          (sum_le_sum fun q hq => (smallBall7770 (pos q hq) he hle).le)
      _ = _ := by simp [mul_sub]
  have c : 2*(S.card:ℝ) ≤ n := by exact_mod_cast small
  unfold a at cover
  linarith [mul_le_mul_of_nonneg_right c he]


theorem prove_claim_5 : Audit.A7770.claim_5 := by
  intro C hc
  obtain ⟨K,hk⟩ := exists_nat_gt C
  have kp : 0 < K := Nat.cast_pos.mp (hc.trans hk)
  obtain ⟨B,bp,groups⟩ := groups7770 K kp
  have b : (1:ℝ) ≤ B := by exact_mod_cast bp
  have b0 : (0:ℝ) < B := Nat.cast_pos.mpr bp
  refine ⟨1/(2*(B:ℝ)),by positivity,?_⟩
  filter_upwards [groups,eventually_ge_atTop 2] with n h n2
  obtain ⟨S,size,pos,rep⟩ := h
  intro v hv
  have hn : 1 ≤ n := by omega
  have nn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have group : ∀ i, ∃ r ∈ S, ∃ d : ℕ, d ≤ B ∧ v i = (d:ℤ)*r := by
    intro i
    obtain ⟨hp,u⟩ := hv i
    have c : (v i : ℝ) ≤ (K : ℝ)*n := u.trans (mul_le_mul_of_nonneg_right hk.le nn.le)
    have bound : v i ≤ (K:ℤ)*n := by exact_mod_cast c
    have nx : (v i).toNat ≤ K*n := by
      rw [Int.toNat_le]
      exact_mod_cast bound
    obtain ⟨r,hr,d,hd,hdx⟩ := rep (v i).toNat (by omega) nx
    exact ⟨r,hr,d,hd,(Int.toNat_of_nonneg hp.le).symm.trans (by exact_mod_cast hdx)⟩
  have t := halfBound v hn (fun i => (hv i).1.ne')
  have low : 1 ≤ 2 * (n:ℝ) * clearance v := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp t
  let e := clearance v / B
  have ep : 0 ≤ e := div_nonneg ((by positivity : (0:ℝ) ≤ 1/(2*n)).trans t) b0.le
  have eq : (B:ℝ)*e = clearance v := mul_div_cancel₀ _ b0.ne'
  have eh : 2*e ≤ 1 := by
    have up : clearance v ≤ 1/2 := by
      apply ciSup_le
      intro x
      obtain ⟨i,g⟩ := mAt v hn x
      rw [g]
      simpa using (AddCircle.norm_le_half_period 1 (x:=v i • x) one_ne_zero)
    nlinarith [mul_le_mul_of_nonneg_right b ep]
  have gain := save7770 v hn (fun i => (hv i).1) S size pos group e ep eh eq
  rw [div_le_iff₀ (by positivity)]
  have rhs : 1/(2*(B:ℝ)) ≤ (n:ℝ)*e := by
    rw [div_le_iff₀ (by positivity)]
    calc
      1 ≤ _ := low
      _ = (n:ℝ)*e*(2*B) := by rw [← eq]; ring
  linarith

end Sub.S10347
