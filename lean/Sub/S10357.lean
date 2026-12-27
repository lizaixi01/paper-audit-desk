import Mathlib
import Audit.A7770

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10357

open MeasureTheory Finset Filter Audit.A7770



open scoped Classical

noncomputable def representative9 (x : Clock) : ℝ :=
  (AddCircle.equivIco (1:ℝ) 0 x).val

noncomputable def arc9 (k : ℕ) (x : Clock) := ⌊representative9 x*k⌋₊

theorem arc9_lt (x : Clock) {k : ℕ} (p : 0 < k) : arc9 k x < k := by
  have a : representative9 x ∈ Set.Ico 0 (0+1) :=
    (AddCircle.equivIco (1:ℝ) 0 x).property
  rw [arc9,Nat.floor_lt (mul_nonneg a.1 (Nat.cast_nonneg _))]
  exact mul_lt_of_lt_one_left (Nat.cast_pos.mpr p) (by simpa using a.2)

theorem arc9_dist (x y : Clock) {k : ℕ} (p : 2 ≤ k) (h : arc9 k x = arc9 k y) :
    ‖x-y‖ ≤ 1/(k:ℝ) := by
  have u : (2:ℝ) ≤ k := by exact_mod_cast p
  have v : (0:ℝ) < k := by linarith
  have lo (z : Clock) : (arc9 k z : ℝ) ≤ representative9 z*k :=
    Nat.floor_le (mul_nonneg (AddCircle.equivIco (1:ℝ) 0 z).property.1 v.le)
  have hi (z : Clock) : representative9 z*k < (arc9 k z:ℝ)+1 := Nat.lt_floor_add_one _
  have r : |representative9 x-representative9 y| ≤ 1/(k:ℝ) := by
    rw [le_div_iff₀ v,←abs_of_pos v,←abs_mul,abs_le]
    have f := hi x
    have g := lo x
    rw [h] at f g
    constructor <;> nlinarith [lo y,hi y]
  have b : |representative9 x-representative9 y| ≤ |(1:ℝ)|/2 :=
    r.trans (by rw [abs_one];exact one_div_le_one_div_of_le (by norm_num) u)
  rw [← (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).mpr b,
    AddCircle.coe_sub,representative9,representative9,
    AddCircle.coe_equivIco,AddCircle.coe_equivIco] at r
  exact r

theorem measurable9 (v : ℤ) (a : ℝ) : MeasurableSet (rankOne v a) :=
  (continuous_const_smul v : Continuous fun x : Clock => v • x).measurable
    Metric.isClosed_closedBall.measurableSet

theorem mem9 {x : Clock} {v : ℤ} {a : ℝ} : x ∈ rankOne v a ↔ ‖v • x‖ ≤ a := by
  simp [rankOne]

theorem vol9 (v : ℤ) (h : v ≠ 0) {a : ℝ} (p : 0 ≤ a) (q : 2*a ≤ 1) :
    volume.real (rankOne v a) = 2*a := by
  rw [rankOne,(Measure.measurePreserving_zsmul volume h).measureReal_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,mBall a p,min_eq_right q]

-- Split the first small ball by the arc of the second coordinate.
-- Translating any nonempty piece to the origin puts that entire
-- piece inside the intersection. The pieces need not have equal sizes.
theorem intersection9 (u v : ℤ) (hu : u ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (lo : 1/(k:ℝ) ≤ δ) :
    1 / (k:ℝ)^2 ≤ volume.real (rankOne u δ ∩ rankOne v δ) := by
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  let B := rankOne u (1/k/2)
  let W := rankOne u δ ∩ rankOne v δ
  let S := fun i : ℕ => {x : Clock | x ∈ B ∧ arc9 k (v • x) = i}
  have cov : B ⊆ ⋃ i ∈ range k, S i :=
    fun x hx => Set.mem_biUnion (mem_range.mpr (arc9_lt (v • x) (by omega : 0 < k))) ⟨hx,rfl⟩
  have bd (i : ℕ) : volume.real (S i) ≤ volume.real W := by
    rcases (S i).eq_empty_or_nonempty with emp|⟨y,hy⟩
    · simp [emp,measureReal_nonneg]
    have sub : S i ⊆ (fun z : Clock => z-y) ⁻¹' W := by
      intro x hx
      refine ⟨mem9.mpr ?_,mem9.mpr ?_⟩
      · rw [smul_sub]
        exact (norm_sub_le _ _).trans (by linarith [mem9.mp hx.1,mem9.mp hy.1])
      rw [smul_sub]
      exact (arc9_dist _ _ hk (hx.2.trans hy.2.symm)).trans lo
    exact (measureReal_mono sub).trans_eq ((measurePreserving_sub_right volume y).measureReal_preimage
      ((measurable9 u δ).inter (measurable9 v δ)).nullMeasurableSet)
  have mass : 1/(k:ℝ) ≤ k * volume.real W := by
    calc
      1/(k:ℝ) = volume.real B := by
        unfold B
        rw [vol9 u hu (by positivity) (by have := one_div_le_one_div_of_le (by norm_num) k2; linarith)]
        ring
      _ ≤ _ := measureReal_mono cov (measure_ne_top _ _)
      _ ≤ _ := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ range k, volume.real W := sum_le_sum fun i _ => bd i
      _ = _ := by simp
  rw [sq,← div_div]
  exact (div_le_iff₀ kp).mpr (by rw [mul_comm];exact mass)


-- Expand the square before integrating, retaining all diagonal terms.
theorem moment9 {n : ℕ} (v : Speeds n) :
    (∫ x : Clock, (overlap v x)^2) =
    ∑ i, ∑ j, volume.real (rankOne (v i) (gap n) ∩ rankOne (v j) (gap n)) := by
  let E := fun i j => rankOne (v i) (gap n) ∩ rankOne (v j) (gap n)
  let g : Fin n → Fin n → Clock → ℝ := fun i j => (E i j).indicator 1
  have m (i j) : MeasurableSet (E i j) := (measurable9 _ _).inter (measurable9 _ _)
  have f (i j) : Integrable (g i j) volume :=
    (integrable_const (1:ℝ)).indicator (m i j)
  have ex (x : Clock) : (overlap v x)^2 = ∑ i, ∑ j, g i j x := by
    simp only [sq,overlap,sum_mul,mul_sum]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    simp only [g,E,Set.indicator,Set.mem_inter_iff,mem9,Pi.one_apply]
    split_ifs <;> simp_all only [mul_zero,mul_one] <;> tauto
  simp_rw [ex]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => f i j))]
  refine sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => f i j)]
  exact sum_congr rfl (fun j _ => integral_indicator_one (m i j))

theorem lower9 {n : ℕ} (hn : 2 ≤ n) (v : Speeds n) (hv : goodSpeeds v)
    (att : clearance v = gap n) :
    1 + (1:ℝ)/8 ≤ ∫ x : Clock, (overlap v x)^2 := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have h : 1 / (2*(n:ℝ)) ≤ gap n := (halfBound v (by omega) hv.1).trans_eq att
  let a : ℝ := 1 / (2*n)^2
  have le (i j : Fin n) :
      a + (if j = i then 1/(n:ℝ) - a else 0) ≤
      volume.real (rankOne (v i) (gap n) ∩ rankOne (v j) (gap n)) := by
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl,Set.inter_self,add_sub_cancel]
      have sub : rankOne (v i) (1/(2*n)) ⊆ rankOne (v i) (gap n) :=
        fun _ t => mem9.mpr ((mem9.mp t).trans h)
      apply le_trans _ (measureReal_mono sub)
      rw [vol9 _ (hv.1 i) (by positivity) (by rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith)]
      field_simp; exact le_rfl
    rw [ite_eq_right e,add_zero]
    simpa [a] using intersection9 _ (v j) (hv.1 i) (k:=2*n) (by omega) (δ:=gap n)
      (by push_cast; exact h)
  rw [moment9]
  apply le_trans _ (sum_le_sum fun i _ => sum_le_sum fun j _ => le i j)
  simp [sum_add_distrib,a]
  field_simp
  nlinarith


theorem prove_claim_9 : Audit.A7770.claim_9 := by
  refine ⟨1/8,by norm_num,?_⟩
  intro N v h ε pos
  filter_upwards [h.1.eventually (eventually_ge_atTop 2),h.2.2.2] with m size cond
  exact (sub_le_self _ pos.le).trans (lower9 size _ cond.2.1 cond.2.2)



-- Shifting each third coordinate by 0,...,K creates more than 4(5n+1) M₂ points.
theorem count7770 (n H L : ℕ) (B D : ℝ)
    (hn : 1 ≤ n) (hp : 1 ≤ H) (hb : 0 < B)
    (h : (n:ℝ) / B * H ≤ D * L) :
    (5*n+1)*4*H < L * (⌊32*D*B⌋₊ + 1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (H:ℝ) := by exact_mod_cast hp
  have h' : (n:ℝ)*H ≤ D*L*B := by
    rw [div_mul_eq_mul_div] at h
    exact (div_le_iff₀ hb).mp h
  suffices (5*(n:ℝ)+1)*4*H < (L:ℝ) * ((⌊32*D*B⌋₊:ℝ) + 1) by
    exact_mod_cast this
  calc
    _ < 32*n*(H:ℝ) := mul_lt_mul_of_pos_right (by linarith) hp'
    _ ≤ (L:ℝ) * (32*D*B) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)

theorem small_scale7770 (N : ℕ → ℕ) (v : ∀ m, Speeds (N m)) (B : ℕ → ℝ)
    (S : setup3 N v) (T : scale3 N B) (C ε : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ m in atTop, 0 < B m ∧ C * B m ≤ ε * Real.log (N m) ∧ C * B m ≤ (N m:ℝ) := by
  obtain ⟨b,hb,bl⟩ := T.1
  have hlog : Tendsto (fun m => Real.log (N m)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp S.1)
  have hll : Tendsto (fun m => Real.log (Real.log (N m))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have ho := (T.2.trans_isLittleO S.2.1).bound
    (show 0 < min ε 1 / C by positivity)
  filter_upwards [bl, ho, hlog.eventually (eventually_ge_atTop 0),
    hll.eventually (eventually_ge_atTop 1), S.1.eventually (eventually_ge_atTop 1)]
    with m hbm ho' hl hll' hn
  have hB := hb.trans_le hbm
  have h2 := one_le_pow₀ hll' (n := 2)
  have hl' : 0 ≤ Real.log (N m) := hl
  simp only [Real.norm_eq_abs, abs_of_pos hB, abs_of_nonneg (div_nonneg hl' (sq_nonneg _))] at ho'
  have hcb : C * B m ≤ min ε 1 * Real.log (N m) := by
    rw [mul_comm, ← le_div_iff₀ hc]
    refine ho'.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_self hl' h2) (by positivity)) hc.le
  refine ⟨hB, hcb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hl'), hcb.trans ?_⟩
  have hn' : 0 < (N m : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ 1 * Real.log (N m) := mul_le_mul_of_nonneg_right (min_le_right _ _) hl'
    _ ≤ (N m:ℝ) := by linarith [Real.log_le_sub_one_of_pos hn']


noncomputable def zeros7770 {r : ℕ} (w : Speeds r) (R : ℝ) : Finset (Speeds r) :=
  (coeffBox (fun _ => R)).filter fun a => dotZ w a = 0

theorem in_box7770 {r : ℕ} {w : Speeds r} {R : ℝ} {x : Speeds r}
    (h : x ∈ zeros7770 w R) (i : Fin r) : -⌊R⌋ ≤ x i ∧ x i ≤ ⌊R⌋ :=
  mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp h).1 i)

theorem equation7770 {u v w : ℤ} {R : ℝ} {x : Speeds 3}
    (h : x ∈ zeros7770 ![u,v,w] R) : x 0*u + x 1*v + x 2*w = 0 := by
  simpa [dotZ, Fin.sum_univ_succ, add_assoc] using (mem_filter.mp h).2

def bucket7770 (x : Speeds 3 × ℕ) : ℤ × Bool × Bool :=
  (x.1 2 + x.2, decide (0 ≤ x.1 0), decide (0 ≤ x.1 1))

theorem signed_diff7770 (R x y : ℤ) (hx : -R ≤ x ∧ x ≤ R) (hy : -R ≤ y ∧ y ≤ R)
    (same : decide (0 ≤ x) = decide (0 ≤ y)) : -R ≤ x-y ∧ x-y ≤ R := by
  simp only [decide_eq_decide] at same
  omega

-- A bucket7770 with more than M₂ entries cannot have constant third coordinate.
theorem varied7770 (u v w : ℤ) (R : ℝ) (F : Finset (Speeds 3 × ℕ))
    (h : ∀ x ∈ F, x.1 ∈ zeros7770 ![u,v,w] R)
    (same : ∀ x ∈ F, ∀ y ∈ F, bucket7770 x = bucket7770 y)
    (size : (zeros7770 ![u,v] R).card < F.card) :
    ∃ x ∈ F, ∃ y ∈ F, x.1 2 < y.1 2 := by
  obtain ⟨a,ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt size)
  by_contra! no
  have const (x : Speeds 3 × ℕ) (hx : x ∈ F) : x.1 2 = a.1 2 :=
    le_antisymm (no a ha x hx) (no x hx a ha)
  let g := fun x : Speeds 3 × ℕ => ![x.1 0 - a.1 0, x.1 1 - a.1 1]
  apply size.not_ge
  refine card_le_card_of_injOn g ?_ ?_
  · intro x hx
    have signs := congrArg Prod.snd (same x hx a ha)
    have s0 := congrArg Prod.fst signs
    have s1 := congrArg Prod.snd signs
    apply mem_filter.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      apply mem_Icc.mpr
      fin_cases i
      · exact signed_diff7770 _ _ _ (in_box7770 (h x hx) 0) (in_box7770 (h a ha) 0) s0
      · exact signed_diff7770 _ _ _ (in_box7770 (h x hx) 1) (in_box7770 (h a ha) 1) s1
    · simp [dotZ, Fin.sum_univ_succ, g]
      have e := equation7770 (h x hx)
      rw [const x hx] at e
      linear_combination e - equation7770 (h a ha)
  · intro x hx y hy he
    have e0 : x.1 0 = y.1 0 := sub_left_inj.mp (congrFun he 0)
    have e1 : x.1 1 = y.1 1 := sub_left_inj.mp (congrFun he 1)
    have e2 := (const x hx).trans (const y hy).symm
    have eq : x.1 2 + x.2 = y.1 2 + y.2 := congrArg Prod.fst (same x hx y hy)
    apply Prod.ext
    · funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
    · omega


theorem close_pair7770 (u v w : ℤ) (n K : ℕ) (R : ℝ)
    (hk : K ≤ n) (hr : R ≤ 2 * n)
    (size : (5*n+1)*4*(zeros7770 ![u,v] R).card < (zeros7770 ![u,v,w] R).card * (K+1)) :
    ∃ x ∈ zeros7770 ![u,v,w] R, ∃ y ∈ zeros7770 ![u,v,w] R,
      0 < y 2 - x 2 ∧ y 2 - x 2 ≤ (K:ℤ) := by
  let S := zeros7770 ![u,v,w] R ×ˢ range (K+1)
  let T := Icc (-2*(n:ℤ)) (3*n) ×ˢ (univ : Finset (Bool × Bool))
  have hr' : ⌊R⌋ ≤ 2 * (n:ℤ) := by exact_mod_cast (Int.floor_le R).trans hr
  have maps : ∀ x ∈ S, bucket7770 x ∈ T := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    have a := in_box7770 h1 2
    have b := mem_range.mp h2
    refine mem_product.mpr ⟨mem_Icc.mpr ?_,mem_univ _⟩
    change -2*(n:ℤ) ≤ x.1 2 + x.2 ∧ x.1 2 + x.2 ≤ 3*n
    omega
  have hT : T.card = (5*n+1)*4 := by
    have hz : (Icc (-2*(n:ℤ)) (3*n)).card = 5*n+1 := by rw [Int.card_Icc]; omega
    unfold T
    rw [card_product, hz]
    simp
  have big : T.card * (zeros7770 ![u,v] R).card < S.card := by
    unfold S
    rw [hT, card_product, card_range]
    exact size
  obtain ⟨c,_,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps big
  let F := S.filter (fun x => bucket7770 x = c)
  have hF (x) (hx : x ∈ F) : x.1 ∈ zeros7770 ![u,v,w] R ∧ x.2 ≤ K :=
    (mem_product.mp (mem_filter.mp hx).1).imp_right fun h2 => Nat.le_of_lt_succ (mem_range.mp h2)
  have same (x) (hx : x ∈ F) (y) (hy : y ∈ F) : bucket7770 x = bucket7770 y :=
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  obtain ⟨x,hx,y,hy,hlt⟩ := varied7770 u v w R F (fun x hx => (hF x hx).1) same hc
  refine ⟨x.1,(hF x hx).1,y.1,(hF y hy).1,sub_pos.mpr hlt,?_⟩
  have eq : x.1 2 + x.2 = y.1 2 + y.2 := congrArg Prod.fst (same x hx y hy)
  have := (hF x hx).2
  omega

theorem diff_bound7770 {u v w : ℤ} {R : ℝ} {x y : Speeds 3}
    (hx : x ∈ zeros7770 ![u,v,w] R) (hy : y ∈ zeros7770 ![u,v,w] R) (i : Fin 3) :
    |((x i - y i : ℤ):ℝ)| ≤ 2 * R := by
  have a : |x i - y i| ≤ 2 * ⌊R⌋ := by
    have := in_box7770 hx i
    have := in_box7770 hy i
    rw [abs_le]
    omega
  exact le_trans (by exact_mod_cast a : |((x i - y i : ℤ):ℝ)| ≤ 2 * (⌊R⌋:ℝ))
    (mul_le_mul_of_nonneg_left (Int.floor_le R) (by norm_num))



-- [REPAIR] SAFE_GENERALIZATION L437-467: arbitrary indices i,j and any scale 1 ≪ B ≪ A, without prior selection or abundance of k. Only (3.12) at the individual k is needed. This includes the choices in the paper.
-- [REPAIR] Proof estimate only. At TeX L506 use the box bound |n_k| ≤ 1/δ_n ≤ 2n in place of the printed O(A). The proposition is unchanged.
theorem prove_claim_10 : Audit.A7770.claim_10 := by
  intro N v B i j D S T hd
  have hc : 0 < 32*D := by positivity
  refine ⟨32*D, hc, ?_⟩
  intro ε he
  filter_upwards [small_scale7770 N v B S T _ ε hc he,
    S.1.eventually (eventually_ge_atTop 1)] with m h hn
  intro k hk
  obtain ⟨hb,small,cap⟩ := h
  have npos : 0 < (N m:ℝ) := by exact_mod_cast hn
  have hlo := prove_claim_1 (N m) hn
  have pos : 0 < gap (N m) := lt_of_lt_of_le (by positivity) hlo
  let R := 1 / gap (N m)
  have hr : R ≤ 2 * N m := by
    exact (div_le_iff₀ pos).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hlo)
  let K := ⌊32*D*B m⌋₊
  have hK : (K:ℝ) ≤ 32*D*B m := Nat.floor_le (by positivity)
  have hKn : K ≤ N m := by exact_mod_cast hK.trans cap
  have hp := multAtLeastOne ![v m (i m),v m (j m)] (fun _ => R)
    (fun _ => one_div_pos.mpr pos)
  have hsize := count7770 (N m) _ _ (B m) D hn hp hb hk.1
  obtain ⟨x,hx,y,hy,lt,le⟩ := close_pair7770
    (v m (i m)) (v m (j m)) (v m k) (N m) K R hKn hr hsize
  have bound : ((y 2 - x 2 : ℤ):ℝ) ≤ 32*D*B m :=
    le_trans (by exact_mod_cast le : ((y 2 - x 2 : ℤ):ℝ) ≤ (K:ℝ)) hK
  refine ⟨y 2 - x 2, x 0 - y 0, x 1 - y 1, lt, bound, bound.trans small, ?_, ?_, ?_⟩
  · linear_combination equation7770 hy - equation7770 hx
  · simpa [R, div_eq_mul_inv] using diff_bound7770 hx hy 0
  · simpa [R, div_eq_mul_inv] using diff_bound7770 hx hy 1

end Sub.S10357
