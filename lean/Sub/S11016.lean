import Mathlib
import Audit.A3307

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11016

open Audit.A3307 Filter Topology Finset
open scoped Classical BigOperators ENNReal
noncomputable def jeR {Y : Type} (F : W Y) (h : CF Y) (i : ℕ) := Real.sqrt (energy F h i)
theorem jeuGap {Y : Type} (A D : Finset Y) (b : Y → ℝ) (C : ℝ)
    (hb : ∀ x, 0 ≤ b x) (hC : ∀ x, b x ≤ C) :
    |(∑ x ∈ D, b x) - ∑ x ∈ A, b x| ≤
      (((A \ D) ∪ (D \ A)).card : ℝ) * C := by
  let S := (A \ D) ∪ (D \ A)
  have bound : ∀ R : Finset Y, R ⊆ S → (∑ x ∈ R, b x) ≤ (S.card : ℝ) * C := by
    intro R h
    refine (sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hb x)).trans ?_
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul S b C (fun x _ => hC x)
  rw [← sum_inter_add_sum_sdiff D A b, ← sum_inter_add_sum_sdiff A D b,
      Finset.inter_comm D A, add_sub_add_left_eq_sub, abs_sub_le_iff]
  exact ⟨(sub_le_self _ (sum_nonneg fun x _ => hb x)).trans (bound _ subset_union_right),
    (sub_le_self _ (sum_nonneg fun x _ => hb x)).trans (bound _ subset_union_left)⟩

theorem jeuFixed {Y : Type} [Group Y] (F : W Y) (hf : folG F)
    (a : CF Y) (C : ℝ) (hC : ∀ x, ‖a x‖ ^ 2 ≤ C)
    (η : ℝ) (hη : 0 < η) (g : Y) :
    ∀ᶠ i in atTop, |energy F (gShift a g) i - energy F a i| ≤ η := by
  have ht : Tendsto (fun i => gapSet (F i) ((F i).image (· * g)) * C) atTop (𝓝 0) := by
    have hs : Tendsto (fun i => gapSet (F i) ((F i).image (· * g))) atTop (𝓝 0) :=
      (hf.2 g).1
    simpa only [zero_mul] using hs.mul_const C
  filter_upwards [ht.eventually_le_const hη] with i hi
  apply le_trans _ hi
  unfold energy avgR gShift gapSet
  rw [← sub_div, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := jeuGap (F i) ((F i).image (· * g)) (fun x => ‖a x‖ ^ 2)
    C (fun _ => sq_nonneg _) hC
  rw [sum_image (mul_left_injective g).injOn] at h
  exact h

theorem jeuAvg {Y : Type} (F : W Y) (i : ℕ) (hi : (F i).Nonempty)
    (a b : CF Y) (η : ℝ) (h : ∀ x, |‖a x‖ ^ 2 - ‖b x‖ ^ 2| ≤ η) :
    |energy F a i - energy F b i| ≤ η := by
  unfold energy avgR
  rw [← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
  have hpos : (0 : ℝ) < (F i).card := by exact_mod_cast Finset.card_pos.mpr hi
  apply (div_le_iff₀ hpos).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm]
  simpa only [nsmul_eq_mul] using
    sum_le_card_nsmul (F i) (fun x => |‖a x‖ ^ 2 - ‖b x‖ ^ 2|) η (fun x _ => h x)

theorem jeuSqrt {x y ε : ℝ} (he : 0 < ε) (h : |x - y| ≤ ε ^ 2) :
    |Real.sqrt x - Real.sqrt y| ≤ ε := by
  have aux : ∀ u v : ℝ, u - v ≤ ε ^ 2 → Real.sqrt u - Real.sqrt v ≤ ε := by
    intro u v huv
    apply sub_le_iff_le_add.mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hv : v ≤ Real.sqrt v ^ 2 := by
      by_cases hv : 0 ≤ v
      · exact (Real.sq_sqrt hv).ge
      · exact le_trans (le_of_not_ge hv) (sq_nonneg _)
    nlinarith only [huv, hv, mul_nonneg he.le (Real.sqrt_nonneg v)]
  rw [abs_sub_le_iff] at h ⊢
  exact ⟨aux x y h.1, aux y x h.2⟩

theorem jeuSq (z t : ℂ) (B D : ℝ) (hz : ‖z‖ ≤ B) (ht : ‖t‖ ≤ B)
    (h : ‖z - t‖ ≤ D) :
    |‖z‖ ^ 2 - ‖t‖ ^ 2| ≤ (B + B) * D := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (add_le_add hz ht) ((abs_norm_sub_norm_le z t).trans h)
    (abs_nonneg _) (add_nonneg ((norm_nonneg _).trans hz) ((norm_nonneg _).trans ht))

theorem jeuNet {Y : Type} [Group Y] (a : CF Y) (ha : matrixCF a)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, (∀ x, ‖a x‖ ^ 2 ≤ C) ∧ ∃ S : Set Y, S.Finite ∧
      ∀ g : Y, ∃ r ∈ S, ∀ x, |‖a (x * g)‖ ^ 2 - ‖a (x * r)‖ ^ 2| ≤ η := by
  obtain ⟨n, v, w, M, _, hmul, hform⟩ := ha
  let orb : Y → Vec n := fun g => M g w
  let B := ‖w‖ * ‖v‖
  have hB : ∀ x, ‖a x‖ ≤ B := by
    intro x
    rw [hform]
    exact (norm_inner_le_norm (M x w) v).trans (by simp [B])
  let L := (B + B) * ‖v‖
  have hL : 0 ≤ L := by unfold L B; positivity
  let δ := η / (L + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have htb : TotallyBounded (Set.range orb) := by
    apply (isCompact_closedBall (0 : Vec n) ‖w‖).totallyBounded.subset
    rintro _ ⟨g, rfl⟩
    simp [Metric.mem_closedBall, orb]
  obtain ⟨U, hU, hfin, cover⟩ := Metric.finite_approx_of_totallyBounded htb δ hd
  let rep := Function.invFun orb
  refine ⟨B ^ 2, fun x => pow_le_pow_left₀ (norm_nonneg _) (hB x) 2,
    rep '' U, hfin.image rep, ?_⟩
  intro g
  obtain ⟨y, hy, hnear⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_range_self g))
  refine ⟨rep y, ⟨y, hy, rfl⟩, ?_⟩
  have hyrep : orb (rep y) = y := Function.invFun_eq (hU hy)
  have hdist : ‖orb g - orb (rep y)‖ ≤ δ := by
    rw [hyrep, ← dist_eq_norm_sub]
    exact (Metric.mem_ball.mp hnear).le
  intro x
  have hdiff : ‖a (x * g) - a (x * rep y)‖ ≤ δ * ‖v‖ := by
    rw [hform, hform, hmul, hmul, ← inner_sub_left, ← map_sub]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
  refine (jeuSq _ _ B _ (hB _) (hB _) hdiff).trans ?_
  calc
    _ = δ * L := by unfold L; ring
    _ ≤ δ * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    _ = η := div_mul_cancel₀ η (by positivity : L + 1 ≠ 0)

theorem jeUniform {Y : Type} [Group Y] (F : W Y) (hf : folG F)
    (a : CF Y) (ha : matrixCF a) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ g : Y, |jeR F (gShift a g) i - jeR F a i| ≤ ε := by
  let η := ε ^ 2 / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C, hC, S, hS, hnet⟩ := jeuNet a ha η hη
  have hall : ∀ᶠ i in atTop, ∀ r ∈ S,
      |energy F (gShift a r) i - energy F a i| ≤ η :=
    hS.eventually_all.mpr (fun r _ => jeuFixed F hf a C hC η hη r)
  filter_upwards [hall] with i hi g
  obtain ⟨r, hr, hx⟩ := hnet g
  apply jeuSqrt he
  refine (abs_sub_le _ (energy F (gShift a r) i) _).trans ?_
  have h1 := jeuAvg F i (hf.1 i) (gShift a g) (gShift a r) η hx
  exact (add_le_add h1 (hi r hr)).trans (by unfold η; linarith)

theorem jeaShift {Y : Type} [Group Y] (F : W Y) (u : CF Y) (M : ℝ)
    (hM : ∀ x, ‖u x‖ ≤ M) (x : Y) (j : ℕ) :
    avgR F (fun g => ‖u (x*g)‖^2) j ≤
      energy F u j + gapSet (F j) ((F j).image (x * ·)) * M^2 := by
  let D := (F j).image (x * ·)
  let f (g : Y) := ‖u g‖^2
  let E := (F j \ D) ∪ (D \ F j)
  have hsub : D ⊆ F j ∪ (D \ F j) := by
    intro y hy
    by_cases h : y ∈ F j
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hy,h⟩))
  have hs : ∑ g ∈ F j, f (x * g) ≤ ∑ g ∈ F j, f g + (E.card:ℝ)*M^2 := calc
    _ = ∑ g ∈ D, f g := (sum_image (fun _ _ _ _ e => mul_left_cancel e)).symm
    _ ≤ ∑ g ∈ F j ∪ (D \ F j), f g := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => sq_nonneg _)
    _ = ∑ g ∈ F j, f g + ∑ g ∈ D \ F j, f g := sum_union disjoint_sdiff_self_right
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ ∑ _ ∈ D \ F j, M^2 :=
          sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hM y) _
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card subset_union_right))
            (sq_nonneg _)
  unfold energy avgR gapSet
  rw [div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right hs (by positivity)

theorem jeaCS {Y : Type} (F : W Y) (u : Y → ℝ) (j : ℕ) (hj : (F j).Nonempty) :
    (avgR F u j)^2 ≤ avgR F (fun g => (u g)^2) j := by
  have hp : 0 < ((F j).card:ℝ) := by exact_mod_cast hj.card_pos
  have cs := sum_mul_sq_le_sq_mul_sq (F j) (fun _ => (1 : ℝ)) u
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  unfold avgR
  rw [div_pow, div_le_iff₀ (by positivity), sq ((F j).card:ℝ), ← mul_assoc,
    div_mul_cancel₀ _ hp.ne', mul_comm _ ((F j).card:ℝ)]
  exact cs

theorem jeAvg {Y : Type} [Group Y] (F : W Y) (hf : folG F)
    (u : CF Y) (hu : bd u) (ε : ℝ) (he : 0 < ε) (hs : sn F u < ENNReal.ofReal ε)
    (i : ℕ) : ∀ᶠ j in atTop, avgR F (fun g => jeR F (gShift u g) i) j ≤ ε := by
  obtain ⟨M, hM⟩ := hu
  obtain ⟨d,hd,hde⟩ := exists_between hs
  have hdt : d ≠ ⊤ := (hde.trans ENNReal.ofReal_lt_top).ne
  have hde' : d.toReal < ε := by
    rw [← ENNReal.ofReal_toReal hdt] at hde
    exact (ENNReal.ofReal_lt_ofReal_iff he).mp hde
  have hgap : 0 < ε^2 - d.toReal^2 := by
    exact sub_pos.mpr (pow_lt_pow_left₀ hde' ENNReal.toReal_nonneg (by decide))
  have hu' : ∀ᶠ j in atTop, energy F u j ≤ d.toReal^2 := by
    filter_upwards [eventually_lt_of_limsup_lt hd] with j hj
    have hr : Real.sqrt (energy F u j) ≤ d.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hdt).mp hj.le
    exact (Real.sqrt_le_iff.mp hr).2
  have hg (x : Y) : ∀ᶠ j in atTop, avgR F (fun g => ‖u (x*g)‖^2) j ≤ ε^2 := by
    have ht : Tendsto (fun j => gapSet (F j) ((F j).image (x * ·)) * M^2)
        atTop (𝓝 0) := by
      have hm : Tendsto (fun j => gapSet (F j) ((F j).image (x * ·))) atTop (𝓝 0) :=
        (hf.2 x).2
      simpa using hm.mul_const (M^2)
    filter_upwards [hu', ht.eventually (gt_mem_nhds hgap)] with j hj hj'
    exact (jeaShift F u M hM x j).trans (by linarith only [hj,hj'])
  filter_upwards [(eventually_all_finset (F i)).mpr fun x _ => hg x] with j hj
  have hpi : 0 < ((F i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
  have hav : avgR F (fun g => energy F (gShift u g) i) j ≤ ε^2 := calc
    _ = avgR F (fun x => avgR F (fun g => ‖u (x*g)‖^2) j) i := by
      unfold energy avgR gShift
      simp only [← Finset.sum_div]
      rw [sum_comm, div_right_comm]
    _ ≤ _ := by
      rw [avgR, div_le_iff₀ hpi, mul_comm]
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hj
  have cs := jeaCS F (fun g => jeR F (gShift u g) i) j (hf.1 j)
  have hsqr (g : Y) : jeR F (gShift u g) i ^ 2 = energy F (gShift u g) i :=
    Real.sq_sqrt (by unfold energy avgR; positivity)
  simp_rw [hsqr] at cs
  exact le_of_sq_le_sq (cs.trans hav) he.le

open MeasureTheory

theorem jemExtend {Y : Type} [Group Y] (h : CF Y) (hb : bd h) :
    ∃ G : U Y → CF Y, (∀ p, gUShift h p (G p)) ∧
      (∀ x, Continuous (fun p => G p x)) ∧ ∀ y, G (pure y) = gShift h y := by
  obtain ⟨M,hM⟩ := hb
  let K := Metric.closedBall (0:ℂ) M
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (x y : Y) : K := ⟨h (x*y), by simpa [K, Metric.mem_closedBall] using hM (x*y)⟩
  let G (p : U Y) (x : Y) := (Ultrafilter.extend (f x) p).val
  have hc (x : Y) : Continuous (fun p => G p x) :=
    continuous_subtype_val.comp (continuous_ultrafilter_extend (f x))
  have hp (y : Y) : G (pure y) = gShift h y := by
    funext x
    exact congrArg Subtype.val (congrFun (ultrafilter_extend_extends (f x)) y)
  refine ⟨G, ?_, hc, hp⟩
  intro p x
  have hq := ((hc x).tendsto p).comp (Ultrafilter.tendsto_pure_self p)
  simp only [Function.comp_def, hp, gShift] at hq
  exact hq

theorem jemAe {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (e : ℕ → X → ℝ) (hc : ∀ i, Continuous (e i))
    (hn : ∀ i x, 0 ≤ e i x) (hb : ∀ i, (∫ x, e i x ∂μ) ≤ (1/2:ℝ)^i) :
    ∀ᵐ x ∂μ, Tendsto (fun i => e i x) atTop (𝓝 0) := by
  have hm (i : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (e i x)) μ :=
    (hc i).measurable.ennreal_ofReal.aemeasurable
  have hs : ∫⁻ x, ∑' i, ENNReal.ofReal (e i x) ∂μ ≠ ∞ := by
    rw [lintegral_tsum hm]
    suffices (∑' i, ∫⁻ x, ENNReal.ofReal (e i x) ∂μ) ≤
        (∑' i : ℕ, ENNReal.ofReal ((1/2:ℝ)^i)) by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two] at this
      exact ne_of_lt (this.trans_lt ENNReal.ofReal_lt_top)
    apply tsum_le_tsum
    intro i
    have hi : Integrable (e i) μ :=
      (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hn i))]
    exact ENNReal.ofReal_le_ofReal (hb i)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hs] with x hx
  simpa only [ENNReal.toReal_ofReal (hn _ x)] using
    (ENNReal.summable_toReal hx.ne).tendsto_atTop_zero

theorem jeMeasure {Y : Type} [Group Y] (D : W Y)
    (h : CF Y) (hb : bd h) (c : ℝ) (ht : Tendsto (jeR D h) atTop (𝓝 c))
    (he : ∀ i : ℕ, ∀ᶠ j in atTop,
      avgR D (fun g => |jeR D (gShift h g) i - c|) j ≤ (1/2:ℝ)^i) :
    measured D {p | ∃ g, gUShift h p g ∧ sn D g = sn D h} true := by
  let : MeasurableSpace (U Y) := borel (U Y)
  have : BorelSpace (U Y) := ⟨rfl⟩
  obtain ⟨G, hg, hc, hp⟩ := jemExtend h hb
  have hR (i : ℕ) : Continuous (fun p => jeR D (G p) i) := by
    unfold jeR energy avgR
    exact (Continuous.div_const (continuous_finsetSum _ (fun x _ => (hc x).norm.pow 2)) _).sqrt
  have hs : {p | ∃ g, gUShift h p g ∧ sn D g = sn D h} =
      {p | sn D (G p) = sn D h} := by
    ext p
    constructor
    · rintro ⟨g,hu,heq⟩
      have hgp : G p = g := funext fun x => tendsto_nhds_unique (hg p x) (hu x)
      exact (congrArg (sn D) hgp).trans heq
    · intro heq
      exact ⟨G p, hg p, heq⟩
  rw [hs]
  refine ⟨fun _ => ?_, ?_⟩
  · have hm : Measurable (fun p => sn D (G p)) :=
      Measurable.limsup (fun i => (hR i).measurable.ennreal_ofReal)
    exact measurableSet_eq_fun hm measurable_const
  intro μ
  change Measure (U Y) at μ
  rintro hμ _ ⟨q, hq, hm⟩
  change IsProbabilityMeasure μ at hμ
  have hq' : q.toFilter ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hq
  let e (i : ℕ) (p : U Y) := |jeR D (G p) i - c|
  have hec (i : ℕ) : Continuous (e i) := ((hR i).sub continuous_const).abs
  have hi (i : ℕ) : (∫ p, e i p ∂μ) ≤ (1/2:ℝ)^i := by
    apply le_of_tendsto (hm (e i) (hec i))
    simpa only [e, hp] using (he i).filter_mono hq'
  have ha : {p | sn D (G p) = sn D h} =ᵐ[μ] Set.univ := by
    filter_upwards [jemAe μ e hec (fun i p => abs_nonneg _) hi] with p hlim
    have ht' : Tendsto (jeR D (G p)) atTop (𝓝 c) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simpa only [Real.dist_eq] using hlim
    exact ⟨fun _ => trivial, fun _ =>
      (ENNReal.tendsto_ofReal ht').limsup_eq.trans (ENNReal.tendsto_ofReal ht).limsup_eq.symm⟩
  exact (measure_congr ha).trans measure_univ

theorem jeAdd {Y : Type} (F : W Y) (n : ℕ) (f g : CF Y) :
    jeR F (f+g) n ≤ jeR F f n + jeR F g n := by
  have h0 (v : CF Y) : 0 ≤ ∑ i ∈ F n, ‖v i‖^2 := sum_nonneg fun i _ => sq_nonneg _
  unfold jeR energy avgR
  rw [Real.sqrt_div (h0 _), Real.sqrt_div (h0 _), Real.sqrt_div (h0 _), ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have hs := Finset.sum_le_sum (s:=F n) (fun i _ =>
    show ‖(f+g) i‖^2 ≤ ‖f i‖^2 + ‖g i‖^2 + 2*(‖f i‖*‖g i‖) from by
      rw [Pi.add_apply]
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i) (g i)) 2
      nlinarith)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (F n) (fun i => ‖f i‖) (fun i => ‖g i‖)
  nlinarith [Real.sq_sqrt (h0 f),Real.sq_sqrt (h0 g)]

theorem jeTriangle {Y : Type} (F : W Y) (i : ℕ) (f g : CF Y) :
    |jeR F f i - jeR F g i| ≤ jeR F (f-g) i := by
  have h := jeAdd F i (f-g) g
  rw [sub_add_cancel] at h
  have h' := jeAdd F i (g-f) f
  rw [sub_add_cancel] at h'
  have he : jeR F (g-f) i = jeR F (f-g) i := by
    simp only [jeR,energy,avgR,Pi.sub_apply,norm_sub_rev (g _) (f _)]
  rw [he] at h'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem jeMBd {Y : Type} [Group Y] (a : CF Y) (ha : matrixCF a) : bd a := by
  obtain ⟨n,v,w,M,_,_,h⟩ := ha
  refine ⟨‖w‖ * ‖v‖,fun g => ?_⟩
  rw [h g]
  simpa using norm_inner_le_norm (𝕜:=ℂ) (M g w) v

theorem jeCompact {Y : Type} [Group Y] (F : W Y) (hf : folG F) (h : CF Y) (hb : bd h) :
    ∃ c : ℝ, ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto (jeR F h ∘ r) atTop (𝓝 c) := by
  obtain ⟨M,hM⟩ := hb
  have h0 := (norm_nonneg (h 1)).trans (hM 1)
  have he (i : ℕ) : jeR F h i ∈ Set.Icc 0 M := by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨h0,?_⟩⟩
    have hpos : 0 < ((F i).card : ℝ) := by exact_mod_cast (hf.1 i).card_pos
    unfold energy avgR
    rw [div_le_iff₀ hpos, mul_comm]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (F i) (fun x => ‖h x‖^2) (M^2)
      (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)
  obtain ⟨c,_,hr⟩ := isCompact_Icc.tendsto_subseq he
  exact ⟨c,hr⟩

theorem jeApprox {Y : Type} [Group Y] (F : W Y) (hf : folG F)
    (h : CF Y) (hb : bd h) (hg : gBes F h) (c : ℝ)
    (r : ℕ → ℕ) (hr : StrictMono r) (ht : Tendsto (jeR F h ∘ r) atTop (𝓝 c))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ j in atTop,
      avgR F (fun g => |jeR F (gShift h g) (r k) - c|) j ≤ ε := by
  have he' : 0 < ε/4 := by positivity
  obtain ⟨a,ha,hs⟩ := hg (ε/4) he'
  have hu : bd (h-a) := by
    obtain ⟨M,hM⟩ := hb
    obtain ⟨L,hL⟩ := jeMBd a ha
    exact ⟨M+L, fun x => (norm_sub_le (h x) (a x)).trans (add_le_add (hM x) (hL x))⟩
  have hh : ∀ᶠ i in atTop, jeR F (h-a) i < ε/4 := by
    filter_upwards [eventually_lt_of_limsup_lt hs] with i hi
    exact (ENNReal.ofReal_lt_ofReal_iff he').mp hi
  filter_upwards [hr.tendsto_atTop.eventually (jeUniform F hf a ha _ he'),
    hr.tendsto_atTop.eventually hh, Metric.tendsto_nhds.mp ht _ he'] with k hk hk' hk''
  rw [Real.dist_eq, Function.comp_apply] at hk''
  have hp (g : Y) : |jeR F (gShift h g) (r k) - c| ≤
      jeR F (gShift (h-a) g) (r k) + 3*(ε/4) := by
    have h1 := abs_le.mp (jeTriangle F (r k) (gShift h g) (gShift a g))
    have h2 := abs_le.mp ((jeTriangle F (r k) h a).trans hk'.le)
    have h3 := abs_le.mp (hk g)
    have h4 := abs_le.mp hk''.le
    change _ ≤ jeR F (gShift h g - gShift a g) (r k) + _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  filter_upwards [jeAvg F hf (h-a) hu _ he' hs (r k)] with j hj
  have hj' : ((F j).card : ℝ) ≠ 0 := by exact_mod_cast (hf.1 j).card_pos.ne'
  unfold avgR at *
  apply le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (s:=F j) (fun g _ => hp g)) (by positivity))
  rw [sum_add_distrib,add_div,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hj']
  linarith only [hj]

theorem jePick (P : ℕ → ℕ → Prop) (h : ∀ i, ∀ᶠ k in atTop, P i k) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, P i (t i) := by
  choose s hs using fun i => eventually_atTop.1 (h i)
  let t := Nat.rec (motive := fun _ => ℕ) (s 0) (fun i a => max (s (i+1)) (a+1))
  refine ⟨t, strictMono_nat_of_lt_succ (fun i => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), ?_⟩
  rintro (_|i)
  · exact hs 0 _ le_rfl
  · exact hs _ _ (le_max_left _ _)

theorem prove_claim_49 : claim_49 := by
  intro Y hG _ F hf h hb hg
  obtain ⟨c,r,hr,ht⟩ := jeCompact F hf h hb
  obtain ⟨t,ht',hseq⟩ := jePick _ (fun i => jeApprox F hf h hb hg c r hr ht
    ((1/2:ℝ)^i) (by positivity))
  have hrt := (hr.comp ht').tendsto_atTop
  refine ⟨F ∘ (r ∘ t), ⟨_,hr.comp ht',rfl⟩, jeMeasure _ h hb c (ht.comp ht'.tendsto_atTop) ?_⟩
  intro i
  exact hrt.eventually (hseq i)

end Sub.S11016
