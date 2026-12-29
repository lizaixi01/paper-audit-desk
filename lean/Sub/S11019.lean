import Mathlib
import Audit.A3307

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11019

open Audit.A3307 Filter Topology Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable def jeR {Y : Type} (F : W Y) (h : CF Y) (i : ℕ) := Real.sqrt (energy F h i)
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

theorem jePick (P : ℕ → ℕ → Prop) (h : ∀ i, ∀ᶠ k in atTop, P i k) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, P i (t i) := by
  choose s hs using fun i => eventually_atTop.1 (h i)
  let t := Nat.rec (motive := fun _ => ℕ) (s 0) (fun i a => max (s (i+1)) (a+1))
  refine ⟨t, strictMono_nat_of_lt_succ (fun i => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), ?_⟩
  rintro (_|i)
  · exact hs 0 _ le_rfl
  · exact hs _ _ (le_max_left _ _)

theorem jfaShift (F : W N) (u : CF N) (K : ℝ) (hK : 0 < K) (x : N) (j : ℕ) :
    avgR F (fun g => min (‖u (x+g)‖^2) K) j ≤
      energy F u j + gapSet (F j) ((F j).image (· + x)) * K := by
  let D := (F j).image (· + x)
  let f (g : N) := min (‖u g‖^2) K
  let E := (F j \ D) ∪ (D \ F j)
  have hsub : D ⊆ F j ∪ (D \ F j) := by
    intro y hy
    by_cases h : y ∈ F j
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hy,h⟩))
  have hs : ∑ g ∈ F j, f (x+g) ≤ ∑ g ∈ F j, ‖u g‖^2 + (E.card:ℝ)*K := calc
    _ = ∑ g ∈ D, f g := by
      unfold D
      rw [sum_image (fun _ _ _ _ e => add_right_cancel e)]
      exact sum_congr rfl fun g _ => congrArg f (add_comm x g)
    _ ≤ ∑ g ∈ F j ∪ (D \ F j), f g := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => le_min (sq_nonneg _) hK.le)
    _ = ∑ g ∈ F j, f g + ∑ g ∈ D \ F j, f g := sum_union disjoint_sdiff_self_right
    _ ≤ _ := by
      refine add_le_add (sum_le_sum fun _ _ => min_le_left _ _) ?_
      calc
        _ ≤ ∑ _ ∈ D \ F j, K := sum_le_sum fun _ _ => min_le_right _ _
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card subset_union_right)) hK.le
  unfold energy avgR gapSet
  have hdec : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat :=
    Subsingleton.elim _ _
  rw [hdec]
  rw [div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right hs (by positivity)

theorem jfClip (F : W N) (hf : fol F) (u : CF N) (ε : ℝ) (he : 0 < ε)
    (hs : sn F u < ENNReal.ofReal ε) (x : N) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ j in atTop, avgR F (fun m => min (‖u (x+m)‖^2) K) j ≤ ε^2 := by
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
  have ht : Tendsto (fun j => gapSet (F j) ((F j).image (· + x)) * K)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun j => gapSet (F j) ((F j).image (· + x))) atTop (𝓝 0) := by
      have hdec : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat :=
        Subsingleton.elim _ _
      have hm := hf.2 x
      unfold stableShifts at hm
      rw [hdec] at hm
      exact hm
    simpa using hm.mul_const K
  filter_upwards [hu', ht.eventually (gt_mem_nhds hgap)] with j hj hj'
  exact (jfaShift F u K hK x j).trans (by linarith only [hj,hj'])

theorem jfaCS {Y : Type} (F : W Y) (u : Y → ℝ) (j : ℕ) (hj : (F j).Nonempty) :
    (avgR F u j)^2 ≤ avgR F (fun g => (u g)^2) j := by
  have hp : 0 < ((F j).card:ℝ) := by exact_mod_cast hj.card_pos
  have cs := sum_mul_sq_le_sq_mul_sq (F j) (fun _ => (1 : ℝ)) u
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  unfold avgR
  rw [div_pow, div_le_iff₀ (by positivity), sq ((F j).card:ℝ), ← mul_assoc,
    div_mul_cancel₀ _ hp.ne', mul_comm _ ((F j).card:ℝ)]
  exact cs

theorem jfaClipSq (F : W N) (hf : fol F) (u : CF N) (i : ℕ) (K : ℝ) (hK : 0 < K) :
    (min (jeR F u i) K)^2 ≤ avgR F (fun x => min (‖u x‖^2) ((F i).card*K^2)) i := by
  let B := (F i).card*K^2
  have hp : 0 < ((F i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
  have hb : 0 ≤ B := by unfold B; positivity
  have hn : 0 ≤ min (jeR F u i) K := le_min (Real.sqrt_nonneg _) hK.le
  by_cases h : ∃ x ∈ F i, B ≤ ‖u x‖^2
  · obtain ⟨x, hx, hu⟩ := h
    refine (pow_le_pow_left₀ hn (min_le_right _ _) 2).trans ?_
    rw [avgR, le_div_iff₀ hp, mul_comm]
    calc
      _ = min (‖u x‖^2) B := (min_eq_right hu).symm
      _ ≤ _ := single_le_sum (f := fun y => min (‖u y‖^2) B)
        (fun _ _ => le_min (sq_nonneg _) hb) hx
  · push Not at h
    refine (pow_le_pow_left₀ hn (min_le_left _ _) 2).trans ?_
    unfold jeR
    rw [Real.sq_sqrt (by unfold energy avgR; positivity)]
    unfold energy avgR
    apply div_le_div_of_nonneg_right _ hp.le
    exact sum_le_sum fun x hx => (min_eq_left (h x hx).le).symm.le

theorem jfAvg (F : W N) (hf : fol F) (u : CF N) (ε : ℝ) (he : 0 < ε)
    (hs : sn F u < ENNReal.ofReal ε) (i : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ j in atTop, avgR F (fun m => min (jeR F (shift u m) i) K) j ≤ ε := by
  have hpi : 0 < ((F i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
  let B := (F i).card*K^2
  have hb : 0 < B := by unfold B; positivity
  filter_upwards [(eventually_all_finset (F i)).mpr fun x _ =>
    jfClip F hf u ε he hs x B hb] with j hj
  apply le_of_sq_le_sq _ he.le
  refine (jfaCS F _ j (hf.1 j)).trans ?_
  calc
    _ ≤ avgR F (fun m => avgR F (fun x => min (‖u (x+m)‖^2) B) i) j := by
      unfold avgR
      exact div_le_div_of_nonneg_right (sum_le_sum fun m _ =>
        jfaClipSq F hf (shift u m) i K hK) (by positivity)
    _ = avgR F (fun x => avgR F (fun m => min (‖u (x+m)‖^2) B) j) i := by
      unfold avgR
      simp only [← Finset.sum_div]
      rw [sum_comm, div_right_comm]
    _ ≤ _ := by
      rw [avgR, div_le_iff₀ hpi, mul_comm]
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hj

theorem jfuGap {Y : Type} (A D : Finset Y) (b : Y → ℝ) (C : ℝ)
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

theorem jfuFixed (F : W N) (hf : fol F)
    (a : CF N) (C : ℝ) (hC : ∀ x, ‖a x‖ ^ 2 ≤ C)
    (η : ℝ) (hη : 0 < η) (g : N) :
    ∀ᶠ i in atTop, |energy F (shift a g) i - energy F a i| ≤ η := by
  let : DecidableEq N := Classical.typeDecidableEq N
  have ht : Tendsto (fun i => gapSet (F i) ((F i).image (· + g)) * C) atTop (𝓝 0) := by
    have hs : Tendsto (fun i => gapSet (F i) ((F i).image (· + g))) atTop (𝓝 0) :=
      hf.2 g
    simpa only [zero_mul] using hs.mul_const C
  filter_upwards [ht.eventually_le_const hη] with i hi
  apply le_trans _ hi
  unfold energy avgR shift gapSet
  rw [← sub_div, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := jfuGap (F i) ((F i).image (· + g)) (fun x => ‖a x‖ ^ 2)
    C (fun _ => sq_nonneg _) hC
  rw [sum_image (add_left_injective g).injOn] at h
  exact h

theorem jfuAvg {Y : Type} (F : W Y) (i : ℕ) (hi : (F i).Nonempty)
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

theorem jfuSqrt {x y ε : ℝ} (he : 0 < ε) (h : |x - y| ≤ ε ^ 2) :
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

theorem jfuSq (z t : ℂ) (B D : ℝ) (hz : ‖z‖ ≤ B) (ht : ‖t‖ ≤ B)
    (h : ‖z - t‖ ≤ D) :
    |‖z‖ ^ 2 - ‖t‖ ^ 2| ≤ (B + B) * D := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (add_le_add hz ht) ((abs_norm_sub_norm_le z t).trans h)
    (abs_nonneg _) (add_nonneg ((norm_nonneg _).trans hz) ((norm_nonneg _).trans ht))

theorem jfuParam (a : CF N) (ha : trig a) :
    ∃ (k : ℕ) (P : N → Fin k → Circle) (B : ℝ),
      0 ≤ B ∧ (∀ n, ‖a n‖ ≤ B) ∧
      ∀ m r n, ‖a (n + m) - a (n + r)‖ ≤ B * dist (P m) (P r) := by
  obtain ⟨k, c, θ, _, h⟩ := ha
  have hmul (t : ℝ) (m n : N) : chi t (m+n) = chi t m * chi t n := by
    unfold chi
    rw [← Complex.exp_add, PNat.add_coe, Nat.cast_add]
    congr 1
    ring
  have hunit (t : ℝ) (n : N) : ‖chi t n‖ = 1 := by
    simp [chi, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  let P (n : N) (i : Fin k) : Circle :=
    ⟨chi (θ i) n, by
      change chi (θ i) n ∈ Metric.sphere (0 : ℂ) 1
      simp only [Metric.mem_sphere, dist_zero_right, hunit]⟩
  refine ⟨k, P, ∑ i, ‖c i‖, sum_nonneg (fun _ _ => norm_nonneg _), ?_, ?_⟩
  · intro n
    rw [h]
    simpa only [norm_mul, hunit, mul_one] using
      norm_sum_le univ (fun i => c i * chi (θ i) n)
  intro m r n
  rw [h, h, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [hmul, hmul, ← mul_sub, ← mul_sub, norm_mul, norm_mul, hunit, one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← dist_eq_norm_sub]
  exact dist_le_pi_dist (P m) (P r) i

theorem jfuNet (a b : CF N) (ha : trig a) (hb : trig b) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, (∀ n, ‖(a-b) n‖ ^ 2 ≤ C) ∧ ∃ S : Set N, S.Finite ∧
      ∀ m : N, ∃ r ∈ S, ∀ n, |‖(a-b) (n+m)‖ ^ 2 - ‖(a-b) (n+r)‖ ^ 2| ≤ η := by
  obtain ⟨k, P, A, hA, ha0, ha1⟩ := jfuParam a ha
  obtain ⟨l, Q, B, hB, hb0, hb1⟩ := jfuParam b hb
  let orb := fun m => (P m, Q m)
  let D := A + B
  have hD : ∀ n, ‖(a-b) n‖ ≤ D := fun n => norm_sub_le_of_le (ha0 n) (hb0 n)
  let L := (D + D) * D
  have hL : 0 ≤ L := by unfold L D; positivity
  let δ := η / (L + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have htb : TotallyBounded (Set.range orb) :=
    isCompact_univ.totallyBounded.subset (Set.subset_univ _)
  obtain ⟨U, hU, hfin, cover⟩ := Metric.finite_approx_of_totallyBounded htb δ hd
  let rep := Function.invFun orb
  refine ⟨D ^ 2, fun n => pow_le_pow_left₀ (norm_nonneg _) (hD n) 2,
    rep '' U, hfin.image rep, ?_⟩
  intro m
  obtain ⟨y, hy, hnear⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_range_self m))
  let r := rep y
  refine ⟨r, ⟨y, hy, rfl⟩, ?_⟩
  have hyrep : orb r = y := Function.invFun_eq (hU hy)
  have hdist : dist (orb m) (orb r) ≤ δ := by
    rw [hyrep]
    exact (Metric.mem_ball.mp hnear).le
  rw [Prod.dist_eq, max_le_iff] at hdist
  intro n
  have hdiff : ‖(a-b) (n+m) - (a-b) (n+r)‖ ≤ D * δ := by
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, show D = A + B from rfl, add_mul]
    exact norm_sub_le_of_le
      ((ha1 m r n).trans (mul_le_mul_of_nonneg_left hdist.1 hA))
      ((hb1 m r n).trans (mul_le_mul_of_nonneg_left hdist.2 hB))
  refine (jfuSq _ _ D _ (hD _) (hD _) hdiff).trans ?_
  calc
    _ = δ * L := by unfold L; ring
    _ ≤ δ * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    _ = η := div_mul_cancel₀ η (by positivity : L + 1 ≠ 0)

theorem jfUniform (F : W N) (hf : fol F) (a b : CF N) (ha : trig a) (hb : trig b)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ m : N, |jeR F (shift (a-b) m) i - jeR F (a-b) i| ≤ ε := by
  let η := ε ^ 2 / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C, hC, S, hS, hnet⟩ := jfuNet a b ha hb η hη
  have hall : ∀ᶠ i in atTop, ∀ r ∈ S,
      |energy F (shift (a-b) r) i - energy F (a-b) i| ≤ η :=
    hS.eventually_all.mpr (fun r _ => jfuFixed F hf (a-b) C hC η hη r)
  filter_upwards [hall] with i hi m
  obtain ⟨r, hr, hx⟩ := hnet m
  apply jfuSqrt he
  refine (abs_sub_le _ (energy F (shift (a-b) r) i) _).trans ?_
  have h1 := jfuAvg F i (hf.1 i) (shift (a-b) m) (shift (a-b) r) η hx
  exact (add_le_add h1 (hi r hr)).trans (by unfold η; linarith)

open MeasureTheory

theorem jfbOpen {K : Type} [CommGroup K] [MetricSpace K]
    [CompactSpace K] [IsTopologicalGroup K] {U : Set K} (hu : U ∈ 𝓝 (1:K)) :
    ∃ V ⊆ U, goodOpen V true := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨r,⟨hr,hrs⟩,hf⟩ := exists_null_frontier_thickening
    (Measure.haar : Measure K) ({1} : Set K) hδ
  rw [Metric.thickening_singleton] at hf
  have h1 := Metric.mem_ball_self (x := (1:K)) hr
  exact ⟨Metric.ball (1:K) r, (Metric.ball_subset_ball hrs.le).trans hb,
    Metric.isOpen_ball, ⟨1,h1⟩, fun _ => h1, Measure.haar, inferInstance, hf⟩

theorem jfBohr (a : CF N) (ha : trig a) (ε : ℝ) (he : 0 < ε) :
    ∃ B, bohr B true ∧ ∀ m ∈ B, ∀ n : N, ‖a (m+n)-a n‖ ≤ ε := by
  obtain ⟨r, c, θ, _, ha⟩ := ha
  have hmul (t : ℝ) (m n : N) : chi t (m+n) = chi t m * chi t n := by
    unfold chi
    rw [← Complex.exp_add, PNat.add_coe, Nat.cast_add]
    congr 1
    ring
  have hunit (t : ℝ) (n : N) : ‖chi t n‖ = 1 := by
    simp [chi, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  let P (n : N) (i : Fin r) : Circle :=
    ⟨chi (θ i) n, by
      change chi (θ i) n ∈ Metric.sphere (0:ℂ) 1
      simp only [Metric.mem_sphere, dist_zero_right, hunit]⟩
  have hp (m n : N) : P (m+n) = P m * P n := by
    ext i
    exact hmul (θ i) m n
  let E (z : Fin r → Circle) := ∑ i, ‖c i‖ * ‖(z i : ℂ) - 1‖
  have hc : Continuous E := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hi : Continuous (fun z : Fin r → Circle => (z i : ℂ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    exact continuous_const.mul (hi.sub continuous_const).norm
  have h1 : E 1 < ε := by simpa [E] using he
  obtain ⟨V,hv,hgood⟩ := jfbOpen (U := {z | E z < ε})
    (hc.continuousAt.eventually (gt_mem_nhds h1))
  refine ⟨P ⁻¹' V, ⟨Fin r → Circle, inferInstance, inferInstance,
    inferInstance, inferInstance, P, V, hp, hgood, rfl⟩, ?_⟩
  intro m hm n
  have hε : E (P m) < ε := hv hm
  rw [ha, ha, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hε.le)
  unfold E
  apply sum_congr rfl
  intro i _
  change ‖c i * chi (θ i) (m+n) - c i * chi (θ i) n‖ =
    ‖c i‖ * ‖chi (θ i) m - 1‖
  rw [hmul, ← mul_sub, ← sub_one_mul, norm_mul, norm_mul, hunit, mul_one]

theorem jftBd (a : CF N) (ha : trig a) : bd a := by
  obtain ⟨r,c,θ,_,he⟩ := ha
  refine ⟨∑ i, ‖c i‖, fun n => ?_⟩
  rw [he]
  refine (norm_sum_le _ _).trans_eq ?_
  apply sum_congr rfl
  intro i _
  simp [chi, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem jfBound (F : W N) (hf : fol F) (f : CF N) (h : f ∈ bes F) :
    ∃ M : ℝ, 0 < M ∧ sn F f < ENNReal.ofReal M := by
  obtain ⟨a,ha,hs⟩ := h 1 zero_lt_one
  obtain ⟨M,hM⟩ := jftBd a ha
  have h₀ := (norm_nonneg (a 1)).trans (hM 1)
  have hb : sn F a ≤ ENNReal.ofReal M := by
    unfold sn
    refine limsup_le_of_le (h := Eventually.of_forall ?_)
    intro i
    apply ENNReal.ofReal_le_ofReal
    refine Real.sqrt_le_iff.mpr ⟨h₀,?_⟩
    have hpos : 0 < ((F i).card : ℝ) := by exact_mod_cast (hf.1 i).card_pos
    unfold energy avgR
    rw [div_le_iff₀ hpos, mul_comm]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (F i) (fun x => ‖a x‖^2) (M^2)
      (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)
  have ht := snAdd F (f-a) a
  rw [sub_add_cancel] at ht
  have he : sn F f < ∞ := ht.trans_lt
    (ENNReal.add_lt_top.mpr ⟨hs.trans ENNReal.ofReal_lt_top, hb.trans_lt ENNReal.ofReal_lt_top⟩)
  exact ⟨(sn F f).toReal + 1, by positivity,
    (ENNReal.lt_ofReal_iff_toReal_lt he.ne).mpr (lt_add_one _)⟩

theorem jfTExt (a : CF N) (ha : trig a) :
    ∃ G : U N → CF N, (∀ p, uShift a p (G p)) ∧ ∀ x, Continuous (fun p => G p x) := by
  obtain ⟨M,hM⟩ := jftBd a ha
  let K := Metric.closedBall (0:ℂ) M
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (x y : N) : K := ⟨a (x+y), by simpa [K, Metric.mem_closedBall] using hM (x+y)⟩
  let G (p : U N) (x : N) := (Ultrafilter.extend (f x) p).val
  have hc (x : N) : Continuous (fun p => G p x) :=
    continuous_subtype_val.comp (continuous_ultrafilter_extend (f x))
  have hp (y x : N) : G (pure y) x = a (x+y) :=
    congrArg Subtype.val (congrFun (ultrafilter_extend_extends (f x)) y)
  refine ⟨G, ?_, hc⟩
  intro p x
  simpa only [Function.comp_def, hp] using ((hc x).tendsto p).comp (Ultrafilter.tendsto_pure_self p)

theorem jfExt (f : CF N) {m : MeasurableSpace (U N)} [BorelSpace (U N)] :
    ∃ (G : U N → CF N) (S : Set (U N)), MeasurableSet S ∧
      (∀ x, Measurable (fun p => G p x)) ∧ (∀ p ∈ S, uShift f p (G p)) ∧
      (∀ p g, uShift f p g → p ∈ S) ∧
      (∀ p : U N, (∀ x : N, ∃ M : ℝ, ∀ᶠ y in p.toFilter, ‖f (x+y)‖ ≤ M) → p ∈ S) := by
  let _ := borel (OnePoint ℂ)
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  let ι : ℂ → OnePoint ℂ := OnePoint.some
  have ho : Topology.IsOpenEmbedding ι := OnePoint.isOpenEmbedding_coe
  have hm : MeasurableEmbedding ι := ho.measurableEmbedding
  let a (x y : N) := ι (f (x+y))
  let E (x : N) := Ultrafilter.extend (a x)
  have hc (x : N) : Continuous (E x) := continuous_ultrafilter_extend (a x)
  have ht (x : N) (p : U N) : Tendsto (a x) p.toFilter (𝓝 (E x p)) := by
    have h : E x ∘ pure = a x := ultrafilter_extend_extends (a x)
    rw [← h]
    exact ((hc x).tendsto p).comp (Ultrafilter.tendsto_pure_self p)
  let G (p : U N) (x : N) := hm.invFun (E x p)
  let S := ⋂ x : N, (E x) ⁻¹' Set.range ι
  refine ⟨G, S, MeasurableSet.iInter fun x => (hc x).measurable hm.measurableSet_range,
    fun x => hm.measurable_invFun.comp (hc x).measurable, ?_, ?_, ?_⟩
  · intro p hp x
    obtain ⟨z,hz⟩ := (Set.mem_iInter.mp hp x : E x p ∈ Set.range ι)
    apply ho.isInducing.tendsto_nhds_iff.mpr
    change Tendsto (a x) p.toFilter (𝓝 (ι (hm.invFun (E x p))))
    rw [← hz, hm.leftInverse_invFun z, hz]
    exact ht x p
  · intro p g hg
    refine Set.mem_iInter.mpr fun x => ?_
    exact ⟨g x, tendsto_nhds_unique ((ho.continuous.tendsto (g x)).comp (hg x)) (ht x p)⟩
  · intro p hp
    refine Set.mem_iInter.mpr fun x => ?_
    obtain ⟨M,hM⟩ := hp x
    have hclosed := ((isCompact_closedBall (0 : ℂ) M).image ho.continuous).isClosed
    have hmem : E x p ∈ ι '' Metric.closedBall (0 : ℂ) M := by
      apply hclosed.mem_of_tendsto (ht x p)
      filter_upwards [hM] with y hy
      exact ⟨f (x+y), Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy), rfl⟩
    exact Set.image_subset_range _ _ hmem

theorem jflExt {Y : Type} (u : Y → ℝ) (hu : ∀ x, 0 ≤ u x) (K : ℝ) (hK : 0 < K) :
    ∃ f : U Y → ℝ, Continuous f ∧ (∀ p, 0 ≤ f p) ∧
      (∀ x, f (pure x) = min (u x) K) ∧
      ∀ p : U Y, Tendsto (fun x => min (u x) K) p.toFilter (𝓝 (f p)) := by
  let g (x : Y) : Set.Icc 0 K := ⟨min (u x) K, le_min (hu x) hK.le, min_le_right _ _⟩
  let f (p : U Y) := (Ultrafilter.extend g p).val
  have hc : Continuous f := continuous_subtype_val.comp (continuous_ultrafilter_extend g)
  have hp (x : Y) : f (pure x) = min (u x) K :=
    congrArg Subtype.val (congrFun (ultrafilter_extend_extends g) x)
  refine ⟨f, hc, fun p => (Ultrafilter.extend g p).property.1, hp, ?_⟩
  intro p
  simpa only [Function.comp_def, hp] using (hc.tendsto p).comp (Ultrafilter.tendsto_pure_self p)

theorem jfLift {Y : Type} (D : W Y) [MeasurableSpace (U Y)] [BorelSpace (U Y)]
    (μ : Measure (U Y)) [IsProbabilityMeasure μ] (q : U ℕ) (hq : free q)
    (hm : ∀ f : U Y → ℝ, Continuous f →
      Tendsto (avgR D (fun x => f (pure x))) q.toFilter (𝓝 (∫ y, f y ∂μ)))
    (u : Y → ℝ) (hu : ∀ x, 0 ≤ u x) (c : ℝ)
    (hb : ∀ K : ℝ, 0 < K → ∀ᶠ i in atTop, avgR D (fun x => min (u x) K) i ≤ c) :
    (∀ᵐ p : U Y ∂μ, ∃ M : ℝ, ∀ᶠ y in p.toFilter, u y ≤ M) ∧
    ∀ v : U Y → ℝ, Measurable v → (∀ᵐ p ∂μ, Tendsto u p.toFilter (𝓝 (v p))) →
      (∫⁻ p, ENNReal.ofReal (v p) ∂μ) ≤ ENNReal.ofReal c := by
  have hq' : q.toFilter ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hq
  let K (n : ℕ) := (n:ℝ) + 1
  have hK (n : ℕ) : 0 < K n := by unfold K; positivity
  have hex (x : ℝ) : ∃ n, x < K n := by
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact ⟨n,hn.trans (lt_add_one _)⟩
  choose f hc hn hp ht using fun n : ℕ => jflExt u hu (K n) (hK n)
  let F (n : ℕ) (p : U Y) := ENNReal.ofReal (f n p)
  have hf (n : ℕ) : Measurable (F n) := (hc n).measurable.ennreal_ofReal
  have hmono : Monotone F := by
    intro i j hij p
    apply ENNReal.ofReal_le_ofReal
    exact le_of_tendsto_of_tendsto' (ht i p) (ht j p) fun _ =>
      min_le_min le_rfl (add_le_add_left (Nat.cast_le.mpr hij) _)
  have hi : (∫⁻ p, ⨆ n, F n p ∂μ) ≤ ENNReal.ofReal c := by
    rw [lintegral_iSup hf hmono]
    refine iSup_le fun n => ?_
    have hint : Integrable (f n) μ :=
      (hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hn n))]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_tendsto (hm (f n) (hc n))
    simpa only [hp] using (hb (K n) (hK n)).filter_mono hq'
  constructor
  · filter_upwards [ae_lt_top (Measurable.iSup hf) (hi.trans_lt ENNReal.ofReal_lt_top).ne]
      with p hfin
    obtain ⟨n, hx⟩ := hex (⨆ i, F i p).toReal
    have hlt : f n p < K n := (ENNReal.ofReal_lt_ofReal_iff (hK n)).mp
      ((le_iSup (fun i => F i p) n).trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).mpr hx))
    refine ⟨K n, ?_⟩
    filter_upwards [(ht n p).eventually (gt_mem_nhds hlt)] with y hy
    exact ((min_lt_iff.mp hy).resolve_right (lt_irrefl _)).le
  · intro v _ hv
    refine le_trans (lintegral_mono_ae ?_) hi
    filter_upwards [hv] with p hlim
    obtain ⟨n,hlt⟩ := hex (v p)
    have he : f n p = v p :=
      (tendsto_nhds_unique (ht n p) (hlim.min tendsto_const_nhds)).trans (min_eq_left hlt.le)
    exact le_iSup_of_le n (le_of_eq (congrArg ENNReal.ofReal he.symm))

theorem jfnExtend (h : CF N) (hb : bd h) :
    ∃ G : U N → CF N, (∀ p, uShift h p (G p)) ∧
      (∀ x, Continuous (fun p => G p x)) ∧ ∀ y, G (pure y) = shift h y := by
  obtain ⟨M,hM⟩ := hb
  let K := Metric.closedBall (0:ℂ) M
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (x y : N) : K := ⟨h (x+y), by simpa [K, Metric.mem_closedBall] using hM (x+y)⟩
  let G (p : U N) (x : N) := (Ultrafilter.extend (f x) p).val
  have hc (x : N) : Continuous (fun p => G p x) :=
    continuous_subtype_val.comp (continuous_ultrafilter_extend (f x))
  have hp (y : N) : G (pure y) = shift h y := by
    funext x
    exact congrArg Subtype.val (congrFun (ultrafilter_extend_extends (f x)) y)
  refine ⟨G, ?_, hc, hp⟩
  intro p x
  have hq := ((hc x).tendsto p).comp (Ultrafilter.tendsto_pure_self p)
  simp only [Function.comp_def, hp, shift] at hq
  exact hq

theorem jfnAe {X : Type} [TopologicalSpace X] [CompactSpace X]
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

theorem jfnMeasure (D : W N)
    (h : CF N) (hb : bd h) (c : ℝ) (ht : Tendsto (jeR D h) atTop (𝓝 c))
    (he : ∀ i : ℕ, ∀ᶠ j in atTop,
      avgR D (fun g => |jeR D (shift h g) i - c|) j ≤ (1/2:ℝ)^i) :
    measured D {p | ∃ g, uShift h p g ∧ sn D g = sn D h} true := by
  let : MeasurableSpace (U N) := borel (U N)
  have : BorelSpace (U N) := ⟨rfl⟩
  obtain ⟨G, hg, hc, hp⟩ := jfnExtend h hb
  have hR (i : ℕ) : Continuous (fun p => jeR D (G p) i) := by
    unfold jeR energy avgR
    exact (Continuous.div_const (continuous_finsetSum _ (fun x _ => (hc x).norm.pow 2)) _).sqrt
  have hs : {p | ∃ g, uShift h p g ∧ sn D g = sn D h} =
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
  change Measure (U N) at μ
  rintro hμ _ ⟨q, hq, hm⟩
  change IsProbabilityMeasure μ at hμ
  have hq' : q.toFilter ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hq
  let e (i : ℕ) (p : U N) := |jeR D (G p) i - c|
  have hec (i : ℕ) : Continuous (e i) := ((hR i).sub continuous_const).abs
  have hi (i : ℕ) : (∫ p, e i p ∂μ) ≤ (1/2:ℝ)^i := by
    apply le_of_tendsto (hm (e i) (hec i))
    simpa only [e, hp] using (he i).filter_mono hq'
  have ha : {p | sn D (G p) = sn D h} =ᵐ[μ] Set.univ := by
    filter_upwards [jfnAe μ e hec (fun i p => abs_nonneg _) hi] with p hlim
    have ht' : Tendsto (jeR D (G p)) atTop (𝓝 c) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simpa only [Real.dist_eq] using hlim
    exact ⟨fun _ => trivial, fun _ =>
      (ENNReal.tendsto_ofReal ht').limsup_eq.trans (ENNReal.tendsto_ofReal ht).limsup_eq.symm⟩
  exact (measure_congr ha).trans measure_univ

theorem jfnBound (F : W N) (hf : fol F) (u : CF N) (M : ℝ)
    (hM : ∀ x, ‖u x‖ ≤ M) (i : ℕ) : jeR F u i ≤ M := by
  have h0 := (norm_nonneg (u 1)).trans (hM 1)
  refine Real.sqrt_le_iff.mpr ⟨h0, ?_⟩
  have hpos : 0 < ((F i).card : ℝ) := by exact_mod_cast (hf.1 i).card_pos
  unfold energy avgR
  rw [div_le_iff₀ hpos, mul_comm]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul (F i) (fun x => ‖u x‖ ^ 2)
    (M ^ 2) (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)

theorem jfnAvg (F : W N) (hf : fol F) (u : CF N) (hu : bd u)
    (ε : ℝ) (he : 0 < ε) (hs : sn F u < ENNReal.ofReal ε)
    (i : ℕ) : ∀ᶠ j in atTop, avgR F (fun m => jeR F (shift u m) i) j ≤ ε := by
  obtain ⟨M, hM⟩ := hu
  have h0 := (norm_nonneg (u 1)).trans (hM 1)
  have hp : 0 < M + 1 := by positivity
  have hclip (m : N) : min (jeR F (shift u m) i) (M+1) = jeR F (shift u m) i := by
    exact min_eq_left ((jfnBound F hf (shift u m) M (fun x => hM (x+m)) i).trans
      (le_add_of_nonneg_right zero_le_one))
  simpa only [hclip] using (jfAvg F hf u ε he hs i (M+1) hp)

theorem jfnCompact (F : W N) (hf : fol F) (h : CF N) (hb : bd h) :
    ∃ c : ℝ, ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto (jeR F h ∘ r) atTop (𝓝 c) := by
  obtain ⟨M,hM⟩ := hb
  have he (i : ℕ) : jeR F h i ∈ Set.Icc 0 M :=
    ⟨Real.sqrt_nonneg _, jfnBound F hf h M hM i⟩
  obtain ⟨c,_,hr⟩ := isCompact_Icc.tendsto_subseq he
  exact ⟨c,hr⟩

theorem jfnApprox (F : W N) (hf : fol F)
    (h : CF N) (hb : bd h) (hg : h ∈ bes F) (c : ℝ)
    (r : ℕ → ℕ) (hr : StrictMono r) (ht : Tendsto (jeR F h ∘ r) atTop (𝓝 c))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ j in atTop,
      avgR F (fun g => |jeR F (shift h g) (r k) - c|) j ≤ ε := by
  have he' : 0 < ε/4 := by positivity
  obtain ⟨a,ha,hs⟩ := hg (ε/4) he'
  have hu : bd (h-a) := by
    obtain ⟨M,hM⟩ := hb
    obtain ⟨L,hL⟩ := jftBd a ha
    exact ⟨M+L, fun x => (norm_sub_le (h x) (a x)).trans (add_le_add (hM x) (hL x))⟩
  have hh : ∀ᶠ i in atTop, jeR F (h-a) i < ε/4 := by
    filter_upwards [eventually_lt_of_limsup_lt hs] with i hi
    exact (ENNReal.ofReal_lt_ofReal_iff he').mp hi
  have hz : trig 0 := ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun n => by simp⟩
  have hun : ∀ᶠ i in atTop, ∀ m, |jeR F (shift a m) i - jeR F a i| ≤ ε/4 := by
    simpa only [sub_zero] using (jfUniform F hf a 0 ha hz _ he')
  filter_upwards [hr.tendsto_atTop.eventually hun,
    hr.tendsto_atTop.eventually hh, Metric.tendsto_nhds.mp ht _ he'] with k hk hk' hk''
  rw [Real.dist_eq, Function.comp_apply] at hk''
  have hp (g : N) : |jeR F (shift h g) (r k) - c| ≤
      jeR F (shift (h-a) g) (r k) + 3*(ε/4) := by
    have h1 := abs_le.mp (jeTriangle F (r k) (shift h g) (shift a g))
    have h2 := abs_le.mp ((jeTriangle F (r k) h a).trans hk'.le)
    have h3 := abs_le.mp (hk g)
    have h4 := abs_le.mp hk''.le
    change _ ≤ jeR F (shift h g - shift a g) (r k) + _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  filter_upwards [jfnAvg F hf (h-a) hu _ he' hs (r k)] with j hj
  have hj' : ((F j).card : ℝ) ≠ 0 := by exact_mod_cast (hf.1 j).card_pos.ne'
  unfold avgR at *
  apply le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (s:=F j) (fun g _ => hp g)) (by positivity))
  rw [sum_add_distrib,add_div,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hj']
  linarith only [hj]

theorem prove_claim_42 : claim_42 := by
  intro F hf h hg hb
  obtain ⟨c,r,hr,ht⟩ := jfnCompact F hf h hb
  obtain ⟨t,ht',hseq⟩ := jePick _ (fun i => jfnApprox F hf h hb hg c r hr ht
    ((1/2:ℝ)^i) (by positivity))
  have hrt := (hr.comp ht').tendsto_atTop
  refine ⟨F ∘ (r ∘ t), ⟨_,hr.comp ht',rfl⟩, jfnMeasure _ h hb c (ht.comp ht'.tendsto_atTop) ?_⟩
  intro i
  exact hrt.eventually (hseq i)

theorem jfRBound (F : W N) (hf : fol F) (v : CF N) (i : ℕ)
    (δ : ℝ) (hd : 0 < δ) (hb : ∀ x, ‖v x‖ ≤ δ) : jeR F v i ≤ δ := by
  refine Real.sqrt_le_iff.mpr ⟨hd.le,?_⟩
  have hci : 0 < ((F i).card:ℝ) := by exact_mod_cast (hf.1 i).card_pos
  unfold energy avgR
  rw [div_le_iff₀ hci,mul_comm]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul (F i) (fun x => ‖v x‖^2) (δ^2)
    (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)

theorem jfRSub (F : W N) (i : ℕ) (u v w : CF N) :
    jeR F (u-w) i ≤ jeR F (u-v) i + jeR F (v-w) i := by
  simpa only [sub_add_sub_cancel] using jeAdd F i (u-v) (v-w)

theorem jfRLimit (F : W N) (i : ℕ) (p : U N) (f g : CF N) (h : uShift f p g) :
    Tendsto (fun m => jeR F (shift f m) i) p.toFilter (𝓝 (jeR F g i)) := by
  unfold jeR energy avgR shift
  exact ((tendsto_finsetSum _ fun n _ => (h n).norm.pow 2).div_const _).sqrt

theorem jfE (F : W N) (v : CF N) (δ : ℝ) (hd : 0 < δ) (hv : sn F v < ENNReal.ofReal δ) :
    ∀ᶠ i in atTop, jeR F v i ≤ δ := by
  filter_upwards [eventually_lt_of_limsup_lt hv] with i hi
  exact ((ENNReal.ofReal_lt_ofReal_iff hd).mp hi).le

theorem jfAp (F : W N) (hf : fol F) (f a b : CF N) (ha : trig a) (hb : trig b)
    (δ : ℝ) (hd : 0 < δ) (h1 : sn F (f-a) < ENNReal.ofReal δ)
    (h2 : sn F (f-b) < ENNReal.ofReal δ)
    (B : Set N) (hB : ∀ m ∈ B, ∀ n : N, ‖a (m+n)-a n‖ ≤ δ) :
    ∀ᶠ i in atTop, ∀ (p : U N) (w : CF N), B ∈ p → uShift b p w →
      jeR F (w-f) i ≤ 5*δ := by
  filter_upwards [jfUniform F hf b a hb ha δ hd, jfE F _ δ hd h1, jfE F _ δ hd h2]
    with i hi hia hib
  intro p w hp hw
  have ht : Tendsto (fun m => jeR F (shift b m - f) i) p.toFilter (𝓝 (jeR F (w-f) i)) := by
    unfold jeR energy avgR
    simp only [Pi.sub_apply,shift]
    exact ((tendsto_finsetSum _ fun n _ => ((hw n).sub_const (f n)).norm.pow 2).div_const _).sqrt
  apply le_of_tendsto ht
  filter_upwards [show B ∈ p.toFilter from hp] with m hm
  have hma : jeR F (shift a m - a) i ≤ δ := by
    apply jfRBound F hf _ i δ hd
    intro x
    simpa only [Pi.sub_apply, shift, add_comm x m] using hB m hm x
  have hba := jfRSub F i b f a
  have hbf : jeR F (b-f) i = jeR F (f-b) i := by
    simp only [jeR,energy,avgR,Pi.sub_apply,norm_sub_rev (b _) (f _)]
  have haf : jeR F (a-f) i = jeR F (f-a) i := by
    simp only [jeR,energy,avgR,Pi.sub_apply,norm_sub_rev (a _) (f _)]
  have hshift := (abs_le.mp (hi m)).2
  change jeR F (shift b m - shift a m) i - jeR F (b-a) i ≤ δ at hshift
  linarith [jfRSub F i (shift b m) (shift a m) f, jfRSub F i (shift a m) a f]

theorem jfDecay {X : Type} [MeasurableSpace X] (μ : Measure X)
    (e : ℕ → X → ℝ) (hm : ∀ i, Measurable (e i)) (hn : ∀ i p, 0 ≤ e i p)
    (hi : ∀ i, (∫⁻ p, ENNReal.ofReal (e i p) ∂μ) ≤ ENNReal.ofReal ((1/2:ℝ)^i)) :
    ∀ᵐ p ∂μ, Tendsto (fun i => e i p) atTop (𝓝 0) := by
  have he (i : ℕ) : AEMeasurable (fun p => ENNReal.ofReal (e i p)) μ :=
    (hm i).ennreal_ofReal.aemeasurable
  have hs : ∫⁻ p, ∑' i, ENNReal.ofReal (e i p) ∂μ ≠ ∞ := by
    rw [lintegral_tsum he]
    refine ne_of_lt ((tsum_le_tsum hi).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum he) hs] with p hp
  simpa only [ENNReal.toReal_ofReal (hn _ p)] using
    (ENNReal.summable_toReal hp.ne).tendsto_atTop_zero

theorem jfMeasR {X : Type} [MeasurableSpace X] (D : W N) (g : X → CF N)
    (hg : ∀ n, Measurable (fun p => g p n)) (i : ℕ) :
    Measurable (fun p => jeR D (g p) i) := by
  unfold jeR energy avgR
  exact (Measurable.div_const (Finset.measurable_fun_sum _ (fun n _ => (hg n).norm.pow_const _)) _).sqrt

theorem jfFull (F : W N) (hf : fol F) (f : CF N) (h : f ∈ bes F)
    (δ : ℝ) (hd : 0 < δ) (B : Set N) (t : ℕ → ℕ) (ht : StrictMono t)
    (b : ℕ → CF N) (hb : ∀ i, trig (b i))
    (hs : ∀ i, sn F (f-b i) < ENNReal.ofReal ((1/2:ℝ)^i))
    (hu : ∀ i, ∀ (p : U N) (w : CF N), B ∈ p → uShift (b i) p w →
        jeR F (w-f) (t i) ≤ 5*δ) :
    measured (F ∘ t) {p | B ∈ p → ∃ g, uShift f p g ∧ sn (F ∘ t) (g-f) < ENNReal.ofReal (7*δ)} true := by
  let D := F ∘ t
  let : MeasurableSpace (U N) := borel (U N)
  have : BorelSpace (U N) := ⟨rfl⟩
  obtain ⟨G,S,hS,hG,htG,hin,hbd⟩ := jfExt f (m := inferInstance)
  have heq : {p | B ∈ p → ∃ g, uShift f p g ∧ sn (F ∘ t) (g-f) < ENNReal.ofReal (7*δ)} =
      {p : U N | B ∈ p}ᶜ ∪ (S ∩ {p | sn D (G p-f) < ENNReal.ofReal (7*δ)}) := by
    ext p
    constructor
    · intro hp
      by_cases hm : B ∈ p
      · obtain ⟨g,hg,h'⟩ := hp hm
        have hs' := hin p g hg
        have hw : G p = g := funext fun x => tendsto_nhds_unique (htG p hs' x) (hg x)
        exact Or.inr ⟨hs',by simpa only [Set.mem_ofPred_eq,hw] using (show sn D (g-f) < _ from h')⟩
      · exact Or.inl hm
    · intro hp hbp
      obtain ⟨hs',hl⟩ := hp.resolve_left (fun h => h hbp)
      exact ⟨G p,htG p hs',hl⟩
  rw [heq]
  refine ⟨fun _ => ?_,?_⟩
  · have hmeas : Measurable (fun p => sn D (G p - f)) :=
      Measurable.limsup (fun i => (jfMeasR D (fun p => G p - f)
        (fun n => (hG n).sub_const (f n)) i).ennreal_ofReal)
    exact (ultrafilter_isOpen_basic B).measurableSet.compl.union
      (hS.inter (measurableSet_lt hmeas measurable_const))
  intro μ
  change Measure (U N) at μ
  rintro hμ _ ⟨q,hq,hm⟩
  change IsProbabilityMeasure μ at hμ
  obtain ⟨M,hM,hfM⟩ := jfBound F hf f h
  have hbnd (x : N) : ∀ᵐ p : U N ∂μ, ∃ L : ℝ, ∀ᶠ y in p.toFilter, ‖f (x+y)‖ ≤ L := by
    have hz := (jfLift D μ q hq hm (fun y => ‖f (x+y)‖^2) (fun _ => sq_nonneg _) (M^2)
      (fun K hK => ht.tendsto_atTop.eventually (jfClip F hf f M hM hfM x K hK))).1
    filter_upwards [hz] with p hp
    obtain ⟨L,hL⟩ := hp
    refine ⟨L+1,?_⟩
    filter_upwards [hL] with y hy
    nlinarith [sq_nonneg (‖f (x+y)‖ - 1/2)]
  have hae : ∀ᵐ p ∂μ, p ∈ S := (ae_all_iff.mpr hbnd).mono (fun p hp => hbd p hp)
  choose A hA hc using fun i => jfTExt (b i) (hb i)
  let e (i : ℕ) (p : U N) := jeR D (G p-A i p) i
  have he (i : ℕ) : Measurable (e i) := jfMeasR D (fun p => G p - A i p)
    (fun n => (hG n).sub (hc i n).measurable) i
  have hi (i : ℕ) : (∫⁻ p, ENNReal.ofReal (e i p) ∂μ) ≤ ENNReal.ofReal ((1/2:ℝ)^i) := by
    refine (jfLift D μ q hq hm (fun m => jeR F (shift (f-b i) m) (t i))
      (fun _ => Real.sqrt_nonneg _) ((1/2:ℝ)^i) (fun K hK => ht.tendsto_atTop.eventually
        (jfAvg F hf (f-b i) _ (by positivity) (hs i) (t i) K hK))).2 (e i) (he i) ?_
    filter_upwards [hae] with p hp
    exact jfRLimit F (t i) p (f-b i) (G p-A i p)
      (fun n => (htG p hp n).sub (hA i p n))
  have hz := jfDecay μ e he (fun _ _ => Real.sqrt_nonneg _) hi
  apply (measure_congr (t := Set.univ) _).trans measure_univ
  filter_upwards [hz,hae] with p hp hp'
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  by_cases hbp : B ∈ p
  · refine Or.inr ⟨hp',?_⟩
    change sn D (G p-f) < _
    apply lt_of_le_of_lt _ (show ENNReal.ofReal (6*δ) < ENNReal.ofReal (7*δ) from
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ => bot_le)) ?_
    filter_upwards [hp.eventually (gt_mem_nhds hd)] with i hi'
    apply ENNReal.ofReal_le_ofReal
    apply (jfRSub D i (G p) (A i p) f).trans
    have hu' : jeR D (A i p - f) i ≤ 5*δ := hu i p (A i p) hbp (hA i p)
    change jeR D (G p-A i p) i < δ at hi'
    linarith
  · exact Or.inl hbp

theorem prove_claim_38 : claim_38 := by
  intro F hf f h ε he
  let δ := ε/7
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,hs⟩ := h δ hd
  obtain ⟨B,hB,hm⟩ := jfBohr a ha δ hd
  choose b hb h' using fun i : ℕ => h (min δ ((1/2:ℝ)^i)) (by positivity)
  have h1 (i : ℕ) : sn F (f-b i) < ENNReal.ofReal δ :=
    (h' i).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have h2 (i : ℕ) : sn F (f-b i) < ENNReal.ofReal ((1/2:ℝ)^i) :=
    (h' i).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  obtain ⟨t,ht,hu⟩ := jePick _ (fun i => jfAp F hf f a (b i) ha (hb i) δ hd hs (h1 i) B hm)
  refine ⟨B,F ∘ t,hB,⟨t,ht,rfl⟩,?_⟩
  have hd' : 7*δ = ε := by unfold δ; ring
  simpa only [hd'] using jfFull F hf f h δ hd B t ht b hb h2 hu

end Sub.S11019
