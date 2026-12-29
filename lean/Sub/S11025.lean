import Mathlib
import Audit.A3307

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11025

open Audit.A3307 Filter Topology Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable def jkCount (B : Finset ℕ) (V : Finset ℤ) (x : ℕ) :=
  (B.filter (fun b : ℕ => (x:ℤ)-b ∈ V)).card

noncomputable def jkTop (s : Finset N) := s.image (fun n => (n.val:ℤ))

noncomputable def jkDiff (F : W N) (k : ℕ) :=
  (Finset.range k).biUnion fun i => ((F k).product (F i)).image
    fun p => (p.1.val:ℤ)-p.2.val

theorem jkBound (B : Finset ℕ) (V : Finset ℤ) (x : ℕ) : jkCount B V x ≤ V.card := by
  exact card_le_card_of_injOn (fun b : ℕ => (x:ℤ)-b) (fun b hb => (mem_filter.mp hb).2)
    (by intro a _ b _ h; dsimp at h; omega)

theorem jkSum (B E : Finset ℕ) (V : Finset ℤ) :
    ∑ x ∈ E, (jkCount B V x : ℝ) ≤ (B.card:ℝ)*V.card := by
  have h (x : ℕ) : (jkCount B V x : ℝ) =
      ∑ b ∈ B, if (x:ℤ)-b ∈ V then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  simp_rw [h]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro b _
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card_of_injOn (fun x : ℕ => (x:ℤ)-b)
    (fun x hx => (mem_filter.mp hx).2) (by intro a _ c _ h; dsimp at h; omega))

theorem jkMass (B S : Finset ℕ) (s : Finset N)
    (hS : ∀ b ∈ B, ∀ n ∈ s, b+n.val ∈ S) (g : ℕ → ℝ) :
    ∑ y ∈ S, (jkCount B (jkTop s) y : ℝ)*g y =
      ∑ b ∈ B, ∑ n ∈ s, g (b+n.val) := by
  have h (y : ℕ) : (jkCount B (jkTop s) y : ℝ)*g y =
      ∑ b ∈ B, if (y:ℤ)-b ∈ jkTop s then g y else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have eq : S.filter (fun y : ℕ => (y:ℤ)-b ∈ jkTop s) = s.image (fun n => b+n.val) := by
    ext y
    constructor
    · intro hy
      obtain ⟨n,hn,he⟩ := mem_image.mp (mem_filter.mp hy).2
      exact mem_image.mpr ⟨n,hn,by omega⟩
    · intro hy
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨hS b hb n hn,mem_image.mpr ⟨n,hn,by omega⟩⟩
  rw [← sum_filter,eq,sum_image]
  intro x _ y _ h'
  exact PNat.coe_injective (Nat.add_left_cancel h')

theorem jkLower (F : W N) (k : ℕ) (B : Finset ℕ) (x : ℕ)
    (i : ℕ) (hi : i < k) (n : N) (hn : n ∈ F i) :
    jkCount B (jkTop (F k)) (x+n.val) ≤ jkCount B (jkDiff F k) x := by
  apply card_le_card
  intro b hb
  obtain ⟨hb',hv⟩ := mem_filter.mp hb
  obtain ⟨m,hm,h⟩ := mem_image.mp hv
  refine mem_filter.mpr ⟨hb',mem_biUnion.mpr ⟨i,mem_range.mpr hi,
    mem_image.mpr ⟨(m,n),mem_product.mpr ⟨hm,hn⟩,?_⟩⟩⟩
  dsimp
  omega

theorem jkLayer (m c : ℕ) (hc : c ≤ m) :
    ∑ j ∈ Finset.range m, (if j < c then (1:ℝ) else 0) = c := by
  rw [← sum_filter]
  have h : (Finset.range m).filter (fun j => j < c) = Finset.range c := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [h,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem jkLoss (E : Finset ℕ) (m : ℕ) (l : ℕ → ℕ) :
    (m:ℝ)*E.card - ∑ x ∈ E, (l x:ℝ) ≤
      ∑ j ∈ Finset.range m, ((E.filter (fun x => l x ≤ j)).card:ℝ) := by
  have h (j : ℕ) : ((E.filter (fun x => l x ≤ j)).card:ℝ) =
      ∑ x ∈ E, (1 - (if j < l x then (1:ℝ) else 0)) := by
    have this (x : ℕ) : 1 - (if j < l x then (1:ℝ) else 0) =
        if l x ≤ j then (1:ℝ) else 0 := by
      by_cases h : l x ≤ j
      · simp [h,not_lt.mpr h]
      · simp [h,lt_of_not_ge h]
    simp_rw [this]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [h]
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  apply sub_le_sub_left
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
    |>.trans (card_range (l x)).le)

theorem jkSave (S : Finset ℕ) (m : ℕ) (l : ℕ → ℕ) (hl : ∀ x, l x ≤ m) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, (∑ x ∈ S, if l x ≤ j then g x else 0) =
      (m:ℝ)*(∑ x ∈ S, g x) - ∑ x ∈ S, (l x:ℝ)*g x := by
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h (j : ℕ) : (if l x ≤ j then g x else 0) =
      g x - (if j < l x then (1:ℝ) else 0)*g x := by
    by_cases h : l x ≤ j
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  simp_rw [h]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,jkLayer _ _ (hl x)]

theorem jkFinite (F : W N) (hf : fol F) (C : ℝ) (hc : 0 < C)
    (ht : ∀ k, ((jkDiff F k).card:ℝ) ≤ C * (F k).card)
    (t : ℝ) (ht' : 0 < t) (k : ℕ)
    (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) (E S : Finset ℕ)
    (hs : ∀ x ∈ E, ∀ i < k, ∀ n ∈ F i, x+n.val ∈ S)
    (he : ∀ x ∈ E, ∃ i < k, t < avgR F (fun n => g (x+n.val)) i) :
    t * E.card ≤ (C+1) * ∑ x ∈ S, g x := by
  induction k generalizing g E with
  | zero =>
    have h : E = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨i,hi,_⟩ := he x hx
      omega
    rw [h,card_empty,Nat.cast_zero,mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ => hg x)
  | succ k ih =>
    let B := E.filter fun x => t < avgR F (fun n => g (x+n.val)) k
    let A := E \ B
    have hB : B ⊆ E := filter_subset _ _
    have hA : A ⊆ E := sdiff_subset
    let m := (F k).card
    have hm : (0:ℝ) < m := Nat.cast_pos.mpr (hf.1 k).card_pos
    let u := jkCount B (jkTop (F k))
    let l := jkCount B (jkDiff F k)
    have hu (x : ℕ) : u x ≤ m := (jkBound _ _ _).trans card_image_le
    have hmass : (B.card:ℝ)*(t*m) ≤ ∑ y ∈ S, (u y:ℝ)*g y := by
      rw [show (∑ y ∈ S, (u y:ℝ)*g y) = _ from jkMass B S (F k)
        (fun b hb => hs b (hB hb) k (Nat.lt_succ_self _)) g]
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x hx
      exact ((lt_div_iff₀ hm).mp (mem_filter.mp hx).2).le
    have hloss : ∑ x ∈ A, (l x:ℝ) ≤ (B.card:ℝ)*(C*m) :=
      (jkSum B A (jkDiff F k)).trans (mul_le_mul_of_nonneg_left (ht k) (by positivity))
    have step (j : ℕ) :
        t * ((A.filter (fun x => l x ≤ j)).card:ℝ) ≤
          (C+1) * ∑ x ∈ S, (if u x ≤ j then g x else 0) := by
      let v (x : ℕ) := if u x ≤ j then g x else 0
      have hv (x : ℕ) : 0 ≤ v x := by unfold v; split; exact hg x; exact le_rfl
      apply ih v hv _ (fun x hx i hi => hs x (hA (mem_filter.mp hx).1) i (by omega))
      intro x hx
      obtain ⟨ha,hl⟩ := mem_filter.mp hx
      obtain ⟨i,hi,hf'⟩ := he x (hA ha)
      have hik : i < k := by
        by_contra h
        have eq : i = k := by omega
        subst i
        exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨hA ha,hf'⟩)
      refine ⟨i,hik,?_⟩
      have hsum : ∑ n ∈ F i, v (x+n.val) = ∑ n ∈ F i, g (x+n.val) := by
        refine sum_congr rfl fun n hn => ?_
        exact ite_eq_left ((jkLower F k B x i hik n hn).trans hl)
      unfold avgR
      rw [hsum]
      exact hf'
    have htotal := sum_le_sum (s:=Finset.range m) (fun j _ => step j)
    rw [← mul_sum,← mul_sum,jkSave S m u hu g] at htotal
    have hL := (mul_le_mul_of_nonneg_left (jkLoss A m l) ht'.le).trans htotal
    have hcard : (E.card:ℝ) = (A.card:ℝ)+B.card := by
      exact_mod_cast (card_sdiff_add_card_eq_card hB).symm
    rw [hcard]
    apply le_of_mul_le_mul_left _ hm
    linarith only [hL,mul_le_mul_of_nonneg_left hloss ht'.le,
      mul_le_mul_of_nonneg_left hmass (show 0 ≤ C+1 by positivity)]

theorem jkDiscrete (F : W N) (hf : tempered F) : ∃ C : ℝ, 0 < C ∧
    ∀ (k L R : ℕ), (∀ i ≤ k, ∀ n ∈ F i, n.val ≤ R) → ∀ (g : ℕ → ℝ),
      (∀ x, 0 ≤ g x) → ∀ t : ℝ, 0 < t →
        t * (((Finset.range L).filter (fun x => ∃ i ≤ k, t < avgR F (fun n => g (x+n.val)) i)).card:ℝ) ≤
          C * ∑ n ∈ Finset.range (L+R), g n := by
  obtain ⟨h,C,hc,hc'⟩ := hf
  have ht (k : ℕ) : ((jkDiff F k).card:ℝ) ≤ C * (F k).card := by
    cases k with
    | zero => simp [jkDiff]; positivity
    | succ k => exact hc' k
  refine ⟨C+1,by positivity,?_⟩
  intro k L R hh g hg t ht'
  apply jkFinite F h C hc ht t ht' (k+1) g hg
  · intro x hx i hi n hn
    have h1 := mem_range.mp (mem_filter.mp hx).1
    have h2 := hh i (by omega) n hn
    exact mem_range.mpr (by omega)
  intro x hx
  obtain ⟨i,hi,hx'⟩ := (mem_filter.mp hx).2
  exact ⟨i,by omega,hx'⟩
theorem jkwInt {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (T : Y → Y)
    (ht : MeasurePreserving T μ μ) (f : Y → ℝ) (hf : Integrable f μ) (r : ℕ) :
    Integrable (fun x => ∑ n ∈ range r, f (T^[n] x)) μ ∧
    (∫ x, ∑ n ∈ range r, f (T^[n] x) ∂μ) = (r:ℝ) * ∫ x, f x ∂μ := by
  have h (n : ℕ) : Integrable (fun x => f (T^[n] x)) μ :=
    ((ht.iterate n).integrable_comp hf.aestronglyMeasurable).mpr hf
  refine ⟨integrable_finsetSum _ (fun n _ => h n), ?_⟩
  have eq (n : ℕ) : (∫ x, f (T^[n] x) ∂μ) = ∫ x, f x ∂μ := by
    have ha : AEStronglyMeasurable f (Measure.map T^[n] μ) := by
      rw [(ht.iterate n).map_eq]
      exact hf.aestronglyMeasurable
    rw [← integral_map (ht.iterate n).measurable.aemeasurable ha, (ht.iterate n).map_eq]
  rw [integral_finsetSum _ (fun n _ => h n)]
  simp only [eq, sum_const, card_range, nsmul_eq_mul]

theorem jkwTransfer {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : Y → Y) (ht : MeasurePreserving T μ μ) (g : Y → ℝ) (hg : Integrable g μ)
    (s : Set Y) (hs : NullMeasurableSet s μ) (C t : ℝ) (ht' : 0 < t)
    (R : ℕ) (hr : 0 < R)
    (hd : ∀ x, t * (∑ n ∈ range R, s.indicator (fun _ => (1:ℝ)) (T^[n] x)) ≤
      C * ∑ n ∈ range (R+R), g (T^[n] x)) :
    μ s ≤ ENNReal.ofReal (2 * C * (∫ x, g x ∂μ) / t) := by
  obtain ⟨hi,he⟩ := jkwInt μ T ht _ ((integrable_const (1:ℝ)).indicator₀ hs) R
  obtain ⟨hi',he'⟩ := jkwInt μ T ht g hg (R+R)
  have h := integral_mono (hi.const_mul t) (hi'.const_mul C) hd
  rw [integral_const_mul, integral_const_mul, he, he', integral_indicator₀ hs,
    setIntegral_const, smul_eq_mul, mul_one, Nat.cast_add] at h
  have hh : μ.real s ≤ 2 * C * (∫ x, g x ∂μ) / t := by
    rw [le_div_iff₀ ht']
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : (0:ℝ) < R)
    linarith only [h]
  exact (ENNReal.ofReal_toReal (measure_ne_top μ s)).symm.trans_le (ENNReal.ofReal_le_ofReal hh)

theorem jkWeak (F : W N) (hf : tempered F) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
      [IsProbabilityMeasure μ] (T : Y → Y), MeasurePreserving T μ μ →
      ∀ (g : Y → ℝ), Integrable g μ → (∀ x, 0 ≤ g x) → ∀ t : ℝ, 0 < t →
        μ {x | ∃ i, t < avgR F (fun n => g (T^[n.val] x)) i} ≤
          ENNReal.ofReal (C * (∫ x, g x ∂μ) / t) := by
  obtain ⟨C,hC,hd⟩ := jkDiscrete F hf
  refine ⟨2*C,by positivity,?_⟩
  intro Y _ μ _ T ht g hg hn t ht'
  let s (k : ℕ) := {x | ∃ i ≤ k, t < avgR F (fun n => g (T^[n.val] x)) i}
  have hmono : Monotone s := by
    rintro i j hij x ⟨n,hn,hx⟩
    exact ⟨n,hn.trans hij,hx⟩
  have heq : {x | ∃ i, t < avgR F (fun n => g (T^[n.val] x)) i} = ⋃ k, s k := by
    ext x
    constructor
    · rintro ⟨i,hi⟩
      exact Set.mem_iUnion.mpr ⟨i,i,le_rfl,hi⟩
    · intro hx
      obtain ⟨_,i,_,hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i,hi⟩
  rw [heq, hmono.measure_iUnion]
  refine iSup_le fun k => ?_
  have hs : NullMeasurableSet (s k) μ := by
    unfold s
    simp only [Set.ofPred_exists]
    refine NullMeasurableSet.iUnion fun i => ?_
    by_cases hi : i ≤ k
    case neg => simp [hi]
    simp only [hi, true_and]
    have ha : Integrable (fun x => avgR F (fun n => g (T^[n.val] x)) i) μ := by
      unfold avgR
      apply Integrable.div_const
      exact integrable_finsetSum _ fun n _ =>
        ((ht.iterate n.val).integrable_comp hg.aestronglyMeasurable).mpr hg
    exact nullMeasurableSet_lt aemeasurable_const ha.aemeasurable
  let B := (range (k+1)).biUnion F
  let R := B.sup (fun n => n.val) + 1
  have hr (i : ℕ) (hi : i ≤ k) (n : N) (hn : n ∈ F i) : n.val ≤ R :=
    (le_sup (s := B) (f := fun m => m.val)
      (mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),hn⟩)).trans (Nat.le_succ _)
  refine jkwTransfer μ T ht g hg (s k) hs C t ht' R (Nat.succ_pos _) ?_
  intro x
  have h := hd k R R hr (fun n => g (T^[n] x)) (fun n => hn _) t ht'
  rw [← sum_boole] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [Set.indicator,s,Set.mem_ofPred_eq]
  simp_rw [Nat.add_comm j, Function.iterate_add_apply]

theorem jkdProjection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : H →ₗᵢ[ℂ] H) (x : H) (B : Set H) (hB : Dense B)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ g h : H, S g = g ∧ h ∈ B ∧ ‖x - (g + (S h - h))‖ < δ := by
  let A := S.toLinearMap - LinearMap.id
  let V := LinearMap.range A
  have ha : Continuous A := S.continuous.sub continuous_id
  obtain ⟨y,hy,g,hg,hxy⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := V.topologicalClosure) x
  have ho : inner ℂ (S g - g) g = 0 :=
    (Submodule.mem_orthogonal _ _).mp hg (A g)
      (V.le_topologicalClosure (LinearMap.mem_range_self A g))
  rw [inner_sub_left, sub_eq_zero] at ho
  have hfix : S g = g := eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ)
    (S.norm_map g).le (by rw [ho, inner_self_eq_norm_sq])
  have hsub : (V : Set H) ⊆ closure (A '' B) := by
    rintro _ ⟨v,rfl⟩
    exact map_mem_closure ha (hB v) (Set.mapsTo_image A B)
  have hyv : y ∈ closure (A '' B) :=
    closure_minimal hsub isClosed_closure
      (show y ∈ closure (V : Set H) by rw [← Submodule.topologicalClosure_coe]; exact hy)
  obtain ⟨_,⟨h,hh,rfl⟩,hsmall⟩ := Metric.mem_closure_iff.mp hyv δ hd
  refine ⟨g,h,hfix,hh,?_⟩
  rw [hxy, show y + g - (g + (S h - h)) = y - (S h - h) by abel]
  rw [dist_eq_norm] at hsmall
  exact hsmall

theorem jkDense {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : Y → Y) (ht : MeasurePreserving T μ μ) (f : Y → ℂ) (hf : Integrable f μ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ g h : Y → ℂ, Integrable g μ ∧ (∀ᵐ x ∂μ, g (T x) = g x) ∧
      Integrable h μ ∧ (∃ M : ℝ, ∀ x, ‖h x‖ ≤ M) ∧
      (∫ x, ‖f x - (g x + (h (T x) - h x))‖ ∂μ) < ε := by
  have hδ := half_pos he
  have hf₁ := memLp_one_iff_integrable.mpr hf
  obtain ⟨b,hsmall,hb₁⟩ := hf₁.exists_simpleFunc_eLpNorm_sub_lt (by simp)
    (ENNReal.ofReal_pos.mpr hδ).ne'
  have hfb := (hf₁.sub hb₁).aestronglyMeasurable
  have he₁ : (∫ x, ‖(f - ⇑b) x‖ ∂μ) < ε/2 := by
    rw [integral_norm_eq_lintegral_eNorm hfb, ← eLpNorm_one_eq_lintegral_eNorm hfb]
    exact ENNReal.toReal_lt_of_lt_ofReal hsmall
  obtain ⟨M,hM⟩ := b.exists_forall_norm_le
  have hb₂ : MemLp b 2 μ :=
    MemLp.of_bound hb₁.aestronglyMeasurable M (Eventually.of_forall hM)
  let V := Lp ℂ 2 μ
  let S : V →ₗᵢ[ℂ] V := Lp.compMeasurePreservingₗᵢ ℂ T ht
  let x : V := hb₂.toLp b
  obtain ⟨g,h,hg,hh,he₂⟩ := jkdProjection S x (Lp.simpleFunc ℂ 2 μ : Set V)
    (Lp.simpleFunc.dense (by norm_num)) _ hδ
  let H : Lp.simpleFunc ℂ 2 μ := ⟨h,hh⟩
  let u := Lp.simpleFunc.toSimpleFunc H
  have hu : MemLp u 2 μ := Lp.simpleFunc.memLp H
  have hu' : ⇑u =ᵐ[μ] ⇑h := Lp.simpleFunc.toSimpleFunc_eq_toFun H
  have hgi := (Lp.memLp g).integrable (by norm_num)
  refine ⟨g,u,hgi,?_,hu.integrable (by norm_num),u.exists_forall_norm_le,?_⟩
  · have eq : ⇑(S g) =ᵐ[μ] ⇑g ∘ T := Lp.coeFn_compMeasurePreserving g ht
    rw [hg] at eq
    exact eq.symm
  let R : V := x - (g + (S h - h))
  have hR : (∫ p, ‖R p‖ ∂μ) < ε/2 := by
    have hr := (Lp.memLp R).aestronglyMeasurable
    rw [integral_norm_eq_lintegral_eNorm hr, ← eLpNorm_one_eq_lintegral_eNorm hr]
    refine lt_of_le_of_lt ?_ he₂
    rw [Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top R)
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hsq : ⇑(S h) =ᵐ[μ] ⇑h ∘ T := Lp.coeFn_compMeasurePreserving h ht
  have heq : (fun p => f p - (g p + (u (T p) - u p))) =ᵐ[μ] (f - ⇑b) + ⇑R := by
    filter_upwards [Lp.coeFn_sub x (g + (S h-h)), Lp.coeFn_add g (S h-h),
      Lp.coeFn_sub (S h) h, hb₂.coeFn_toLp, hsq, hu', ht.quasiMeasurePreserving.ae_eq_comp hu']
      with p h₁ h₂ h₃ h₄ h₅ h₆ h₇
    change x p = b p at h₄
    change u (T p) = h (T p) at h₇
    change f p - (g p + (u (T p) - u p)) = (f p - b p) + R p
    unfold R
    rw [h₁,Pi.sub_apply,h₂,Pi.add_apply,h₃,Pi.sub_apply,h₄,h₅,Function.comp_apply,h₇,h₆]
    abel
  have ha := (hf₁.sub hb₁).integrable le_rfl
  have hr := (Lp.memLp R).integrable (by norm_num)
  calc
    _ = ∫ p, ‖((f - ⇑b) + ⇑R) p‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [heq] with p hp
      exact congrArg (fun z : ℂ => ‖z‖) hp
    _ ≤ ∫ p, ‖(f - ⇑b) p‖ + ‖R p‖ ∂μ :=
      integral_mono (ha.add hr).norm (ha.norm.add hr.norm) fun p => norm_add_le _ _
    _ < ε := by rw [integral_add ha.norm hr.norm]; linarith only [he₁,hR]

theorem jkaLimit (u v : ℕ → ℂ)
    (h : ∀ᶠ j in atTop, ∀ᶠ i in atTop, ‖u i - v j‖ ≤ (1/2:ℝ)^j) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧ Tendsto v atTop (𝓝 (limUnder atTop u)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨j, hj, hs⟩ := (h.and (hpow.eventually_lt_const (half_pos he))).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp hj
    refine ⟨N, fun m hm n hn => ?_⟩
    refine (dist_triangle (u m) (v j) (u n)).trans_lt ?_
    rw [dist_comm (v j), dist_eq_norm_sub, dist_eq_norm_sub]
    linarith only [hN m hm, hN n hn, hs]
  have ht := hc.tendsto_limUnder
  refine ⟨ht, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [h, hpow.eventually_lt_const he] with j hj hs
  rw [dist_comm, dist_eq_norm_sub]
  exact (le_of_tendsto (ht.sub_const (v j)).norm hj).trans_lt hs

theorem jkaInt {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (u : ℕ → Y → ℂ)
    (hu : ∀ i, Integrable (u i) μ) (M : ℝ) (hm : ∀ i, (∫ x, ‖u i x‖ ∂μ) ≤ M)
    (g : Y → ℂ) (h : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) atTop (𝓝 (g x))) :
    Integrable g μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun i => (hu i).aestronglyMeasurable) h, ?_⟩
  have hbound (i : ℕ) : (∫⁻ x, ‖u i x‖ₑ ∂μ) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hu i)]
    exact ENNReal.ofReal_le_ofReal (hm i)
  calc
    (∫⁻ x, ‖g x‖ₑ ∂μ) = ∫⁻ x, liminf (fun i => ‖u i x‖ₑ) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [h] with x hx
      exact hx.eNorm.liminf_eq.symm
    _ ≤ liminf (fun i => ∫⁻ x, ‖u i x‖ₑ ∂μ) atTop :=
      lintegral_liminf_le' (fun i => (hu i).aestronglyMeasurable.aemeasurable.eNorm)
    _ ≤ ENNReal.ofReal M := liminf_le_of_frequently_le' (.of_forall hbound)
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem jkAe {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : Y → Y) (ht : MeasurePreserving T μ μ) (u : ℕ → Y → ℂ)
    (hu : ∀ i, Integrable (u i) μ) (M : ℝ) (hm : ∀ i, (∫ x, ‖u i x‖ ∂μ) ≤ M)
    (v : ℕ → Y → ℂ) (hv : ∀ j, ∀ᵐ x ∂μ, v j (T x) = v j x)
    (h : ∀ j : ℕ, μ {x | ¬ (∀ᶠ i in atTop, ‖u i x - v j x‖ ≤ (1/2:ℝ)^j)} ≤
      ENNReal.ofReal ((1/2:ℝ)^j)) :
    ∃ g : Y → ℂ, Integrable g μ ∧ (∀ᵐ x ∂μ, g (T x) = g x) ∧
      ∀ᵐ x ∂μ, Tendsto (fun i => u i x) atTop (𝓝 (g x)) := by
  let s (j : ℕ) := {x | ¬ (∀ᶠ i in atTop, ‖u i x - v j x‖ ≤ (1/2:ℝ)^j)}
  have hsum : (∑' j, μ (s j)) ≠ ⊤ := by
    have hs : (∑' j, μ (s j)) ≤ ∑' j : ℕ, ENNReal.ofReal ((1/2:ℝ)^j) :=
      tsum_le_tsum (fun j => h j)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two] at hs
    exact ne_of_lt (hs.trans_lt ENNReal.ofReal_lt_top)
  let g (x : Y) := limUnder atTop (fun i => u i x)
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) atTop (𝓝 (g x)) ∧
      Tendsto (fun j => v j x) atTop (𝓝 (g x)) := by
    filter_upwards [ae_eventually_notMem hsum] with x hx
    exact jkaLimit (fun i => u i x) (fun j => v j x) (hx.mono fun _ hj => not_not.mp hj)
  have hu' := hconv.mono (fun _ hx => hx.1)
  have hv' := hconv.mono (fun _ hx => hx.2)
  refine ⟨g, jkaInt μ u hu M hm g hu', ?_, hu'⟩
  filter_upwards [hv', ht.quasiMeasurePreserving.ae hv', ae_all_iff.mpr hv] with x hx htx he
  exact tendsto_nhds_unique htx (hx.congr fun j => (he j).symm)

theorem jkL1 {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (T : Y → Y)
    (ht : MeasurePreserving T μ μ) (F : W N) (hf : fol F)
    (f : Y → ℂ) (h : Integrable f μ) (i : ℕ) :
    Integrable (fun x => avr F (fun n => f (T^[n.val] x)) i) μ ∧
    (∫ x, ‖avr F (fun n => f (T^[n.val] x)) i‖ ∂μ) ≤ ∫ x, ‖f x‖ ∂μ := by
  have hi (n : N) : Integrable (fun x => f (T^[n.val] x)) μ :=
    ((ht.iterate n.val).integrable_comp h.aestronglyMeasurable).mpr h
  have he (n : N) : (∫ x, ‖f (T^[n.val] x)‖ ∂μ) = ∫ x, ‖f x‖ ∂μ := by
    have ha : AEStronglyMeasurable (fun x => ‖f x‖) (Measure.map T^[n.val] μ) := by
      rw [(ht.iterate n.val).map_eq]
      exact h.norm.aestronglyMeasurable
    rw [← integral_map (ht.iterate n.val).measurable.aemeasurable ha,(ht.iterate n.val).map_eq]
  have h1 : Integrable (fun x => avr F (fun n => f (T^[n.val] x)) i) μ :=
    (integrable_finsetSum (F i) fun n _ => hi n).div_const _
  have h2 : Integrable (fun x => (∑ n ∈ F i, ‖f (T^[n.val] x)‖) / ((F i).card : ℝ)) μ :=
    (integrable_finsetSum (F i) fun n _ => (hi n).norm).div_const _
  refine ⟨h1,(integral_mono h1.norm h2 (fun x => ?_)).trans ?_⟩
  · simp only [avr,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  · rw [integral_div,integral_finsetSum _ (fun n _ => (hi n).norm)]
    have hne : ((F i).card : ℝ) ≠ 0 := by exact_mod_cast (hf.1 i).card_pos.ne'
    simp only [he,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hne,le_refl]

theorem jkDiffLimit (F : W N) (hf : fol F) (b : N → ℂ) (M : ℝ) (hb : ∀ n, ‖b n‖ ≤ M) :
    Tendsto (avr F (fun n => b (n+1)-b n)) atTop (𝓝 0) := by
  have h := hf.2 1
  unfold stableShifts at h
  have hd : (fun a b : N => Classical.propDecidable (a=b)) = instDecidableEqPNat := Subsingleton.elim _ _
  rw [hd] at h
  apply squeeze_zero_norm _ (show Tendsto (fun i => gapSet (F i) ((F i).image (·+1)) * M)
    atTop (𝓝 0) by simpa using h.mul_const M)
  intro i
  let D := (F i).image (·+1)
  have he : ∑ n ∈ F i, b (n+1) = ∑ n ∈ D, b n :=
    (sum_image (fun _ _ _ _ e => add_right_cancel e)).symm
  have he' : Disjoint (F i \ D) (D \ F i) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hh (S : Finset N) : ‖∑ n ∈ S, b n‖ ≤ (S.card:ℝ)*M :=
    (norm_sum_le _ _).trans (by simpa only [nsmul_eq_mul] using sum_le_card_nsmul S (fun n => ‖b n‖) M (fun n _ => hb n))
  unfold avr gapSet
  rw [hd,sum_sub_distrib,he,norm_div,Complex.norm_natCast,div_mul_eq_mul_div,
    ← sum_sdiff_sub_sum_sdiff,card_union_of_disjoint he',Nat.cast_add,add_comm,add_mul]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hh _) (hh _)))
    (by positivity)

theorem jkGood {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : Y → Y) (ht : MeasurePreserving T μ μ) (F : W N) (hf : fol F)
    (g h : Y → ℂ) (hg : ∀ᵐ x ∂μ, g (T x) = g x) (M : ℝ) (hh : ∀ x, ‖h x‖ ≤ M) :
    ∀ᵐ x ∂μ, Tendsto (fun i => avr F
      (fun n => g (T^[n.val] x) + (h (T (T^[n.val] x)) - h (T^[n.val] x))) i) atTop (𝓝 (g x)) := by
  have he (n : ℕ) : ∀ᵐ x ∂μ, g (T^[n] x) = g x := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih,(ht.iterate n).quasiMeasurePreserving.ae hg] with x hx hx'
      rw [Function.iterate_succ_apply',hx',hx]
  filter_upwards [ae_all_iff.mpr he] with x hx
  have hl := (jkDiffLimit F hf (fun n => h (T^[n.val] x)) M (fun _ => hh _)).const_add (g x)
  rw [add_zero] at hl
  apply hl.congr'
  refine Eventually.of_forall fun i => ?_
  have hn : ((F i).card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hf.1 i).card_pos.ne'
  simp only [avr,hx,PNat.add_coe,show (1:N).val = 1 by rfl,Function.iterate_succ_apply',
    sum_add_distrib,sum_const,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hn]

theorem jkStep {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : Y → Y) (ht : MeasurePreserving T μ μ) (F : W N) (hf : tempered F)
    (f : Y → ℂ) (h : Integrable f μ) (δ : ℝ) (hd : 0 < δ) :
    ∃ g : Y → ℂ, (∀ᵐ x ∂μ, g (T x) = g x) ∧
      μ {x | ¬(∀ᶠ i in atTop, ‖avr F (fun n => f (T^[n.val] x)) i - g x‖ ≤ δ)} ≤
        ENNReal.ofReal δ := by
  obtain ⟨C,hC,hmax⟩ := jkWeak F hf
  obtain ⟨g,b,hg,hin,hb,⟨M,hM⟩,hsmall⟩ := jkDense μ T ht f h (δ*(δ/2)/C) (by positivity)
  let u (x : Y) := g x + (b (T x) - b x)
  let e (x : Y) := ‖f x - u x‖
  have hi : Integrable e μ :=
    (h.sub (hg.add (((ht.integrable_comp hb.aestronglyMeasurable).mpr hb).sub hb))).norm
  have hd' := half_pos hd
  have hl : μ {x | ∃ i, δ/2 < avgR F (fun n => e (T^[n.val] x)) i} ≤ ENNReal.ofReal δ := by
    refine (hmax μ T ht e hi (fun _ => norm_nonneg _) _ hd').trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ hd',mul_comm C]
    exact ((lt_div_iff₀ hC).mp hsmall).le
  refine ⟨g,hin,le_trans (measure_mono_ae ?_) hl⟩
  filter_upwards [jkGood μ T ht F hf.1 g b hin M hM] with x hx
  intro hbad
  by_contra hmax'
  apply hbad
  filter_upwards [Metric.tendsto_nhds.mp hx _ hd'] with i hi'
  have hne : avgR F (fun n => e (T^[n.val] x)) i ≤ δ/2 :=
    le_of_not_gt fun h' => hmax' ⟨i,h'⟩
  have htri : ‖avr F (fun n => f (T^[n.val] x)) i - avr F (fun n => u (T^[n.val] x)) i‖ ≤
      avgR F (fun n => e (T^[n.val] x)) i := by
    unfold avr avgR e
    rw [← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  rw [dist_eq_norm_sub] at hi'
  apply (norm_sub_le_norm_sub_add_norm_sub _ (avr F (fun n => u (T^[n.val] x)) i) _).trans
  exact (add_le_add (htri.trans hne) hi'.le).trans (by rw [add_halves])

theorem jkAll (F : W N) (hf : tempered F)
    {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : Y → Y) (ht : MeasurePreserving T μ μ) (f : Y → ℂ) (h : Integrable f μ) :
    ∃ g : Y → ℂ, Integrable g μ ∧ (∀ᵐ x ∂μ, g (T x) = g x) ∧
      ∀ᵐ x ∂μ, Tendsto (avr F (fun n => f (T^[n.val] x))) atTop (𝓝 (g x)) := by
  choose v hv hbad using fun j : ℕ => jkStep μ T ht F hf f h ((1/2:ℝ)^j) (by positivity)
  exact jkAe μ T ht (fun i x => avr F (fun n => f (T^[n.val] x)) i)
    (fun i => (jkL1 μ T ht F hf.1 f h i).1) _ (fun i => (jkL1 μ T ht F hf.1 f h i).2)
    v hv hbad

-- [NOTE] L1972-L1977: the names ν and μ refer to the one Borel probability measure
-- of the system. Invariance of the L¹ class means equality almost everywhere.
theorem prove_claim_41 : claim_41 := by
  intro F hf Y _ _ _ _ μ _ T ht f h
  exact jkAll F hf μ T ht f h

def jkLen (k : ℕ) := (k+1)*2^(k+3)

theorem jkModel :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (μ : Measure Y) (_ : IsProbabilityMeasure μ) (T : Y → Y) (A : Set Y),
      MeasurePreserving T μ μ ∧ MeasurableSet A ∧ μ A < 1 ∧
      ∀ x : Y, ∀ k : ℕ, ∃ r : ℕ, r < jkLen k ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ k+1 → T^[r+n] x ∈ A := by
  have hlen (k : ℕ) : NeZero (jkLen k) := ⟨by unfold jkLen; positivity⟩
  let Y := (k : ℕ) → ZMod (jkLen k)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let U : TopologicalSpace.PositiveCompacts Y := ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩
  let μ := Measure.addHaarMeasure U
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  let E (k : ℕ) (z : ZMod (jkLen k)) := {x : Y | x k = z}
  have hE (k : ℕ) (z : ZMod (jkLen k)) : MeasurableSet (E k z) :=
    (isClosed_eq (continuous_apply k) continuous_const).measurableSet
  have heq (k : ℕ) (z : ZMod (jkLen k)) : μ (E k z) = μ (E k 0) := by
    let b : Y := fun j => (z.val : ZMod (jkLen j))
    have hb : b k = z := ZMod.natCast_zmod_val z
    have he : (b + ·) ⁻¹' E k z = E k 0 := by
      ext x
      change b k + x k = z ↔ x k = 0
      rw [hb, add_eq_left]
    rw [← (measurePreserving_add_left μ b).measure_preimage (hE k z).nullMeasurableSet, he]
  have mass (k : ℕ) : (jkLen k : ℝ≥0∞) * μ (E k 0) = 1 := by
    have hd : Pairwise (Function.onFun Disjoint (E k)) := by
      intro z t h
      exact Set.disjoint_left.mpr fun _ hz ht => h (Eq.trans (Eq.symm hz) ht)
    have hall : (⋃ z, E k z) = Set.univ := Set.eq_univ_of_forall fun x =>
      Set.mem_iUnion.mpr ⟨x k,rfl⟩
    have hm := measure_iUnion (μ := μ) hd (hE k)
    rw [hall,measure_univ,tsum_fintype] at hm
    simpa only [heq, sum_const, card_univ, ZMod.card, nsmul_eq_mul] using hm.symm
  let B (k : ℕ) := ⋃ i : Fin (k+1), E k (i.val + 1)
  have bound (k : ℕ) : μ (B k) ≤ (2⁻¹ : ℝ≥0∞)^k * (2⁻¹ : ℝ≥0∞)^3 := by
    refine (measure_iUnion_fintype_le μ (fun i : Fin (k+1) => E k (i.val + 1))).trans ?_
    simp only [heq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : (2:ℝ≥0∞)^(k+3) * (((k+1:ℕ):ℝ≥0∞) * μ (E k 0)) = 1 := by
      rw [← mul_assoc, mul_comm ((2:ℝ≥0∞)^(k+3)), ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2),
        ← Nat.cast_pow, ← Nat.cast_mul]
      exact mass k
    rw [← pow_add, ← ENNReal.inv_pow,
      ← ENNReal.inv_mul_cancel_left (by positivity : (2:ℝ≥0∞)^(k+3) ≠ 0) (by finiteness)
        (b := ((k+1:ℕ):ℝ≥0∞) * μ (E k 0)), hm, mul_one]
  let T (x : Y) := 1 + x
  refine ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,μ,inferInstance,
    T,⋃ k, B k, measurePreserving_add_left μ 1, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun i => hE k _
  · refine (measure_iUnion_le B).trans_lt ((tsum_le_tsum bound).trans_lt ?_)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, pow_succ' _ 2,
      ENNReal.mul_inv_cancel_left (by norm_num) (by finiteness), ← ENNReal.inv_pow,
      ENNReal.inv_lt_one]
    norm_num
  intro x k
  let r := (-x k).val
  refine ⟨r,ZMod.val_lt _,?_⟩
  intro n hn hn'
  have iter (m : ℕ) : T^[m] x k = (m : ZMod (jkLen k)) + x k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change 1 + T^[m] x k = _
      rw [ih, Nat.cast_succ, add_comm (m : ZMod (jkLen k)) 1, add_assoc]
  refine Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨⟨n-1,by omega⟩,?_⟩⟩
  change T^[r+n] x k = ((n-1 : ℕ) : ZMod (jkLen k)) + 1
  have hr : (r : ZMod (jkLen k)) = -x k := ZMod.natCast_zmod_val _
  rw [iter, Nat.cast_add, hr, Nat.cast_sub hn, Nat.cast_one]
  abel

theorem jkWindows : ∃ F : W N, fol F ∧ ∀ k : ℕ, ∀ r : ℕ, r < jkLen k →
    ∃ i : ℕ, k ≤ i ∧ ∀ n ∈ F i, r < n.val ∧ n.val ≤ r + (k+1) := by
  let B (k : ℕ) := ∑ j ∈ range k, jkLen j
  have hB (k : ℕ) : B (k+1) = B k + jkLen k := sum_range_succ _ _
  have hm : StrictMono B := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [hB]
    exact lt_add_of_pos_right _ (show 0 < jkLen k by unfold jkLen; positivity)
  let d (i : ℕ) := Nat.findGreatest (fun k => B k ≤ i) i
  let a (i : ℕ) := i - B (d i)
  let b (i : ℕ) := a i + (d i + 1)
  have ht : Tendsto (fun i => b i - a i) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (B k)] with i hi
    have hki : k ≤ i := (hm.id_le k).trans hi
    have hkd : k ≤ d i := Nat.le_findGreatest hki hi
    simp only [b,Nat.add_sub_cancel_left]
    exact hkd.trans (Nat.le_succ _)
  refine ⟨_,prove_claim_51 a b (fun i => lt_add_of_pos_right _ (Nat.succ_pos _)) ht,?_⟩
  intro k r hr
  have hki : k ≤ B k + r := (hm.id_le k).trans (Nat.le_add_right _ _)
  have hd : d (B k + r) = k := by
    refine Nat.findGreatest_eq_iff.mpr ⟨hki,fun _ => Nat.le_add_right _ _,?_⟩
    intro n hn _
    have hlt : B k + r < B (k+1) := by rw [hB]; exact Nat.add_lt_add_left hr _
    exact not_le.mpr (hlt.trans_le (hm.monotone hn))
  have ha : a (B k + r) = r := by unfold a; rw [hd, Nat.add_sub_cancel_left]
  refine ⟨B k + r,hki,?_⟩
  intro n hn
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  simp only [mem_Ico, b, ha, hd] at hj
  exact ⟨Nat.succ_le_succ hj.1,hj.2⟩

theorem jkFail : ∃ F, fol F ∧ ¬ ergodicLimit F := by
  obtain ⟨F, hf, hw⟩ := jkWindows
  refine ⟨F, hf, ?_⟩
  intro hlim
  obtain ⟨Y, _, _, _, _, μ, _, T, A, ht, ha, hμ, hx⟩ := jkModel
  let f : CF Y := A.indicator (fun _ => (1 : ℂ))
  have hfi : Integrable f μ := (integrable_const _).indicator ha
  obtain ⟨g, _, _, hg⟩ := hlim Y μ T ht f hfi
  let b (n : N) (x : Y) := f (T^[n.val] x)
  let u (i : ℕ) (x : Y) := avr F (fun n => b n x) i
  have hne (i : ℕ) : ((F i).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_ne_zero.mpr (hf.1 i))
  have hfreq (x : Y) : ∃ᶠ i in atTop, u i x ∈ ({1} : Set ℂ) := by
    apply frequently_atTop.mpr
    intro k
    obtain ⟨r, hr, hr'⟩ := hx x k
    obtain ⟨i, hi, hi'⟩ := hw k r hr
    refine ⟨i, hi, ?_⟩
    have hone (n : N) (hn : n ∈ F i) : b n x = 1 := by
      obtain ⟨hlt, hle⟩ := hi' n hn
      have hmem := hr' (n.val - r) (by omega) (by omega)
      rw [Nat.add_sub_of_le hlt.le] at hmem
      exact Set.indicator_of_mem hmem _
    change (∑ n ∈ F i, b n x) / ((F i).card : ℂ) = 1
    rw [sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one, div_self (hne i)]
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) atTop (𝓝 1) := by
    filter_upwards [hg] with x h
    have he : g x = 1 := isClosed_singleton.mem_of_frequently_of_tendsto (hfreq x) h
    rw [← he]
    exact h
  have hbi (n : N) : Integrable (b n) μ :=
    (ht.iterate n.val).integrable_comp_of_integrable hfi
  have hui (i : ℕ) : Integrable (u i) μ :=
    (integrable_finsetSum (F i) (f := b) (fun n _ => hbi n)).div_const _
  have hub (i : ℕ) : ∀ᵐ x ∂μ, ‖u i x‖ ≤ 1 := by
    apply Eventually.of_forall
    intro x
    change ‖(∑ n ∈ F i, b n x) / ((F i).card : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_natCast]
    apply div_le_one_of_le₀ _ (by positivity)
    have hb (n : N) (_ : n ∈ F i) : ‖b n x‖ ≤ 1 := by
      by_cases hn : T^[n.val] x ∈ A <;> simp [b, f, hn]
    simpa using norm_sum_le_of_le (F i) (n := fun _ => 1) hb
  have hv := tendsto_integral_of_dominated_convergence (F := u) (f := fun _ => (1 : ℂ))
    (fun _ => 1) (fun i => (hui i).aestronglyMeasurable) (integrable_const _) hub hconv
  have hbint (n : N) : (∫ x, b n x ∂μ) = (μ.real A : ℂ) := by
    have htp := ht.iterate n.val
    have hmeas : AEStronglyMeasurable f (μ.map T^[n.val]) := by
      rw [htp.map_eq]
      exact hfi.aestronglyMeasurable
    unfold b
    rw [← integral_map htp.measurable.aemeasurable hmeas, htp.map_eq]
    simp [f, integral_indicator_const _ ha, Complex.real_smul]
  have huint (i : ℕ) : (∫ x, u i x ∂μ) = (μ.real A : ℂ) := by
    unfold u avr
    rw [integral_div, integral_finsetSum (F i) (f := b) (fun n _ => hbi n)]
    simp_rw [hbint]
    rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (hne i)]
  simp_rw [huint] at hv
  have he : (μ.real A : ℂ) = 1 := by
    simpa using tendsto_nhds_unique tendsto_const_nhds hv
  have hlt : μ.real A < 1 := by
    simpa [Measure.real_def] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ A) ENNReal.one_ne_top).mpr hμ
  exact hlt.ne (Complex.ofReal_eq_one.mp he)

theorem prove_claim_68 : claim_68 := by
  refine ⟨jkFail,?_⟩
  intro F hf
  obtain ⟨B,hB,ht⟩ := prove_claim_69 F hf
  exact ⟨B,hB,prove_claim_41 B ht⟩

end Sub.S11025
