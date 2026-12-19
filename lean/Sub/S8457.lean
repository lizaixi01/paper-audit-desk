import Mathlib
import Audit.A2687

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8457

open Audit.A2687

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

variable {E : Set ℝ} {s t r R x y : ℝ}

structure ThinCover (t : ℝ) (E : Set ℝ) where
  center : ℕ → ℝ
  radius : ℕ → ℝ
  pos : ∀ i, 0 < radius i
  covers : ∀ x ∈ E, ∃ i, dist x (center i) ≤ radius i
  total : (∑' i, ENNReal.ofReal ((radius i)^t)) ≤ ENNReal.ofReal (((1/4:ℝ)^t)/16)

lemma cover_exists (ht : 0 < t) (hz : Measure.hausdorffMeasure t E = 0) :
    Nonempty (ThinCover t E) := by
  let ε := ((1/4:ℝ)^t)/32
  have he : 0 < ε := by unfold ε; positivity
  have hu := ENNReal.ofReal_pos.mpr he
  rw [Measure.hausdorffMeasure_apply] at hz
  have hh := (le_iSup₂ (f:=fun r : ℝ≥0∞ => fun _ : 0 < r =>
    ⨅ (U : ℕ → Set ℝ) (_ : E ⊆ ⋃ i, U i) (_ : ∀ i, ediam (U i) ≤ r),
    ∑' i, ⨆ _ : (U i).Nonempty, ediam (U i)^t) 1 one_pos)
  rw [hz] at hh
  obtain ⟨U,hU,_,hs⟩ := by simpa only [iInf_lt_iff] using hh.trans_lt hu
  obtain ⟨d,hd,hd'⟩ := ENNReal.exists_pos_sum_of_countable hu.ne' ℕ
  let w (i : ℕ) : ℝ≥0∞ := (⨆ _ : (U i).Nonempty, ediam (U i)^t) + d i
  have hw : (∑' i, w i) ≤ ENNReal.ofReal (((1/4:ℝ)^t)/16) := by
    unfold w
    rw [tsum_add]
    apply (add_le_add hs.le hd'.le).trans_eq
    rw [← ENNReal.ofReal_add he.le he.le]
    congr 1
    unfold ε
    ring
  have hne (i) : w i ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_tsum w i).trans hw)
  have hp (i) : 0 < (w i).toReal := ENNReal.toReal_pos
    (ne_of_gt (lt_of_lt_of_le (ENNReal.coe_pos.mpr (hd i)) (le_add_self))) (hne i)
  let c (i : ℕ) := Classical.epsilon fun a => a ∈ U i
  let b (i : ℕ) := (w i).toReal ^ t⁻¹
  refine ⟨⟨c,b,fun i => Real.rpow_pos_of_pos (hp _) _,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hU hx)
    have hn : (U i).Nonempty := ⟨x,hi⟩
    have hc : c i ∈ U i := Classical.epsilon_spec hn
    have hdist := edist_le_ediam_of_mem hi hc
    have hcost : edist x (c i) ^ t ≤ w i :=
      (ENNReal.rpow_le_rpow hdist ht.le).trans ((le_iSup (fun _ : (U i).Nonempty =>
        ediam (U i)^t) hn).trans le_self_add)
    have hr := ENNReal.toReal_mono (hne i) hcost
    rw [← ENNReal.toReal_rpow,edist_dist,ENNReal.toReal_ofReal dist_nonneg] at hr
    refine ⟨i,?_⟩
    rw [← Real.rpow_le_rpow_iff dist_nonneg (Real.rpow_pos_of_pos (hp i) t⁻¹).le ht]
    rwa [Real.rpow_inv_rpow (hp i).le ht.ne']
  refine le_trans (tsum_le_tsum (g:=w) (fun i => ?_)) hw
  unfold b
  rw [Real.rpow_inv_rpow (hp i).le ht.ne',ENNReal.ofReal_toReal (hne i)]

variable (W : ThinCover t E)

noncomputable def ThinCover.atoms : Measure ℝ :=
  Measure.sum fun i => ENNReal.ofReal ((W.radius i)^t) • Measure.dirac (W.center i)

lemma ThinCover.finite : IsFiniteMeasure W.atoms := by
  constructor
  rw [ThinCover.atoms,Measure.sum_apply_of_countable]
  simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact W.total.trans_lt ENNReal.ofReal_lt_top

lemma power_limit (hs : 0 < s) :
    Tendsto (fun r : ℝ => r^s) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_rpow_const hs.le).continuousWithinAt
    (x:=(0:ℝ)) (s:=Set.Ioi 0)
  simpa only [ContinuousWithinAt,Real.zero_rpow hs.ne'] using h

def LocalBudget (μ : Measure ℝ) (x s t : ℝ) :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, μ (closedBall x (4*r^s)) ≤ ENNReal.ofReal (r^t/16)

-- A finite measure has bounded upper density at almost every point.
lemma budget_ae (μ : Measure ℝ) [IsFiniteMeasure μ] (ht : 0 < t) (hs : t < s) :
    ∀ᵐ x : ℝ, LocalBudget μ x s t := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume,μ.rnDeriv_lt_top volume] with x h hfin
  obtain ⟨K,hK,hK'⟩ := exists_between hfin
  have hp : 0 < K.toReal :=
    ENNReal.toReal_pos (ne_of_gt (zero_le.trans_lt hK)) hK'.ne
  have hv : Tendsto (fun r : ℝ => 4*r^s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using (power_limit (ht.trans hs)).const_mul 4
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < 4*r^s
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hr _)
  unfold LocalBudget
  filter_upwards [(h.comp hv).eventually_lt_const hK,
    (power_limit (sub_pos.mpr hs)).eventually_lt_const
      (show 0 < 1/(128*K.toReal) by positivity),self_mem_nhdsWithin] with r h1 h2 hr
  have hr' : 0 < r := hr
  have hx : μ (closedBall x (4*r^s)) / volume (closedBall x (4*r^s)) ≤ K := h1.le
  rw [Real.volume_closedBall,ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
    (by positivity)).ne' ENNReal.ofReal_ne_top] at hx
  apply hx.trans
  rw [← ENNReal.ofReal_toReal hK'.ne,← ENNReal.ofReal_mul hp.le]
  apply ENNReal.ofReal_le_ofReal
  have he := (lt_div_iff₀ (by positivity : 0 < 128*K.toReal)).mp h2
  rw [show r^s = r^(s-t)*r^t by rw [← Real.rpow_add hr',sub_add_cancel]]
  linarith [mul_le_mul_of_nonneg_right he.le (Real.rpow_nonneg hr'.le t)]

def ThinCover.active (x R : ℝ) (i : ℕ) :=
  dist x (W.center i) ≤ R+W.radius i

noncomputable def ThinCover.item (x R : ℝ) (i : ℕ) : ℝ≥0∞ :=
  if W.active x R i then ENNReal.ofReal (W.radius i ^ t) else 0

def ThinCover.good (x R : ℝ) := 0 < R ∧
  (∑' i, W.item x R i) ≤ ENNReal.ofReal (R^t/16)

lemma ThinCover.strict_size (ht : 0 < t) (h : W.good x R) {i : ℕ}
    (hi : W.active x R i) : W.radius i < R := by
  have hb := (le_tsum (W.item x R) i).trans h.2
  have hp := W.pos i
  have hr := Real.rpow_pos_of_pos h.1 t
  rw [ThinCover.item,ite_eq_left hi,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  exact (Real.rpow_lt_rpow_iff hp.le h.1.le ht).mp (by linarith)

noncomputable def ThinCover.forbidden (x R : ℝ) :=
  ⋃ i : ℕ, if W.active x R i then closedBall (W.center i) (3*W.radius i) else ∅

lemma ThinCover.small_forbidden (ht : 0 < t) (ht' : t < 1) (h : W.good x R) :
    volume (W.forbidden x R) < volume (closedBall x (R/2)) := by
  let c := 6*R^(1-t)
  have hr := h.1
  have hc : 0 < c := by unfold c; positivity
  have hi (i : ℕ) : volume (if W.active x R i then closedBall (W.center i)
      (3*W.radius i) else ∅) ≤ ENNReal.ofReal c * W.item x R i := by
    unfold ThinCover.item
    split_ifs with hv
    · rw [Real.volume_closedBall,← ENNReal.ofReal_mul hc.le]
      apply ENNReal.ofReal_le_ofReal
      have hp := W.pos i
      have hl := Real.rpow_le_rpow hp.le (W.strict_size ht h hv).le (sub_nonneg.mpr ht'.le)
      have he : W.radius i ^ (1-t)*W.radius i ^ t = W.radius i := by
        rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
      unfold c
      linarith [mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hp.le t)]
    simp
  unfold ThinCover.forbidden
  refine ((measure_iUnion_le _).trans (tsum_le_tsum hi)).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (zero_le : 0 ≤ ENNReal.ofReal c))
  rw [Real.volume_closedBall,← ENNReal.ofReal_mul hc.le,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have he : R^(1-t)*R^t=R := by rw [← Real.rpow_add hr,sub_add_cancel,Real.rpow_one]
  unfold c
  linarith

lemma ThinCover.interior_point (ht : 0 < t) (ht' : t < 1) (h : W.good x R)
    {P : ℝ → Prop} (hP : ∀ᵐ y, P y) :
    ∃ y, dist y x ≤ R/2 ∧ P y ∧ ∀ i, W.active x R i → 3*W.radius i < dist y (W.center i) := by
  by_contra! hn
  apply (W.small_forbidden ht ht' h).not_ge
  refine measure_mono_ae ?_
  filter_upwards [hP] with y hy
  intro hyx
  obtain ⟨i,hi,he⟩ := hn y hyx hy
  exact Set.mem_iUnion.mpr ⟨i,by rw [ite_eq_left hi]; exact he⟩

abbrev Windows := ℕ → ℝ → ℝ → Prop

def frequent (H : Windows) (s y : ℝ) :=
  ∀ n : ℕ, ∀ d : ℝ, 0 < d → ∃ z r, H n z r ∧ 0 < r ∧ r < d ∧ dist y z ≤ r^s

variable {H : Windows}

lemma ThinCover.descend (ht : 0 < t) (hs : t < s) (hs' : s < 1) (h : W.good x R)
    (hH : ∀ᵐ y, frequent H s y) (n : ℕ) :
    ∃ z r, W.good z r ∧ H n z r ∧ closedBall z r ⊆ closedBall x R ∧ r < W.radius n := by
  have : IsFiniteMeasure W.atoms := W.finite
  obtain ⟨y,hy,⟨hf,hb⟩,hfar⟩ :=
    W.interior_point ht (hs.trans hs') h (hH.and (budget_ae W.atoms ht hs))
  have hR := h.1
  have ha : ∀ᶠ r : ℝ in 𝓝[>] 0, W.atoms (closedBall y (4*r^s)) ≤
      ENNReal.ofReal (r^t/16) ∧ r^s < R/4 ∧ r < W.radius n ∧ r < 1 := by
    filter_upwards [hb,(power_limit (ht.trans hs)).eventually_lt_const
      (show 0<R/4 by positivity),eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (W.pos n)),eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))] with r h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp ha
  obtain ⟨z,r,hz,hr,hrδ,hd⟩ := hf n δ hδ
  obtain ⟨hbudget,hrR,hrn,hr1⟩ := hsub
    (show r ∈ ball 0 δ ∩ Set.Ioi (0:ℝ) from
      ⟨by simpa [mem_ball,Real.dist_eq,abs_of_pos hr],hr⟩)
  have hrs : r ≤ r^s := Real.self_le_rpow_of_le_one hr.le hr1.le hs'.le
  have hzx : dist z x + r ≤ R := by linarith [dist_triangle z y x,dist_comm z y]
  refine ⟨z,r,⟨hr,?_⟩,hz,?_,hrn⟩
  · apply le_trans _ hbudget
    rw [ThinCover.atoms,Measure.sum_apply_of_countable]
    refine tsum_le_tsum fun i => ?_
    rw [ThinCover.item]
    split_ifs with hi
    · have hzi : dist z (W.center i) ≤ r+W.radius i := hi
      have hai : W.active x R i := by
        unfold ThinCover.active
        linarith [dist_triangle x z (W.center i),dist_comm x z]
      have hmem : W.center i ∈ closedBall y (4*r^s) := by
        rw [mem_closedBall,dist_comm]
        linarith [hfar i hai,dist_triangle y z (W.center i),Real.rpow_pos_of_pos hr s]
      rw [smul_apply,Measure.dirac_apply_of_mem hmem,smul_eq_mul,mul_one]
    exact zero_le
  · intro v hv
    rw [mem_closedBall] at hv ⊢
    linarith [dist_triangle v z x]

lemma follow {A : Type} (a : A) (Q : ℕ → A → A → Prop)
    (step : ∀ n x, ∃ y, Q n x y) : ∃ f : ℕ → A, f 0 = a ∧ ∀ n, Q n (f n) (f (n+1)) := by
  choose g hg using step
  let f (n : ℕ) : A := Nat.rec (motive:=fun _ => A) a g n
  exact ⟨f,rfl,fun n => hg n (f n)⟩

lemma transfer (ht : 0 < t) (hs : t < s) (hs' : s < 1)
    (hH : ∀ᵐ y, frequent H s y)
    (hE : ∀ x ∈ Set.Icc (0:ℝ) 1, (∀ n, ∃ z r, H n z r ∧ x ∈ closedBall z r) → x ∈ E) :
    ENNReal.ofReal t ≤ dimH E := by
  by_contra! h
  have h0 : Measure.hausdorffMeasure t E = 0 := by
    apply hausdorffMeasure_of_dimH_lt (d:=⟨t,ht.le⟩)
    rw [ENNReal.ofReal_eq_coe_nnreal ht.le] at h
    exact h
  obtain ⟨W⟩ := cover_exists ht h0
  let State := {p : ℝ × ℝ // W.good p.1 p.2}
  have hinit : W.good (1/2) (1/4) := by
    refine ⟨by norm_num,le_trans (tsum_le_tsum ?_) W.total⟩
    intro i
    rw [ThinCover.item]
    split_ifs <;> simp
  let start : State := ⟨(1/2,1/4),hinit⟩
  have step (n : ℕ) (a : State) : ∃ b : State, H n b.val.1 b.val.2 ∧
      closedBall b.val.1 b.val.2 ⊆ closedBall a.val.1 a.val.2 ∧ b.val.2 < W.radius n := by
    obtain ⟨z,r,hg,hh⟩ := W.descend ht hs hs' a.property hH n
    exact ⟨⟨(z,r),hg⟩,hh⟩
  obtain ⟨P,hstart,hn⟩ := follow start (fun n a b => H n b.val.1 b.val.2 ∧
    closedBall b.val.1 b.val.2 ⊆ closedBall a.val.1 a.val.2 ∧ b.val.2 < W.radius n) step
  have hp (n : ℕ) : W.good (P n).val.1 (P n).val.2 := (P n).property
  let I (n : ℕ) := closedBall (P n).val.1 (P n).val.2
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I
    (fun i => (hn i).2.1) (fun i => ⟨_,mem_closedBall_self (hp i).1.le⟩)
    (isCompact_closedBall _ _) (fun _ => isClosed_closedBall)
  have hv (n) := Set.mem_iInter.mp hx n
  have hxi : x ∈ Set.Icc (0:ℝ) 1 := by
    have hh := hv 0
    unfold I at hh
    rw [hstart] at hh
    change x ∈ closedBall (1/2:ℝ) (1/4) at hh
    rw [mem_closedBall,Real.dist_eq,abs_le] at hh
    constructor <;> linarith
  have hxe := hE x hxi (fun n => ⟨(P (n+1)).val.1,(P (n+1)).val.2,(hn n).1,hv _⟩)
  obtain ⟨i,hi⟩ := W.covers x hxe
  have ha : W.active (P (i+1)).val.1 (P (i+1)).val.2 i := by
    have h1 := mem_closedBall.mp (hv (i+1))
    unfold ThinCover.active
    exact (dist_triangle _ x _).trans (add_le_add ((dist_comm _ _).trans_le h1) hi)
  exact (W.strict_size ht (hp (i+1)) ha).not_ge (hn i).2.2.le

variable {ψ : ℕ → ℝ}

noncomputable def rad (ψ : ℕ → ℝ) (q : ℕ) := ψ q / q

def Small (ψ : ℕ → ℝ) := ∀ q, ψ q ∈ Set.Icc (0:ℝ) (1/2)

lemma rad_nonneg (h : Small ψ) (q : ℕ) : 0 ≤ rad ψ q :=
  div_nonneg (h q).1 (Nat.cast_nonneg _)

lemma rad_small (h : Small ψ) {q : ℕ} (_hq : 0 < q) :
    2*rad ψ q ≤ 1/(q:ℝ) := by
  rw [rad,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [(h q).2]) (Nat.cast_nonneg _)

lemma unbounded_q {S : Set (ℤ × ℕ)} (hs : S ⊆ solutionsLe ψ x) (h : S.Infinite) (N : ℕ) :
    ∃ (a : ℤ) (q : ℕ), N < q ∧ (a,q) ∈ S := by
  classical
  let T (q : ℕ) := (Finset.Icc ⌈x*q-ψ q⌉ ⌊x*q+ψ q⌋).image (fun a : ℤ => (a,q))
  by_contra! he
  apply h
  refine ((Finset.range (N+1)).biUnion T).finite_toSet.subset ?_
  rintro ⟨a,q⟩ ha
  obtain ⟨hq,hg,hh⟩ := hs ha
  change 0 < q at hq
  change Int.gcd a q = 1 at hg
  change |x-(a:ℝ)/q| ≤ ψ q/q at hh
  have hn : q ≤ N := le_of_not_gt (fun h' => he a q h' ha)
  have hp : (0:ℝ) < q := by positivity
  have h1 := (abs_le.mp hh)
  have hl := mul_le_mul_of_nonneg_right h1.1 hp.le
  have hu := mul_le_mul_of_nonneg_right h1.2 hp.le
  rw [neg_mul,sub_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at hl
  rw [sub_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at hu
  refine Finset.mem_biUnion.mpr ⟨q,Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩,rfl⟩⟩
  · linarith
  · linarith

def targets (ψ : ℕ → ℝ) : Windows := fun n z r =>
  ∃ (a : ℤ) (q : ℕ), n < q ∧ Int.gcd a q = 1 ∧ z=(a:ℝ)/q ∧ r=rad ψ q

lemma in_target (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ n, ∃ z r, targets ψ n z r ∧ x ∈ closedBall z r) : x ∈ printedA ψ := by
  refine ⟨hx,?_⟩
  intro hn
  obtain ⟨N,hN⟩ := (hn.image Prod.snd).bddAbove
  obtain ⟨z,r,⟨a,q,hq,hg,rfl,rfl⟩,hh⟩ := h N
  rw [mem_closedBall,Real.dist_eq] at hh
  exact hq.not_ge (hN (show q ∈ Prod.snd '' solutionsLe ψ x from
    ⟨(a,q),⟨Nat.zero_lt_of_lt hq,hg,hh⟩,rfl⟩))

noncomputable def enlarged (ψ : ℕ → ℝ) (s : ℝ) (q : ℕ) :=
  (q:ℝ) * rad ψ q ^ s

lemma inflated_frequent (hp : Small ψ) (hs : 0 < s) (h : (solutions (enlarged ψ s) y).Infinite) :
    frequent (targets ψ) s y := by
  intro n d hd
  obtain ⟨m,hm⟩ := exists_nat_gt (1/d)
  have hh : solutions (enlarged ψ s) y ⊆ solutionsLe (enlarged ψ s) y :=
    fun _ he => ⟨he.1,he.2.1,he.2.2.le⟩
  obtain ⟨a,q,hq,hmem⟩ := unbounded_q hh h (max n m)
  have hg : Int.gcd a q = 1 := hmem.2.1
  have he : |y-(a:ℝ)/q| < enlarged ψ s q / q := hmem.2.2
  have hq0 : 0 < q := by omega
  have hq' : (0:ℝ) < q := by positivity
  rw [enlarged,mul_div_cancel_left₀ _ hq'.ne'] at he
  have hsmall : rad ψ q < d := by
    have hu : 1/d < (q:ℝ) := hm.trans (Nat.cast_lt.mpr (show m<q by omega))
    have hv : 1/(q:ℝ) < d := by
      rw [div_lt_iff₀ hq',mul_comm]
      exact (div_lt_iff₀ hd).mp hu
    linarith [rad_small hp hq0]
  refine ⟨_,_,⟨a,q,by omega,hg,rfl,rfl⟩,?_,hsmall,by rw [Real.dist_eq]; exact he.le⟩
  by_contra! hn
  rw [le_antisymm hn (rad_nonneg hp q),Real.zero_rpow hs.ne'] at he
  exact (abs_nonneg _).not_gt he

def nums (q : ℕ) := (Finset.Ico 1 (1+q)).filter q.Coprime
abbrev Labels := Σ n : ℕ, ↥(nums (n+1))

noncomputable def tailBalls (ψ : ℕ → ℝ) (N : ℕ) (p : Labels) : Set ℝ :=
  if N ≤ p.1 then closedBall ((p.2.val:ℝ)/(↑(p.1+1:ℕ):ℝ)) (rad ψ (p.1+1)) else ∅

lemma tail_covers (h : Small ψ) (N : ℕ) : printedA ψ ⊆ ⋃ p, tailBalls ψ N p := by
  rintro x ⟨hx,he⟩
  obtain ⟨a,q,hq,ha⟩ := unbounded_q (Set.Subset.refl _) he (N+1)
  have hq' : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hg : Int.gcd a q = 1 := ha.2.1
  have hh : |x - (a:ℝ)/q| ≤ ψ q / q := ha.2.2
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have hl' := mul_le_mul_of_nonneg_right hl hq'.le
  have hu' := mul_le_mul_of_nonneg_right hu hq'.le
  rw [neg_mul,sub_mul,div_mul_cancel₀ _ hq'.ne',div_mul_cancel₀ _ hq'.ne'] at hl'
  rw [sub_mul,div_mul_cancel₀ _ hq'.ne',div_mul_cancel₀ _ hq'.ne'] at hu'
  have hp : -1 < (a:ℝ) := by linarith [(h q).2,mul_nonneg hx.1 hq'.le]
  have hhi : (a:ℝ) < q+1 := by linarith [(h q).2,mul_le_mul_of_nonneg_right hx.2 hq'.le]
  have hpos : 0 ≤ a := by
    have : (-1:ℤ) < a := by exact_mod_cast hp
    omega
  have hi : a < (q:ℤ)+1 := by exact_mod_cast hhi
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz] at hg
    simp at hg
    omega
  have hnum : a.toNat ∈ nums q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,← Int.gcd_natCast_natCast,
      Int.toNat_of_nonneg hpos,hg]
  cases q with
  | zero => omega
  | succ n =>
    refine Set.mem_iUnion.mpr ⟨⟨n,⟨a.toNat,hnum⟩⟩,?_⟩
    rw [tailBalls,ite_eq_left (by dsimp; omega),mem_closedBall,Real.dist_eq]
    have hc : (a.toNat:ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg hpos
    change |x - (a.toNat:ℝ)/(↑(n+1:ℕ):ℝ)| ≤ _
    rwa [hc]

lemma tail_diam (N : ℕ) (p : Labels) :
    ediam (tailBalls ψ N p) ≤ ENNReal.ofReal (2*rad ψ (p.1+1)) := by
  unfold tailBalls
  split_ifs
  · apply ediam_le
    intro x hx y hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by
      rw [mem_closedBall] at hx hy
      linarith [dist_triangle_right x y ((p.2.val:ℝ)/(↑(p.1+1:ℕ):ℝ))])
  rw [ediam_empty]
  exact zero_le

lemma tail_small (h : Small ψ) (N : ℕ) (p : Labels) :
    ediam (tailBalls ψ N p) ≤ ENNReal.ofReal (1/((N:ℝ)+1)) := by
  by_cases hp : N ≤ p.1
  · apply (tail_diam N p).trans
    apply ENNReal.ofReal_le_ofReal
    apply (rad_small h (Nat.succ_pos _)).trans
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add hp (le_refl 1)
  rw [tailBalls,ite_eq_right hp,ediam_empty]
  exact zero_le

noncomputable def terms (ψ : ℕ → ℝ) (s : ℝ) (n : ℕ) :=
  ((n+1).totient:ℝ) * rad ψ (n+1)^s

def finiteExponents (ψ : ℕ → ℝ) : Set ℝ := {s | 0 ≤ s ∧ Summable (terms ψ s)}

lemma terms_pos (h : Small ψ) (s : ℝ) (n : ℕ) : 0 ≤ terms ψ s n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (rad_nonneg h _) _)

lemma total_cost (h : Small ψ) (hs : s ∈ finiteExponents ψ) (N : ℕ) :
    (∑' p : Labels, ediam (tailBalls ψ N p)^s) ≤
      ENNReal.ofReal ((2:ℝ)^s * (∑' n, terms ψ s n)) := by
  have h0 : 0 ≤ s := hs.1
  have hp : 0 ≤ (2:ℝ)^s := by positivity
  rw [tsum_sigma',ENNReal.ofReal_mul hp,ENNReal.ofReal_tsum_of_nonneg (terms_pos h s) hs.2,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : ↥(nums (n+1)), (ENNReal.ofReal (2*rad ψ (n+1)))^s :=
      Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (tail_diam N ⟨n,i⟩) h0
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nums,Nat.filter_coprime_Ico_eq_totient,
        nsmul_eq_mul,ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (rad_nonneg h _)) h0,
        Real.mul_rpow (by norm_num) (rad_nonneg h _),ENNReal.ofReal_mul hp,terms,
        ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      ac_rfl

lemma convergence_dimension (h : Small ψ) (hs : s ∈ finiteExponents ψ) :
    dimH (printedA ψ) ≤ ENNReal.ofReal s := by
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have he := Measure.hausdorffMeasure_le_liminf_tsum (ι:=fun _ : ℕ => Labels) s
    (printedA ψ) _ hr (tailBalls ψ) (.of_forall (tail_small h)) (.of_forall (tail_covers h))
  have hc := he.trans (liminf_le_of_frequently_le
    (Eventually.frequently (Eventually.of_forall (total_cost h hs))))
  rw [ENNReal.ofReal_eq_coe_nnreal hs.1]
  exact dimH_le_of_hausdorffMeasure_ne_top (d:=⟨s,hs.1⟩)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc)

lemma exponent_three (h : Small ψ) : (3:ℝ) ∈ finiteExponents ψ := by
  have ht := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr (show 1<2 by decide))
  refine ⟨by norm_num,Summable.of_nonneg_of_le (terms_pos h _) (fun n => ?_) ht⟩
  have hn : 0 < (↑(n+1:ℕ):ℝ) := by positivity
  have hb := rad_small h (Nat.succ_pos n)
  have hm := rad_nonneg h (n+1)
  unfold terms
  rw [show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  calc
    _ ≤ (↑(n+1:ℕ):ℝ)*(1/(↑(n+1:ℕ):ℝ))^3 :=
      mul_le_mul (Nat.cast_le.mpr (Nat.totient_le _))
        (pow_le_pow_left₀ hm (by linarith) _) (pow_nonneg hm _) hn.le
    _ = _ := by field_simp

lemma divergence_scale (_h : Small ψ) (hs : 0 < s) (hs' : s < sInf (finiteExponents ψ)) :
    DSSeriesDiverges (enlarged ψ s) := by
  intro hu
  have h1 := (summable_nat_add_iff 1).mpr hu
  have hb : BddBelow (finiteExponents ψ) := ⟨0,fun _ hh => hh.1⟩
  apply hs'.not_ge
  apply csInf_le hb
  refine ⟨hs.le,h1.congr ?_⟩
  intro n
  dsimp only [enlarged,terms]
  have hn : (0:ℝ)<↑(n+1:ℕ) := by positivity
  field_simp

lemma lower_dimension (ds : DuffinSchaefferStatement) (h : Small ψ)
    (ht : 0 < t) (h1 : t < min (sInf (finiteExponents ψ)) 1) :
    ENNReal.ofReal t ≤ dimH (printedA ψ) := by
  obtain ⟨s,hs,hb⟩ := exists_between h1
  obtain ⟨hs1,hs2⟩ := lt_min_iff.mp hb
  have h0 := ht.trans hs
  have he (q) : 0 ≤ enlarged ψ s q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (rad_nonneg h _) _)
  have hf := (ds _ he).1.mpr (divergence_scale h h0 hs1)
  exact transfer ht hs hs2 (hf.mono fun _ hy => inflated_frequent h h0 hy)
    (fun _ hx hh => in_target hx hh)

lemma dimension_formula (ds : DuffinSchaefferStatement) : claim_3 := by
  intro ψ h
  let E := printedA ψ
  let d := (dimH E).toReal
  let b := sInf (finiteExponents ψ)
  have h1 : dimH E ≤ 1 := (dimH_mono (Set.subset_univ E)).trans_eq Real.dimH_univ
  have hne : dimH E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have he : ENNReal.ofReal d = dimH E := ENNReal.ofReal_toReal hne
  have hd : d ≤ b := by
    apply le_csInf ⟨_,exponent_three h⟩
    intro s hs
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (convergence_dimension h hs)).trans_eq
      (ENNReal.toReal_ofReal hs.1)
  have hd1 : d ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  change dimH E = ENNReal.ofReal (min b 1)
  rw [← he]
  apply congrArg ENNReal.ofReal
  apply le_antisymm (le_min hd hd1)
  by_contra! hh
  obtain ⟨t,ht,ht'⟩ := exists_between hh
  have ht0 : 0 < t := ENNReal.toReal_nonneg.trans_lt ht
  have hx : ENNReal.ofReal t ≤ dimH E := lower_dimension ds h ht0 ht'
  exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr ht |>.not_ge (hx.trans_eq he.symm)

theorem prove_claim_3 : Audit.A2687.claim_3 := dimension_formula duffin_schaeffer

end Sub.S8457
