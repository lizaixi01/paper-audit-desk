import Mathlib
import Audit.A2710

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7198

open Audit.A2710
open Filter Topology
open scoped Topology

lemma mxl_log_eq_sub_one {w : ℝ} (hw : 0 < w) (h : Real.log w = w - 1) : w = 1 := by
  by_contra hne
  have hl := Real.log_lt_sub_one_of_pos hw hne
  linarith

lemma mxl_Ukl_self (x : ℝ) : Ukl x x = 0 := by
  rcases eq_or_ne x 0 with h | h
  · simp [Ukl, h]
  · unfold Ukl
    rw [div_self h, Real.log_one]
    ring

lemma mxl_Ukl_eq_zero_iff {x y : ℝ} (hx0 : 0 ≤ x) (hy : 0 < y) : Ukl x y = 0 ↔ x = y := by
  constructor
  · intro h
    set z : ℝ := x / y with hz
    have hy0 : y ≠ 0 := hy.ne'
    have hx : x = y * z := by
      rw [hz]
      exact (mul_div_cancel₀ x hy.ne').symm
    have hkey : z * Real.log z - z + 1 = 0 := by
      have h1 : y * (z * Real.log z - z + 1) = 0 := by
        rw [← h]
        unfold Ukl
        rw [hx, mul_div_cancel_left₀ z hy.ne']
        ring
      exact (mul_eq_zero.mp h1).resolve_left hy.ne'
    have hzpos : 0 < z := by
      rcases le_or_gt z 0 with hle | hlt
      · have hz0 : z = 0 := le_antisymm hle (div_nonneg hx0 hy.le)
        rw [hz0] at hkey
        norm_num at hkey
      · exact hlt
    have hz0 : z ≠ 0 := hzpos.ne'
    have hlog : Real.log z = 1 - 1 / z := by
      field_simp at hkey ⊢
      linarith
    have hw : 1 / z = 1 := by
      apply mxl_log_eq_sub_one (one_div_pos.mpr hzpos)
      rw [Real.log_div one_ne_zero hzpos.ne', Real.log_one, hlog]
      ring
    have hz1 : z = 1 := by
      rw [one_div] at hw
      exact inv_eq_one.mp hw
    rw [hx, hz1, mul_one]
  · rintro rfl
    exact mxl_Ukl_self _

lemma mxl_continuous_Ucost {n : ℕ} (P : UData n) : Continuous (Ucost P) := by
  unfold Ucost
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

lemma mxl_continuous_Urows {n : ℕ} (i : Fin n) : Continuous (fun X : UPlan n => Urows X i) := by
  unfold Urows
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i)

lemma mxl_continuous_Ucols {n : ℕ} (j : Fin n) : Continuous (fun X : UPlan n => Ucols X j) := by
  unfold Ucols
  exact continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i)

lemma mxl_continuousAt_Ukl {x y : ℝ} (hy : 0 < y) :
    ContinuousAt (fun p : ℝ × ℝ => Ukl p.1 p.2) (x, y) := by
  have hdiv : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (x, y) :=
    continuousAt_fst.div continuousAt_snd hy.ne'
  have hml : ContinuousAt (fun p : ℝ × ℝ => (p.1 / p.2) * Real.log (p.1 / p.2)) (x, y) :=
    Real.continuous_mul_log.continuousAt.comp hdiv
  have hmul : ContinuousAt (fun p : ℝ × ℝ => p.2 * ((p.1 / p.2) * Real.log (p.1 / p.2))) (x, y) :=
    continuousAt_snd.mul hml
  have heq : (fun p : ℝ × ℝ => Ukl p.1 p.2) =
      fun p => p.2 * ((p.1 / p.2) * Real.log (p.1 / p.2)) - p.1 + p.2 := by
    funext p
    unfold Ukl
    by_cases h : p.2 = 0
    · rw [h]
      simp
    · rw [← mul_assoc, mul_div_cancel₀ p.1 h]
  rw [heq]
  exact (hmul.sub continuousAt_fst).add continuousAt_snd

lemma mxl_continuous_Ukl_comp {Y : Type*} [TopologicalSpace Y] {a : ℝ} (ha : 0 < a)
    {f : Y → ℝ} (hf : Continuous f) : Continuous (fun x => Ukl (f x) a) := by
  have h : Continuous (fun x => (f x, a)) := hf.prodMk continuous_const
  have heq : (fun x => Ukl (f x) a) = (fun p : ℝ × ℝ => Ukl p.1 p.2) ∘ (fun x => (f x, a)) := rfl
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun x =>
    ContinuousAt.comp (x := x) (mxl_continuousAt_Ukl (x := f x) (y := a) ha) h.continuousAt

lemma mxl_continuous_UK {n : ℕ} (a : UVec n) (ha : ∀ i, 0 < a i) :
    Continuous (fun x : UVec n => UK x a) := by
  unfold UK
  exact continuous_finsetSum _ fun i _ => mxl_continuous_Ukl_comp (ha i) (continuous_apply i)

lemma mxl_UK_self {n : ℕ} (a : UVec n) : UK a a = 0 :=
  Finset.sum_eq_zero fun i _ => mxl_Ukl_self (a i)

lemma mxl_UK_eq_zero {n : ℕ} {x a : UVec n} (hx : ∀ i, 0 ≤ x i) (ha : ∀ i, 0 < a i)
    (h : UK x a = 0) : x = a := by
  funext i
  have hterm : Ukl (x i) (a i) = 0 := by
    unfold UK at h
    have hnn : 0 ≤ fun j => Ukl (x j) (a j) := fun j => Unn (hx j) (ha j)
    have hz := (Fintype.sum_eq_zero_iff_of_nonneg hnn).mp h
    exact congrFun hz i
  exact (mxl_Ukl_eq_zero_iff (hx i) (ha i)).mp hterm

lemma mxl_Ucost_nonneg {n : ℕ} (P : UData n) {X : UPlan n} (hX : Uok X) : 0 ≤ Ucost P X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (P.pc i j) (hX i j)

lemma mxl_UKrows_nonneg {n : ℕ} (P : UData n) {X : UPlan n} (hX : Uok X) :
    0 ≤ UK (Urows X) P.a :=
  Finset.sum_nonneg fun i _ => Unn (Urpos hX i) (P.pa i)

lemma mxl_UKcols_nonneg {n : ℕ} (P : UData n) {X : UPlan n} (hX : Uok X) :
    0 ≤ UK (Ucols X) P.b :=
  Finset.sum_nonneg fun i _ => Unn (Ucpos hX i) (P.pb i)

lemma mxl_Uwith_feasible {n : ℕ} (P : UData n) (t : ℝ) {Y : UPlan n}
    (h : Ufeasible P Y) : Uwith P t Y = Ucost P Y := by
  obtain ⟨hok, hr, hc⟩ := h
  unfold Uwith
  rw [hr, hc, mxl_UK_self, mxl_UK_self]
  ring

lemma mxl_Uwith_ge {n : ℕ} (P : UData n) {t : ℝ} (ht : 0 < t) {X : UPlan n}
    (hX : Uok X) : Ucost P X ≤ Uwith P t X := by
  unfold Uwith
  have h1 := mxl_UKrows_nonneg P hX
  have h2 := mxl_UKcols_nonneg P hX
  nlinarith [mul_nonneg ht.le h1, mul_nonneg ht.le h2]

lemma mxl_Uwith_le {n : ℕ} (P : UData n) {t : ℝ} (ht : 0 < t) {X : UPlan n}
    (hX : Uok X) : t * UK (Urows X) P.a ≤ Uwith P t X := by
  have h0 := mxl_Ucost_nonneg P hX
  have h2 := mxl_UKcols_nonneg P hX
  have h1 : 0 ≤ t * UK (Ucols X) P.b := mul_nonneg ht.le h2
  unfold Uwith
  linarith

lemma mxl_Uwith_le_cols {n : ℕ} (P : UData n) {t : ℝ} (ht : 0 < t) {X : UPlan n}
    (hX : Uok X) : t * UK (Ucols X) P.b ≤ Uwith P t X := by
  have h0 := mxl_Ucost_nonneg P hX
  have h2 := mxl_UKrows_nonneg P hX
  have h1 : 0 ≤ t * UK (Urows X) P.a := mul_nonneg ht.le h2
  unfold Uwith
  linarith

lemma mxl_Ukl_le_imp_le {x y c : ℝ} (hy : 0 < y) (h : Ukl x y ≤ c) :
    x ≤ max c (Real.exp 2 * max 1 y) := by
  by_contra hx
  push_neg at hx
  have hc : c < x := (le_max_left _ _).trans_lt hx
  have he : Real.exp 2 * max 1 y < x := (le_max_right _ _).trans_lt hx
  have hepos : 0 < Real.exp 2 * max 1 y := mul_pos (Real.exp_pos 2) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y))
  have hxpos : 0 < x := hepos.trans he
  have hlog : 2 < Real.log (x / y) := by
    have h1 : Real.exp 2 < x / y := by
      rw [lt_div_iff₀ hy]
      linarith [mul_le_mul_of_nonneg_left (le_max_right 1 y) (Real.exp_pos 2).le]
    have h2 := Real.log_lt_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at h2
  have hmul : 2 * x < x * Real.log (x / y) := by
    have hm := mul_lt_mul_of_pos_left hlog hxpos
    linarith
  have hlast : c < Ukl x y := by
    unfold Ukl
    linarith
  linarith

lemma mxl_bound {m : ℕ} (P : UData m) {Y : UPlan m} (hY : Ufeasible P Y)
    {X : ℝ → UPlan m} (hX : ∀ t : ℝ, 0 < t → Umin (Uwith P t) (X t)) :
    ∀ t : ℝ, 1 ≤ t → ∀ i j, 0 ≤ X t i j ∧
      X t i j ≤ max (Ucost P Y) (Real.exp 2 * max 1 (∑ i, P.a i)) := by
  intro t ht i j
  have ht0 : 0 < t := by linarith
  have hXt := hX t ht0
  have hok := hXt.1
  have hmin := hXt.2 Y hY.1
  have hYval : Uwith P t Y = Ucost P Y := mxl_Uwith_feasible P t hY
  have hle : Uwith P t (X t) ≤ Ucost P Y := by
    rw [← hYval]
    exact hmin
  have htr : t * UK (Urows (X t)) P.a ≤ Ucost P Y := (mxl_Uwith_le P ht0 hok).trans hle
  have hrn := mxl_UKrows_nonneg P hok
  have hUK : UK (Urows (X t)) P.a ≤ Ucost P Y := by
    nlinarith [mul_le_mul_of_nonneg_right ht hrn]
  have hsingle : Ukl (Urows (X t) i) (P.a i) ≤ UK (Urows (X t)) P.a :=
    Finset.single_le_sum (fun j _ => Unn (Urpos hok j) (P.pa j)) (Finset.mem_univ i)
  have hco := mxl_Ukl_le_imp_le (P.pa i) (hsingle.trans hUK)
  have hrow : Urows (X t) i ≤ max (Ucost P Y) (Real.exp 2 * max 1 (∑ i, P.a i)) :=
    hco.trans (max_le (le_max_left _ _) (mul_le_mul_of_nonneg_left
      (max_le (le_max_left _ _) ((Finset.single_le_sum (fun j _ => (P.pa j).le)
        (Finset.mem_univ i)).trans (le_max_right _ _))) (Real.exp_pos 2).le |>.trans (le_max_right _ _)))
  exact ⟨hok i j, (Finset.single_le_sum (fun k _ => hok i k) (Finset.mem_univ j)).trans hrow⟩

lemma mxl_UK_cluster {m : ℕ} (P : UData m) {Y : UPlan m} (hY : Ufeasible P Y)
    {X : ℝ → UPlan m} (hX : ∀ t : ℝ, 0 < t → Umin (Uwith P t) (X t))
    {Z : UPlan m} (hZ : ∀ V ∈ 𝓝 Z, ∀ T : ℝ, ∃ t, T ≤ t ∧ X t ∈ V)
    {u : UPlan m → UVec m} (hu : Continuous u) (huZ : ∀ i, 0 ≤ u Z i)
    {w : UVec m} (hw : ∀ i, 0 < w i)
    (hU : ∀ t : ℝ, 0 < t → ∀ W : UPlan m, Uok W → t * UK (u W) w ≤ Uwith P t W) :
    UK (u Z) w = 0 := by
  have hK : Continuous (fun W : UPlan m => UK (u W) w) := (mxl_continuous_UK w hw).comp hu
  have hC : 0 ≤ Ucost P Y := mxl_Ucost_nonneg P hY.1
  have hnn : 0 ≤ UK (u Z) w := Finset.sum_nonneg fun i _ => Unn (huZ i) (hw i)
  by_contra h
  have hpos : 0 < UK (u Z) w := lt_of_le_of_ne hnn (Ne.symm h)
  set δ : ℝ := UK (u Z) w with hδ
  have hδpos : 0 < δ := hpos
  have hev : ∀ᶠ W in 𝓝 Z, dist (UK (u W) w) δ < δ / 2 :=
    (Metric.continuousAt_iff'.mp hK.continuousAt) (δ / 2) (by linarith)
  obtain ⟨t, htT, htV⟩ :=
    hZ {W | dist (UK (u W) w) δ < δ / 2} hev (max 1 (2 * Ucost P Y / δ))
  have ht1 : 1 ≤ t := (le_max_left _ _).trans htT
  have ht0 : 0 < t := by linarith
  have hXt := hX t ht0
  have hle : Uwith P t (X t) ≤ Ucost P Y := by
    rw [← mxl_Uwith_feasible P t hY]
    exact hXt.2 Y hY.1
  have htr : t * UK (u (X t)) w ≤ Ucost P Y := (hU t ht0 (X t) hXt.1).trans hle
  have hdist : dist (UK (u (X t)) w) δ < δ / 2 := htV
  rw [Real.dist_eq] at hdist
  have hsmall : UK (u (X t)) w ≤ δ / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 * Ucost P Y / δ ≤ t := (le_max_right _ _).trans htT
    rw [div_le_iff₀ hδpos] at h2
    nlinarith
  have hge : δ / 2 < UK (u (X t)) w := by
    have := abs_lt.mp hdist
    linarith
  linarith

lemma mxl_cluster {m : ℕ} (P : UData m) {Y Z : UPlan m} (hY : Ufeasible P Y)
    (hYopt : ∀ Z, Ufeasible P Z → Ucost P Y ≤ Ucost P Z)
    {X : ℝ → UPlan m} (hX : ∀ t : ℝ, 0 < t → Umin (Uwith P t) (X t))
    (hZ : ∀ V ∈ 𝓝 Z, ∀ T : ℝ, ∃ t, T ≤ t ∧ X t ∈ V) :
    Ufeasible P Z ∧ Ucost P Z = Ucost P Y := by
  have hC : 0 ≤ Ucost P Y := mxl_Ucost_nonneg P hY.1
  have hcube : ∀ i j, Z i j ∈ Set.Icc (0 : ℝ) (max (Ucost P Y) (Real.exp 2 * max 1 (∑ i, P.a i))) := by
    intro i j
    have hcl : IsClosed {W : UPlan m | W i j ∈ Set.Icc (0 : ℝ) (max (Ucost P Y) (Real.exp 2 * max 1 (∑ i, P.a i)))} :=
      isClosed_Icc.preimage
        (show Continuous (fun W : UPlan m => W i j) from (continuous_apply j).comp (continuous_apply i))
    have hmem : Z ∈ closure {W : UPlan m | W i j ∈ Set.Icc (0 : ℝ) (max (Ucost P Y) (Real.exp 2 * max 1 (∑ i, P.a i)))} := by
      rw [mem_closure_iff]
      intro o ho hoZ
      obtain ⟨t, ht1, htV⟩ := hZ o (ho.mem_nhds hoZ) 1
      exact ⟨X t, htV, mxl_bound P hY hX t ht1 i j⟩
    rwa [hcl.closure_eq] at hmem
  have hZok : Uok Z := fun i j => (Set.mem_Icc.mp (hcube i j)).1
  have hZrows : ∀ i, 0 ≤ Urows Z i := fun i => Urpos hZok i
  have hZcols : ∀ j, 0 ≤ Ucols Z j := fun j => Ucpos hZok j
  have hUr : Continuous (fun W : UPlan m => (Urows W : UVec m)) := continuous_pi fun i => mxl_continuous_Urows i
  have hUc : Continuous (fun W : UPlan m => (Ucols W : UVec m)) := continuous_pi fun j => mxl_continuous_Ucols j
  have hrowsZ : Urows Z = P.a :=
    mxl_UK_eq_zero hZrows P.pa
      (mxl_UK_cluster P hY hX hZ hUr hZrows P.pa (fun t ht W hW => mxl_Uwith_le P ht hW))
  have hcolsZ : Ucols Z = P.b :=
    mxl_UK_eq_zero hZcols P.pb
      (mxl_UK_cluster P hY hX hZ hUc hZcols P.pb (fun t ht W hW => mxl_Uwith_le_cols P ht hW))
  have hcostle : Ucost P Z ≤ Ucost P Y := by
    by_contra h
    push_neg at h
    have hcont : Continuous (Ucost P) := mxl_continuous_Ucost P
    have hev : ∀ᶠ W in 𝓝 Z, dist (Ucost P W) (Ucost P Z) < Ucost P Z - Ucost P Y :=
      (Metric.continuousAt_iff'.mp hcont.continuousAt) _ (by linarith)
    obtain ⟨t, ht1, htV⟩ := hZ _ hev 1
    have ht0 : 0 < t := by linarith
    have hXt := hX t ht0
    have hle : Uwith P t (X t) ≤ Ucost P Y := by
      rw [← mxl_Uwith_feasible P t hY]
      exact hXt.2 Y hY.1
    have hu : Ucost P (X t) ≤ Ucost P Y := (mxl_Uwith_ge P ht0 hXt.1).trans hle
    have hd : dist (Ucost P (X t)) (Ucost P Z) < Ucost P Z - Ucost P Y := htV
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hd
    linarith
  exact ⟨⟨hZok, hrowsZ, hcolsZ⟩, le_antisymm hcostle (hYopt Z ⟨hZok, hrowsZ, hcolsZ⟩)⟩

lemma mxl_tendsto_value {m : ℕ} (P : UData m) {Y : UPlan m} (hY : Ufeasible P Y)
    (hYopt : ∀ Z, Ufeasible P Z → Ucost P Y ≤ Ucost P Z)
    {X : ℝ → UPlan m} (hX : ∀ t : ℝ, 0 < t → Umin (Uwith P t) (X t)) :
    Tendsto (fun t => Uwith P t (X t)) atTop (𝓝 (Ucost P Y)) := by
  have hcost : Tendsto (fun t => Ucost P (X t)) atTop (𝓝 (Ucost P Y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra h
    push_neg at h
    have h' : ∀ k : ℕ, ∃ n : ℝ, max (k : ℝ) 1 ≤ n ∧ ε ≤ dist (Ucost P (X n)) (Ucost P Y) :=
      fun k => h (max (k : ℝ) 1)
    choose t htN htd using h'
    set M : ℝ := max (Ucost P Y) (Real.exp 2 * max 1 (∑ i, P.a i)) with hM
    have hmem : ∀ k, X (t k) ∈ Set.pi Set.univ (fun _ : Fin m => Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) M)) := by
      intro k
      rw [Set.mem_univ_pi]
      intro i
      rw [Set.mem_univ_pi]
      intro j
      exact mxl_bound P hY hX (t k) (le_trans (le_max_right _ _) (htN k)) i j
    have hcompact : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) M))) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨Z, hZmem, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hmem
    have hZcl : ∀ V ∈ 𝓝 Z, ∀ T : ℝ, ∃ t, T ≤ t ∧ X t ∈ V := by
      intro V hV T
      have h1 : ∀ᶠ k in atTop, X (t (φ k)) ∈ V := hconv.eventually hV
      obtain ⟨K, hK⟩ := exists_nat_ge T
      have h2 : ∀ᶠ k in atTop, T ≤ t (φ k) := by
        filter_upwards [eventually_ge_atTop K] with k hk
        have hk1 : (K : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast (le_trans hk (hφ.id_le k))
        calc T ≤ (K : ℝ) := hK
          _ ≤ (φ k : ℝ) := hk1
          _ ≤ max (φ k : ℝ) 1 := le_max_left _ _
          _ ≤ t (φ k) := htN (φ k)
      obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
      exact ⟨t (φ k), hk2, hk1⟩
    have hZeq : Ucost P Z = Ucost P Y := (mxl_cluster P hY hYopt hX hZcl).2
    have hlim : Tendsto (fun k => Ucost P (X (t (φ k)))) atTop (𝓝 (Ucost P Y)) := by
      have h1 := ((mxl_continuous_Ucost P).tendsto Z).comp hconv
      rwa [hZeq] at h1
    have hle : ∀ k, Ucost P (X (t k)) ≤ Ucost P Y - ε := by
      intro k
      have ht0 : 0 < t k := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (htN k))
      have hXt := hX (t k) ht0
      have hmin : Uwith P (t k) (X (t k)) ≤ Ucost P Y := by
        rw [← mxl_Uwith_feasible P (t k) hY]
        exact hXt.2 Y hY.1
      have hu : Ucost P (X (t k)) ≤ Ucost P Y := (mxl_Uwith_ge P ht0 hXt.1).trans hmin
      have hd : ε ≤ dist (Ucost P (X (t k))) (Ucost P Y) := htd k
      rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hd
      linarith
    have hfin := le_of_tendsto hlim (Eventually.of_forall fun k => hle (φ k))
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcost tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mxl_Uwith_ge P ht (hX t ht).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← mxl_Uwith_feasible P t hY]
    exact (hX t ht).2 Y hY.1

theorem solution : Audit.A2710.claim_11 := by
  intro m P hmass Y hY hYopt X hX
  exact ⟨mxl_tendsto_value P hY hYopt hX,
    fun Z hZ => mxl_cluster P hY hYopt hX hZ⟩

end Sub.S7198
