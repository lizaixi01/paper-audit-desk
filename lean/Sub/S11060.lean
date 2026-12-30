import Mathlib
import Audit.A8687

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11060

open Audit.A8687 Finset Matrix
open scoped Classical Matrix

abbrev KfE (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def kfBil {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (y : KfE m) (x : KfE d) : ℝ :=
  ∑ i, ∑ j, (y i * x j) * W i j

theorem kfNBound {n : ℕ} (S : Finset (KfE n)) (hs : ∀ x ∈ S, ‖x‖ ≤ 1)
    (hd : (S : Set (KfE n)).PairwiseDisjoint (fun x => Metric.ball x (1/8))) :
    S.card ≤ 9 ^ n := by
  let μ : MeasureTheory.Measure (KfE n) := MeasureTheory.volume
  have hu : (⋃ x ∈ S, Metric.ball x (1 / 8)) ⊆ Metric.ball (0 : KfE n) (9 * (1 / 8)) := by
    refine Set.iUnion₂_subset fun x hx => Metric.ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hs x hx]
  have hv : (S.card : ENNReal) * μ (Metric.ball 0 (1 / 8)) ≤
      9 ^ n * μ (Metric.ball 0 (1 / 8)) := by
    calc
      _ = μ (⋃ x ∈ S, Metric.ball x (1 / 8)) := by
        rw [MeasureTheory.measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_center, sum_const, nsmul_eq_mul]
      _ ≤ μ (Metric.ball 0 (9 * (1 / 8))) := MeasureTheory.measure_mono hu
      _ = _ := by
        rw [μ.addHaar_ball_mul_of_pos _ (by norm_num : (0 : ℝ) < 9)]
        simp [KfE]
  have hpos : 0 < μ (Metric.ball 0 (1 / 8)) := Metric.measure_ball_pos _ _ (by norm_num)
  have hfin : μ (Metric.ball 0 (1 / 8)) ≠ ⊤ := MeasureTheory.measure_ball_ne_top
  exact_mod_cast (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).mp hv

theorem kfNet (n : ℕ) :
    ∃ S : Finset (KfE n), S.card ≤ 9^n ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧
    ∀ x : KfE n, ‖x‖ ≤ 1 → ∃ z ∈ S, ‖x-z‖ ≤ 1/4 := by
  by_contra! h
  have grow (k : ℕ) : ∃ S : Finset (KfE n), S.card = k ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      (S : Set (KfE n)).PairwiseDisjoint (fun x => Metric.ball x (1 / 8)) := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨S, hcard, hs, hd⟩ := ih
      obtain ⟨x, hx, hfar⟩ := h S (kfNBound S hs hd) hs
      have hne : x ∉ S := by
        intro hx'
        have hxx := hfar x hx'
        norm_num at hxx
      refine ⟨insert x S, by rw [card_insert_of_notMem hne, hcard], ?_, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · exact hs z hz
      · rw [coe_insert]
        apply hd.insert
        intro z hz _
        apply Metric.ball_disjoint_ball
        rw [dist_eq_norm]
        linarith [hfar z hz]
  obtain ⟨S, hc, hs, hd⟩ := grow (9 ^ n + 1)
  exact (Nat.not_succ_le_self _) (hc ▸ kfNBound S hs hd)

theorem kfSTrace {m d r : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ (y : KfE m) (x : KfE d), kfBil W y x ≤ c * ‖y‖ * ‖x‖)
    (z : Fin r → KfE m) (x : Fin r → KfE d)
    (ht : (∑ k, ‖z k‖ ^ 2) = ∑ k, kfBil W (z k) (x k))
    (hx : (∑ k, ‖x k‖ ^ 2) ≤ (d : ℝ)) :
    Real.sqrt (∑ k, ‖z k‖ ^ 2) ≤ c * Real.sqrt d := by
  let t := ∑ k, ‖z k‖ ^ 2
  have hn : 0 ≤ t := sum_nonneg fun _ _ => sq_nonneg _
  have h : t ≤ Real.sqrt t * (c * Real.sqrt d) := by
    calc
      t = ∑ k, kfBil W (z k) (x k) := ht
      _ ≤ ∑ k, c * (‖z k‖ * ‖x k‖) := by
        refine sum_le_sum fun k _ => ?_
        rw [← mul_assoc]
        exact hw _ _
      _ ≤ c * (Real.sqrt t * Real.sqrt (∑ k, ‖x k‖ ^ 2)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Real.sum_mul_le_sqrt_mul_sqrt univ (fun k => ‖z k‖) (fun k => ‖x k‖)) hc
      _ ≤ c * (Real.sqrt t * Real.sqrt d) := by
        gcongr
      _ = _ := mul_left_comm _ _ _
  rcases hn.eq_or_lt with h0 | hp
  · change Real.sqrt t ≤ _
    rw [← h0, Real.sqrt_zero]
    positivity
  · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
    exact (Real.mul_self_sqrt hn).trans_le h

theorem kfSDP {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ (y : KfE m) (x : KfE d), kfBil W y x ≤ c * ‖y‖ * ‖x‖) :
    fSDP W (fun _ => 1) (fun _ => -1) (fun _ => 1) ≤
      c * Real.sqrt m * Real.sqrt d := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨P, ⟨hp, h1, _, _, hz, hx⟩, rfl⟩
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hp
  have hP (i j : SDPIdx d m) : P i j = ∑ k, v k i * v k j := by
    simp [hv, Matrix.sum_apply, Matrix.vecMulVec_apply]
  let x : Fin r → KfE d := fun k => WithLp.toLp 2 (fun j => v k (.inr (.inl j)))
  let z : Fin r → KfE m := fun k => WithLp.toLp 2 (fun i => v k (.inr (.inr i)))
  let b : Fin r → ℝ := fun k => v k (.inl ())
  have hb : ∑ k, (b k)^2 = 1 := by
    simpa only [P1, hP, b, sq] using h1
  have hxx : (∑ k, ‖x k‖ ^ 2) ≤ (d : ℝ) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : Fin d, (1:ℝ) := by
        refine sum_le_sum fun j _ => ?_
        simpa [Pxx, hP, x, sq] using hx j
      _ = _ := by simp
  have hzz : (∑ k, ‖z k‖ ^ 2) = ∑ i, Pzz P i i := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [sum_comm]
    simp [Pzz, hP, z, sq]
  have ht : (∑ k, ‖z k‖ ^ 2) = ∑ k, kfBil W (z k) (x k) := by
    rw [hzz]
    simp only [kfBil, hz, Matrix.mul_apply, Pxz, Matrix.of_apply, hP]
    rw [sum_comm (s := (univ : Finset (Fin r)))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin r)))]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [z, x]
    ring
  have hs : (∑ i, (Pz P i)^2) ≤ ∑ k, ‖z k‖ ^ 2 := by
    rw [hzz]
    refine sum_le_sum fun i _ => ?_
    have h := sum_mul_sq_le_sq_mul_sq univ (fun k => z k i) b
    rw [hb, mul_one] at h
    simpa only [Pz, Pzz, Matrix.of_apply, hP, b, z, WithLp.ofLp_toLp, sq] using h
  calc
    _ ≤ Real.sqrt m * Real.sqrt (∑ i, (Pz P i)^2) := by
      simpa only [one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]
        using Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ => 1) (Pz P)
    _ ≤ Real.sqrt m * (c * Real.sqrt d) :=
      mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hs).trans (kfSTrace W c hc hw z x ht hxx)) (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem kfRMany {n : ℕ} {α : Type} [Fintype α] (f : Fin n → α → ℝ)
    (b : Fin n → ℝ) (c : ℝ) (h : ∀ i, ∑ a, Real.exp (f i a) ≤ c * Real.exp (b i)) :
    ∑ v : Fin n → α, Real.exp (∑ i, f i (v i)) ≤ c^n * Real.exp (∑ i, b i) := by
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => α) (fun i a => Real.exp (f i a))]
  calc
    _ ≤ ∏ i, (c * Real.exp (b i)) :=
      Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) (fun i _ => h i)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem kfROne (u : ℝ) :
    ∑ a : Bool, Real.exp (u * (if a then 1 else -1)) ≤ 2 * Real.exp (u^2/2) := by
  have h := Real.cosh_le_exp_half_sq u
  rw [Real.cosh_eq] at h
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
  linarith only [h]

theorem kfRMoment {m d : ℕ} (y : KfE m) (x : KfE d) (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (t : ℝ) :
    (∑ B : Fin m → Fin d → Bool, Real.exp (t * kfBil (signMatrix B) y x)) ≤
      (2:ℝ)^(m*d) * Real.exp (t^2/2) := by
  let u := fun (i : Fin m) (j : Fin d) => t * (y i * x j)
  have hrow (i : Fin m) := kfRMany
    (fun (j : Fin d) (a : Bool) => u i j * (if a then 1 else -1))
    (fun j => (u i j)^2/2) 2 (fun j => kfROne (u i j))
  have hall := kfRMany (fun (i : Fin m) (r : Fin d → Bool) => ∑ j, u i j * (if r j then 1 else -1))
    (fun i => ∑ j, (u i j)^2/2) (2^d) hrow
  have hsq : (∑ i, ∑ j, (u i j)^2/2) ≤ t^2/2 := by
    calc
      _ = (t^2/2) * ‖y‖^2 * ‖x‖^2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Finset.mul_sum _ _ (t^2/2), Finset.sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold u
        ring
      _ ≤ (t^2/2) * 1^2 * 1^2 := by gcongr
      _ = _ := by ring
  rw [← pow_mul, Nat.mul_comm d m] at hall
  refine le_trans ?_ (hall.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq)
    (by positivity)))
  simp only [kfBil, signMatrix, Matrix.of_apply, u, Finset.mul_sum, mul_assoc, le_refl]

theorem kfRad {m d : ℕ} (y : KfE m) (x : KfE d) (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    ((univ.filter (fun B : Fin m → Fin d → Bool => t < kfBil (signMatrix B) y x)).card : ℝ) ≤
      (2:ℝ)^(m*d) * Real.exp (-(t^2/2)) := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t^2))
  rw [mul_assoc, ← Real.exp_add, show -(t^2/2)+t^2 = t^2/2 by ring]
  refine le_trans ?_ (kfRMoment y x hy hx t)
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun B _ => ?_
  split
  · next h => exact Real.exp_le_exp.mpr (by rw [sq]; exact mul_le_mul_of_nonneg_left h.le ht)
  · exact (Real.exp_pos _).le

theorem kfBox {m d : ℕ} (B : Fin m → Fin d → Bool) (i : Fin m) (w : ℝ) :
    lpUpperBound (boxMin (signMatrix B) (fun _ => -1) (fun _ => 1) i)
      (boxMax (signMatrix B) (fun _ => -1) (fun _ => 1) i) w =
      if d = 0 then 0 else (w+d)/2 := by
  have h (j : Fin d) : max (signMatrix B i j) 0 - min (signMatrix B i j) 0 = 1 := by
    simp only [signMatrix,of_apply]
    split <;> norm_num
  have h' (j : Fin d) : -max (signMatrix B i j) 0 + min (signMatrix B i j) 0 = -1 := by
    linarith [h j]
  have hl : boxMin (signMatrix B) (fun _ => -1) (fun _ => 1) i = -(d:ℝ) := by
    simp [boxMin,h']
  have hu : boxMax (signMatrix B) (fun _ => -1) (fun _ => 1) i = (d:ℝ) := by
    simp [boxMax,← sub_eq_add_neg,h]
  rw [hl,hu,lpUpperBound,relu,relu, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _)),
    max_eq_left (Nat.cast_nonneg _)]
  by_cases hd : d = 0
  · simp [hd]
  · have hpos : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [ite_eq_right hd,ite_eq_right (by linarith : (d:ℝ) ≠ -(d:ℝ))]
    field_simp
    ring

theorem kfLP {m d : ℕ} (B : Fin m → Fin d → Bool) :
    (1 / 2 : ℝ) * (m : ℝ) * (d : ℝ) ≤
      fLP (signMatrix B) (fun _ => 1) (fun _ => -1) (fun _ => 1) := by
  unfold fLP
  refine le_csSup ?_ ?_
  · refine ⟨(m:ℝ)*d,?_⟩
    rintro _ ⟨x,z,hz,rfl⟩
    have h1 (i : Fin m) : ((signMatrix B).mulVec x) i ≤ (d:ℝ) := by
      simp only [mulVec,dotProduct]
      refine le_trans (b := ∑ _j : Fin d, (1:ℝ)) (sum_le_sum fun j _ => ?_) (by simp)
      simp only [signMatrix,of_apply]
      have := hz.2.2.2 j
      split <;> linarith
    have h2 (i : Fin m) : z i ≤ (d:ℝ) := by
      have hb := hz.2.2.1 i
      rw [kfBox] at hb
      split at hb <;> linarith [h1 i, Nat.cast_nonneg (α := ℝ) d]
    refine le_trans (b := ∑ _i : Fin m, (d:ℝ)) (sum_le_sum fun i _ => ?_) (by simp)
    simpa using h2 i
  · refine ⟨0,fun _ => (d:ℝ)/2,?_,?_⟩
    · refine ⟨fun _ => by positivity,fun _ => ?_,fun i => ?_,fun _ => by norm_num⟩
      · rw [mulVec_zero,Pi.zero_apply]; positivity
      · rw [kfBox,mulVec_zero,Pi.zero_apply]
        split <;> simp_all
    · simp; ring

theorem kfHom {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (c : ℝ)
    (h : ∀ (y : KfE m) (x : KfE d), ‖y‖ ≤ 1 → ‖x‖ ≤ 1 → kfBil W y x ≤ c)
    (y : KfE m) (x : KfE d) :
    kfBil W y x ≤ c * ‖y‖ * ‖x‖ := by
  by_cases hy : y = 0
  · simp [hy,kfBil]
  by_cases hx : x = 0
  · simp [hx,kfBil]
  have hp := norm_pos_iff.mpr hy
  have hq := norm_pos_iff.mpr hx
  have he := h (‖y‖⁻¹ • y) (‖x‖⁻¹ • x)
    (by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])
    (by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hq.ne'])
  have heq : kfBil W (‖y‖⁻¹ • y) (‖x‖⁻¹ • x) = kfBil W y x / ‖x‖ / ‖y‖ := by
    simp only [kfBil, Finset.sum_div, PiLp.smul_apply,smul_eq_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [heq, div_le_iff₀ hp, div_le_iff₀ hq] at he
  exact he

theorem kfLift {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (t : ℝ)
    (S : Finset (KfE m)) (T : Finset (KfE d)) (hs : ∀ y ∈ S, ‖y‖ ≤ 1)
    (hs' : ∀ y : KfE m, ‖y‖ ≤ 1 → ∃ z ∈ S, ‖y-z‖ ≤ 1/4)
    (ht' : ∀ x : KfE d, ‖x‖ ≤ 1 → ∃ z ∈ T, ‖x-z‖ ≤ 1/4)
    (hb : ∀ y ∈ S, ∀ x ∈ T, kfBil W y x ≤ t)
    (y : KfE m) (x : KfE d) : kfBil W y x ≤ 2*t * ‖y‖ * ‖x‖ := by
  let f := fun p : KfE m × KfE d => kfBil W p.1 p.2
  let A := (Metric.closedBall (0 : KfE m) 1) ×ˢ (Metric.closedBall (0 : KfE d) 1)
  have mem (u : KfE m) (v : KfE d) : (u,v) ∈ A ↔ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 := by
    simp [A,Metric.mem_closedBall]
  have cf : Continuous f := by
    unfold f kfBil
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp continuous_snd)).mul continuous_const
  have hc : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨⟨u,v⟩,hmem,hmax⟩ := hc.exists_isMaxOn ⟨(0,0),(mem _ _).mpr (by simp)⟩ cf.continuousOn
  obtain ⟨hu,hv⟩ := (mem _ _).mp hmem
  let c := kfBil W u v
  have hh (y : KfE m) (x : KfE d) (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1) : kfBil W y x ≤ c :=
    hmax ((mem _ _).mpr ⟨hy,hx⟩)
  have hp : 0 ≤ c := by simpa [kfBil] using hh 0 0 (by simp) (by simp)
  obtain ⟨a,ha,ha'⟩ := hs' u hu
  obtain ⟨b,hb',hb''⟩ := ht' v hv
  have h1 := (kfHom W c hh (u-a) v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ha' hp) hv (norm_nonneg _) (by positivity))
  have h2 := (kfHom W c hh a (v-b)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hs a ha) hp) hb'' (norm_nonneg _) (by positivity))
  have he : c = kfBil W (u-a) v + kfBil W a (v-b) + kfBil W a b := by
    simp only [c,kfBil,PiLp.sub_apply,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have hl : c ≤ 2*t := by linarith only [he,h1,h2,hb a ha b hb']
  exact (kfHom W c hh y x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (norm_nonneg _)) (norm_nonneg _))

theorem kfExp (m d : ℕ) :
    ((9:ℝ)^m * 9^d) * Real.exp (-((4 * Real.sqrt ((d:ℝ)+m))^2/2)) ≤
      Real.exp (-((d:ℝ)+m)) := by
  have h : 9 ≤ Real.exp (7:ℝ) := by
    have hh : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hb := pow_le_pow_left₀ (by norm_num) hh 7
    rw [← Real.exp_nat_mul] at hb
    norm_num at hb
    linarith
  rw [← pow_add]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h (m+d))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  apply le_of_eq
  congr 1
  ring

theorem kfScale (m d : ℕ) :
    2 * (4 * Real.sqrt ((d:ℝ)+m)) * Real.sqrt m * Real.sqrt d ≤
      8 * ((m:ℝ)*Real.sqrt d + d*Real.sqrt m) := by
  have h : Real.sqrt ((d:ℝ)+m) ≤ Real.sqrt d + Real.sqrt m := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d),
        Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
        mul_nonneg (Real.sqrt_nonneg (d:ℝ)) (Real.sqrt_nonneg (m:ℝ))]
  have hh := mul_le_mul_of_nonneg_right h
    (mul_nonneg (Real.sqrt_nonneg (m:ℝ)) (Real.sqrt_nonneg (d:ℝ)))
  linarith only [hh,congrArg (fun a : ℝ => a * Real.sqrt d) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)),
    congrArg (fun a : ℝ => a * Real.sqrt m) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d))]

theorem kfBad (m d : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (E : (Fin m → Fin d → Bool) → Prop)
    (hE : ∀ B, (∀ (y : KfE m) (x : KfE d), kfBil (signMatrix B) y x ≤ 2*t*‖y‖*‖x‖) → E B) :
    ((univ.filter fun B => ¬ E B).card : ℝ) ≤
      ((9:ℝ)^m * 9^d) * ((2:ℝ)^(m*d) * Real.exp (-(t^2/2))) := by
  obtain ⟨S,hs,hs1,hs2⟩ := kfNet m
  obtain ⟨T,hu,hu1,hu2⟩ := kfNet d
  let bad := fun p : KfE m × KfE d =>
    univ.filter (fun B : Fin m → Fin d → Bool => t < kfBil (signMatrix B) p.1 p.2)
  have hsub : (univ.filter fun B => ¬ E B) ⊆ (S ×ˢ T).biUnion bad := by
    intro B hB
    by_contra hb
    apply (mem_filter.mp hB).2
    refine hE B (kfLift _ t S T hs1 hs2 hu2 ?_)
    intro y hy x hx
    by_contra! he
    exact hb (mem_biUnion.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,mem_filter.mpr ⟨mem_univ B,he⟩⟩)
  have hc := (card_le_card hsub).trans card_biUnion_le
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_sum]
  refine le_trans (b := ∑ _p ∈ S ×ˢ T, (2:ℝ)^(m*d) * Real.exp (-(t^2/2))) ?_ ?_
  · refine sum_le_sum fun p hp => kfRad p.1 p.2
      (hs1 _ (mem_product.mp hp).1) (hu1 _ (mem_product.mp hp).2) _ ht
  · rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (by exact_mod_cast hs) (by exact_mod_cast hu) (by positivity) (by positivity)

theorem kfFull (m d : ℕ) :
    ((univ : Finset (Fin m → Fin d → Bool)).card : ℝ) = (2:ℝ)^(m*d) := by
  simp [← pow_mul, Nat.mul_comm]

-- [REPAIR] L658-666. At d=0 the interval endpoints coincide, so the frozen upper envelope uses the value at that single point. This extends the positive-dimensional statement without excluding any case.
-- [NOTE] L914-945. We take z_i=d/2 using the row one-norm in L927 directly. The two-norm displayed at L924 would not yield the stated objective. The confidence statement denotes a lower bound on probability.
-- [NOTE] L703-714. Uniform independent signs give equal mass to every Boolean matrix. We exhibit the absolute constant 8. The bounds include zero-dimensional cases.
theorem prove_claim_1 : claim_1 := by
  refine ⟨8,fun m d => ⟨?_,?_⟩⟩
  · unfold rademacherProb
    rw [filter_true_of_mem (fun B _ => kfLP B),kfFull,div_self (by positivity)]
  · let E := fun B : Fin m → Fin d → Bool =>
      fSDP (signMatrix B) (fun _ => 1) (fun _ => -1) (fun _ => 1) ≤
        8 * ((m:ℝ)*Real.sqrt d + d*Real.sqrt m)
    let t := 4 * Real.sqrt ((d:ℝ)+m)
    have hb := kfBad m d t (by unfold t; positivity) E
      (fun B hB => (kfSDP (signMatrix B) (2*t) (by unfold t; positivity) hB).trans (kfScale m d))
    have hh : ((univ.filter fun B => ¬ E B).card : ℝ) ≤
        (2:ℝ)^(m*d) * Real.exp (-((d:ℝ)+m)) := by
      rw [mul_left_comm] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (kfExp m d) (by positivity))
    have he := congrArg (fun n : ℕ => (n:ℝ)) (card_filter_add_card_filter_not (s := univ) E)
    rw [Nat.cast_add, kfFull] at he
    change 1 - _ ≤ ((univ.filter E).card:ℝ) / ((2:ℝ)^(m*d))
    rw [le_div_iff₀ (by positivity)]
    linarith only [he,hh]

end Sub.S11060
