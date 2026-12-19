import Mathlib
import Audit.A7274

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7958

open Audit.A7274

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem tangentBound {n : ℕ} {g : Ambient n → ℝ} (hc : ConvexOn ℝ Set.univ g)
    (hd : Differentiable ℝ g) (x y : Ambient n) :
    g x + inner ℝ (y-x) (gradient g x) ≤ g y := by
  let L := AffineMap.lineMap (k := ℝ) x y
  have hh : HasDerivAt (g ∘ L) (fderiv ℝ g (L 0) (y-x)) 0 :=
    (hd (L 0)).hasFDerivAt.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have h := (hc.comp_affineMap L).le_slope_of_hasDerivAt (x := 0) (y := 1)
    (by simp) (by simp) zero_lt_one hh
  have he : L 0 = x := by simp [L]
  rw [he, ← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm] at h
  simpa [slope_def_field,L,le_sub_iff_add_le'] using h

theorem convexHalf {n : ℕ} (x y : Ambient n) : Convex ℝ (halfSpace n x y) := by
  intro a ha b hb u v hu hv he
  change inner ℝ (a-y) (x-y) ≤ 0 at ha
  change inner ℝ (b-y) (x-y) ≤ 0 at hb
  change inner ℝ (u • a + v • b - y) (x-y) ≤ 0
  have ht : u • a + v • b - y = u • (a-y) + v • (b-y) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
  rw [ht,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu ha) (mul_nonpos_of_nonneg_of_nonpos hv hb)

theorem projHalf {n : ℕ} {x y : Ambient n} {S : Set (Ambient n)}
    (hc : Convex ℝ S) (hp : IsProjection n x S y) : S ⊆ halfSpace n x y := by
  have h : ‖x-y‖ = ⨅ u : S, ‖x-u.val‖ := by
    have _ : Nonempty S := ⟨⟨y,hp.1⟩⟩
    apply le_antisymm
    · apply le_ciInf
      intro u
      rw [norm_sub_rev, norm_sub_rev x u.val]
      exact hp.2 _ u.property
    · exact ciInf_le (f := fun w : S => ‖x-w.val‖) ⟨0,by rintro _ ⟨u,rfl⟩; exact norm_nonneg _⟩ ⟨y,hp.1⟩
  intro u hu
  change inner ℝ (u-y) (x-y) ≤ 0
  rw [real_inner_comm]
  exact (norm_eq_iInf_iff_real_inner_le_zero hc hp.1).mp h u hu

theorem halfPythagoras {n : ℕ} {x y z : Ambient n} (h : z ∈ halfSpace n x y) :
    ‖z-y‖^2 + ‖y-x‖^2 ≤ ‖z-x‖^2 := by
  change inner ℝ (z-y) (x-y) ≤ 0 at h
  have he := norm_sub_sq_real (z-y) (x-y)
  rw [sub_sub_sub_cancel_right,norm_sub_rev x y] at he
  linarith

theorem gradientNonzero {n : ℕ} {g : Ambient n → ℝ} (hc : ConvexOn ℝ Set.univ g)
    (hd : Differentiable ℝ g) {a x : Ambient n} (ha : g a < 0) (hx : 0 < g x) :
    gradient g x ≠ 0 := by
  intro h
  have hh := tangentBound hc hd x a
  rw [h,inner_zero_right] at hh
  linarith

theorem feasibleHalf {n : ℕ} {g : Ambient n → ℝ} (hc : ConvexOn ℝ Set.univ g)
    (hd : Differentiable ℝ g) {a : Ambient n} (ha : g a < 0) {x z : Ambient n}
    (hz : z = x - (if 0 < g x then g x / ‖gradient g x‖^2 else 0) • gradient g x) :
    {y | g y ≤ 0} ⊆ halfSpace n x z := by
  intro y hy
  change g y ≤ 0 at hy
  change inner ℝ (y-z) (x-z) ≤ 0
  rw [hz,sub_sub_cancel,show ∀ w : Ambient n, y-(x-w) = y-x+w by intro w; abel]
  by_cases hx : 0 < g x
  · have h := tangentBound hc hd x y
    have hn := norm_ne_zero_iff.mpr (gradientNonzero hc hd ha hx)
    rw [ite_eq_left hx,real_inner_smul_right,inner_add_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  · simp [hx]

theorem alwaysInside {n : ℕ} {g : Ambient n → ℝ} (hc : ConvexOn ℝ Set.univ g)
    (hd : Differentiable ℝ g) {a : Ambient n} (ha : g a < 0)
    {x z : ℕ → Ambient n} (hi : HgzIterates n g x z) (t : ℕ) :
    {y | g y ≤ 0} ⊆ halfSpace n (x 0) (x t) := by
  induction t with
  | zero =>
    intro y _
    simp [halfSpace]
  | succ t ih =>
    apply Set.Subset.trans _ (projHalf ((convexHalf _ _).inter (convexHalf _ _)) (hi t).2)
    exact Set.subset_inter ih (feasibleHalf hc hd ha (hi t).1)

-- Convexity bounds the directional derivatives on any ball by the
-- oscillation of g on the concentric ball of radius one larger.
theorem gradientBound {n : ℕ} {g : Ambient n → ℝ} (hc : ConvexOn ℝ Set.univ g)
    (hd : Differentiable ℝ g) (u : Ambient n) (r : ℝ) (hr : 0 ≤ r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Ambient n, ‖x-u‖ ≤ r → ‖gradient g x‖ ≤ M := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall u (r+1)).bddAbove_image hd.continuous.abs.continuousOn
  have hb (v : Ambient n) (hv : ‖v-u‖ ≤ r+1) : |g v| ≤ B :=
    hB ⟨v,by rwa [Metric.mem_closedBall, dist_eq_norm],rfl⟩
  have hnn := (abs_nonneg _).trans (hb u (by simp; linarith))
  refine ⟨2*B,by positivity,?_⟩
  intro x hx
  let v := gradient g x
  by_cases hv : v = 0
  · change ‖v‖ ≤ _
    rw [hv,norm_zero]
    positivity
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y := x + ‖v‖⁻¹ • v
  have hy : ‖y-x‖ = 1 := by
    rw [show y-x = ‖v‖⁻¹ • v by unfold y; abel,norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have ht := tangentBound hc hd x y
  have he : inner ℝ (y-x) (gradient g x) = ‖v‖ := by
    change inner ℝ (y-x) v = _
    rw [show y-x = ‖v‖⁻¹ • v by unfold y; abel, real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  rw [he] at ht
  have h1 := (abs_le.mp (hb x (by linarith))).1
  have h2 := (abs_le.mp (hb y (by linarith [norm_sub_le_norm_sub_add_norm_sub y x u]))).2
  change ‖v‖ ≤ _
  linarith

theorem orbitBound {n : ℕ} {g : Ambient n → ℝ} (hc : ConvexOn ℝ Set.univ g)
    (hd : Differentiable ℝ g) {a : Ambient n} (ha : g a < 0)
    {x z : ℕ → Ambient n} (hi : HgzIterates n g x z) :
    BddAbove (Set.range fun t => ‖gradient g (x t)‖ * ‖x t - a‖) := by
  obtain ⟨M,hM,hb⟩ := gradientBound hc hd (x 0) ‖a-x 0‖ (norm_nonneg _)
  refine ⟨M * (‖a-x 0‖+‖x 0-a‖),?_⟩
  rintro _ ⟨t,rfl⟩
  have h := halfPythagoras (alwaysInside hc hd ha hi t (show a ∈ {y | g y ≤ 0} from ha.le))
  have hx : ‖x t-x 0‖ ≤ ‖a-x 0‖ := by nlinarith [norm_nonneg (a-x 0),sq_nonneg ‖a-x t‖]
  exact mul_le_mul (hb _ hx) ((norm_sub_le_norm_sub_add_norm_sub _ (x 0) _).trans
    (add_le_add_left hx _)) (norm_nonneg _) hM

theorem rhoBounds {n : ℕ} {g : Ambient n → ℝ} {a : Ambient n} (ha : g a < 0)
    {x : ℕ → Ambient n}
    (hb : BddAbove (Set.range fun t => ‖gradient g (x t)‖ * ‖x t - a‖)) :
    0 ≤ rho n g x a ∧ ∀ t, (-1/g a)*(‖gradient g (x t)‖*‖x t-a‖) ≤ rho n g x a := by
  have hc : 0 ≤ -1/g a := div_nonneg_of_nonpos (by norm_num) ha.le
  have hle (t : ℕ) : (-1/g a)*(‖gradient g (x t)‖*‖x t-a‖) ≤ rho n g x a :=
    mul_le_mul_of_nonneg_left (le_ciSup hb t) hc
  exact ⟨(mul_nonneg hc (by positivity)).trans (hle 0),hle⟩

-- Interpolate with the strictly feasible point to bound the distance to a
-- feasible point by the length of the subgradient projection step.
theorem feasibleCorrection {n : ℕ} {g : Ambient n → ℝ} (hc : ConvexOn ℝ Set.univ g)
    (hd : Differentiable ℝ g) {a u z : Ambient n} (ha : g a < 0)
    (hz : z = u - (if 0 < g u then g u / ‖gradient g u‖^2 else 0) • gradient g u) :
    ∃ y, g y ≤ 0 ∧ ‖y-u‖ ≤ (-1/g a)*(‖gradient g u‖*‖u-a‖)*‖z-u‖ := by
  by_cases hu : 0 < g u
  · let c := g u / (g u - g a)
    have hp : 0 < g u - g a := sub_pos.mpr (ha.trans hu)
    have hc0 : 0 ≤ c := (div_pos hu hp).le
    have hc1 : c ≤ 1 := (div_le_one hp).mpr (by linarith)
    have hn := norm_pos_iff.mpr (gradientNonzero hc hd ha hu)
    let y := (1-c) • u + c • a
    have hy : g y ≤ 0 := by
      have ht := hc.2 (Set.mem_univ u) (Set.mem_univ a) (sub_nonneg.mpr hc1) hc0
        (show (1-c)+c = 1 by ring)
      apply ht.trans
      simp only [smul_eq_mul,c]
      field_simp
      linarith
    have hdist : ‖y-u‖ = c * ‖u-a‖ := by
      have he : y-u = c • (a-u) := by unfold y; module
      rw [he, norm_smul,Real.norm_of_nonneg hc0,norm_sub_rev a u]
    have hstep : ‖z-u‖ = g u / ‖gradient g u‖ := by
      rw [hz,ite_eq_left hu,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
        Real.norm_of_nonneg (by positivity)]
      field_simp
    refine ⟨y,hy,?_⟩
    rw [hdist,hstep]
    calc
      _ ≤ g u / (-g a)*‖u-a‖ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hu.le (neg_pos.mpr ha) (by linarith)) (norm_nonneg _)
      _ = _ := by field_simp
  · refine ⟨u,le_of_not_gt hu,?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg_of_nonpos (by norm_num) ha.le)
      (by positivity)) (norm_nonneg _)

theorem normGap {n : ℕ} {g : Ambient n → ℝ} (hc : ConvexOn ℝ Set.univ g)
    (hd : Differentiable ℝ g) {a u s : Ambient n} (ha : g a < 0)
    {x z : ℕ → Ambient n} (hi : HgzIterates n g x z)
    (hp : IsProjection n u {y | g y ≤ 0} s) (t : ℕ) :
    ‖s-u‖ - ‖x t-u‖ ≤ rho n g x a * ‖z t-x t‖ := by
  obtain ⟨y,hy,hdist⟩ := feasibleCorrection hc hd ha (hi t).1
  have ht := (rhoBounds ha (orbitBound hc hd ha hi)).2 t
  have h := hdist.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  linarith [hp.2 y hy,norm_sub_le_norm_sub_add_norm_sub y (x t) u]

theorem gapDrop {R r s v b : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hle : r ≤ R) (hd : R-r ≤ b*v) (hstep : v^2 + r^2 ≤ s^2) :
    (R^2-r^2)^2 ≤ max (8*b^2) 2 * R^2 * ((R^2-r^2) - (R^2-s^2)) := by
  have h1 : R^2-r^2 ≤ 2*R*(b*v) := by
    rw [sq_sub_sq]
    exact mul_le_mul (by linarith) hd (sub_nonneg.mpr hle) (by positivity)
  have h2 : 0 ≤ R^2-r^2 := sub_nonneg.mpr (pow_le_pow_left₀ hr hle _)
  have hm : 4*b^2 ≤ max (8*b^2) 2 :=
    le_trans (by nlinarith [sq_nonneg b]) (le_max_left _ _)
  calc
    _ ≤ (2*R*(b*v))^2 := pow_le_pow_left₀ h2 h1 _
    _ = 4*b^2 * R^2 * v^2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (by linarith)
      (sq_nonneg _) (by positivity)

theorem scalarRate (a : ℕ → ℝ) (K : ℝ) (hk : 0 ≤ K) (h0 : 2*a 0 ≤ K)
    (hd : ∀ t, a (t+1) ≤ a t)
    (hdrop : ∀ t, a t ^ 2 ≤ K*(a t - a (t+1))) (t : ℕ) :
    a t ≤ K / (t+2:ℝ) := by
  induction t with
  | zero => rw [Nat.cast_zero]; linarith
  | succ t ih =>
    have ht : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
    rw [le_div_iff₀ (by positivity)] at ih
    rw [Nat.cast_succ, le_div_iff₀ (by positivity)]
    by_contra! h
    have hm := hd t
    have h1 : K < a t * ((t:ℝ)+1+2) :=
      h.trans_le (mul_le_mul_of_nonneg_right hm (by positivity))
    have hp : 0 < a t := pos_of_mul_pos_left (hk.trans_lt h1) (by positivity)
    have h2 : (a t - a (t+1))*((t:ℝ)+1+2) < a t := by linarith
    have hbad : a t^2 < a t^2 := calc
      _ ≤ K*(a t - a (t+1)) := hdrop t
      _ ≤ a t*((t:ℝ)+1+2)*(a t-a (t+1)) :=
        mul_le_mul_of_nonneg_right h1.le (sub_nonneg.mpr hm)
      _ = a t*((a t-a (t+1))*((t:ℝ)+1+2)) := by ring
      _ < _ := by rw [sq]; exact mul_lt_mul_of_pos_left h2 hp
    exact lt_irrefl _ hbad

theorem sqrtConstant (b : ℝ) (hb : 0 ≤ b) :
    max (8*b^2) 2 ≤ (max (2*Real.sqrt 2*b) (Real.sqrt 2))^2 := by
  apply max_le
  · apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ 2*Real.sqrt 2*b) (le_max_left _ _) 2)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    exact le_of_eq (by ring)
  · exact (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).ge.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)

theorem prove_claim_1 : Audit.A7274.claim_1 := by
  intro n g hc hd a _ ha x z s hi hp
  have hbd := orbitBound hc hd ha hi
  have hb := (rhoBounds ha hbd).1
  let R := ‖s-x 0‖
  let b := rho n g x a
  let A (t : ℕ) := R^2 - ‖x t - x 0‖^2
  let K := max (8*b^2) 2 * R^2
  have hR : 0 ≤ R := norm_nonneg _
  have hpy (t : ℕ) : ‖s-x t‖^2 + ‖x t-x 0‖^2 ≤ R^2 :=
    halfPythagoras (alwaysInside hc hd ha hi t hp.1)
  have hx (t : ℕ) : ‖x t-x 0‖ ≤ R := by nlinarith [hpy t,sq_nonneg ‖s-x t‖]
  have hstep (t : ℕ) : ‖z t-x t‖^2 + ‖x t-x 0‖^2 ≤ ‖x (t+1)-x 0‖^2 := by
    have he := halfPythagoras (hi t).2.1.1
    have hz := halfPythagoras (hi t).2.1.2
    linarith [sq_nonneg ‖x (t+1)-z t‖]
  have h0 : 2*A 0 ≤ K := by
    simp only [A,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hm (t : ℕ) : A (t+1) ≤ A t := by
    unfold A
    linarith [hstep t,sq_nonneg ‖z t-x t‖]
  have hdrop (t : ℕ) : A t^2 ≤ K*(A t-A (t+1)) :=
    gapDrop hR (norm_nonneg _) (hx t) (normGap hc hd ha hi hp t) (hstep t)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨hbd,?_⟩
  intro t
  rw [norm_sub_rev (x 0) s]
  have hrate := scalarRate A K hK h0 hm hdrop t
  refine ⟨hrate,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_rev (x t) s,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have he : ‖s-x t‖^2 ≤ A t := le_sub_iff_add_le.mpr (hpy t)
  exact (he.trans hrate).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sqrtConstant _ hb) (sq_nonneg _)) (by positivity))

end Sub.S7958
