import Mathlib
import Audit.A2678

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11033

open Audit.A2678 Set Filter Topology Finset
open scoped Classical Real
-- Self-contained prerequisites adapted from our issues 11030, 11028 and 10944.


noncomputable def jnArg (x y a : ℝ) := Real.pi / 2 + Real.arctan ((a-x) / y)
noncomputable def jnPhase {d : ℕ} (a : Fin d → ℝ) (x y : ℝ) := ∑ j, jnArg x y (a j)

theorem jnPFactor (x y a : ℝ) (hy : 0 < y) :
    ∃ r : ℝ, 0 < r ∧ (x : ℂ) + y * Complex.I - a =
      (r : ℂ) * Complex.exp ((jnArg x y a : ℂ) * Complex.I) := by
  have hs : 0 < Real.sqrt (1 + ((a - x) / y)^2) := by positivity
  refine ⟨y * Real.sqrt (1 + ((a - x) / y)^2), mul_pos hy hs, ?_⟩
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp [jnArg, Real.sin_add, Real.cos_add, Real.sin_arctan, Real.cos_arctan] <;>
    field_simp
  ring

theorem jnPolar {d : ℕ} {f : CR} {a : Fin d → ℝ} (h : factored f a) (x y : ℝ)
    (hy : 0 < y) : ∃ r : ℝ, 0 < r ∧ f ((x : ℂ) + y * Complex.I) =
      (r : ℂ) * Complex.exp ((jnPhase a x y : ℂ) * Complex.I) := by
  obtain ⟨_, k, hk, hf⟩ := h
  choose r hr he using fun i => jnPFactor x y (a i) hy
  refine ⟨k * ∏ i, r i, mul_pos hk (Finset.prod_pos fun i _ => hr i), ?_⟩
  rw [hf, jnPhase, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sum,
    Finset.sum_mul, Complex.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg ((k : ℂ) * ·) (Finset.prod_congr rfl fun i _ => he i)

noncomputable def jnLAngle (c : ℝ) : ℝ :=
  if 0 < c then Real.pi else if c < 0 then 0 else Real.pi / 2

theorem jnLAngle_limit (c : ℝ) :
    Tendsto (fun t : ℝ => Real.pi / 2 + Real.arctan (c * t)) atTop (𝓝 (jnLAngle c)) := by
  rcases lt_trichotomy 0 c with h | h | h
  · have ht : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have hh := ht.comp (tendsto_id.const_mul_atTop h)
    simpa [Function.comp_def, jnLAngle, h, add_halves] using
      (tendsto_const_nhds (x := Real.pi / 2)).add hh
  · subst c
    simp [jnLAngle]
  · have ht : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
      Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
    have hh := ht.comp (tendsto_id.const_mul_atTop_of_neg h)
    simpa [Function.comp_def, jnLAngle, h.not_gt, h] using
      (tendsto_const_nhds (x := Real.pi / 2)).add hh

theorem jnLAngle_bounds (c : ℝ) : 0 ≤ jnLAngle c ∧ jnLAngle c ≤ Real.pi := by
  unfold jnLAngle
  split_ifs <;> constructor <;> linarith [Real.pi_pos]

theorem jnLAngle_gap {n : ℕ} (a b : Fin (n+1) → ℝ) (ha : Monotone a)
    (hb : Monotone b) (j : Fin n) (x : ℝ) (hx : b j.succ < x) (hy : x < a j.castSucc) :
    Real.pi < ∑ i, (jnLAngle (a i - x) - jnLAngle (b i - x)) := by
  have hlt : j.castSucc < j.succ := Fin.castSucc_lt_succ
  have hA (i : Fin (n+1)) (hi : j.castSucc ≤ i) : jnLAngle (a i - x) = Real.pi :=
    ite_eq_left (sub_pos.mpr (hy.trans_le (ha hi)))
  have hB (i : Fin (n+1)) (hi : i ≤ j.succ) : jnLAngle (b i - x) = 0 := by
    have hbi := sub_neg.mpr ((hb hi).trans_lt hx)
    simp [jnLAngle, hbi, hbi.not_gt]
  calc
    Real.pi < ∑ i ∈ ({j.castSucc, j.succ} : Finset (Fin (n+1))),
        (jnLAngle (a i - x) - jnLAngle (b i - x)) := by
      rw [Finset.sum_pair hlt.ne, hA _ le_rfl, hB _ hlt.le, hA _ hlt.le, hB _ le_rfl]
      linarith [Real.pi_pos]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ _
      apply sub_nonneg.mpr
      rcases le_total i j.succ with hi | hi
      · rw [hB _ hi]
        exact (jnLAngle_bounds _).1
      · rw [hA _ (hlt.le.trans hi)]
        exact (jnLAngle_bounds _).2

theorem jnGap {n : ℕ} (a b : Fin (n+1) → ℝ) (ha : Monotone a) (hb : Monotone b)
    (j : Fin n) (h : b j.succ < a j.castSucc) :
    ∃ x y : ℝ, 0 < y ∧ jnPhase a x y = jnPhase b x y + Real.pi := by
  obtain ⟨x, hx, hy⟩ := exists_between h
  let F := fun t : ℝ => jnPhase a x t⁻¹ - jnPhase b x t⁻¹
  have hc : Continuous F := by
    simp only [F, jnPhase, jnArg, div_inv_eq_mul]
    fun_prop
  have hzero : F 0 = 0 := by simp [F, jnPhase, jnArg]
  have ht (c : Fin (n+1) → ℝ) :
      Tendsto (fun t : ℝ => jnPhase c x t⁻¹) atTop (𝓝 (∑ i, jnLAngle (c i - x))) := by
    simp only [jnPhase, jnArg, div_inv_eq_mul]
    exact tendsto_finsetSum _ fun i _ => jnLAngle_limit _
  have hpi := jnLAngle_gap a b ha hb j x hx hy
  rw [Finset.sum_sub_distrib] at hpi
  have he : ∀ᶠ t in atTop, Real.pi < F t :=
    ((ht a).sub (ht b)).eventually (lt_mem_nhds hpi)
  obtain ⟨u, hu, hfu⟩ := ((eventually_ge_atTop 0).and he).exists
  have h0pi : F 0 < Real.pi := hzero.symm ▸ Real.pi_pos
  obtain ⟨t, htmem, hft⟩ := intermediate_value_Icc hu hc.continuousOn
    (show Real.pi ∈ Set.Icc (F 0) (F u) from ⟨h0pi.le, hfu.le⟩)
  have htpos : 0 < t := by
    apply lt_of_le_of_ne htmem.1
    intro heq
    exact h0pi.ne (heq ▸ hft)
  refine ⟨x, t⁻¹, inv_pos.mpr htpos, ?_⟩
  unfold F at hft
  linarith

theorem jnNonzero {d : ℕ} {f : CR} {a : Fin d → ℝ} (h : factored f a)
    (z : ℂ) (hz : 0 < z.im) : f z ≠ 0 := by
  obtain ⟨r,hr,he⟩ := jnPolar h z.re z.im hz
  rw [Complex.re_add_im] at he
  rw [he]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

theorem jnPair {n : ℕ} {f g : CR} {a b : Fin (n+1) → ℝ}
    (hf : factored f a) (hg : factored g b)
    (hh : ∀ u v : ℝ, 0 < u → 0 < v → u+v = 1 → ∀ z : ℂ, 0 < z.im →
      (u : ℂ)*f z + (v : ℂ)*g z ≠ 0) (j : Fin n) : a j.castSucc ≤ b j.succ := by
  by_contra! h
  obtain ⟨x,y,hy,he⟩ := jnGap a b hf.1 hg.1 j h
  obtain ⟨r,hr,er⟩ := jnPolar hf x y hy
  obtain ⟨s,hs,es⟩ := jnPolar hg x y hy
  have hsum : s / (r+s) + r / (r+s) = 1 := by rw [← add_div,add_comm s]; exact div_self (by positivity)
  apply hh _ _ (by positivity) (by positivity) hsum ((x:ℂ) + y*Complex.I) (by simpa)
  rw [er, es, he, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.ofReal_div, Complex.ofReal_div]
  ring

-- This direction needs only the factorizations, not a choice of normalization.
theorem jnCommon {n k : ℕ} (f : Fin k → CR) (hk : 0 < k)
    (hh : ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
        ∃ a : Fin (n+1) → ℝ, factored (fun z => ∑ i, (c i : ℂ) * f i z) a) :
    common n f := by
  have hf (i : Fin k) : ∃ a : Fin (n+1) → ℝ, factored (f i) a := by
    have he (z : ℂ) : (∑ l, (((Pi.single i 1 : Fin k → ℝ) l) : ℂ) * f l z) = f i z := by
      simp [Pi.single_apply, apply_ite Complex.ofReal, ite_mul]
    simpa only [he] using hh (Pi.single i 1)
      (fun l => by by_cases h : l = i <;> simp [h]) (by simp)
  choose a ha using hf
  have hp (i l : Fin k) (j : Fin n) : a i j.castSucc ≤ a l j.succ := by
    apply jnPair (ha i) (ha l) _ j
    intro u v hu hv hsum z hz
    let c := (Pi.single i u : Fin k → ℝ) + Pi.single l v
    have pos (q : Fin k) : 0 ≤ c q := by
      simp only [c,Pi.add_apply,Pi.single_apply]
      split_ifs <;> positivity
    have he : ∑ q, c q = 1 := by simpa [c, sum_add_distrib] using hsum
    obtain ⟨b,hb⟩ := hh c pos he
    have hn := jnNonzero hb z hz
    simpa [c, Pi.single_apply, apply_ite Complex.ofReal, add_mul, ite_mul, sum_add_distrib] using hn
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  choose l _ hl using fun j : Fin n => exists_max_image univ
    (fun i => a i j.castSucc) univ_nonempty
  refine ⟨fun j => a (l j) j.castSucc, ?_, fun i => ⟨a i, ha i, fun j =>
    ⟨hl j i (mem_univ _), hp (l j) i j⟩⟩⟩
  intro j r hjr
  exact ((ha (l j)).1 (Fin.castSucc_le_castSucc_iff.mpr hjr)).trans (hl r (l j) (mem_univ _))

open Matrix
open scoped ComplexOrder
theorem joWeight {m d : ℕ} (l : Fin m → ℕ)
    (v : (i : Fin m) → Fin (l i) → Vec d) (p : (i : Fin m) → Fin (l i) → ℝ)
    (hp : weights p) (s : ChoiceAt l) (i : Fin m) (c : Fin (l i) → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1) :
    ∃ q : (k : Fin m) → Fin (l k) → ℝ, (∀ k j, 0 ≤ q k j) ∧
      (∀ k, 0 < ∑ j, q k j) ∧ ∀ z : ℂ,
      (∑ j, (c j : ℂ) * (∑ t : ChoiceAt l,
        if (∀ k : Fin m, k < i → t k = s k) ∧ t i = j then leaf v p t z else 0)) =
      ∑ t : ChoiceAt l, leaf v q t z := by
  let w : (k : Fin m) → Fin (l k) → ℝ :=
    Function.update (β := fun k => Fin (l k) → ℝ)
      (fun k j => if k < i ∧ j ≠ s k then 0 else 1) i c
  have wi (j : Fin (l i)) : w i j = c j := by simp [w]
  have wk (k : Fin m) (hk : k ≠ i) (j : Fin (l k)) :
      w k j = if k < i ∧ j ≠ s k then 0 else 1 := by
    simp only [w, Function.update_of_ne hk]
  have hq (k : Fin m) (j : Fin (l k)) : 0 ≤ w k j * p k j := by
    apply mul_nonneg _ (hp.1 k j).le
    by_cases hk : k = i
    · subst k
      rw [wi]
      exact hc j
    · rw [wk k hk]
      split <;> norm_num
  refine ⟨fun k j => w k j * p k j, hq, ?_, ?_⟩
  · intro k
    apply Finset.sum_pos' (fun j _ => hq k j)
    by_cases hk : k = i
    · subst k
      have hex : ∃ j, 0 < c j := by
        by_contra! hn
        have hs : ∑ j, c j ≤ 0 := Finset.sum_nonpos (fun j _ => hn j)
        linarith
      obtain ⟨j, hj⟩ := hex
      refine ⟨j, Finset.mem_univ _, mul_pos ?_ (hp.1 _ _)⟩
      rwa [wi]
    · refine ⟨s k, Finset.mem_univ _, mul_pos ?_ (hp.1 _ _)⟩
      simp [wk k hk]
  · intro z
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro t _
    have heq : leaf v (fun k j => w k j * p k j) t z =
        (∏ k, (w k (t k) : ℂ)) * leaf v p t z := by
      simp only [leaf, Complex.ofReal_mul, Finset.prod_mul_distrib, mul_assoc]
    rw [heq]
    by_cases ht : ∀ k : Fin m, k < i → t k = s k
    · have hw : (∏ k, (w k (t k) : ℂ)) = (c (t i) : ℂ) := by
        rw [Finset.prod_eq_single i, wi]
        · intro k _ hk
          simp [wk k hk]
          exact ht k
        · simp
      rw [hw, Finset.sum_eq_single (t i)]
      · rw [ite_eq_left (And.intro ht (rfl : t i = t i))]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · have hw : (∏ k, (w k (t k) : ℂ)) = 0 := by
        push Not at ht
        obtain ⟨k, hk, hne⟩ := ht
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        simp [wk k hk.ne, hk, hne]
      simp [ht, hw]


theorem joNorm {d m : ℕ} (l : Fin m → ℕ) (v : (i : Fin m) → Fin (l i) → Vec d)
    (q : (i : Fin m) → Fin (l i) → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hpos : ∀ i, 0 < ∑ j, q i j) :
    ∃ a : Fin d → ℝ, factored (fun z => ∑ s : ChoiceAt l, leaf v q s z) a := by
  let w := fun i => ∑ j, q i j
  let r := fun i j => q i j / w i
  have hr (i) : ∑ j, r i j = 1 := by
    simp only [r, ← Finset.sum_div]
    exact div_self (hpos i).ne'
  let A : Fin m → Mat d := fun i => ∑ j, (r i j : ℂ) • outerM (v i j)
  have hA (i) : (A i).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro j _
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.nonneg_iff.mpr
      ⟨div_nonneg (hq i j) (hpos i).le, rfl⟩)
  obtain ⟨a,ha,k,hk,he⟩ := prove_claim_18 d m A hA
  refine ⟨a, ha, (∏ i, w i) * k, mul_pos (prod_pos (fun i _ => hpos i)) hk, ?_⟩
  intro z
  have eq : (∑ s : ChoiceAt l, leaf v q s z) = (∏ i, (w i : ℂ)) * mixed A z := by
    have hrw : (∑ s : ChoiceAt l, leaf v r s z) = mixed A z := iter16 l v r hr (z • (1:Mat d))
    rw [← hrw, Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    unfold leaf
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [← Complex.ofReal_mul, show w i * r i (s i) = q i (s i) from
      mul_div_cancel₀ _ (hpos i).ne']
  dsimp only
  rw [eq, he, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc]

-- We prove the family property even with repeated atoms. This also covers zero vectors.
theorem jpFamily (n m : ℕ) (l : Fin m → ℕ) (v : (i : Fin m) → Fin (l i) → Vec (n+1))
    (p : (i : Fin m) → Fin (l i) → ℝ) : weights p → family n l (leaf v p) := by
  intro hp
  constructor
  · intro s
    let q := fun i j => if j = s i then p i j else 0
    have hq (i) (j) : 0 ≤ q i j := by
      dsimp [q]
      split
      · exact (hp.1 i j).le
      · exact le_rfl
    have hpos (i) : 0 < ∑ j, q i j := by simpa [q] using hp.1 i (s i)
    have e : (fun z => ∑ t : ChoiceAt l, leaf v q t z) = leaf v p s := by
      funext z
      rw [sum_eq_single s]
      · simp [leaf,q]
      · intro t _ hts
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hts
        have hn : ∏ k, (q k (t k) : ℂ) = 0 :=
          prod_eq_zero (mem_univ i) (by simp [q,hi])
        rw [leaf, hn, zero_mul]
      · simp
    rw [← e]
    exact joNorm l v q hq hpos
  intro s i
  apply jnCommon _ (Fin.pos (s i))
  intro c hc h1
  obtain ⟨q,hq,hpos,he⟩ := joWeight l v p hp s i c hc h1
  simp only [he]
  exact joNorm l v q hq hpos

-- Self-contained prerequisites from our barrier proofs in issue 11028.

private theorem jmSPnorm (z w : ℂ) :
    ‖z - (starRingEnd ℂ) w‖ ^ 2 = ‖z - w‖ ^ 2 + 4 * z.im * w.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem jmSPden {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    z - (starRingEnd ℂ) w ≠ 0 := by
  intro he
  have him := congrArg Complex.im he
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
  linarith

private theorem jmSPball {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖(z - w) / (z - (starRingEnd ℂ) w)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (jmSPden hz hw))]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [jmSPnorm]
  exact lt_add_of_pos_right _ (by positivity)

private theorem jmSPunit {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hu
  exact lt_irrefl _ hu

private theorem jmSPupper {w u : ℂ} (hw : 0 < w.im) (hu : ‖u‖ < 1) :
    0 < ((w - u * (starRingEnd ℂ) w) / (1 - u)).im := by
  have hsq : Complex.normSq u < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simpa using (sq_lt_sq₀ (norm_nonneg u) zero_le_one).mpr hu
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr (jmSPunit hu))
  convert mul_pos hw (sub_pos.mpr hsq) using 1
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re,
    Complex.one_im, Complex.one_re, Complex.conj_im, Complex.conj_re, Complex.normSq_apply]
  ring

private theorem jmSPinverse {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    (w - (z - w) / (z - (starRingEnd ℂ) w) * (starRingEnd ℂ) w) /
      (1 - (z - w) / (z - (starRingEnd ℂ) w)) = z := by
  apply (div_eq_iff (jmSPunit (jmSPball hz hw))).mpr
  have h := jmSPden hz hw
  field_simp
  ring

theorem jmSchwarz (f : ℂ → ℂ)
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    (hi : ∀ z : ℂ, 0 < z.im → 0 < (f z).im)
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖f z - f w‖ ^ 2 * z.im * w.im ≤ ‖z - w‖ ^ 2 * (f z).im * (f w).im := by
  -- Conjugate f by Cayley maps centered at w and at f w.
  let g (u : ℂ) := (w - u * (starRingEnd ℂ) w) / (1 - u)
  let F (u : ℂ) := (f (g u) - f w) / (f (g u) - (starRingEnd ℂ) (f w))
  have hdF : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    intro u hu
    have hu' : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
    have hgu : 0 < (g u).im := jmSPupper hw hu'
    have hgd : DifferentiableAt ℂ g u := by
      have hdu : DifferentiableAt ℂ (fun u : ℂ => u) u := differentiableAt_id
      exact ((differentiableAt_const w).sub (hdu.mul_const ((starRingEnd ℂ) w))).div
        ((differentiableAt_const (1 : ℂ)).sub hdu) (jmSPunit hu')
    have hfd : DifferentiableAt ℂ (fun u => f (g u)) u := (hd (g u) hgu).comp u hgd
    exact ((hfd.sub_const (f w)).div (hfd.sub_const ((starRingEnd ℂ) (f w)))
      (jmSPden (hi (g u) hgu) (hi w hw))).differentiableWithinAt
  have hmF : MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro u hu
    have hu' : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (jmSPball (hi (g u) (jmSPupper hw hu')) (hi w hw)).le
  have hzero : F 0 = 0 := by simp [F, g]
  have h := Complex.norm_le_norm_of_mapsTo_ball hdF hmF hzero (jmSPball hz hw)
  unfold F g at h
  rw [jmSPinverse hz hw, norm_div, norm_div] at h
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow, div_pow, div_le_div_iff₀
    (pow_pos (norm_pos_iff.mpr (jmSPden (hi z hz) (hi w hw))) 2)
    (pow_pos (norm_pos_iff.mpr (jmSPden hz hw)) 2),
    jmSPnorm z w, jmSPnorm (f z) (f w)] at hsq
  linarith only [hsq]

theorem jmRight (f g : ℝ → ℝ)
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (g x) x)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 < g x)
    (hsp : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (f y - f x)^2 ≤ (y-x)^2 * g x * g y)
    (hinc : StrictMonoOn f (Ici 0)) (x y : ℝ) (hx : 0 ≤ x) (hy : x < y) :
    f y - f x ≤ g x * (y - x) := by
  have hf (t : ℝ) (ht : x < t) : 0 < f t - f x :=
    sub_pos.mpr (hinc hx (hx.trans ht.le) ht)
  let H (t : ℝ) := (t - x)⁻¹ - g x * (f t - f x)⁻¹
  let H' (t : ℝ) := -1 / (t - x)^2 - g x * (-g t / (f t - f x)^2)
  have hH (t : ℝ) (ht : x < t) : HasDerivAt H (H' t) t :=
    (((hasDerivAt_id' t).sub_const x).fun_inv (sub_pos.mpr ht).ne').fun_sub
      ((((hd t (hx.trans ht.le)).sub_const (f x)).fun_inv (hf t ht).ne').const_mul (g x))
  have hmono : MonotoneOn H (Ioi x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) (f' := H')
      (fun t ht => (hH t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hH t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have hxt : x < t := interior_subset ht
    unfold H'
    rw [sub_nonneg, ← mul_div_assoc, mul_neg, neg_div, neg_div, neg_le_neg_iff,
      div_le_div_iff₀ (pow_pos (sub_pos.mpr hxt) _) (pow_pos (hf t hxt) _)]
    linarith only [hsp x t hx (hx.trans hxt.le)]
  have hle : H y ≤ 0 := by
    apply ge_of_tendsto (tendsto_inv_atTop_zero (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop (y - x)] with r hr
    have hyr : y ≤ r + x := sub_le_iff_le_add.mp hr
    have hxr : r + x ∈ Ioi x := hy.trans_le hyr
    refine (hmono hy hxr hyr).trans ?_
    unfold H
    rw [add_sub_cancel_right]
    exact sub_le_self _ (mul_nonneg (hp x hx).le (inv_nonneg.mpr (hf _ hxr).le))
  unfold H at hle
  rwa [sub_nonpos, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (sub_pos.mpr hy) (hf y hy),
    one_mul] at hle

theorem jmReal (f g : ℝ → ℝ) (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (g x) x)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 < g x)
    (hsp : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (f y - f x)^2 ≤ (y-x)^2 * g x * g y)
    (b : ℝ) (hb : 0 ≤ b) : 0 ≤ f b - f 0 ∧ b * g b ≤ f b - f 0 := by
  have hinc : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hp x (interior_subset hx))
  refine ⟨sub_nonneg.mpr (hinc.monotoneOn (mem_Ici.mpr le_rfl) hb hb), ?_⟩
  rcases hb.eq_or_lt with rfl | hpos
  · simp
  let q (x : ℝ) := (f b - f x) / (b - x)
  let q' (x : ℝ) := (-g x * (b - x) - (f b - f x) * -1) / (b - x)^2
  have hq (x : ℝ) (hx : x ∈ Ico 0 b) : HasDerivAt q (q' x) x :=
    ((hd x hx.1).const_sub (f b)).fun_div ((hasDerivAt_id' x).const_sub b) (sub_pos.mpr hx.2).ne'
  have hanti : AntitoneOn q (Ico 0 b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _) (f' := q')
      (fun x hx => (hq x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hq x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ Ico 0 b := interior_subset hx
    exact div_nonpos_of_nonpos_of_nonneg (by
      linarith only [jmRight f g hd hp hsp hinc x b hx'.1 hx'.2]) (sq_nonneg _)
  have hl : Tendsto q (𝓝[<] b) (𝓝 (g b)) := by
    apply ((hd b hpos.le).tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)).congr
    intro x
    rw [slope_comm, slope_def_field]
  have hle : g b ≤ q 0 := by
    apply le_of_tendsto hl
    filter_upwards [Ico_mem_nhdsLT hpos] with x hx
    exact hanti ⟨le_rfl, hpos⟩ hx hx.1
  unfold q at hle
  rw [sub_zero, le_div_iff₀ hpos, mul_comm] at hle
  exact hle

theorem jmISlice {m : ℕ} (p : Multi m) (i : Fin m) (w : Vec m) :
    ∃ q : Polynomial ℂ,
      (∀ z : ℂ, q.eval z = MvPolynomial.eval₂ Complex.ofRealHom
        (fun j => w j + if j = i then z else 0) p) ∧
      q.derivative.eval 0 = MvPolynomial.eval₂ Complex.ofRealHom w (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨Polynomial.C (Complex.ofRealHom a), by simp, by simp⟩
  | add p r ihp ihr =>
    obtain ⟨q, hq, hdq⟩ := ihp
    obtain ⟨t, ht, hdt⟩ := ihr
    exact ⟨q + t, by simp [hq, ht], by simp [hdq, hdt]⟩
  | mul_X p j ih =>
    obtain ⟨q, hq, hdq⟩ := ih
    refine ⟨q * (Polynomial.C (w j) + if j = i then Polynomial.X else 0), ?_, ?_⟩
    · intro z
      by_cases hji : j = i <;> simp [hji, hq, MvPolynomial.eval₂_mul]
    · have h0 : q.eval 0 = MvPolynomial.eval₂ Complex.ofRealHom w p := by simpa using hq 0
      rw [MvPolynomial.pderiv_mul]
      by_cases hji : j = i
      · subst j
        simp [Polynomial.derivative_mul, hdq, h0, MvPolynomial.eval₂_mul]
      · simp [hji, Polynomial.derivative_mul, hdq,
          MvPolynomial.pderiv_X_of_ne hji, MvPolynomial.eval₂_mul]

theorem jmISum (s : Multiset ℂ) (hs : ∀ z ∈ s, z.im ≤ 0) :
    ((s.map fun z => 1 / (0 - z)).sum).im ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    apply add_nonpos
    · rw [one_div, Complex.inv_im, Complex.sub_im, Complex.zero_im, zero_sub, neg_neg]
      exact div_nonpos_of_nonpos_of_nonneg (hs z (by simp)) (Complex.normSq_nonneg _)
    · exact ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)

theorem jmIm {m : ℕ} (p : Multi m) (hp : realStable p) (i : Fin m) (w : Vec m) (hw : upper w) :
    (MvPolynomial.eval₂ Complex.ofRealHom w (MvPolynomial.pderiv i p) /
      MvPolynomial.eval₂ Complex.ofRealHom w p).im ≤ 0 := by
  obtain ⟨q, hq, hdq⟩ := jmISlice p i w
  have h0 : q.eval 0 = MvPolynomial.eval₂ Complex.ofRealHom w p := by simpa using hq 0
  have hn : q.eval 0 ≠ 0 := h0.trans_ne (hp w hw)
  have hqne : q ≠ 0 := by
    intro he
    exact hn (by rw [he, Polynomial.eval_zero])
  rw [← hdq, ← h0, (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hn]
  apply jmISum
  intro z hz
  by_contra! him
  have hr : q.eval z = 0 := (Polynomial.mem_roots hqne).mp hz
  rw [hq] at hr
  refine hp _ ?_ hr
  intro j
  by_cases hji : j = i
  · simpa [hji] using add_pos (hw i) him
  · simpa [hji] using hw j

open MvPolynomial

noncomputable def jmZ {m : ℕ} (z : RV m) (j : Fin m) (a : ℝ) (s : ℂ) : Vec m :=
  fun k => ((z k : ℂ) + a * Complex.I) + if k = j then s else 0

noncomputable def jmEv {m : ℕ} (p : Multi m) (z : RV m) (j : Fin m) (a : ℝ) (s : ℂ) :=
  eval₂ Complex.ofRealHom (jmZ z j a s) p

theorem jmUpper {m : ℕ} (z : RV m) (j : Fin m) {a : ℝ} {s : ℂ}
    (ha : 0 < a) (hs : 0 < s.im) : upper (jmZ z j a s) := by
  intro k
  by_cases h : k = j <;> simp [jmZ, h] <;> linarith

theorem jmCont {m : ℕ} (p : Multi m) (z : RV m) (j : Fin m) (s : ℂ) :
    Continuous (fun a => jmEv p z j a s) := by
  unfold jmEv
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X]
    exact hp.mul (by unfold jmZ; fun_prop)

theorem jmDer {m : ℕ} (p : Multi m) (z : RV m) (j : Fin m) (a : ℝ) (s : ℂ) :
    HasDerivAt (jmEv p z j a) (jmEv (pderiv j p) z j a s) s := by
  unfold jmEv
  induction p using MvPolynomial.induction_on with
  | C a => simp only [pderiv_C, eval₂_zero, eval₂_C]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add,eval₂_add]; exact hp.add hq
  | mul_X p k hp =>
    simp only [pderiv_mul, pderiv_X, eval₂_add, eval₂_mul, eval₂_X]
    apply HasDerivAt.fun_mul hp
    by_cases h : k = j
    · simp only [jmZ,Pi.single_apply,h, ite_true,eval₂_one]
      exact (hasDerivAt_id' _).const_add _
    · simp only [jmZ,Pi.single_apply,h, ite_false,eval₂_zero]
      exact hasDerivAt_const _ _

theorem jmCast {m : ℕ} (p : Multi m) (z : RV m) (j : Fin m) (x : ℝ) :
    jmEv p z j 0 x = (valR p (z + Pi.single j x) : ℂ) := by
  have e := MvPolynomial.eval₂_comp Complex.ofRealHom (z + Pi.single j x) p
  have u : (⇑Complex.ofRealHom ∘ (z + Pi.single j x)) = jmZ z j 0 x := by
    funext k
    by_cases h : k = j <;> simp [jmZ, h]
  rw [u] at e
  exact e.symm


noncomputable def jmDelta {m : ℕ} (p : Multi m) (i j : Fin m) (v : RV m) : ℝ :=
  (valR (pderiv j (pderiv i p)) v * valR p v - valR (pderiv i p) v *
      valR (pderiv j p) v) / valR p v ^ 2

noncomputable def jmFunc {m : ℕ} (p : Multi m) (z : RV m) (i j : Fin m)
    (a : ℝ) (s : ℂ) := s - jmEv (pderiv i p) z j a s / jmEv p z j a s

theorem jmQDer {m : ℕ} (p : Multi m) (z : RV m) (i j : Fin m) (x : ℝ)
    (hne : valR p (z + Pi.single j x) ≠ 0) :
    HasDerivAt (fun s => jmEv (pderiv i p) z j 0 s / jmEv p z j 0 s)
      (jmDelta p i j (z + Pi.single j x) : ℂ) (x:ℂ) := by
  have hn : jmEv p z j 0 (x:ℂ) ≠ 0 := by rw [jmCast]; exact Complex.ofReal_ne_zero.mpr hne
  have h := (jmDer (pderiv i p) z j 0 x).fun_div (jmDer p z j 0 x) hn
  simp only [jmCast] at h
  simp only [jmDelta, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  exact h

theorem jmBarDer {m : ℕ} (p : Multi m) (z : RV m) (i j : Fin m) (x : ℝ)
    (hne : valR p (z + Pi.single j x) ≠ 0) :
    HasDerivAt (fun t : ℝ => barrier p i (z + Pi.single j t))
      ((valR (pderiv j (pderiv i p)) (z + Pi.single j x) * valR p (z + Pi.single j x) -
        valR (pderiv i p) (z + Pi.single j x) * valR (pderiv j p) (z + Pi.single j x)) /
          valR p (z + Pi.single j x) ^ 2) x := by
  simpa only [jmCast, ← Complex.ofReal_div, Complex.ofReal_re, barrier, jmDelta] using
    (jmQDer p z i j x hne).real_of_complex

noncomputable def jmUp (x t : ℝ) : ℂ := x + (t : ℂ) * Complex.I

theorem jmUpLim (x : ℝ) : Tendsto (jmUp x) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
  have h : Continuous (jmUp x) := by unfold jmUp; fun_prop
  simpa [jmUp] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem jmUpIm (x t : ℝ) : (jmUp x t).im = t := by simp [jmUp]

theorem jmSlope {F : ℂ → ℂ} {x f g : ℝ}
    (hd : HasDerivAt F (g : ℂ) x) (hv : F x = (f : ℂ)) :
    Tendsto (fun t : ℝ => (F (jmUp x t)).im / t) (𝓝[>] 0) (𝓝 g) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)*Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [jmUp] using (show Tendsto (fun t => jmUp 0 t) _ _ from jmUpLim 0)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))) Complex.I_ne_zero
  have hl := Complex.continuous_re.continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht)
  have calcRe (a : ℂ) (t : ℝ) :
      (((t : ℂ) * Complex.I)⁻¹ * (a - f)).re = a.im / t := by
    rw [← div_eq_inv_mul, mul_comm (t:ℂ), ← div_div, Complex.div_ofReal_re, Complex.div_I]
    simp
  simpa only [Function.comp_def, smul_eq_mul, hv, calcRe, Complex.ofReal_re, jmUp] using hl

theorem jmLimitPick (F : ℝ → ℂ → ℂ) (D : ℂ → ℂ)
    (hd : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.im → DifferentiableAt ℂ (F a) s)
    (hi : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.im → s.im ≤ (F a s).im)
    (hl : ∀ s : ℂ, D s ≠ 0 → Tendsto (fun a => F a s) (𝓝[>] 0) (𝓝 (F 0 s)))
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) (dz : D z ≠ 0) (dw : D w ≠ 0) :
    z.im ≤ (F 0 z).im ∧
    ‖F 0 z - F 0 w‖ ^ 2 * z.im * w.im ≤ ‖z-w‖ ^ 2 * (F 0 z).im * (F 0 w).im := by
  have iz := Complex.continuous_im.continuousAt.tendsto.comp (hl z dz)
  have iw := Complex.continuous_im.continuousAt.tendsto.comp (hl w dw)
  refine ⟨ge_of_tendsto iz ?_, le_of_tendsto_of_tendsto
    (((((hl z dz).sub (hl w dw)).norm.pow 2).mul_const z.im).mul_const w.im)
    ((iz.const_mul (‖z-w‖ ^ 2)).mul iw) ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with a ha using hi a ha z hz
  filter_upwards [self_mem_nhdsWithin] with a ha using
    jmSchwarz (F a) (hd a ha) (fun s hs => hs.trans_le (hi a ha s hs)) z w hz hw


theorem jmEdge (F : ℝ → ℂ → ℂ) (D : ℂ → ℂ)
    (hd : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.im → DifferentiableAt ℂ (F a) s)
    (hi : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.im → s.im ≤ (F a s).im)
    (hl : ∀ s : ℂ, D s ≠ 0 → Tendsto (fun a => F a s) (𝓝[>] 0) (𝓝 (F 0 s)))
    (f g : ℝ → ℝ) (hv : ∀ x : ℝ, F 0 x = (f x : ℂ))
    (hD : Continuous D) (hD0 : ∀ x : ℝ, 0 ≤ x → D x ≠ 0)
    (hder : ∀ x : ℝ, 0 ≤ x → HasDerivAt (F 0) (g x : ℂ) x)
    (b : ℝ) (hb : 0 ≤ b) :
    b ≤ f b - f 0 ∧ b * g b ≤ f b - f 0 := by
  have hlim (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun t => (F 0 (jmUp x t)).im / t) (𝓝[>] 0) (𝓝 (g x)) :=
    jmSlope (hder x hx) (hv x)
  have hev (x : ℝ) (hx : 0 ≤ x) : ∀ᶠ t in 𝓝[>] (0:ℝ), D (jmUp x t) ≠ 0 :=
    ((hD.tendsto _).comp (jmUpLim x)).eventually_ne (hD0 x hx)
  have hpos (x : ℝ) (hx : 0 ≤ x) : 1 ≤ g x := by
    apply ge_of_tendsto (hlim x hx)
    filter_upwards [self_mem_nhdsWithin,hev x hx] with t ht h
    change 0 < t at ht
    have h' : 0 < (jmUp x t).im := (jmUpIm x t).symm ▸ ht
    apply (one_le_div ht).mpr
    simpa only [jmUpIm] using (jmLimitPick F D hd hi hl _ _ h' h' h h).1
  have hsp (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (f y - f x)^2 ≤ (y-x)^2 * g x * g y := by
    have lim (u : ℝ) (hu : 0 ≤ u) : Tendsto (fun t => F 0 (jmUp u t)) (𝓝[>] 0)
        (𝓝 (f u : ℂ)) := hv u ▸ (hder u hu).continuousAt.tendsto.comp (jmUpLim u)
    have hn := ((lim y hy).sub (lim x hx)).norm.pow 2
    have hm := ((jmUpLim y).sub (jmUpLim x)).norm.pow 2
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hn hm
    apply le_of_tendsto_of_tendsto hn ((hm.mul (hlim x hx)).mul (hlim y hy))
    filter_upwards [self_mem_nhdsWithin,hev x hx,hev y hy] with t ht dx dy
    change 0 < t at ht
    have h' (u : ℝ) : 0 < (jmUp u t).im := by rw [jmUpIm]; exact ht
    have h := (jmLimitPick F D hd hi hl _ _ (h' y) (h' x) dy dx).2
    rw [jmUpIm, jmUpIm] at h
    field_simp
    linarith only [h]
  have hreal (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (g x) x := by
    simpa only [hv, Complex.ofReal_re] using (hder x hx).real_of_complex
  refine ⟨?_,(jmReal f g hreal (fun x hx => zero_lt_one.trans_le (hpos x hx)) hsp b hb).2⟩
  have hdf (x : ℝ) (hx : x ∈ Ici (0:ℝ)) := (hreal x hx).sub (hasDerivAt_id' x)
  have hm : MonotoneOn (fun x => f x - x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx =>
      (hdf x hx).continuousAt.continuousWithinAt) (fun x hx =>
      (hdf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    exact (hdf x (interior_subset hx)).deriv.symm ▸ sub_nonneg.mpr (hpos x (interior_subset hx))
  have h := hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hb) hb
  dsimp at h
  linarith


-- Apply the upper half-plane estimate first with a positive imaginary
-- shift in every variable. Only take limits where the denominator is nonzero.
-- Adding the identity to the negative logarithmic derivative makes the
-- boundary slope strictly positive even in the constant case.
theorem joBarrier4 : claim_24 := by
  intro m p z hp ha i j b hb
  let f := fun t : ℝ => t - barrier p i (z + Pi.single j t)
  let g := fun t : ℝ => 1 - jmDelta p i j (z + Pi.single j t)
  let F := jmFunc p z i j
  let D := jmEv p z j 0
  have hd (a : ℝ) (he : 0 < a) (s : ℂ) (hs : 0 < s.im) : DifferentiableAt ℂ (F a) s := by
    exact ((hasDerivAt_id' s).differentiableAt.sub ((jmDer (pderiv i p) z j a s).differentiableAt.div
      (jmDer p z j a s).differentiableAt (hp _ (jmUpper z j he hs))))
  have hi (a : ℝ) (he : 0 < a) (s : ℂ) (hs : 0 < s.im) : s.im ≤ (F a s).im := by
    dsimp only [F, jmFunc, Complex.sub_im]
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (jmIm p hp i _ (jmUpper z j he hs)))
  have hl (s : ℂ) (hne : D s ≠ 0) :
      Tendsto (fun a => F a s) (𝓝[>] 0) (𝓝 (F 0 s)) := by
    exact (tendsto_const_nhds.sub (((jmCont (pderiv i p) z j s).tendsto 0).div
      ((jmCont p z j s).tendsto 0) hne)).mono_left nhdsWithin_le_nhds
  have hv (x : ℝ) : F 0 (x:ℂ) = (f x : ℂ) := by
    simp only [F, f, jmFunc, jmCast, Complex.ofReal_sub, Complex.ofReal_div, barrier]
  have hne (x : ℝ) (hx : 0 ≤ x) : valR p (z + Pi.single j x) ≠ 0 := by
    apply ne_of_gt
    apply ha
    intro k
    by_cases h : k = j <;> simp [h,hx]
  have hD : Continuous D := continuous_iff_continuousAt.mpr
    (fun s => (jmDer p z j 0 s).continuousAt)
  have hD0 (x : ℝ) (hx : 0 ≤ x) : D (x:ℂ) ≠ 0 := by
    rw [show D = jmEv p z j 0 from rfl, jmCast]
    exact Complex.ofReal_ne_zero.mpr (hne x hx)
  have hg (x : ℝ) (hx : 0 ≤ x) : HasDerivAt (F 0) (g x : ℂ) (x:ℂ) := by
    simp only [g, Complex.ofReal_sub, Complex.ofReal_one]
    exact (hasDerivAt_id' _).sub (jmQDer p z i j x (hne x hx))
  obtain ⟨h1,h2⟩ := jmEdge F D hd hi hl f g hv hD hD0 hg b hb
  rw [(jmBarDer p z i j b (hne b hb)).deriv]
  simp only [f, g, Pi.single_zero, add_zero, jmDelta] at h1 h2
  constructor <;> linarith only [h1, h2]

theorem jmEMono {m : ℕ} (p : Multi m) (z t : RV m) (i : Fin m)
    (hp : realStable p) (hz : isAbove p z) (ht : ∀ k, 0 ≤ t k) :
    barrier p i (z + t) ≤ barrier p i z := by
  -- Insert one coordinate at a time, preserving the above-roots condition.
  have step (s : Finset (Fin m)) :
      barrier p i (z + ∑ k ∈ s, Pi.single k (t k)) ≤ barrier p i z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hs : 0 ≤ ∑ k ∈ s, (Pi.single k (t k) : RV m) :=
        Finset.sum_nonneg fun k _ => Pi.single_nonneg.mpr (ht k)
      have ha : isAbove p (z + ∑ k ∈ s, Pi.single k (t k)) := by
        intro u hu
        rw [add_assoc]
        exact hz _ fun k => add_nonneg (hs k) (hu k)
      rw [Finset.sum_insert hj, add_comm (Pi.single j (t j) : RV m), ← add_assoc]
      exact (joBarrier4 m p _ hp ha i j (t j) (ht j)).1.trans ih
  simpa only [Finset.univ_sum_single] using step Finset.univ

-- [NOTE] ksbarriers.tex L319 uses x+t in the proof for z+t in the statement.
theorem joBarrier5 : claim_25 := by
  intro m p z i hp hz hi t ht
  have h := (jmEMono p z t i hp hz ht).trans_lt hi
  have hlt := (div_lt_iff₀ (hz t ht)).mp h
  simpa [valR, sub_pos] using hlt

theorem jmEineq (a b u v c δ : ℝ) (hb : 0 < b) (hδ : 0 < δ)
    (hj : v / b ≤ 1 - 1 / δ) (hi : u / b ≤ a)
    (hd : u / b ≤ a + δ * ((c * b - u * v) / b ^ 2)) :
    0 < b - v ∧ (u - c) / (b - v) ≤ a := by
  have hv : v / b < 1 := hj.trans_lt (sub_lt_self _ (one_div_pos.mpr hδ))
  have hpos : 0 < b - v := sub_pos.mpr (by simpa using (div_lt_iff₀ hb).mp hv)
  have h1 : 1 ≤ δ * (1 - v / b) := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    linarith only [hj]
  -- Multiply the nonnegative drop a - u / b by a factor at least one.
  have h2 := le_mul_of_one_le_left (sub_nonneg.mpr hi) h1
  have h3 : -((c * b - u * v) / b ^ 2) ≤ (1 - v / b) * (a - u / b) := by
    apply le_of_mul_le_mul_left _ hδ
    linarith only [h2, hd]
  refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
  field_simp at h3
  apply le_of_mul_le_mul_left _ hb
  linarith only [h3]

-- [REPAIR] L391 uses i for j (see L371,L393), and L386 may divide by zero, so we multiply instead.
-- [REPAIR] L336-L339 require the shifted barrier to exist. We prove (p - ∂ⱼp)(z + δeⱼ) ≠ 0 explicitly since division is total here. This follows from Φʲ ≤ 1 - 1/δ < 1 and monotonicity, with no extra premise.
theorem joBarrier6 : claim_26 := by
  intro m p z j δ hp hz hδ hj i
  have hb := hz (Pi.single j δ) (Pi.single_nonneg.mpr hδ.le)
  have hv := (joBarrier4 m p z hp hz j j δ hδ.le).1.trans hj
  obtain ⟨hi, hd⟩ := joBarrier4 m p z hp hz i j δ hδ.le
  rw [(jmBarDer p z i j δ hb.ne').deriv] at hd
  obtain ⟨hne, hle⟩ := jmEineq (barrier p i z) _ _ _ _ δ hb hδ hv hi hd
  refine ⟨?_, ?_⟩
  · simpa [valR] using hne.ne'
  · simpa [barrier, valR, MvPolynomial.pderiv_comm i j p] using hle


theorem joStable {m : ℕ} (p : Multi m) (i : Fin m) (hp : realStable p) :
    realStable (p - MvPolynomial.pderiv i p) := by
  intro w hw
  obtain ⟨q, hq, hdq⟩ := jmISlice p i w
  have h0 : q.eval 0 = MvPolynomial.eval₂ Complex.ofRealHom w p := by simpa using hq 0
  have hn : q.eval 0 ≠ 0 := h0.trans_ne (hp w hw)
  have hqne : q ≠ 0 := by
    intro he
    exact hn (by rw [he, Polynomial.eval_zero])
  have roots : ∀ r ∈ q.roots, (1 : ℝ) * r.im < 0 := by
    intro r hr
    rw [one_mul]
    by_contra! him
    have hz : q.eval r = 0 := (Polynomial.mem_roots hqne).mp hr
    rw [hq] at hz
    refine hp _ ?_ hz
    intro j
    by_cases hji : j = i
    · simpa [hji] using add_pos_of_pos_of_nonneg (hw i) him
    · simpa [hji] using hw j
  rw [MvPolynomial.eval₂_sub, ← h0, ← hdq, sub_ne_zero]
  intro he
  have hs := (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hn
  rw [← he, div_self hn] at hs
  rcases negSum18 1 q.roots roots with h | h <;> rw [← hs] at h <;> simp at h

theorem joAct {m : ℕ} (p : Multi m) (i : Fin m) :
    (fun z : Vec m => MvPolynomial.eval₂ Complex.ofRealHom z (p - MvPolynomial.pderiv i p)) =
      varAct i (fun z => MvPolynomial.eval₂ Complex.ofRealHom z p) := by
  funext w
  obtain ⟨q, hq, hdq⟩ := jmISlice p i w
  have he : (fun t : ℂ => MvPolynomial.eval₂ Complex.ofRealHom (w + Pi.single i t) p) =
      (fun t => q.eval t) := by
    funext t
    rw [hq]
    have hw : (w + Pi.single i t : Vec m) = fun j => w j + if j = i then t else 0 := by
      funext j
      simp [Pi.single_apply]
    rw [hw]
  rw [MvPolynomial.eval₂_sub, varAct, he, Polynomial.deriv, hdq]

theorem joRpReal {m : ℕ} (q : MvPolynomial (Fin m) ℂ)
    (h : MvPolynomial.map (starRingEnd ℂ) q = q) :
    ∃ p : Multi m, MvPolynomial.map Complex.ofRealHom p = q := by
  let p : Multi m := ⟨Finsupp.mapRange Complex.re Complex.zero_re q.coeff⟩
  refine ⟨p, MvPolynomial.ext _ _ ?_⟩
  intro t
  rw [MvPolynomial.coeff_map]
  change Complex.ofRealHom ((Finsupp.mapRange Complex.re Complex.zero_re q.coeff) t) = _
  rw [Finsupp.mapRange_apply]
  apply Complex.conj_eq_iff_re.mp
  rw [← MvPolynomial.coeff_map, h]

theorem joRep {m d : ℕ} (A : Fin m → Mat d) (ha : ∀ i, (A i).PosSemidef) :
    ∃ p : Multi m, ∀ z : Vec m, MvPolynomial.eval₂ Complex.ofRealHom z p =
      (∑ i, z i • A i).det := by
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) ℂ) :=
    Matrix.of fun j k => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i j k)
  have hc : (MvPolynomial.map (starRingEnd ℂ)).mapMatrix M = M.transpose := by
    apply Matrix.ext
    intro j k
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.transpose_apply, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : starRingEnd ℂ (A i j k) = A i k j := (ha i).isHermitian.apply k j
    rw [he]
  obtain ⟨p, hp⟩ := joRpReal M.det (by rw [RingHom.map_det, hc, Matrix.det_transpose])
  refine ⟨p, fun z => ?_⟩
  rw [MvPolynomial.eval₂_eq_eval_map, hp, RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro j k
  simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum,
    map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]

theorem joPcStable {m d : ℕ} (A : Fin m → Mat d) (ha : ∀ i, (A i).PosSemidef)
    (hs : ∑ i, A i = 1) (z : Vec m) (hz : upper z) :
    (∑ i, z i • A i).det ≠ 0 := by
  have lower : ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ (z i).im := by
    by_cases h : (Finset.univ : Finset (Fin m)).Nonempty
    · obtain ⟨j, _, hj⟩ := Finset.exists_min_image _ (fun i => (z i).im) h
      exact ⟨_, hz j, fun i => hj i (mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (h ⟨i, mem_univ i⟩).elim⟩
  obtain ⟨a, hp, hb⟩ := lower
  let w := (a : ℂ) * Complex.I
  have hw : w.im = a := by simp [w]
  have hsum (s : Finset (Fin m)) :
      upper18 1 (w • (1 : Mat d) + ∑ i ∈ s, (z i - w) • A i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty, add_zero]
      exact upperI18 (by simpa [hw] using hp)
    | @insert i s hi ih =>
      rw [sum_insert hi, add_comm ((z i - w) • A i), ← add_assoc]
      exact upperAdd18 ih (ha i) (by simpa [Complex.sub_im, hw] using hb i)
  apply neverZero18 (b := 1)
  have h := hsum univ
  simp only [sub_smul, sum_sub_distrib, ← Finset.smul_sum, hs, add_sub_cancel] at h
  exact h

theorem joPencil {m d : ℕ} (A : Fin m → Mat d) (ha : ∀ i, (A i).PosSemidef)
    (hs : ∑ i, A i = 1) (p : Multi m)
    (he : ∀ z : Vec m, MvPolynomial.eval₂ Complex.ofRealHom z p = (∑ i, z i • A i).det)
    (t : ℝ) (ht : 0 < t) : realStable p ∧ isAbove p (fun _ => t) ∧
      ∀ i, (barrier p i (fun _ => t) : ℂ) = ((A i).trace / (t : ℂ)) := by
  let M := (t : ℂ) • (1 : Mat d)
  have htc : (0 : ℂ) < t := by exact_mod_cast ht
  have hm : M.PosDef := Matrix.PosDef.one.smul htc
  refine ⟨fun z hz => by rw [he]; exact joPcStable A ha hs z hz, ?_, ?_⟩
  · intro u hu
    have hn : (∑ i, (u i : ℂ) • A i).PosSemidef :=
      Matrix.posSemidef_sum _ fun i _ => (ha i).smul (show (0 : ℂ) ≤ u i by exact_mod_cast hu i)
    have hdet := (hm.add_posSemidef hn).det_pos
    have ev : (valR p ((fun _ => t) + u) : ℂ) = (M + ∑ i, (u i : ℂ) • A i).det := by
      change Complex.ofRealHom (MvPolynomial.eval _ p) = _
      rw [MvPolynomial.eval₂_comp, he]
      simp [M, add_smul, sum_add_distrib, ← Finset.smul_sum, hs]
    rw [← ev] at hdet
    exact_mod_cast hdet
  · intro i
    let v : RV m := fun _ => t
    have hev : jmEv p v i 0 = fun s : ℂ => (M + s • A i).det := by
      funext s
      unfold jmEv
      rw [he]
      simp [jmZ, v, M, add_smul, sum_add_distrib, ite_smul, ← Finset.smul_sum, hs]
    have hc (q : Multi m) : jmEv q v i 0 0 = (valR q v : ℂ) := by
      simpa using jmCast q v i 0
    have hd : (valR p v : ℂ) = M.det := by rw [← hc, hev]; simp
    have hder := jmDer p v i 0 0
    rw [hev, hc] at hder
    have hnum := hder.unique (prove_claim_15 d M (A i) (isUnit_iff_ne_zero.mpr hm.det_pos.ne'))
    have hi : M⁻¹ = (t : ℂ)⁻¹ • (1 : Mat d) := by
      apply Matrix.inv_eq_left_inv
      unfold M
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ htc.ne', one_smul]
    change ((valR (MvPolynomial.pderiv i p) v / valR p v : ℝ) : ℂ) = _
    rw [Complex.ofReal_div, hd, hnum, mul_div_cancel_left₀ _ hm.det_pos.ne',
      hi, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem joScalar {m d : ℕ} (A : Fin m → Mat d) (ε : ℝ) (hd : 0 < d)
    (hs : ∑ i, A i = 1) (he : ∀ i, trace (A i) ≤ (ε : ℂ)) :
    ∃ t δ : ℝ, 0 < t ∧ 0 < δ ∧ t + δ = (1 + Real.sqrt ε)^2 ∧
      ∀ i, (A i).trace / (t : ℂ) ≤ ((1 - 1 / δ : ℝ) : ℂ) := by
  have hε : 0 < ε := by
    by_contra! hn
    have hn' : (ε : ℂ) ≤ 0 := by simp [Complex.le_def, hn]
    have hsum : (∑ i, (A i).trace) ≤ 0 :=
      Finset.sum_nonpos (fun i _ => (he i).trans hn')
    rw [← Matrix.trace_sum, hs, Matrix.trace_one, Fintype.card_fin] at hsum
    have hz : (d : ℝ) ≤ 0 := by simpa using (Complex.le_def.mp hsum).1
    exact (not_le.mpr (Nat.cast_pos.mpr hd)) hz
  have ht : 0 < ε + Real.sqrt ε := by positivity
  have hδ : 0 < 1 + Real.sqrt ε := by positivity
  have hsquare := Real.sq_sqrt hε.le
  refine ⟨ε + Real.sqrt ε, 1 + Real.sqrt ε, ht, hδ, ?_, ?_⟩
  · nlinarith
  · intro i
    have hratio : ε / (ε + Real.sqrt ε) = 1 - 1 / (1 + Real.sqrt ε) := by
      field_simp
      nlinarith
    obtain ⟨hre, him⟩ := Complex.le_def.mp (he i)
    rw [Complex.le_def, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, ← hratio]
    exact ⟨div_le_div_of_nonneg_right hre ht.le, by rw [him, Complex.ofReal_im, zero_div]⟩


theorem joIter {m : ℕ} (p : Multi m) (z : RV m) (δ : ℝ)
    (hp : realStable p) (ha : isAbove p z) (hd : 0 < δ)
    (hb : ∀ i, barrier p i z ≤ 1 - 1 / δ) (l : List (Fin m)) :
    ∃ q : Multi m, realStable q ∧
      (fun y : Vec m => MvPolynomial.eval₂ Complex.ofRealHom y q) =
        l.foldr varAct (fun y => MvPolynomial.eval₂ Complex.ofRealHom y p) ∧
      isAbove q (z + (l.map fun i => (Pi.single i δ : RV m)).sum) ∧
      ∀ i, barrier q i (z + (l.map fun j => (Pi.single j δ : RV m)).sum) ≤ 1 - 1 / δ := by
  induction l with
  | nil => exact ⟨p,hp,rfl,by simpa using ha,by simpa using hb⟩
  | cons j l ih =>
    obtain ⟨q,hq,he,haz,hbz⟩ := ih
    let w := z + (l.map fun i => (Pi.single i δ : RV m)).sum
    have h1 : barrier q j w < 1 := (hbz j).trans_lt (sub_lt_self _ (by positivity))
    have h2 := joBarrier5 m q w j hq haz h1
    have h3 := joBarrier6 m q w j δ hq haz hd (hbz j)
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [add_comm (Pi.single j δ : RV m), ← add_assoc]
    refine ⟨q - MvPolynomial.pderiv j q,joStable q j hq, ?_, ?_, fun i => (h3 i).2.trans (hbz i)⟩
    · rw [joAct, he]
    · intro t ht
      rw [add_assoc]
      apply h2
      intro i
      rw [Pi.add_apply, Pi.single_apply]
      split <;> linarith [ht i]

-- [NOTE] Positive matrix dimension is implicit in the largest root. The trace sum forces positive epsilon without an added assumption.
theorem jpMax : claim_20 := by
  rintro (_|d) m A ε hd ha hs he
  · exact (lt_irrefl _ hd).elim
  obtain ⟨t,δ,ht,hδ,heq,hbound⟩ := joScalar A ε hd hs he
  obtain ⟨p,hp⟩ := joRep A ha
  obtain ⟨hst,hab,hb⟩ := joPencil A ha hs p hp t ht
  have h (i : Fin m) : barrier p i (fun _ => t) ≤ 1 - 1/δ := by
    have h1 := hbound i
    rw [← hb i] at h1
    exact_mod_cast h1
  obtain ⟨q,_,hQ,hpos,_⟩ := joIter p _ δ hst hab hδ h (List.finRange m)
  rw [← List.sum_toFinset _ (List.nodup_finRange m), List.toFinset_finRange] at hpos
  obtain ⟨a,ha'⟩ := prove_claim_18 (d+1) m A ha
  let r := a (Fin.last d)
  have hr : maxroot (mixed A) r := atLast ha'
  refine ⟨r,hr,?_⟩
  by_contra! hlt
  have hpos' := hpos (fun _ => r - (t+δ)) (fun _ => sub_nonneg.mpr (by linarith))
  have hconst : ((fun _ => t) + (∑ i : Fin m, (Pi.single i δ : RV m)) +
      fun _ => r - (t+δ)) = fun _ => r := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hconst] at hpos'
  have hroot := hr.1
  rw [prove_claim_21 (d+1) m A ha hs, ← funext hp, ← hQ] at hroot
  have hzero : (valR q (fun _ => r) : ℂ) = 0 := by
    have hcast := MvPolynomial.eval₂_comp Complex.ofRealHom (fun _ => r) q
    exact hcast.trans hroot
  exact (Complex.ofReal_ne_zero.mpr hpos'.ne') hzero
def qbP {d : ℕ} (T : Mat d) (b : ℝ) : Prop :=
  ∀ x : Vec d, |(star x ⬝ᵥ T.mulVec x).re| ≤ b * (∑ i, Complex.normSq (x i))

def blockP {d : ℕ} (T : Mat d) (s : Fin d → Prop) [DecidablePred s] : Mat d :=
  Matrix.of fun i j => if s i ∧ s j then T i j else 0

theorem euclidSqP {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i, Complex.normSq (x i) := by
  simp only [EuclideanSpace.norm_sq_eq, Complex.normSq_eq_norm_sq]

theorem euclidNormP {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    ‖x‖ = Real.sqrt (∑ i, Complex.normSq (x i)) := by
  rw [← euclidSqP, Real.sqrt_sq (norm_nonneg _)]

open scoped InnerProductSpace in
theorem toQbP {d : ℕ} {T : Mat d} {b : ℝ} (pb : 0 ≤ b) (h : opBound T b) :
    qbP T b := by
  have bound (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖ = 1) : ‖T.toEuclideanLin u‖ ≤ b := by
    rw [euclidNormP]
    exact h u (by rw [← euclidSqP, hu, one_pow])
  have aux (u : EuclideanSpace ℂ (Fin d)) : ‖T.toEuclideanLin u‖ ≤ b * ‖u‖ := by
    by_cases h0 : u = 0
    · rw [h0, map_zero, norm_zero]
      exact mul_nonneg pb le_rfl
    have hp : 0 < ‖u‖ := norm_pos_iff.mpr h0
    have hu := bound ((‖u‖ : ℂ)⁻¹ • u) (by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne'])
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
      inv_mul_le_iff₀ hp, mul_comm] at hu
    exact hu
  intro x
  let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
  rw [dotProduct_comm]
  change |(⟪u, T.toEuclideanLin u⟫_ℂ).re| ≤ b * (∑ i, Complex.normSq (u i))
  rw [← euclidSqP]
  calc
    _ ≤ ‖⟪u, T.toEuclideanLin u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖T.toEuclideanLin u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (b * ‖u‖) := mul_le_mul_of_nonneg_left (aux u) (norm_nonneg _)
    _ = _ := by ring

theorem eigenQbP {d : ℕ} {T : Mat d} (ht : T.IsHermitian) {b : ℝ} (h : qbP T b)
    (i : Fin d) : |ht.eigenvalues i| ≤ b := by
  have hv := h (ht.eigenvectorBasis i)
  rw [← euclidSqP, ht.eigenvectorBasis.norm_eq_one i, one_pow, mul_one] at hv
  rw [ht.eigenvalues_eq i]
  exact hv

open scoped InnerProductSpace in
theorem ofQbP {d : ℕ} {T : Mat d} (ht : T.IsHermitian) {b : ℝ} (pb : 0 ≤ b)
    (h : qbP T b) : opBound T b := by
  let e := ht.eigenvectorBasis
  have eig (i : Fin d) : T.toEuclideanLin (e i) = (ht.eigenvalues i : ℂ) • e i := by
    apply PiLp.ext
    intro j
    simpa only [PiLp.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using!
      congrFun (ht.mulVec_eigenvectorBasis i) j
  intro x hx
  let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
  have hu : ‖u‖ ^ 2 = 1 := by rw [euclidSqP]; exact hx
  change Real.sqrt (∑ i, Complex.normSq ((T.toEuclideanLin u) i)) ≤ b
  rw [← euclidNormP, ← sq_le_sq₀ (norm_nonneg _) pb, ← e.sum_sq_norm_inner_left]
  calc
    _ ≤ ∑ i, b ^ 2 * ‖⟪u, e i⟫_ℂ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr ht) u (e i), eig,
          inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (abs_nonneg _) pb).mpr (eigenQbP ht h i)) (sq_nonneg _)
    _ = b ^ 2 := by rw [← Finset.mul_sum, e.sum_sq_norm_inner_left, hu, mul_one]

theorem pullP {n d : ℕ} (Q : Mat d) (u : Fin n ↪ Fin d) {b : ℝ} (h : qbP Q b) :
    qbP (Q.submatrix u u) b := by
  intro x
  let y : Vec d := Function.extend u x 0
  have hy (i : Fin n) : y (u i) = x i := u.injective.extend_apply x 0 i
  have hz (j : Fin d) (hj : j ∉ Set.range u) : y j = 0 :=
    Function.extend_apply' (f := u) x (0 : Vec d) j hj
  have mass : (∑ i, Complex.normSq (x i)) = ∑ j, Complex.normSq (y j) := by
    apply Fintype.sum_of_injective u u.injective
    · intro j hj
      simp [hz j hj]
    · intro i
      rw [hy]
  have act (i : Fin n) : ((Q.submatrix u u).mulVec x) i = (Q.mulVec y) (u i) := by
    simp only [Matrix.mulVec, dotProduct, submatrix_apply]
    apply Fintype.sum_of_injective u u.injective
    · intro j hj
      simp [hz j hj]
    · intro j
      rw [hy]
  have form : star x ⬝ᵥ (Q.submatrix u u).mulVec x = star y ⬝ᵥ Q.mulVec y := by
    simp only [dotProduct, Pi.star_apply]
    apply Fintype.sum_of_injective u u.injective
    · intro j hj
      simp [hz j hj]
    · intro i
      rw [hy, act]
  rw [form, mass]
  exact h y

theorem cutP {n : ℕ} (T : Mat n) (s : Fin n → Prop) [DecidablePred s] (x : Vec n) :
    star x ⬝ᵥ (blockP T s).mulVec x =
    star (fun i => if s i then x i else 0) ⬝ᵥ T.mulVec (fun i => if s i then x i else 0) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, blockP, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : s i <;> by_cases hj : s j <;> simp [hi, hj]

theorem cutQbP {n : ℕ} (T : Mat n) (s : Fin n → Prop) [DecidablePred s] {b : ℝ}
    (pb : 0 ≤ b) (h : qbP T b) : qbP (blockP T s) b := by
  intro x
  rw [cutP]
  refine le_trans (h _) (mul_le_mul_of_nonneg_left ?_ pb)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : s i
  · simp [hi]
  · simpa [hi] using Complex.normSq_nonneg (x i)

theorem blockHermP {n : ℕ} {T : Mat n} (ht : T.IsHermitian) (s : Fin n → Prop)
    [DecidablePred s] : (blockP T s).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply]
  by_cases hi : s i <;> by_cases hj : s j <;> simp [blockP, hi, hj, ht.apply]

theorem defectP {n : ℕ} {A : Mat n} (h : A.IsHermitian)
    (hb : ∀ i, |h.eigenvalues i| ≤ 1) :
    ∃ D : Mat n, D.IsHermitian ∧ A * D = D * A ∧ A * A + D * D = 1 := by
  let U := Unitary.conjStarAlgAut ℂ (Mat n) h.eigenvectorUnitary
  let f : Fin n → ℂ := fun i => (h.eigenvalues i : ℂ)
  let g : Fin n → ℂ := fun i => (Real.sqrt (1 - h.eigenvalues i ^ 2) : ℂ)
  have hA : A = U (diagonal f) := h.spectral_theorem
  refine ⟨U (diagonal g), ?_, ?_, ?_⟩
  · change star (U (diagonal g)) = _
    rw [← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
    have hg : star g = g := by funext i; simp [g]
    rw [hg]
  · rw [hA, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    funext i
    exact mul_comm _ _
  · rw [hA, ← map_mul, ← map_mul, ← map_add, diagonal_mul_diagonal,
      diagonal_mul_diagonal, diagonal_add]
    have he : (fun i => f i * f i + g i * g i) = (fun _ => (1 : ℂ)) := by
      funext i
      obtain ⟨hl, hu⟩ := abs_le.mp (hb i)
      have hp : 0 ≤ 1 - h.eigenvalues i ^ 2 := by nlinarith
      simp only [f, g, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hp,
        Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [he, diagonal_one, map_one]

theorem dilateP {n : ℕ} {A : Mat n} (h : A.IsHermitian) (d : ∀ i, A i i = 0)
    (hb : ∀ i, |h.eigenvalues i| ≤ 1) :
    ∃ (Q : Mat (2*n)) (u v : Fin n ↪ Fin (2*n)),
      Q.IsHermitian ∧ Q * Q = Q ∧ (∀ i, Q i i = 1/2) ∧
      (∀ i j, Q (u i) (u j) = ((1 : Mat n) i j + A i j) / 2) ∧
      (∀ i j, Q (v i) (v j) = ((1 : Mat n) i j - A i j) / 2) := by
  obtain ⟨D,hD,hc,hs⟩ := defectP h hb
  let B := fromBlocks A D D (-A)
  have hB : B.IsHermitian := h.fromBlocks hD.eq h.neg
  have hBB : B * B = 1 := by
    unfold B
    rw [fromBlocks_multiply, neg_mul, neg_mul, mul_neg, mul_neg, neg_neg, hc, hs,
      add_comm (D * D), hs, add_neg_cancel, fromBlocks_one]
  let P := (1/2 : ℂ) • (1 + B)
  have hp : P.IsHermitian :=
    (isHermitian_one.add hB).smul (by rw [isSelfAdjoint_iff]; simp)
  have hpp : P * P = P := by
    have h2 : (1 + B) * (1 + B) = (1 + B) + (1 + B) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, hBB, add_comm B]
    unfold P
    rw [Matrix.smul_mul, Matrix.mul_smul, h2, smul_add, ← add_smul,
        show (1/2 : ℂ) + 1/2 = 1 by norm_num, one_smul]
  let e : (Fin n ⊕ Fin n) ≃ Fin (2*n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  refine ⟨P.submatrix e.symm e.symm, ⟨fun i => e (.inl i), e.injective.comp Sum.inl_injective⟩,
    ⟨fun i => e (.inr i), e.injective.comp Sum.inr_injective⟩, hp.submatrix _, ?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, hpp]
  · intro i
    rw [submatrix_apply]
    cases e.symm i with
    | inl j => simp [P, B, d]
    | inr j => simp [P, B, d]
  · intro i j
    change P (e.symm (e (.inl i))) (e.symm (e (.inl j))) = _
    by_cases hij : i = j <;> simp [P, B, Matrix.one_apply, hij] <;> ring
  · intro i j
    change P (e.symm (e (.inr i))) (e.symm (e (.inr j))) = _
    by_cases hij : i = j <;> simp [P, B, Matrix.one_apply, hij] <;> ring

theorem massDotP {n : ℕ} (x : Vec n) :
    (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
  simp [dotProduct, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self]

theorem projBoundP {d : ℕ} {Q : Mat d} (h : Q.IsHermitian) (p : Q * Q = Q) :
    qbP Q 1 := by
  intro x
  let y := Q.mulVec x
  have z : star y ⬝ᵥ y = star x ⬝ᵥ y := by
    unfold y
    rw [star_mulVec, h.eq, ← dotProduct_mulVec, mulVec_mulVec, p]
  have w : star y ⬝ᵥ x = star x ⬝ᵥ y := by
    unfold y
    rw [star_mulVec, h.eq, ← dotProduct_mulVec]
  have nonneg (v : Vec d) : 0 ≤ (star v ⬝ᵥ v).re := by
    rw [massDotP]
    exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have u := nonneg (x - y)
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, z, w] at u
  simp only [Complex.sub_re] at u
  change |(star x ⬝ᵥ y).re| ≤ _
  rw [abs_of_nonneg (z ▸ nonneg y : 0 ≤ (star x ⬝ᵥ y).re), one_mul, ← massDotP]
  linarith

theorem midP {n : ℕ} {D H : Mat n} {ε : ℝ}
    (pe : 0 < ε) (hu : qbP (((2 : ℝ)⁻¹) • (D + H)) ((1 + ε)/2))
    (hv : qbP (((2 : ℝ)⁻¹) • (D - H)) ((1 + ε)/2))
    (sd : Fin n → Prop) [DecidablePred sd] (hd : D = blockP 1 sd)
    (hh : H = blockP H sd) : qbP H ε := by
  intro x
  let y : Vec n := fun i => if sd i then x i else 0
  have ey : D.mulVec y = y := by
    rw [hd]
    ext i
    by_cases hi : sd i
    · change (∑ j, blockP (1 : Mat n) sd i j * y j) = y i
      rw [sum_eq_single i]
      · simp [blockP, hi]
      · intro j _ hj
        simp [blockP, Matrix.one_apply, Ne.symm hj]
      · simp
    · simp [blockP, mulVec, dotProduct, hi, y]
  have hm : (∑ i, Complex.normSq (y i)) ≤ ∑ i, Complex.normSq (x i) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : sd i
    · simp [y, hi]
    · simp [y, hi, Complex.normSq_nonneg]
  have he : star x ⬝ᵥ H.mulVec x = star y ⬝ᵥ H.mulVec y := by
    conv_lhs => rw [hh]
    exact cutP H sd x
  have a := (abs_le.mp (hu y)).2
  have b := (abs_le.mp (hv y)).2
  simp only [smul_mulVec, add_mulVec, sub_mulVec, ey, dotProduct_smul,
    dotProduct_add, dotProduct_sub, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.sub_re, massDotP] at a b
  have hle := mul_le_mul_of_nonneg_left hm pe.le
  rw [he, abs_le]
  constructor <;> linarith

-- [REPAIR] PROOF_COMPLETION: L15–20 cite the reduction. We prove it here by dilation, a common refinement of the two colorings, and rescaling, with no added hypotheses.
theorem unitP (r : {ε : ℝ // 0 < ε} → ℕ)
    (hyp : ∀ (n : ℕ) (Q : Mat (2*n)), Q.IsHermitian → Q * Q = Q → (∀ i, Q i i = 1/2) →
      ∀ ε, isPaving Q (r ε) ((1 + ε.val)/2))
    {n : ℕ} {T : Mat n} (ht : T.IsHermitian) (hd : ∀ i, T i i = 0)
    (h : qbP T 1) (ε : {ε : ℝ // 0 < ε}) :
    ∃ c : Fin n → Fin (r ε ^ 2), ∀ j, qbP (blockP T (fun i => c i = j)) ε.val := by
  obtain ⟨Q, u, v, hq, hp, hdiag, hu, hv⟩ := dilateP ht hd (eigenQbP ht h)
  obtain ⟨a, ha⟩ := hyp n Q hq hp hdiag ε
  have bound (k : Fin (r ε)) :
      qbP (blockP Q (fun i => a i = k)) ((1 + ε.val)/2) := by
    have tmp := ha k 1 zero_le_one (ofQbP hq zero_le_one (projBoundP hq hp))
    rw [mul_one] at tmp
    exact toQbP (by have := ε.property; positivity) tmp
  let e : (Fin (r ε) × Fin (r ε)) ≃ Fin (r ε ^ 2) :=
    finProdFinEquiv.trans (finCongr (by rw [pow_two]))
  let c := fun i : Fin n => e (a (u i), a (v i))
  refine ⟨c, fun j => ?_⟩
  let s := fun i : Fin n => c i = j
  change qbP (blockP T s) ε.val
  have sub (i : Fin n) (hi : s i) : a (u i) = (e.symm j).1 ∧ a (v i) = (e.symm j).2 := by
    have hh : (a (u i), a (v i)) = e.symm j := e.eq_symm_apply.mpr hi
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  have pos : 0 ≤ (1 + ε.val)/2 := by have := ε.property; positivity
  have upper := cutQbP _ s pos (pullP _ u (bound (e.symm j).1))
  have lower := cutQbP _ s pos (pullP _ v (bound (e.symm j).2))
  have xu : blockP ((blockP Q (fun i => a i = (e.symm j).1)).submatrix u u) s =
      ((2 : ℝ)⁻¹) • (blockP 1 s + blockP T s) := by
    ext i k
    by_cases hi : s i
    · by_cases hk : s k
      · simp [blockP, hi, hk, (sub i hi).1, (sub k hk).1, hu, Complex.real_smul]
        <;> ring
      · simp [blockP, hk]
    · simp [blockP, hi]
  have xv : blockP ((blockP Q (fun i => a i = (e.symm j).2)).submatrix v v) s =
      ((2 : ℝ)⁻¹) • (blockP 1 s - blockP T s) := by
    ext i k
    by_cases hi : s i
    · by_cases hk : s k
      · simp [blockP, hi, hk, (sub i hi).2, (sub k hk).2, hv, Complex.real_smul]
        <;> ring
      · simp [blockP, hk]
    · simp [blockP, hi]
  rw [xu] at upper
  rw [xv] at lower
  refine midP ε.property upper lower s rfl ?_
  ext i k
  by_cases hi : s i <;> by_cases hk : s k <;> simp [blockP, hi, hk]

theorem rescaleQbP {d : ℕ} {T : Mat d} {b : ℝ} (h : qbP T b) {a : ℝ} (ha : 0 ≤ a) :
    qbP (a • T) (a * b) := by
  intro x
  simp only [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg ha]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) ha

theorem jpReduction : claim_28 := by
  classical
  intro r hyp n T ht hd ε
  obtain ⟨c₀, _⟩ := unitP r hyp (n := n) (T := 0) (by simp) (by simp)
    (by
      intro x
      simp only [zero_mulVec, dotProduct_zero, Complex.zero_re, abs_zero, one_mul]
      exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) ε
  by_contra fail
  unfold isPaving at fail
  push Not at fail
  choose j b nb hT bad using fail
  -- There are only finitely many colorings. At the smallest failed bound,
  -- a single successful coloring also works at its own allegedly failed bound.
  obtain ⟨c, _, hmin⟩ := Finset.exists_min_image Finset.univ b ⟨c₀, Finset.mem_univ c₀⟩
  have good : ∃ f : Fin n → Fin (r ε ^ 2), ∀ k, qbP (blockP T (fun i => f i = k)) (ε.val * b c) := by
    have hb := toQbP (nb c) (hT c)
    rcases (nb c).eq_or_lt with hz | hp
    · refine ⟨c₀, fun k => ?_⟩
      rw [← hz, mul_zero]
      rw [← hz] at hb
      exact cutQbP _ _ le_rfl hb
    · have normed := rescaleQbP hb (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel₀ hp.ne'] at normed
      obtain ⟨f, hf⟩ := unitP r hyp (ht.smul (k := (b c)⁻¹) (by simp [IsSelfAdjoint]))
        (fun i => by simp [hd]) normed ε
      refine ⟨f, fun k => ?_⟩
      have hm : blockP ((b c)⁻¹ • T) (fun i => f i = k) =
          (b c)⁻¹ • blockP T (fun i => f i = k) := by
        ext i l
        simp [blockP, smul_ite]
      have hu := rescaleQbP (hf k) hp.le
      rw [hm, smul_inv_smul₀ hp.ne', mul_comm] at hu
      exact hu
  obtain ⟨f, hf⟩ := good
  apply bad f
  apply ofQbP (blockHermP ht (fun i => f i = j f)) (mul_nonneg ε.property.le (nb f))
  intro x
  refine (hf (j f) x).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (hmin f (Finset.mem_univ _)) ε.property.le
  · exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

open scoped InnerProductSpace in
theorem jpOfEig {d : ℕ} {T : Mat d} (ht : T.IsHermitian) {b : ℝ} (pb : 0 ≤ b)
    (h : ∀ i, |ht.eigenvalues i| ≤ b) : opBound T b := by
  let e := ht.eigenvectorBasis
  have eig (i : Fin d) : T.toEuclideanLin (e i) = (ht.eigenvalues i : ℂ) • e i := by
    apply PiLp.ext
    intro j
    simpa only [PiLp.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using!
      congrFun (ht.mulVec_eigenvectorBasis i) j
  intro x hx
  let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
  have hu : ‖u‖ ^ 2 = 1 := by rw [euclidSqP]; exact hx
  change Real.sqrt (∑ i, Complex.normSq ((T.toEuclideanLin u) i)) ≤ b
  rw [← euclidNormP, ← sq_le_sq₀ (norm_nonneg _) pb, ← e.sum_sq_norm_inner_left]
  calc
    _ ≤ ∑ i, b ^ 2 * ‖⟪u, e i⟫_ℂ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr ht) u (e i), eig,
          inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (abs_nonneg _) pb).mpr (h i)) (sq_nonneg _)
    _ = b ^ 2 := by rw [← Finset.mul_sum, e.sum_sq_norm_inner_left, hu, mul_one]

theorem jpChar {d : ℕ} (T : Mat d) (ht : T.IsHermitian) (i : Fin d) :
    charF T (ht.eigenvalues i) = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨(ht.eigenvectorBasis i).ofLp,?_,?_⟩
  · rw [Ne, WithLp.ofLp_eq_zero]
    exact norm_pos_iff.mp (by rw [ht.eigenvectorBasis.norm_eq_one]; exact zero_lt_one)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ht.mulVec_eigenvectorBasis]
  ext k
  simp [Complex.real_smul]

theorem jpTrace {d : ℕ} (v : Vec d) :
    trace (outerM v) = ((∑ j, Complex.normSq (v j) : ℝ) : ℂ) := by
  rw [outerM, trace_vecMulVec, dotProduct_comm]
  simp [dotProduct, Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

theorem jpSelect : claim_6 := by
  rintro (_|d) m ε n v p hd _ _ hp h1 hs he
  · exact (lt_irrefl 0 hd).elim
  have hn (i) : 0 < n i := by
    by_contra! h
    have hz : (∑ j, p i j) = 0 := sum_eq_zero fun j _ => by have := j.isLt; omega
    linarith [h1 i]
  have hw : weights p := ⟨hp,h1⟩
  let A := fun i => ∑ j, (p i j : ℂ) • outerM (v i j)
  have ha (i) : (A i).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => (Matrix.posSemidef_vecMulVec_self_star _).smul
      (Complex.nonneg_iff.mpr ⟨(hp i j).le,rfl⟩)
  have ht (i) : (A i).trace ≤ (ε:ℂ) := by
    simp only [A, Matrix.trace_sum, Matrix.trace_smul, jpTrace, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact_mod_cast he i
  obtain ⟨r,hr,hb⟩ := jpMax (d+1) m A ε hd ha hs ht
  obtain ⟨s,x,y,hx,hy,hxy⟩ := prove_claim_11 d m n (leaf v p) hn (jpFamily d m n v p hw)
  have hy' : mixed A (y:ℂ) = 0 := (prove_claim_16 _ _ n v p hw y).symm.trans hy.1
  let T := ∑ i, outerM (v i (s i))
  have hT : T.PosSemidef := Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_vecMulVec_self_star _
  refine ⟨s, jpOfEig hT.isHermitian (sq_nonneg _) ?_⟩
  intro i
  rw [abs_of_nonneg (hT.eigenvalues_nonneg i)]
  apply le_trans _ (hxy.trans ((hr.2 _ hy').trans hb))
  apply hx.2
  rw [leaf, jpChar T hT.isHermitian i, mul_zero]
theorem jpBPositive {m d : ℕ} (hd : 0 < d) (δ : ℝ) (u : Fin m → Vec d)
    (hu : (∑ i, outerM (u i)) = 1)
    (hδ : ∀ i, (∑ k, Complex.normSq (u i k)) ≤ δ) : 0 < δ := by
  by_contra! hn
  let x : Fin d := ⟨0, hd⟩
  have hx := congrArg (fun A : Mat d => (A x x).re) hu
  simp only [Matrix.sum_apply, Complex.re_sum, outerM, vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Matrix.one_apply_eq,
    Complex.one_re] at hx
  have hnon : ∑ i, Complex.normSq (u i x) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => le_trans ?_ ((hδ i).trans hn)
    exact Finset.single_le_sum (f := fun k => Complex.normSq (u i k))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ x)
  linarith

noncomputable def jpBVec {r d : ℕ} (j : Fin r) (u : Vec d) : Vec (r*d) :=
  fun x => if j = (finProdFinEquiv.symm x).1 then
    (Real.sqrt r : ℂ) * u (finProdFinEquiv.symm x).2 else 0

theorem jpBValue {r d : ℕ} (u : Vec d) (j b : Fin r) (x : Fin d) :
    jpBVec j u (finProdFinEquiv (b, x)) =
    if j = b then (Real.sqrt r : ℂ) * u x else 0 := by
  simp [jpBVec]

theorem jpBOuter {r d : ℕ} (u : Vec d) (j b c : Fin r) (x y : Fin d) :
    outerM (jpBVec j u) (finProdFinEquiv (b, x)) (finProdFinEquiv (c, y)) =
    if j = b ∧ j = c then ((r : ℝ) : ℂ) * outerM u x y else 0 := by
  simp only [outerM, vecMulVec_apply, Pi.star_apply, jpBValue]
  by_cases hb : j = b
  · subst b
    by_cases hc : j = c
    · subst c
      simp only [and_self, ite_true, Complex.star_def, map_mul, Complex.conj_ofReal]
      have hs : (Real.sqrt r : ℂ)^2 = ((r : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      rw [← hs]
      ring
    · simp [hc]
  · simp [hb]

theorem jpBMass {r d : ℕ} (j : Fin r) (u : Vec d) :
    (∑ k, Complex.normSq (jpBVec j u k)) = (r : ℝ) * ∑ x, Complex.normSq (u x) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [jpBValue, ite_true, Complex.normSq_mul, Complex.normSq_ofReal,
      ← sq, Real.sq_sqrt (Nat.cast_nonneg r), Finset.mul_sum]
  · intro b _ h
    simp [jpBValue, Ne.symm h]
  · simp

theorem jpBExpect {r m d : ℕ} (hr : 0 < r) (u : Fin m → Vec d)
    (hu : (∑ i, outerM (u i)) = 1) :
    (∑ i, ∑ j : Fin r, (((r : ℝ)⁻¹ : ℝ) : ℂ) • outerM (jpBVec j (u i))) = 1 := by
  have hr' : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply Matrix.ext
  intro x y
  obtain ⟨⟨b, k⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨c, l⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, jpBOuter,
    Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have h (i : Fin m) :
      (∑ j : Fin r, (((r : ℝ)⁻¹ : ℝ) : ℂ) *
        (if j = b ∧ j = c then ((r : ℝ) : ℂ) * outerM (u i) k l else 0)) =
      if b = c then outerM (u i) k l else 0 := by
    rw [Finset.sum_eq_single b]
    · by_cases hbc : b = c
      · simp only [hbc, and_self, ite_true, Complex.ofReal_inv, inv_mul_cancel_left₀ hr']
      · simp [hbc]
    · intro j _ hj
      simp [hj]
    · simp
  simp only [h]
  by_cases hbc : b = c
  · simp only [hbc, ite_true, true_and, ← Matrix.sum_apply, hu, Matrix.one_apply]
  · simp [hbc]

def jpBIn {r d : ℕ} (j : Fin r) : Fin d ↪ Fin (r*d) :=
  ⟨fun x => finProdFinEquiv (j, x),
    fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩

theorem jpBRestrict {r m d : ℕ} (u : Fin m → Vec d) (c : Fin m → Fin r) (j : Fin r) :
    (∑ i, outerM (jpBVec (c i) (u i))).submatrix (jpBIn (d := d) j) (jpBIn j) =
      (r : ℝ) • (∑ i with c i = j, outerM (u i)) := by
  apply Matrix.ext
  intro x y
  rw [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
    Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  change outerM (jpBVec (c i) (u i)) (finProdFinEquiv (j,x))
    (finProdFinEquiv (j,y)) = _
  rw [jpBOuter]
  simp [and_self, smul_ite, Complex.real_smul]

theorem jpBScale {r : ℕ} (hr : 0 < r) (δ : ℝ) :
    (r : ℝ)⁻¹ * (1 + Real.sqrt ((r : ℝ) * δ))^2 =
      (1 / Real.sqrt r + Real.sqrt δ)^2 := by
  have hp : 0 < Real.sqrt (r : ℝ) := by positivity
  rw [Real.sqrt_mul (Nat.cast_nonneg r)]
  conv_lhs => lhs; rw [← Real.sq_sqrt (Nat.cast_nonneg r)]
  field_simp

theorem jpBSubset {r m d : ℕ} (hr : 0 < r) (δ : ℝ) (u : Fin m → Vec d)
    (c : Fin m → Fin r)
    (hc : opBound (∑ i, outerM (jpBVec (c i) (u i))) ((1 + Real.sqrt ((r : ℝ) * δ))^2))
    (j : Fin r) :
    opBound (∑ i with c i = j, outerM (u i)) ((1 / Real.sqrt r + Real.sqrt δ)^2) := by
  have hp : 0 < (r : ℝ) := by positivity
  have hq := pullP _ (jpBIn (d := d) j) (toQbP (sq_nonneg _) hc)
  rw [jpBRestrict] at hq
  have hres := rescaleQbP hq (inv_nonneg.mpr hp.le)
  rw [inv_smul_smul₀ hp.ne', jpBScale hr] at hres
  refine ofQbP ?_ (sq_nonneg _) hres
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (Matrix.posSemidef_vecMulVec_self_star (u i)).isHermitian.eq

-- [NOTE] The paper works with positive dimension and list length, and r is any positive integer. The color classes partition the indices, allowing empty classes (r may exceed m).
-- [NOTE] We use the sampled block index even when different samples coincide, and keep the sqrt r scaling in the block computation.
theorem prove_claim_5 : claim_5 := by
  intro d m r δ u hd hm hr hu hδ
  have hδp := jpBPositive hd δ u hu hδ
  have hrp : 0 < (r : ℝ) := by positivity
  have hs : ∑ _j : Fin r, (r : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hrp.ne']
  have hv (i : Fin m) : (∑ j : Fin r, (r : ℝ)⁻¹ *
      ∑ k, Complex.normSq (jpBVec j (u i) k)) ≤ (r : ℝ) * δ := by
    simp only [jpBMass, ← Finset.sum_mul, hs, one_mul]
    exact mul_le_mul_of_nonneg_left (hδ i) hrp.le
  obtain ⟨c, hc⟩ := jpSelect (r*d) m ((r : ℝ) * δ) (fun _ => r)
    (fun i j => jpBVec j (u i)) (fun _ _ => (r : ℝ)⁻¹) (Nat.mul_pos hr hd)
    hm (mul_pos hrp hδp) (fun _ _ => inv_pos.mpr hrp) (fun _ => hs)
    (jpBExpect hr u hu) hv
  exact ⟨c, jpBSubset hr δ u c hc⟩

theorem jpFForm {d m : ℕ} (w : Fin m → Vec d) (x : Vec d) (s : Finset (Fin m)) :
    (star x ⬝ᵥ (∑ i ∈ s, outerM (w i)).mulVec x).re = frame w x s := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [outerM, Matrix.vecMulVec_mulVec, dotProduct_smul]
  change ((star x ⬝ᵥ w i) * (star (w i) ⬝ᵥ x)).re = _
  rw [mul_comm, Matrix.star_dotProduct (w i) x, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem jpFUnit {d m : ℕ} (w : Fin m → Vec d)
    (h : ∀ x : Vec d, lengthV x = 1 → frame w x Finset.univ = 1) :
    (∑ i, outerM (w i)) = 1 := by
  have ht : (∑ i, outerM (w i)).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_sum, outerM, Matrix.conjTranspose_vecMulVec]
  have he : RCLike.ofReal ∘ ht.eigenvalues = (fun _ => (1 : ℂ)) := by
    funext i
    have hv := h (ht.eigenvectorBasis i) (by
      rw [lengthV, ← euclidNormP, ht.eigenvectorBasis.norm_eq_one])
    rw [← jpFForm] at hv
    have hi : ht.eigenvalues i = 1 := by rw [ht.eigenvalues_eq i]; exact hv
    simp [hi]
  exact ht.spectral_theorem.trans (by rw [he, Matrix.diagonal_one, map_one])

theorem jpFConst : (1 / Real.sqrt 2 + Real.sqrt (1/18))^2 = 8 / 9 := by
  have h : 1 / Real.sqrt 2 = 3 * Real.sqrt (1/18) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/18)]
    norm_num
  rw [h, ← add_one_mul, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/18)]
  norm_num

-- [NOTE] The two inverse images of a color map encode the two sets of the partition, with the empty class allowed in degenerate dimensions.
theorem prove_claim_8 : claim_8 := by
  refine ⟨18, 2, by norm_num, by norm_num, ?_⟩
  intro d m w hw h
  by_cases hd : d = 0
  · subst d
    refine ⟨fun _ => 0, fun x hx => ?_⟩
    simp [lengthV] at hx
  by_cases hm : m = 0
  · subst m
    refine ⟨fun _ => 0, fun x hx j => ?_⟩
    norm_num [frame]
  let a : ℂ := (Real.sqrt (1/18) : ℝ)
  have ha : Complex.normSq a = 1/18 := by
    rw [show a = ((Real.sqrt (1/18) : ℝ) : ℂ) from rfl,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  let u := fun i => a • w i
  have hu (i : Fin m) : ∑ j, Complex.normSq (u i j) ≤ 1/18 := by
    simp only [u, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ha, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (by norm_num) (Real.sqrt_le_one.mp (hw i))
  have scale (x : Vec d) (s : Finset (Fin m)) : frame u x s = 1/18 * frame w x s := by
    simp only [frame, u, dotProduct_smul, smul_eq_mul, Complex.normSq_mul, ha,
      Finset.mul_sum]
  have h1 : (∑ i, outerM (u i)) = 1 := by
    apply jpFUnit
    intro x hx
    rw [scale, h x hx]
    norm_num
  obtain ⟨c, hc⟩ := prove_claim_5 d m 2 (1/18) u (Nat.pos_of_ne_zero hd)
    (Nat.pos_of_ne_zero hm) (by decide) h1 hu
  refine ⟨c, fun x hx j => ?_⟩
  have hb := hc j
  rw [Nat.cast_ofNat, jpFConst] at hb
  have hq := (abs_le.mp (toQbP (by norm_num) hb x)).2
  rw [jpFForm, scale, Real.sqrt_eq_one.mp hx, mul_one] at hq
  linarith

theorem jpPCols {d : ℕ} (Q : Mat d) (h : Q.IsHermitian) (p : Q * Q = Q)
    (hd : ∀ i, Q i i = 1/2) :
    (∑ i, outerM (fun j => Q j i)) = Q ∧ ∀ i, (∑ j, Complex.normSq (Q j i)) ≤ 1/2 := by
  constructor
  · apply Matrix.ext
    intro i k
    rw [Matrix.sum_apply]
    calc
      _ = (Q * Q) i k := by
        rw [Matrix.mul_apply]
        exact sum_congr rfl fun j _ => congrArg (Q i j * ·) (h.apply j k)
      _ = Q i k := congrArg (fun M : Mat d => M i k) p
  · intro i
    have e : star (fun j => Q j i) ⬝ᵥ (fun j => Q j i) = 1/2 := by
      rw [← hd i]
      calc
        _ = (Q * Q) i i := by
          rw [Matrix.mul_apply]
          exact sum_congr rfl fun j _ => congrArg (· * Q j i) (h.apply i j)
        _ = Q i i := congrArg (fun M : Mat d => M i i) p
    rw [← massDotP (fun j => Q j i), e]
    norm_num

theorem jpPOuter {d : ℕ} (x v : Vec d) :
    (star x ⬝ᵥ (outerM v).mulVec x).re = Complex.normSq (star v ⬝ᵥ x) := by
  rw [outerM, vecMulVec_mulVec, dotProduct_smul]
  change ((star x ⬝ᵥ v) * (star v ⬝ᵥ x)).re = _
  rw [star_dotProduct x v, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

open scoped InnerProductSpace in
theorem jpPUnit {d : ℕ} (x z : Vec d) (b : ℝ) (hb : 0 ≤ b)
    (hx : (∑ i, Complex.normSq (x i)) = 1)
    (hz : (∑ i, Complex.normSq (z i)) ≤ b * (star x ⬝ᵥ z).re) :
    Real.sqrt (∑ i, Complex.normSq (z i)) ≤ b := by
  let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
  let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 z
  have hu : ‖u‖ = 1 := by rw [euclidNormP, show (∑ i, Complex.normSq (u i)) = 1 from hx, Real.sqrt_one]
  have hv : ‖v‖ ^ 2 ≤ b * ‖v‖ := by
    rw [euclidSqP]
    refine hz.trans (mul_le_mul_of_nonneg_left ?_ hb)
    rw [dotProduct_comm]
    change (⟪u, v⟫_ℂ).re ≤ ‖v‖
    exact (Complex.re_le_norm _).trans (by simpa [hu] using norm_inner_le_norm u v)
  change Real.sqrt (∑ i, Complex.normSq (v i)) ≤ b
  rw [← euclidNormP]
  nlinarith

theorem jpPPart {d r : ℕ} (Q : Mat d) (h : Q.IsHermitian) (p : Q * Q = Q)
    (u : Fin (d+d) → Vec d) (hu : ∀ i : Fin d, u (Fin.castAdd d i) = fun k => Q k i)
    (c : Fin (d+d) → Fin r) (j : Fin r) (b : ℝ) (hb : 0 ≤ b)
    (hc : opBound (∑ i with c i = j, outerM (u i)) b) :
    opBound (blockP Q (fun i => c (Fin.castAdd d i) = j)) b := by
  intro x hx
  -- With w the restriction of x to the chosen color, y = Qw and z is y on that color.
  -- The frame bound at y gives ‖z‖² ≤ b ‖y‖² = b Re ⟪x,z⟫.
  let s := fun i : Fin d => c (Fin.castAdd d i) = j
  let w : Vec d := fun i => if s i then x i else 0
  let y := Q.mulVec w
  let z := (blockP Q s).mulVec x
  have hz (i : Fin d) : z i = if s i then y i else 0 := by
    by_cases hi : s i <;> simp [z, blockP, Matrix.mulVec, dotProduct, hi, y, w, ite_mul, mul_ite]
  have hy : Q.mulVec y = y := by unfold y; rw [mulVec_mulVec, p]
  have hdot (i : Fin d) : star (u (Fin.castAdd d i)) ⬝ᵥ y = y i := by
    rw [hu]
    calc
      _ = (Q.mulVec y) i := by
        exact sum_congr rfl fun k _ => congrArg (· * y k) (h.apply i k)
      _ = _ := congrFun hy i
  have hform : star x ⬝ᵥ z = star y ⬝ᵥ y := by
    change star x ⬝ᵥ (blockP Q s).mulVec x = _
    rw [cutP]
    change star w ⬝ᵥ Q.mulVec w = star y ⬝ᵥ y
    unfold y
    rw [star_mulVec, h.eq, ← dotProduct_mulVec, mulVec_mulVec, p]
  apply jpPUnit x z b hb hx
  rw [hform, massDotP]
  have bound := (abs_le.mp (toQbP hb hc y)).2
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, sum_filter, Fin.sum_univ_add] at bound
  simp only [jpPOuter] at bound
  refine le_trans ?_ bound
  apply le_add_of_le_of_nonneg
  · apply sum_le_sum
    intro i _
    rw [hz, hdot]
    by_cases hi : s i <;> simp only [s] at hi <;> simp [s, hi]
  · apply sum_nonneg
    intro i _
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl

theorem jpProj (d r : ℕ) (hr : 0 < r) (Q : Mat d) (h : Q.IsHermitian)
    (p : Q * Q = Q) (hd : ∀ i, Q i i = 1/2) :
    ∃ c : Fin d → Fin r, ∀ j,
      opBound (Matrix.of fun x y => if c x = j ∧ c y = j then Q x y else 0)
        ((1 / Real.sqrt r + Real.sqrt (1/2))^2) := by
  rcases d.eq_zero_or_pos with h0 | hdpos
  · subst d
    refine ⟨Fin.elim0, fun j x hx => ?_⟩
    simp at hx
  let R := 1 - Q
  have hR : R.IsHermitian := isHermitian_one.sub h
  have pR : R * R = R := by
    unfold R
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, p, sub_self, sub_zero]
  have hdR (i : Fin d) : R i i = 1/2 := by
    simp [R, hd]
    ring
  obtain ⟨sumQ, normQ⟩ := jpPCols Q h p hd
  obtain ⟨sumR, normR⟩ := jpPCols R hR pR hdR
  -- The columns of Q and 1 - Q together give a decomposition of the identity.
  let u := Fin.append (fun i k => Q k i) (fun i k => R k i)
  have us : ∑ i, outerM (u i) = 1 := by
    rw [Fin.sum_univ_add]
    simp only [u, Fin.append_left, Fin.append_right, sumQ, sumR]
    exact add_sub_cancel _ _
  have un (i : Fin (d+d)) : ∑ k, Complex.normSq (u i k) ≤ 1/2 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [u, Fin.append_left] using normQ j
    · simpa only [u, Fin.append_right] using normR j
  obtain ⟨c, hc⟩ := prove_claim_5 d (d+d) r (1/2) u hdpos (by omega) hr us un
  refine ⟨fun i => c (Fin.castAdd d i), fun j => ?_⟩
  exact jpPPart Q h p u (fun i => Fin.append_left _ _ i) c j _ (sq_nonneg _) (hc j)


open Filter Topology

theorem jpLower {n : ℕ} (hn : 0 < n) (Q : Mat n) (hp : Q * Q = Q)
    (hdiag : ∀ i, Q i i = 1/2) (b : ℝ) (hb : 0 ≤ b) (hu : opBound Q b) : 1 ≤ b := by
  let i : Fin n := ⟨0,hn⟩
  let x : Vec n := Q *ᵥ Pi.single i (1:ℂ)
  have hx : x i = 1/2 := by simp [x,hdiag]
  have hpos : 0 < ∑ j, Complex.normSq (x j) :=
    sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i, mem_univ _, Complex.normSq_pos.mpr (by rw [hx]; norm_num)⟩
  have hid : Q *ᵥ x = x := by unfold x; rw [mulVec_mulVec, hp]
  have he := toQbP hb hu x
  rw [hid,massDotP,abs_of_pos hpos] at he
  exact le_of_mul_le_mul_right (by simpa using he : 1 * (∑ i, Complex.normSq (x i)) ≤ _) hpos

theorem jpCount (ε : {ε : ℝ // 0 < ε}) :
    ∃ r : ℕ, 0 < r ∧ (1 / Real.sqrt r + Real.sqrt (1/2))^2 < (1 + ε.val)/2 := by
  have hl := (((Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1).add_const (Real.sqrt (1/2))).pow 2
  have hlt : (0 + Real.sqrt (1/2))^2 < (1 + ε.val)/2 := by
    rw [zero_add,Real.sq_sqrt (by norm_num)]
    linarith [ε.property]
  exact ((eventually_gt_atTop (0:ℕ)).and (hl.eventually (gt_mem_nhds hlt))).exists

-- [NOTE] The color map encodes diagonal 0/1 projections summing to the identity. Quantifying over all nonnegative norm bounds includes the operator norm itself.
-- [NOTE] This is the qualitative assertion at L48-L52. We choose an integer large enough by a limit argument and do not require the generally nonintegral equality in the later quantitative statement.
theorem prove_claim_9 : claim_9 := by
  choose r hr hrb using jpCount
  have aux (n : ℕ) (Q : Mat (2*n)) (h : Q.IsHermitian) (p : Q * Q = Q)
      (hd : ∀ i, Q i i = 1/2) (ε : {ε : ℝ // 0 < ε}) :
      isPaving Q (r ε) ((1 + ε.val)/2) := by
    obtain ⟨c,hc⟩ := jpProj _ _ (hr ε) Q h p hd
    refine ⟨c,fun j b hb hu x hx => (hc j x hx).trans ?_⟩
    have hn : 0 < 2*n := by
      by_contra! h0
      have hz : (∑ i, Complex.normSq (x i)) = 0 := sum_eq_zero fun i _ => by
        have := i.isLt
        omega
      linarith
    have hl := jpLower hn Q p hd b hb hu
    exact (hrb ε).le.trans (le_mul_of_one_le_right (by have := ε.property; positivity) hl)
  intro e he
  exact ⟨r ⟨e,he⟩ ^ 2, fun d T ht hd => jpReduction r aux d T ht hd ⟨e,he⟩⟩



noncomputable def jqLag (d m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d+1), Polynomial.monomial k
    ((m.choose (d-k) : ℝ) * (-(m:ℝ))^k / (k.factorial : ℝ))

noncomputable def jqS {d : ℕ} (a : Fin d → ℝ) (x : ℝ) := ∑ j, 1 / (x - a j)
noncomputable def jqT {d : ℕ} (a : Fin d → ℝ) (x : ℝ) := ∑ j, (1 / (x - a j))^2

theorem jqOCoeff (d m k : ℕ) :
    (jqLag d m).coeff k = if k ≤ d then
      (m.choose (d-k) : ℝ) * (-(m:ℝ))^k / (k.factorial : ℝ) else 0 := by
  simp only [jqLag, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

theorem jqOChoose (m n : ℕ) :
    (m.choose (n+1) : ℝ) * (n + 1 : ℝ) = (m.choose n : ℝ) * ((m:ℝ) - n) := by
  rcases le_or_gt n m with h | h
  · have he := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq m n)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using he
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]

theorem jqORec (d m k : ℕ) :
    ((m:ℝ) - d + 1 + k) * (k + 1 : ℝ) * (jqLag d m).coeff (k+1) +
    (m:ℝ) * ((d:ℝ) - k) * (jqLag d m).coeff k = 0 := by
  rw [jqOCoeff, jqOCoeff]
  rcases lt_trichotomy k d with hk | hk | hk
  · rw [ite_eq_left (Nat.succ_le_of_lt hk), ite_eq_left hk.le]
    have hc := jqOChoose m (d-(k+1))
    rw [show d-(k+1)+1 = d-k by omega, Nat.cast_sub (Nat.succ_le_of_lt hk),
      Nat.cast_succ] at hc
    have hp : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    linear_combination (m:ℝ) * (-(m:ℝ))^k * hc
  · subst k
    simp
  · simp [hk.not_ge, (Nat.lt_succ_of_lt hk).not_ge]

theorem jqOX (p : Polynomial ℝ) (k : ℕ) :
    (Polynomial.X * Polynomial.derivative p).coeff k = (k:ℝ) * p.coeff k := by
  cases k with
  | zero => simp
  | succ n => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Nat.cast_succ, mul_comm]

theorem jqOde (d m : ℕ) (x : ℝ) :
    x * (Polynomial.derivative (Polynomial.derivative (jqLag d m))).eval x +
    ((m:ℝ) - d + 1 - (m:ℝ)*x) * (Polynomial.derivative (jqLag d m)).eval x +
    (m:ℝ) * d * (jqLag d m).eval x = 0 := by
  have h : Polynomial.X * Polynomial.derivative (Polynomial.derivative (jqLag d m)) +
      Polynomial.C ((m:ℝ) - d + 1) * Polynomial.derivative (jqLag d m) -
      Polynomial.C (m:ℝ) * (Polynomial.X * Polynomial.derivative (jqLag d m)) +
      Polynomial.C ((m:ℝ) * d) * jqLag d m = 0 := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, jqOX,
      Polynomial.coeff_derivative, Polynomial.coeff_zero]
    linear_combination jqORec d m k
  have hx := congrArg (Polynomial.eval x) h
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero] at hx
  linear_combination hx

theorem jqDProd {d : ℕ} (a : Fin d → ℝ) (x : ℝ) (hx : ∀ i, a i < x)
    (s : Finset (Fin d)) :
    HasDerivAt (fun y => ∏ i ∈ s, (y - a i))
      ((∏ i ∈ s, (x - a i)) * ∑ i ∈ s, 1 / (x - a i)) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert i s hi ih =>
    have hn : x - a i ≠ 0 := (sub_pos.mpr (hx i)).ne'
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert (((hasDerivAt_id' x).sub_const (a i)).mul ih) using 1
    field_simp

theorem jqDSum {d : ℕ} (a : Fin d → ℝ) (x : ℝ) (hx : ∀ i, a i < x) :
    HasDerivAt (jqS a) (-jqT a x) x := by
  unfold jqS jqT
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hn : x - a i ≠ 0 := (sub_pos.mpr (hx i)).ne'
  simpa [one_div, inv_pow, neg_div] using! ((hasDerivAt_id' x).sub_const (a i)).inv hn

theorem jqDer {d : ℕ} (P : Polynomial ℝ) (a : Fin d → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hf : ∀ y : ℝ, P.eval y = c * ∏ i, (y - a i)) (x : ℝ) (hx : ∀ i, a i < x) :
    P.eval x ≠ 0 ∧ (Polynomial.derivative P).eval x = P.eval x * jqS a x ∧
      (Polynomial.derivative (Polynomial.derivative P)).eval x =
        P.eval x * ((jqS a x)^2 - jqT a x) := by
  have hd (y : ℝ) (hy : ∀ i, a i < y) :
      P.derivative.eval y = P.eval y * jqS a y := by
    apply (P.hasDerivAt y).unique
    rw [hf y, mul_assoc]
    exact ((jqDProd a y hy Finset.univ).const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hf)
  refine ⟨?_, hd x hx, ?_⟩
  · rw [hf]
    exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ => (sub_pos.mpr (hx i)).ne')
  · have hnear : ∀ᶠ y in 𝓝 x, ∀ i, a i < y :=
      Filter.eventually_all.mpr fun i => eventually_gt_nhds (hx i)
    have he : (fun y => P.derivative.eval y) =ᶠ[𝓝 x] fun y => P.eval y * jqS a y :=
      hnear.mono hd
    have h2 := (P.derivative.hasDerivAt x).unique
      (((P.hasDerivAt x).mul (jqDSum a x hx)).congr_of_eventuallyEq he)
    rw [h2, hd x hx]
    ring

theorem jqBCast (d m : ℕ) (y : ℝ) :
    (((jqLag d m).eval y : ℝ) : ℂ) = lag (d := d) m y := by
  unfold jqLag lag
  rw [Polynomial.eval_finsetSum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.eval_monomial, mul_pow]
  push_cast
  ring

theorem jqBound (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∃ r : ℝ, maxroot (lag (d := d) m) r ∧ r ≤ (1 + Real.sqrt ((d:ℝ) / m))^2 ∧
      ∃ (a : Fin d → ℝ) (c : ℝ), c ≠ 0 ∧ (∀ i, a i ≤ r) ∧
        ∀ y : ℝ, (jqLag d m).eval y = c * ∏ i, (y - a i) := by
  let A := fun _ : Fin m => (1 / (m : ℂ)) • (1 : Mat d)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha (i : Fin m) : (A i).PosSemidef :=
    Matrix.PosSemidef.one.smul (show (0 : ℂ) ≤ 1 / m by positivity)
  have hs : (∑ i, A i) = 1 := by
    rw [show (∑ i, A i) = m • ((1 / (m : ℂ)) • (1 : Mat d)) by simp [A],
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, one_div, mul_inv_cancel₀ hm', one_smul]
  have ht (i : Fin m) : (A i).trace ≤ (((d : ℝ) / m : ℝ) : ℂ) := by
    apply le_of_eq
    simp [A, Matrix.trace_smul, div_eq_mul_inv, mul_comm]
  obtain ⟨r, hroot, hbound⟩ := jpMax d m A ((d : ℝ) / m) hd ha hs ht
  obtain ⟨C, hC, hc⟩ := prove_claim_34 d m hd hm
  have hlag : maxroot (lag (d := d) m) r := by
    constructor
    · exact (mul_eq_zero.mp ((hc r).symm.trans hroot.1)).resolve_left hC
    · intro s h
      exact hroot.2 s ((hc s).trans (by rw [h, mul_zero]))
  obtain ⟨a, _, k, _, hfac⟩ := prove_claim_18 d m A ha
  let c := (C⁻¹ * k).re
  have he (y : ℝ) : (jqLag d m).eval y = c * ∏ i, (y - a i) := by
    have hec : (((jqLag d m).eval y : ℝ) : ℂ) = (C⁻¹ * k) * ((∏ i, (y - a i) : ℝ) : ℂ) := by
      rw [jqBCast, mul_assoc, Complex.ofReal_prod]
      simp only [Complex.ofReal_sub]
      rw [← hfac, hc, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
    simpa only [c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      using congrArg Complex.re hec
  refine ⟨r, hlag, hbound, a, c, ?_, ?_, he⟩
  · intro hz
    have ht' := hlag.2 (r+1) (by rw [← jqBCast, he, hz, zero_mul, Complex.ofReal_zero])
    linarith
  · intro i
    apply hroot.2
    rw [hfac, prod_eq_zero (mem_univ i) (sub_self _), mul_zero]


theorem jqGap {d m : ℕ} (a : Fin d → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hf : ∀ y : ℝ, (jqLag d m).eval y = c * ∏ i, (y - a i))
    (x h : ℝ) (hh : 0 < h) (hx : ∀ i, h ≤ x - a i) :
    4*x*((m:ℝ)*d) ≤ ((m:ℝ) - d + 1 - (m:ℝ)*x)^2 + 4*x^2*((d:ℝ)*(1/h)^2) := by
  obtain ⟨hn,h1,h2⟩ := jqDer _ a c hc hf x (fun i => sub_pos.mp (hh.trans_le (hx i)))
  have ht : jqT a x ≤ (d:ℝ)*(1/h)^2 := by
    calc
      jqT a x ≤ ∑ _ : Fin d, (1/h)^2 := by
        apply sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (by have := hh.trans_le (hx i); positivity)
          (one_div_le_one_div_of_le hh (hx i)) _
      _ = _ := by simp
  let S := jqS a x
  let B := (m:ℝ) - d + 1 - (m:ℝ)*x
  have h0 : x * (S^2 - jqT a x) + B*S + (m:ℝ)*d = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hn
    have ho := jqOde d m x
    rw [h1,h2] at ho
    unfold S B
    linarith only [ho]
  have hid : 4*x*((m:ℝ)*d) + (2*x*S+B)^2 = B^2 + 4*x^2*jqT a x := by
    linarith only [congrArg (fun z => 4*x*z) h0]
  calc
    _ ≤ 4*x*((m:ℝ)*d) + (2*x*S+B)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := hid
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left ht (by positivity)) _

theorem jqNear (q ε : ℝ) (hq : 0 < q) (he : 0 < ε) :
    ∃ x h : ℝ, 0 < h ∧ (1+Real.sqrt q)^2 - ε ≤ x-h ∧
      (1 - q - x)^2 < 4*x*q := by
  let s := Real.sqrt q
  let h := min s (ε/2)
  have hs : 0 < s := Real.sqrt_pos.mpr hq
  have hh : 0 < h := lt_min hs (half_pos he)
  refine ⟨(1+s)^2-h,h,hh,?_,?_⟩
  · change (1+s)^2 - ε ≤ _
    linarith [show h ≤ ε/2 from min_le_right _ _]
  have ha : q = s^2 := (Real.sq_sqrt hq.le).symm
  rw [ha]
  linarith only [mul_pos hh (show 0 < 4*s-h by linarith [show h ≤ s from min_le_left _ _])]

theorem jqRescale (D M x h q : ℝ) (hp : 0 < M) (hd : D / M = q)
    (hi : (1-q+ M⁻¹ - x)^2 + 4*x^2*q*(1/h)^2*M⁻¹ < 4*x*q) :
    (M-D+1-M*x)^2 + 4*x^2*(D*(1/h)^2) < 4*x*(M*D) := by
  obtain rfl := (div_eq_iff hp.ne').mp hd
  have hb : M-q*M+1-M*x = (1-q+M⁻¹-x)*M := by
    have ha := inv_mul_cancel₀ hp.ne'
    linarith
  rw [hb]
  have hu := mul_lt_mul_of_pos_right hi (sq_pos_of_pos hp)
  have ht : 4*x^2*q*(1/h)^2*M⁻¹*M^2 = 4*x^2*(q*M*(1/h)^2) := by
    rw [mul_assoc, sq M, ← mul_assoc M⁻¹ M M, inv_mul_cancel₀ hp.ne']
    ring
  rw [add_mul, ht] at hu
  linarith only [hu]

-- [NOTE] ksconclusion.tex L48-L50: the fixed positive ratio of integer dimensions is rational. Taking the reduced numerator and denominator covers all pairs by positive integer multiples. The limiting bound is positive, so ratio and difference convergence agree.
theorem prove_claim_36 : claim_36 := by
  intro a b ha hb ε he
  let q : ℝ := (a:ℝ)/b
  obtain ⟨x,h,hh,hx,hd⟩ := jqNear q ε (by unfold q; positivity) he
  let f := fun v : ℝ => (1-q+v-x)^2 + 4*x^2*q*(1/h)^2*v
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 < 4*x*q := by simpa [f] using hd
  have ht : Tendsto (fun k : ℕ => k*b) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hb) tendsto_id
  have hl := (hf.tendsto 0).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht).inv_tendsto_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds h0))
  refine ⟨N,fun k hkn hk => ?_⟩
  have hq : ((k*a:ℕ):ℝ)/((k*b:ℕ):ℝ) = q := by
    simp only [q,Nat.cast_mul]
    exact mul_div_mul_left _ _ (by positivity)
  obtain ⟨r,hr,hu,w,c,hc,hw,hp⟩ := jqBound (k*a) (k*b) (Nat.mul_pos hk ha) (Nat.mul_pos hk hb)
  rw [hq] at hu
  refine ⟨r,hr,?_⟩
  change |r - (1+Real.sqrt q)^2| < ε
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  by_contra! hfar
  have hg := jqGap w c hc hp x h hh (fun i => by linarith only [hw i,hfar,hx])
  exact (not_lt_of_ge hg) (jqRescale _ _ _ _ _ (by positivity) hq (hN k hkn))

end Sub.S11033
