import Mathlib
import Audit.A2678

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11030

open Audit.A2678 Set Filter Topology Finset
open scoped Classical Real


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

theorem jnPArgMono (x y : ℝ) (hy : 0 < y) : Monotone (jnArg x y) := by
  intro a b hab
  exact add_le_add_right (Real.arctan_strictMono.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hab x) hy.le)) _

theorem jnBetween {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ)
    (h : ∀ j, a (Fin.castSucc j) ≤ b j ∧ b j ≤ a (Fin.succ j))
    (x y : ℝ) (hy : 0 < y) :
    0 < jnPhase a x y - jnPhase b x y ∧ jnPhase a x y - jnPhase b x y < Real.pi := by
  have hm := jnPArgMono x y hy
  constructor
  · have hp : 0 < jnArg x y (a 0) := by
      unfold jnArg
      exact neg_lt_iff_pos_add'.mp (Real.neg_pi_div_two_lt_arctan _)
    unfold jnPhase
    rw [Fin.sum_univ_succ]
    exact sub_pos.mpr (lt_add_of_pos_of_le hp
      (Finset.sum_le_sum fun i _ => hm (h i).2))
  · have hp : jnArg x y (a (Fin.last n)) < Real.pi := by
      unfold jnArg
      linarith [Real.arctan_lt_pi_div_two ((a (Fin.last n) - x) / y)]
    unfold jnPhase
    rw [Fin.sum_univ_castSucc]
    exact sub_lt_iff_lt_add'.mpr (add_lt_add_of_le_of_lt
      (Finset.sum_le_sum fun i _ => hm (h i).1) hp)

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

theorem jnSRealRoots (q : Polynomial ℝ)
    (hu : ∀ z : ℂ, 0 < z.im → q.eval₂ Complex.ofRealHom z ≠ 0)
    (z : ℂ) (hz : q.eval₂ Complex.ofRealHom z = 0) : z.im = 0 := by
  apply le_antisymm
  · exact le_of_not_gt fun h => hu z h hz
  · by_contra! h
    apply hu (starRingEnd ℂ z) (by simpa using h)
    have hc : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
      ext x
      simp
    have he := Polynomial.hom_eval₂ q Complex.ofRealHom (starRingEnd ℂ) z
    rw [hc, hz, map_zero] at he
    exact he.symm

theorem jnFact {n k : ℕ} (f : Fin k → Polynomial ℝ)
    (hf : ∀ i, (f i).natDegree = n+1 ∧ 0 < (f i).leadingCoeff)
    (c : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i) (h1 : ∑ i, c i = 1)
    (hu : ∀ z : ℂ, 0 < z.im → (∑ i, (c i : ℂ) * (f i).eval₂ Complex.ofRealHom z) ≠ 0) :
    ∃ a : Fin (n+1) → ℝ, factored (fun z => ∑ i, (c i : ℂ) * (f i).eval₂ Complex.ofRealHom z) a := by
  let q := ∑ i, Polynomial.C (c i) * f i
  have he (z : ℂ) : q.eval₂ Complex.ofRealHom z =
      ∑ i, (c i : ℂ) * (f i).eval₂ Complex.ofRealHom z := by
    simp only [q, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rfl
  have ht (i : Fin k) : 0 < (f i).coeff (n+1) := by
    rw [← (hf i).1]
    exact (hf i).2
  have hp : 0 < q.coeff (n+1) := by
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    have hpos : ∃ i, 0 < c i := by
      by_contra! h
      exact one_ne_zero (h1.symm.trans (sum_eq_zero fun i _ => le_antisymm (h i) (hc i)))
    obtain ⟨i, hi⟩ := hpos
    exact sum_pos' (fun j _ => mul_nonneg (hc j) (ht j).le)
      ⟨i, mem_univ _, mul_pos hi (ht i)⟩
  have hd : q.natDegree = n+1 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ hp.ne'
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (hf i).1.le
  have hl : 0 < q.leadingCoeff := by rw [Polynomial.leadingCoeff, hd]; exact hp
  have hq : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hl.ne'
  let p := (q * Polynomial.C q.leadingCoeff⁻¹).map Complex.ofRealHom
  have hm : p.Monic := (Polynomial.monic_mul_leadingCoeff_inv hq).map _
  have hd' : p.natDegree = n+1 := by
    unfold p
    rw [Polynomial.natDegree_map, Polynomial.natDegree_mul_C (inv_ne_zero hl.ne'), hd]
  have hv (z : ℂ) : p.eval z * (q.leadingCoeff : ℂ) = q.eval₂ Complex.ofRealHom z := by
    have hn : (q.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    unfold p
    rw [Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_inv₀,
      show Complex.ofRealHom q.leadingCoeff = (q.leadingCoeff : ℂ) from rfl,
      mul_assoc, inv_mul_cancel₀ hn, mul_one]
  have hr (z : ℂ) (hz : p.eval z = 0) : z.im = 0 := by
    apply jnSRealRoots q (fun w hw => by rw [he]; exact hu w hw) z
    rw [← hv, hz, zero_mul]
  obtain ⟨a, ha, r, hpos, hprod⟩ := sortedRoots18 (n+1) p hm hd' hr
  refine ⟨a, ha, q.leadingCoeff * r, mul_pos hl hpos, ?_⟩
  intro z
  dsimp only at hprod ⊢
  rw [← he, ← hv, hprod, Complex.ofReal_mul, mul_comm _ (q.leadingCoeff : ℂ), mul_assoc]


theorem jnNonzero {d : ℕ} {f : CR} {a : Fin d → ℝ} (h : factored f a)
    (z : ℂ) (hz : 0 < z.im) : f z ≠ 0 := by
  obtain ⟨r,hr,he⟩ := jnPolar h z.re z.im hz
  rw [Complex.re_add_im] at he
  rw [he]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

theorem jnRotate {n : ℕ} {f : CR} {a : Fin (n+1) → ℝ} {b : Fin n → ℝ}
    (hf : factored f a) (h : ∀ j, a j.castSucc ≤ b j ∧ b j ≤ a j.succ)
    (z : ℂ) (hz : 0 < z.im) :
    0 < (f z * Complex.exp (-((jnPhase b z.re z.im : ℂ) * Complex.I))).im := by
  obtain ⟨r,hr,he⟩ := jnPolar hf z.re z.im hz
  rw [Complex.re_add_im] at he
  obtain ⟨hl,hu⟩ := jnBetween a b h z.re z.im hz
  rw [he, mul_assoc, ← Complex.exp_add, ← sub_eq_add_neg, ← sub_mul, ← Complex.ofReal_sub,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, zero_add, add_zero]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hl hu)

theorem jnConvex {n k : ℕ} {f : Fin k → CR} (hf : common n f)
    (c : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i) (h1 : ∑ i, c i = 1)
    (z : ℂ) (hz : 0 < z.im) : (∑ i, (c i : ℂ) * f i z) ≠ 0 := by
  obtain ⟨b,_,hs⟩ := hf
  let w := Complex.exp (-((jnPhase b z.re z.im : ℂ) * Complex.I))
  have hpos (i) : 0 < (f i z * w).im := by
    obtain ⟨a,hf,hh⟩ := hs i
    exact jnRotate hf hh z hz
  have hp : ∃ i, 0 < c i := by
    by_contra! hn
    have hz' := sum_nonpos (s := univ) (fun i _ => hn i)
    linarith
  obtain ⟨j,hj⟩ := hp
  have hab : 0 < ((∑ i, (c i : ℂ) * f i z) * w).im := by
    have hI (c : ℝ) (z : ℂ) : ((c:ℂ)*z).im = c*z.im := by simp
    simp only [sum_mul, Complex.im_sum, mul_assoc, hI]
    exact sum_pos' (fun i _ => mul_nonneg (hc i) (hpos i).le)
      ⟨j,mem_univ _,mul_pos hj (hpos j)⟩
  intro h
  simp [h] at hab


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

-- [NOTE] k is positive as for the listed family with weights summing to one. Degree n+1 is positive since the interlacer in L39-L50 has degree one less.
-- [NOTE] L37,L39-L50: real coefficients are necessary on both sides, on the right by choosing single weights. With positive leading coefficient, sorted factorization is equivalent to real rootedness.
theorem prove_claim_12 : claim_12 := by
  intro n k f hk hf
  constructor
  · intro h c hc h1
    exact jnFact f hf c hc h1 (jnConvex h c hc h1)
  exact jnCommon _ hk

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

-- [NOTE] The support contains distinct atoms of positive mass. The sums keep all probabilities, including that of the next index.
-- [REPAIR] ksmixed.tex L237-L254: with the leaf weights L205-L210 the replacement probabilities are proportional to lambda_j * p_j, not just lambda_j. joWeight and joNorm retain that factor and the positive normalization. The family statement is unchanged.
theorem prove_claim_19 : claim_19 := by
  intro n m l v p hp _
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
theorem prove_claim_20 : claim_20 := by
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

end Sub.S11030
