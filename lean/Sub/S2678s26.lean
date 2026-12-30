import Mathlib
import Audit.A2678
import Audit.A2678s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s26

open Set Real Filter Audit.A2678

private theorem bound26 (u v b : ℝ) (h : v / u ≤ b) : u * v ≤ b * u^2 := by
  rcases lt_trichotomy u 0 with hn|hz|hp
  · have w := mul_le_mul_of_nonpos_left ((div_le_iff_of_neg hn).mp h) hn.le
    linarith
  · simp [hz]
  · have w := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h) hp.le
    linarith

private theorem noZero26 (f g : ℝ → ℝ) (b δ : ℝ)
    (hfg : ∀ x : ℝ, AnalyticAt ℝ f x ∧ HasDerivAt f (g x) x) (h₀ : f 0 ≠ 0)
    (hb : ∀ x, δ ≤ x → g x / f x ≤ b) : f δ ≠ 0 := by
  intro hδ
  have ha : AnalyticOnNhd ℝ f univ := fun x _ => (hfg x).1
  have hd : ∀ x, HasDerivAt f (g x) x := fun x => (hfg x).2
  let F := fun x => exp ((-2*b)*x) * (f x)^2
  let G := fun x => exp ((-2*b)*x) * (-2*b) * (f x)^2 +
    exp ((-2*b)*x) * (2 * f x * g x)
  have hg (x : ℝ) : HasDerivAt F (G x) x := by
    unfold F G
    simpa only [mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
      ((((hasDerivAt_id' x).const_mul (-2*b)).exp).mul ((hd x).pow 2))
  have hn (x : ℝ) (hx : x ∈ interior (Ici δ)) : G x ≤ 0 := by
    have h := bound26 _ _ _ (hb x (interior_subset hx))
    have k := mul_nonpos_of_nonneg_of_nonpos (exp_pos ((-2*b)*x)).le (sub_nonpos.mpr h)
    unfold G
    linarith
  have hanti : AntitoneOn F (Ici δ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici δ)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).hasDerivWithinAt) hn
  have hz : f =ᶠ[nhds (δ+1)] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioi_mem_nhds (show δ < δ + 1 by linarith)] with x hx
    have hxx : δ < x := hx
    have hle : F x ≤ F δ := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxx.le) hxx.le
    have h : exp ((-2*b)*x) * (f x)^2 ≤ 0 := by
      simpa only [F, hδ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using hle
    have hzero := nonpos_of_mul_nonpos_right h (exp_pos _)
    exact sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))
  exact h₀ (congrFun (ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hz) 0)

private noncomputable def ray26 {n : ℕ} (p : Multi n) (z : RV n) (j : Fin n) : ℝ → ℝ :=
  fun t => valR p (z + Pi.single j t)

private theorem line26 {n : ℕ} (p : Multi n) (z : RV n) (j : Fin n) (x : ℝ) :
    AnalyticAt ℝ (ray26 p z j) x ∧
    HasDerivAt (ray26 p z j)
      (ray26 (MvPolynomial.pderiv j p) z j x) x := by
  unfold ray26 valR
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C,MvPolynomial.pderiv_C,map_zero]
    exact ⟨analyticAt_const, hasDerivAt_const _ _⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, hp.2.add hq.2⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Derivation.leibniz, smul_eq_mul, map_add,
      Pi.add_apply]
    by_cases hi : i = j
    · subst i
      simp only [MvPolynomial.pderiv_X, Pi.single_eq_same,map_one,mul_one]
      refine ⟨hp.1.mul (analyticAt_const.add analyticAt_id),?_⟩
      convert hp.2.mul ((hasDerivAt_id' x).const_add (z j)) using 1
      ring
    · simp only [Pi.single_eq_of_ne hi, MvPolynomial.pderiv_X_of_ne hi, map_zero, mul_zero,
        add_zero, zero_add]
      refine ⟨hp.1.mul analyticAt_const,?_⟩
      rw [mul_comm]
      exact hp.2.mul_const (z i)

private theorem stable26 {n : ℕ} (p : Multi n) : realStable p ↔
    Audit.A2678s26.isRealStable (MvPolynomial.map (algebraMap ℝ ℂ) p) := by
  constructor
  · intro hp
    refine ⟨fun z hz => ?_, p, rfl⟩
    rw [MvPolynomial.eval_map]
    exact hp z hz
  · intro hp z hz
    have h := hp.1 z hz
    rw [MvPolynomial.eval_map] at h
    exact h

private theorem shift26 {n : ℕ} (j : Fin n) (t : ℝ) :
    t • Audit.A2678s26.basisVec j = Pi.single j t := by
  ext i
  by_cases hi : i = j <;> simp [Audit.A2678s26.basisVec,hi]

private theorem keep26 {m : ℕ} (q : Multi m) (z : RV m) (j : Fin m) (δ b : ℝ)
    (h₀ : valR q (z + Pi.single j 0) ≠ 0)
    (h : ∀ x : ℝ, δ ≤ x → barrier q j (z + Pi.single j x) ≤ b) :
    valR q (z + Pi.single j δ) ≠ 0 := by
  change ray26 q z j 0 ≠ 0 at h₀
  change ∀ x : ℝ, δ ≤ x → ray26 (MvPolynomial.pderiv j q) z j x / ray26 q z j x ≤ b at h
  change ray26 q z j δ ≠ 0
  exact noZero26 (ray26 q z j) (ray26 (MvPolynomial.pderiv j q) z j) b δ (line26 q z j) h₀ h

theorem solution : Audit.A2678.claim_26 ↔ Audit.A2678s26.claim_1 := by
  constructor
  · intro h m p z δ j hp hz hd hb i
    rw [shift26]
    exact (h m p z j δ ((stable26 p).mpr hp) hz hd hb i).2
  · intro h m p z j δ hp hz hd hb i
    let q := p - MvPolynomial.pderiv j p
    have ha (t : ℝ) (ht : δ ≤ t) (k : Fin m) :
        barrier q k (z + Pi.single j t) ≤ barrier p k z := by
      have hb' : barrier p j z ≤ 1 - 1/t :=
        hb.trans (sub_le_sub_left (one_div_le_one_div_of_le hd ht) _)
      have result := h m p z t j ((stable26 p).mp hp) hz (hd.trans_le ht) hb' k
      rw [shift26] at result
      exact result
    refine ⟨?_,ha δ le_rfl i⟩
    have hpos : 0 < valR p z := by
      simpa using hz 0 (fun _ => le_rfl)
    have hlt : valR (MvPolynomial.pderiv j p) z < valR p z := by
      have hk : barrier p j z < 1 := hb.trans_lt (sub_lt_self _ (one_div_pos.mpr hd))
      simpa using (div_lt_iff₀ hpos).mp hk
    have h0 : valR q (z + Pi.single j 0) ≠ 0 := by
      simp only [Pi.single_zero,add_zero,q,valR,map_sub]
      exact sub_ne_zero.mpr (ne_of_gt hlt)
    exact keep26 q z j δ (barrier p j z) h0 (fun x hx => ha x hx j)

end Sub.S2678s26
