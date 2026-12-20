import Mathlib
import Audit.A2678

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8864

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=7, max_chunk=725, total_lines=3829)

-- === MODULE: M00_Barrier.lean ===
open Matrix Polynomial Finset Filter Topology

lemma r2678_sin_pos_sign {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : r ≠ 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧ 0 < r * Real.sin ((m : ℝ) * θ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases lt_or_gt_of_ne hr with hrneg | hrpos
  · refine ⟨3 * Real.pi / (2 * (m : ℝ)), by positivity, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    · have harg : (m : ℝ) * (3 * Real.pi / (2 * (m : ℝ))) = 3 * Real.pi / 2 := by
        field_simp
      rw [harg]
      have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
        have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
      rw [hsin]
      linarith
  · refine ⟨Real.pi / (2 * (m : ℝ)), by positivity, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    · have harg : (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 := by
        field_simp
      rw [harg, Real.sin_pi_div_two, mul_one]
      exact hrpos

lemma r2678_eval₂_real_of_mem_roots {P : Polynomial ℝ} (hP : P ≠ 0)
    (r : ℝ) (hr : P.eval r = 0) :
    r ∈ P.roots :=
  (Polynomial.mem_roots hP).mpr hr

lemma r2678_rootMultiplicity_map_ofReal (Q : Polynomial ℝ) (r : ℝ) :
    (Q.map Complex.ofRealHom).rootMultiplicity (r : ℂ) = Q.rootMultiplicity r := by
  by_cases hQ : Q = 0
  · subst Q; simp
  obtain ⟨Q2, hQ2eq, hQ2ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ r
  have hQ2eval : Q2.eval r ≠ 0 := fun hz => hQ2ndvd (Polynomial.dvd_iff_isRoot.mpr hz)
  have hQ2map_eval : (Q2.map Complex.ofRealHom).eval (r : ℂ) ≠ 0 := by
    rw [Polynomial.eval_map, show (r : ℂ) = Complex.ofRealHom r from rfl, Polynomial.eval₂_at_apply]
    intro hz; exact hQ2eval (Complex.ofReal_eq_zero.mp hz)
  have hQ2map_ne : Q2.map Complex.ofRealHom ≠ 0 := fun h0 => hQ2map_eval (by simp [h0])
  have hQmap_eq : Q.map Complex.ofRealHom =
      (Polynomial.X - Polynomial.C (r : ℂ)) ^ Q.rootMultiplicity r * Q2.map Complex.ofRealHom := by
    conv_lhs => rw [hQ2eq]
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
  rw [hQmap_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) hQ2map_ne),
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hQ2map_eval, add_zero]

lemma r2678_splits_of_all_real_roots (Q : Polynomial ℝ)
    (_hQ : Q ≠ 0)
    (hroots : ∀ r ∈ (Q.map Complex.ofRealHom).roots, r.im = 0) :
    Q.Splits := by
  have hdeg : (Q.map Complex.ofRealHom).natDegree = Q.natDegree :=
    Polynomial.natDegree_map Complex.ofRealHom
  have hcard : Q.roots.card = Q.natDegree := by
    have hc : (Q.map Complex.ofRealHom).roots.card = Q.natDegree := by
      rw [← hdeg, ← (IsAlgClosed.splits (Q.map Complex.ofRealHom)).natDegree_eq_card_roots]
    have hmap : Q.roots.map Complex.ofRealHom = (Q.map Complex.ofRealHom).roots := by
      refine le_antisymm ?_ ?_
      · rw [Multiset.le_iff_count]
        intro z
        by_cases hz : z.im = 0
        · have hz' : z = Complex.ofRealHom z.re := Complex.ext rfl (by simpa using hz)
          rw [hz', Multiset.count_map_eq_count' Complex.ofRealHom Q.roots Complex.ofReal_injective z.re,
            Polynomial.count_roots, Polynomial.count_roots]
          exact (r2678_rootMultiplicity_map_ofReal Q z.re).symm.le
        · rw [Multiset.count_eq_zero.mpr]
          · exact Nat.zero_le _
          intro hmem
          rcases Multiset.mem_map.mp hmem with ⟨x, _, rfl⟩
          exact hz (by simp)
      · rw [Multiset.le_iff_count]
        intro z
        by_cases hz : z.im = 0
        · have hz' : z = Complex.ofRealHom z.re := Complex.ext rfl (by simpa using hz)
          rw [hz', Multiset.count_map_eq_count' Complex.ofRealHom Q.roots Complex.ofReal_injective z.re,
            Polynomial.count_roots, Polynomial.count_roots]
          exact (r2678_rootMultiplicity_map_ofReal Q z.re).le
        · rw [Multiset.count_eq_zero.mpr]
          · exact Nat.zero_le _
          intro hmem
          exact hz (hroots z hmem)
    have hcm := congrArg Multiset.card hmap
    simpa [hc] using hcm
  exact Polynomial.splits_iff_card_roots.mpr hcard

lemma r2678_eventually_eval₂_ne_zero (H : Polynomial ℝ) (hH : H ≠ 0) (μ : ℝ) (u : ℂ)
    (hu : u ≠ 0) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      H.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u) ≠ 0 := by
  let S := (H.map Complex.ofRealHom).roots.toFinset.erase (μ : ℂ)
  have hbound : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, δ < ‖z - (μ : ℂ)‖ := by
    by_cases hS : S.Nonempty
    · obtain ⟨z0, hz0, hmin⟩ := S.exists_min_image (fun z => ‖z - (μ : ℂ)‖) hS
      have hne : z0 ≠ (μ : ℂ) := (Finset.mem_erase.mp hz0).1
      have hpos : 0 < ‖z0 - (μ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      refine ⟨‖z0 - (μ : ℂ)‖ / 2, half_pos hpos, fun z hz => ?_⟩
      linarith [hmin z hz]
    · exact ⟨1, one_pos, fun z hz => (hS ⟨z, hz⟩).elim⟩
  obtain ⟨δ, hδ, hdist⟩ := hbound
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hunorm)] with ε hε
  intro hev
  have hmem : ((μ : ℂ) + (ε : ℂ) * u) ∈ (H.map Complex.ofRealHom).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hH)]
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hev
  have hneμ : (μ : ℂ) + (ε : ℂ) * u ≠ (μ : ℂ) := by
    intro h
    have hmul : (ε : ℂ) * u = 0 := by
      have := congrArg (fun x => x - (μ : ℂ)) h
      simpa using this
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact (Complex.ofReal_eq_zero.mp h1 |> hε.1.ne').elim
    · exact hu h2
  have hmemS : ((μ : ℂ) + (ε : ℂ) * u) ∈ S :=
    Finset.mem_erase.mpr ⟨hneμ, Multiset.mem_toFinset.mpr hmem⟩
  have hgt := hdist _ hmemS
  have hnorm : ‖((μ : ℂ) + (ε : ℂ) * u) - (μ : ℂ)‖ = ε * ‖u‖ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
  rw [hnorm] at hgt
  have hlt : ε * ‖u‖ < δ := (lt_div_iff₀ hunorm).mp hε.2
  linarith

lemma r2678_eventually_eval₂_ne_zero_large (H : Polynomial ℝ) (hH : H ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → H.eval₂ Complex.ofRealHom z ≠ 0 := by
  let S := (H.map Complex.ofRealHom).roots.toFinset
  by_cases hS : S.Nonempty
  · obtain ⟨z0, _, hmax⟩ := S.exists_max_image (fun z => ‖z‖) hS
    refine ⟨max ‖z0‖ 1, by positivity, fun z hz hev => ?_⟩
    have hmem : z ∈ S := Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots (Polynomial.map_ne_zero hH)).mpr <| by
        rw [Polynomial.IsRoot, Polynomial.eval_map]; exact hev
    have hle := hmax z hmem
    linarith [le_max_left ‖z0‖ 1]
  · refine ⟨1, one_pos, fun z _ hev => ?_⟩
    have hmem : z ∈ S := Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots (Polynomial.map_ne_zero hH)).mpr <| by
        rw [Polynomial.IsRoot, Polynomial.eval_map]; exact hev
    exact hS ⟨z, hmem⟩

lemma r2678_poly_eval₂_div_pow_tendsto (R : Polynomial ℝ) (u : ℂ) :
    Tendsto (fun M : ℝ => R.eval₂ Complex.ofRealHom ((M : ℂ) * u) / (M : ℂ) ^ R.natDegree)
      atTop (nhds ((R.leadingCoeff : ℂ) * u ^ R.natDegree)) := by
  let n := R.natDegree
  have hsum : ∀ M : ℝ, 0 < M →
      R.eval₂ Complex.ofRealHom ((M : ℂ) * u) / (M : ℂ) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          (R.coeff k : ℂ) * u ^ k * ((M : ℂ) ^ (n - k))⁻¹ := by
    intro M hM
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_pow]
    have hpow : (M : ℂ) ^ n = (M : ℂ) ^ k * (M : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkle]
    rw [hpow]
    field_simp [hMc]
    simp [mul_comm]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      Tendsto (fun M : ℝ => (R.coeff k : ℂ) * u ^ k * ((M : ℂ) ^ (n - k))⁻¹)
        atTop (nhds (if k = n then (R.leadingCoeff : ℂ) * u ^ n else 0)) := by
    intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkn : k = n
    · subst k
      simp only [Nat.sub_self, pow_zero, inv_one, mul_one, ite_true, Polynomial.leadingCoeff, n]
      exact tendsto_const_nhds
    · have hpos : 0 < n - k := by omega
      simp only [hkn, ite_false]
      have ht : Tendsto (fun M : ℝ => (M : ℝ) ^ (n - k)) atTop atTop :=
        tendsto_pow_atTop hpos.ne'
      have htinv : Tendsto (fun M : ℝ => ((M : ℝ) ^ (n - k))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ht
      have htc' : Tendsto (fun M : ℝ => ((M : ℂ) ^ (n - k))⁻¹) atTop (nhds 0) := by
        have h1 : Tendsto (fun M : ℝ => (((M ^ (n - k))⁻¹ : ℝ) : ℂ)) atTop (nhds (0 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp htinv
        have h2 : (fun M : ℝ => (((M ^ (n - k))⁻¹ : ℝ) : ℂ)) =
            (fun M : ℝ => ((M : ℂ) ^ (n - k))⁻¹) := by
          funext M; rw [Complex.ofReal_inv, Complex.ofReal_pow]
        rwa [h2] at h1
      simpa using htc'.const_mul ((R.coeff k : ℂ) * u ^ k)
  have htot : Tendsto (fun M : ℝ => ∑ k ∈ Finset.range (n + 1),
      (R.coeff k : ℂ) * u ^ k * ((M : ℂ) ^ (n - k))⁻¹) atTop
      (nhds (∑ k ∈ Finset.range (n + 1),
        if k = n then (R.leadingCoeff : ℂ) * u ^ n else 0)) := by
    refine Finset.induction_on (Finset.range (n + 1)) ?_ (fun a s ha ih => ?_) hterm
    · intro _; simp
    · intro ht
      simp_rw [Finset.sum_insert ha]
      exact (ht a (by simp)).add (ih fun k hk => ht k (by simp [hk]))
  have htarget : (∑ k ∈ Finset.range (n + 1),
      if k = n then (R.leadingCoeff : ℂ) * u ^ n else 0) = (R.leadingCoeff : ℂ) * u ^ n := by
    simp
  rw [htarget] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  exact (hsum M hM).symm

lemma r2678_im_of_real_mul_exp (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

lemma r2678_pick_partial_fraction_aux (P Q G P0 Q0 : Polynomial ℝ) (b : ℝ)
    (hG : G ≠ 0) (hQ : Q ≠ 0) (hP0 : P = G * P0) (hQ0 : Q = G * Q0)
    (hQ0ne : Q0 ≠ 0) (hcop : IsCoprime P0 Q0)
    (hroots : ∀ r ∈ (Q.map Complex.ofRealHom).roots, r.im = 0 ∧ r.re < b)
    (hpick : ∀ w : ℂ, 0 < w.im →
      (P.eval₂ Complex.ofRealHom w / Q.eval₂ Complex.ofRealHom w).im ≤ 0) :
    ∃ (c0 c1 : ℝ) (s : ℕ) (c μ : Fin s → ℝ),
      c1 ≤ 0 ∧ (∀ k, 0 < c k) ∧ (∀ k, μ k < b) ∧
      ∀ y : ℝ, b ≤ y → P.eval y / Q.eval y = c0 + c1 * y + ∑ k, c k / (y - μ k) := by
  classical
  have hQ0roots_c : ∀ r ∈ (Q0.map Complex.ofRealHom).roots, r.im = 0 ∧ r.re < b := by
    intro r hr
    apply hroots
    have hdiv : Q0.map Complex.ofRealHom ∣ Q.map Complex.ofRealHom :=
      ⟨G.map Complex.ofRealHom, by rw [hQ0, Polynomial.map_mul, mul_comm]⟩
    exact Multiset.mem_of_le (Polynomial.roots.le_of_dvd (Polynomial.map_ne_zero hQ) hdiv) hr
  have hQ0splits : Q0.Splits :=
    r2678_splits_of_all_real_roots Q0 hQ0ne (fun r hr => (hQ0roots_c r hr).1)
  have hQ0roots_lt : ∀ μ ∈ Q0.roots, μ < b := by
    intro μ hμ
    have hc : (μ : ℂ) ∈ (Q0.map Complex.ofRealHom).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hQ0ne), Polynomial.IsRoot,
        Polynomial.eval_map]
      have h0 : Q0.eval μ = 0 := (Polynomial.mem_roots hQ0ne).mp hμ
      rw [show (μ : ℂ) = Complex.ofRealHom μ from rfl, Polynomial.eval₂_at_apply, h0, map_zero]
    simpa using (hQ0roots_c (μ : ℂ) hc).2
  have hratio : ∀ w : ℂ, G.eval₂ Complex.ofRealHom w ≠ 0 →
      P.eval₂ Complex.ofRealHom w / Q.eval₂ Complex.ofRealHom w =
        P0.eval₂ Complex.ofRealHom w / Q0.eval₂ Complex.ofRealHom w := by
    intro w hw
    rw [hP0, hQ0, Polynomial.eval₂_mul, Polynomial.eval₂_mul]
    exact mul_div_mul_left _ _ hw
  have hnodup : Q0.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro μ
    by_contra hgt
    push Not at hgt
    have hm : 2 ≤ Q0.rootMultiplicity μ := by
      rw [← Polynomial.count_roots]
      omega
    set m := Q0.rootMultiplicity μ
    obtain ⟨Q2, hQ2eq, hQ2ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q0 hQ0ne μ
    have hQ2eval : Q2.eval μ ≠ 0 := by
      intro hz
      exact hQ2ndvd (Polynomial.dvd_iff_isRoot.mpr hz)
    have hQ2ne : Q2 ≠ 0 := by
      intro h0; exact hQ2eval (by simp [h0])
    have hP0eval : P0.eval μ ≠ 0 := by
      intro hz
      have h1 : Polynomial.X - Polynomial.C μ ∣ P0 := Polynomial.dvd_iff_isRoot.mpr hz
      have h2 : Polynomial.X - Polynomial.C μ ∣ Q0 := by
        rw [hQ2eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : m ≠ 0)) Q2
      have hunit : IsUnit (Polynomial.X - Polynomial.C μ) := hcop.isUnit_of_dvd' h1 h2
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
      simp at hdeg
    let r : ℝ := P0.eval μ / Q2.eval μ
    have hrne : r ≠ 0 := div_ne_zero hP0eval hQ2eval
    obtain ⟨θ, hθ0, hθpi, hpos⟩ := r2678_sin_pos_sign hm (neg_ne_zero.mpr hrne)
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu_im : 0 < u.im := by
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
    let F : ℝ → ℝ := fun ε =>
      ((u ^ m)⁻¹ * (P0.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u) /
        Q2.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u))).im
    have hF_nonpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), F ε ≤ 0 := by
      filter_upwards [r2678_eventually_eval₂_ne_zero G hG μ u hu_ne,
        self_mem_nhdsWithin] with ε hGne hεpos
      have hεp : 0 < ε := hεpos
      have hw_im : 0 < ((μ : ℂ) + (ε : ℂ) * u).im := by
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, zero_mul, add_zero]
        exact mul_pos hεp hu_im
      have hp_le := hpick _ hw_im
      rw [hratio _ hGne] at hp_le
      have hQ0_ev : Q0.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u) =
          (ε : ℂ) ^ m * u ^ m * Q2.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u) := by
        rw [hQ2eq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        change ((μ : ℂ) + (ε : ℂ) * u - (μ : ℂ)) ^ m * Q2.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u) = _
        rw [add_sub_cancel_left, mul_pow]
      rw [hQ0_ev] at hp_le
      have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hεp.ne'
      have hscale : F ε = ε ^ m *
          (P0.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u) /
            ((ε : ℂ) ^ m * u ^ m * Q2.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u))).im := by
        unfold F
        have hrew : (u ^ m)⁻¹ * (P0.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u) /
            Q2.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u)) =
            ((ε ^ m : ℝ) : ℂ) * (P0.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u) /
              ((ε : ℂ) ^ m * u ^ m * Q2.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u))) := by
          rw [Complex.ofReal_pow]
          field_simp [hεc, pow_ne_zero m hu_ne]
        rw [hrew, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [hscale]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hεp.le m) hp_le
    have hcontP : Continuous (fun ε : ℝ => P0.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u)) := by
      have h1 : Continuous (fun z : ℂ => P0.eval₂ Complex.ofRealHom z) :=
        (P0.map Complex.ofRealHom).continuous.congr fun z => by simp [Polynomial.eval_map]
      exact h1.comp (by fun_prop)
    have hcontQ : Continuous (fun ε : ℝ => Q2.eval₂ Complex.ofRealHom ((μ : ℂ) + (ε : ℂ) * u)) := by
      have h1 : Continuous (fun z : ℂ => Q2.eval₂ Complex.ofRealHom z) :=
        (Q2.map Complex.ofRealHom).continuous.congr fun z => by simp [Polynomial.eval_map]
      exact h1.comp (by fun_prop)
    have hQ2c0 : Q2.eval₂ Complex.ofRealHom ((μ : ℂ) + (0 : ℂ) * u) ≠ 0 := by
      rw [zero_mul, add_zero, show (μ : ℂ) = Complex.ofRealHom μ from rfl, Polynomial.eval₂_at_apply]
      intro hz; exact hQ2eval (Complex.ofReal_eq_zero.mp hz)
    have hF_lim : Tendsto F (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((u ^ m)⁻¹ * (r : ℂ)).im)) := by
      have hc : ContinuousAt F 0 := by
        unfold F
        refine Complex.continuous_im.continuousAt.comp ?_
        refine continuousAt_const.mul (hcontP.continuousAt.div hcontQ.continuousAt ?_)
        simpa using hQ2c0
      have hval : F 0 = ((u ^ m)⁻¹ * (r : ℂ)).im := by
        unfold F
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        rw [show (μ : ℂ) = Complex.ofRealHom μ from rfl, Polynomial.eval₂_at_apply,
          Polynomial.eval₂_at_apply]
        congr 2; dsimp [r]; rw [Complex.ofReal_div]
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hle : ((u ^ m)⁻¹ * (r : ℂ)).im ≤ 0 := le_of_tendsto hF_lim hF_nonpos
    have hval_pos : 0 < ((u ^ m)⁻¹ * (r : ℂ)).im := by
      have heq : (u ^ m)⁻¹ * (r : ℂ) =
          (r : ℂ) * Complex.exp (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        rw [mul_comm]
        congr 1
        dsimp [u]
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [heq, r2678_im_of_real_mul_exp]
      have hs : Real.sin (-(m : ℝ) * θ) = -Real.sin ((m : ℝ) * θ) := by
        rw [show -(m : ℝ) * θ = -((m : ℝ) * θ) by ring, Real.sin_neg]
      rw [hs]
      simpa [mul_comm, neg_mul] using hpos
    linarith
  let L := Q0.roots.toList
  let s := L.length
  let μ : Fin s → ℝ := fun k => L.get k
  have hLcoe : (↑L : Multiset ℝ) = Q0.roots := Multiset.coe_toList _
  have hμ_inj : Function.Injective μ := by
    have hLn : L.Nodup := by
      rw [← Multiset.coe_nodup, hLcoe]; exact hnodup
    exact List.nodup_iff_injective_get.mp hLn
  have hμ_lt : ∀ k, μ k < b := by
    intro k
    apply hQ0roots_lt
    rw [← hLcoe]
    exact List.get_mem L k
  let q0 : ℝ := Q0.leadingCoeff
  have hq0 : q0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0ne
  have hQ0_fac : Q0 = Polynomial.C q0 * ∏ k : Fin s, (Polynomial.X - Polynomial.C (μ k)) := by
    have he := hQ0splits.eq_prod_roots
    rw [← hLcoe, Multiset.map_coe, Multiset.prod_coe] at he
    have hp : (L.map fun x => Polynomial.X - Polynomial.C x).prod =
        ∏ k : Fin s, (Polynomial.X - Polynomial.C (μ k)) := by
      conv_lhs => rw [← List.ofFn_get L, List.map_ofFn]
      exact (Fin.prod_ofFn (fun k : Fin s => Polynomial.X - Polynomial.C (μ k))).symm |> fun h => by
        simpa [Function.comp_def, μ] using h.symm
    rw [hp] at he
    exact he
  let Qk : Fin s → Polynomial ℝ := fun k =>
    Polynomial.C q0 * ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (μ j))
  have hQ0_mul : ∀ k : Fin s, Q0 = (Polynomial.X - Polynomial.C (μ k)) * Qk k := by
    intro k
    dsimp [Qk]
    rw [hQ0_fac, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    ring
  have hQk_eval : ∀ k : Fin s, (Qk k).eval (μ k) ≠ 0 := by
    intro k
    dsimp [Qk]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    refine mul_ne_zero hq0 (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hμ_inj h.symm))
  have hP0_at : ∀ k : Fin s, P0.eval (μ k) ≠ 0 := by
    intro k hz
    have h1 : Polynomial.X - Polynomial.C (μ k) ∣ P0 := Polynomial.dvd_iff_isRoot.mpr hz
    have h2 : Polynomial.X - Polynomial.C (μ k) ∣ Q0 := by
      rw [hQ0_mul k]; exact dvd_mul_right _ _
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd' h1 h2)
    simp at hdeg
  let c : Fin s → ℝ := fun k => P0.eval (μ k) / (Qk k).eval (μ k)
  have hc_pos : ∀ k : Fin s, 0 < c k := by
    intro k
    have hc_ne : c k ≠ 0 := div_ne_zero (hP0_at k) (hQk_eval k)
    let F : ℝ → ℝ := fun ε =>
      ((-Complex.I) * (P0.eval₂ Complex.ofRealHom ((μ k : ℂ) + (ε : ℂ) * Complex.I) /
        (Qk k).eval₂ Complex.ofRealHom ((μ k : ℂ) + (ε : ℂ) * Complex.I))).im
    have hF_nonpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), F ε ≤ 0 := by
      filter_upwards [r2678_eventually_eval₂_ne_zero G hG (μ k) Complex.I Complex.I_ne_zero,
        self_mem_nhdsWithin] with ε hGne hεpos
      have hεp : 0 < ε := hεpos
      have hw_im : 0 < ((μ k : ℂ) + (ε : ℂ) * Complex.I).im := by simp [hεp]
      have hp_le := hpick _ hw_im
      rw [hratio _ hGne, hQ0_mul k, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, Polynomial.eval₂_C] at hp_le
      have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hεp.ne'
      have hscale : F ε = ε *
          (P0.eval₂ Complex.ofRealHom ((μ k : ℂ) + (ε : ℂ) * Complex.I) /
            (((μ k : ℂ) + (ε : ℂ) * Complex.I - (μ k : ℂ)) *
              (Qk k).eval₂ Complex.ofRealHom ((μ k : ℂ) + (ε : ℂ) * Complex.I))).im := by
        unfold F
        have hrew : (-Complex.I) * (P0.eval₂ Complex.ofRealHom ((μ k : ℂ) + (ε : ℂ) * Complex.I) /
            (Qk k).eval₂ Complex.ofRealHom ((μ k : ℂ) + (ε : ℂ) * Complex.I)) =
            (ε : ℂ) * (P0.eval₂ Complex.ofRealHom ((μ k : ℂ) + (ε : ℂ) * Complex.I) /
              (((μ k : ℂ) + (ε : ℂ) * Complex.I - (μ k : ℂ)) *
                (Qk k).eval₂ Complex.ofRealHom ((μ k : ℂ) + (ε : ℂ) * Complex.I))) := by
          rw [add_sub_cancel_left]
          field_simp [hεc, Complex.I_ne_zero]
          simp [Complex.I_sq]; ring
        rw [hrew, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [hscale]
      exact mul_nonpos_of_nonneg_of_nonpos hεp.le hp_le
    have hcontP : Continuous (fun ε : ℝ =>
        P0.eval₂ Complex.ofRealHom ((μ k : ℂ) + (ε : ℂ) * Complex.I)) := by
      have h1 : Continuous (fun z : ℂ => P0.eval₂ Complex.ofRealHom z) :=
        (P0.map Complex.ofRealHom).continuous.congr fun z => by simp [Polynomial.eval_map]
      exact h1.comp (by fun_prop)
    have hcontQ : Continuous (fun ε : ℝ =>
        (Qk k).eval₂ Complex.ofRealHom ((μ k : ℂ) + (ε : ℂ) * Complex.I)) := by
      have h1 : Continuous (fun z : ℂ => (Qk k).eval₂ Complex.ofRealHom z) :=
        ((Qk k).map Complex.ofRealHom).continuous.congr fun z => by simp [Polynomial.eval_map]
      exact h1.comp (by fun_prop)
    have hQkc0 : (Qk k).eval₂ Complex.ofRealHom ((μ k : ℂ) + (0 : ℂ) * Complex.I) ≠ 0 := by
      rw [zero_mul, add_zero, show (μ k : ℂ) = Complex.ofRealHom (μ k) from rfl, Polynomial.eval₂_at_apply]
      intro hz; exact hQk_eval k (Complex.ofReal_eq_zero.mp hz)
    have hF_lim : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(c k))) := by
      have hc : ContinuousAt F 0 := by
        unfold F
        refine Complex.continuous_im.continuousAt.comp ?_
        refine continuousAt_const.mul (hcontP.continuousAt.div hcontQ.continuousAt ?_)
        simpa using hQkc0
      have hval : F 0 = -(c k) := by
        unfold F
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        rw [show (μ k : ℂ) = Complex.ofRealHom (μ k) from rfl, Polynomial.eval₂_at_apply,
          Polynomial.eval₂_at_apply]
        have heq : P0.eval (μ k) / (Qk k).eval (μ k) = c k := rfl
        rw [← map_div₀, heq]
        simp
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hle : -(c k) ≤ 0 := le_of_tendsto hF_lim hF_nonpos
    exact lt_of_le_of_ne (by linarith) hc_ne.symm
  let N : Polynomial ℝ := P0 - ∑ k : Fin s, Polynomial.C (c k) * Qk k
  have hN_dvd : Q0 ∣ N := by
    have hprod_dvd : (∏ k : Fin s, (Polynomial.X - Polynomial.C (μ k))) ∣ N := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hμ_inj h)))
      · intro k _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        dsimp [N]
        rw [Polynomial.eval_sub, show (∑ j : Fin s, Polynomial.C (c j) * Qk j).eval (μ k) =
          ∑ j : Fin s, (Polynomial.C (c j) * Qk j).eval (μ k) by
            simpa only [Polynomial.coe_evalRingHom] using
              map_sum (Polynomial.evalRingHom (μ k)) (fun j : Fin s => Polynomial.C (c j) * Qk j) Finset.univ]
        rw [Finset.sum_eq_single k]
        · simp [c, div_mul_cancel₀ _ (hQk_eval k)]
        · intro j _ hjk
          rw [Polynomial.eval_mul, Polynomial.eval_C]
          have hzero : (Qk j).eval (μ k) = 0 := by
            dsimp [Qk]
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
            apply mul_eq_zero_of_right
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
              (by simp)
          rw [hzero, mul_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
    rcases hprod_dvd with ⟨T, hT⟩
    refine ⟨Polynomial.C q0⁻¹ * T, ?_⟩
    rw [hT, hQ0_fac]
    have : Polynomial.C q0 * Polynomial.C q0⁻¹ = (1 : Polynomial ℝ) := by
      rw [← map_mul, mul_inv_cancel₀ hq0, map_one]
    calc
      (∏ k : Fin s, (Polynomial.X - Polynomial.C (μ k))) * T
          = 1 * ((∏ k : Fin s, (Polynomial.X - Polynomial.C (μ k))) * T) := (one_mul _).symm
      _ = Polynomial.C q0 * Polynomial.C q0⁻¹ * ((∏ k : Fin s, (Polynomial.X - Polynomial.C (μ k))) * T) := by rw [this]
      _ = Polynomial.C q0 * (∏ k : Fin s, (Polynomial.X - Polynomial.C (μ k))) * (Polynomial.C q0⁻¹ * T) := by ring
  rcases hN_dvd with ⟨R, hR⟩
  have hP0_eq : P0 = Q0 * R + ∑ k : Fin s, Polynomial.C (c k) * Qk k := by
    have : P0 - ∑ k : Fin s, Polynomial.C (c k) * Qk k = Q0 * R := hR
    rw [← this]; ring
  have hfrac : ∀ w : ℂ, Q0.eval₂ Complex.ofRealHom w ≠ 0 →
      P0.eval₂ Complex.ofRealHom w / Q0.eval₂ Complex.ofRealHom w =
        R.eval₂ Complex.ofRealHom w + ∑ k : Fin s, (c k : ℂ) / (w - (μ k : ℂ)) := by
    intro w hw
    rw [hP0_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul, add_div, mul_div_cancel_left₀ _ hw]
    congr 1
    rw [show (∑ k : Fin s, Polynomial.C (c k) * Qk k).eval₂ Complex.ofRealHom w =
        ∑ k : Fin s, (Polynomial.C (c k) * Qk k).eval₂ Complex.ofRealHom w from
      map_sum (Polynomial.eval₂RingHom Complex.ofRealHom w) _ _, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have hmul := congrArg (Polynomial.eval₂ Complex.ofRealHom w) (hQ0_mul k)
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at hmul
    rw [hmul] at hw ⊢
    have h1 : w - (μ k : ℂ) ≠ 0 := left_ne_zero_of_mul hw
    have h2 : (Qk k).eval₂ Complex.ofRealHom w ≠ 0 := right_ne_zero_of_mul hw
    field_simp [h1, h2]
    change (c k : ℂ) * (w - (μ k : ℂ)) = (w - (μ k : ℂ)) * (c k : ℂ)
    ring
  have hdeg_le : R.natDegree ≤ 1 ∧ R.coeff 1 ≤ 0 := by
    have hcoeff_nonpos : ∀ (θ : ℝ), 0 < θ → θ < Real.pi →
        1 ≤ R.natDegree →
        R.leadingCoeff * Real.sin ((R.natDegree : ℝ) * θ) ≤ 0 := by
      intro θ hθ0 hθpi hdeg
      let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hu_im : 0 < u.im := by
        rw [Complex.exp_ofReal_mul_I_im]
        exact Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      obtain ⟨RG, hRGpos, hRG⟩ := r2678_eventually_eval₂_ne_zero_large G hG
      obtain ⟨RQ, hRQpos, hRQ⟩ := r2678_eventually_eval₂_ne_zero_large Q0 hQ0ne
      let Bμ : ℝ := ∑ k : Fin s, |μ k|
      let M0 : ℝ := max (max RG RQ) (Bμ + 1)
      have hLHS : Tendsto (fun M : ℝ =>
          (R.eval₂ Complex.ofRealHom ((M : ℂ) * u) / (M : ℂ) ^ R.natDegree).im)
          atTop (nhds (((R.leadingCoeff : ℂ) * u ^ R.natDegree).im)) :=
        (Complex.continuous_im.tendsto _).comp (r2678_poly_eval₂_div_pow_tendsto R u)
      have hLHS_val : ((R.leadingCoeff : ℂ) * u ^ R.natDegree).im =
          R.leadingCoeff * Real.sin ((R.natDegree : ℝ) * θ) := by
        dsimp [u]
        rw [← Complex.exp_nat_mul]
        have : (R.natDegree : ℂ) * ((θ : ℂ) * Complex.I) =
            (((R.natDegree : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, r2678_im_of_real_mul_exp]
      rw [hLHS_val] at hLHS
      have hRHS_zero : Tendsto (fun M : ℝ =>
          ∑ k : Fin s, c k / (M - |μ k|)) atTop (nhds 0) := by
        have ht : ∀ k ∈ (Finset.univ : Finset (Fin s)),
            Tendsto (fun M : ℝ => c k / (M - |μ k|)) atTop (nhds 0) := by
          intro k _
          have hsub : Tendsto (fun M : ℝ => M - |μ k|) atTop atTop :=
            tendsto_atTop_add_const_right atTop (-|μ k|) tendsto_id
          have hinv : Tendsto (fun M : ℝ => (M - |μ k|)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp hsub
          simpa [div_eq_mul_inv] using hinv.const_mul (c k)
        have htot : Tendsto (fun M : ℝ => ∑ k ∈ (Finset.univ : Finset (Fin s)),
            c k / (M - |μ k|)) atTop (nhds (∑ _k ∈ (Finset.univ : Finset (Fin s)), (0 : ℝ))) := by
          refine Finset.induction_on (Finset.univ : Finset (Fin s)) ?_ (fun a t ha ih => ?_) ht
          · intro _; simp
          · intro hh
            simp_rw [Finset.sum_insert ha]
            exact (hh a (by simp)).add (ih fun k hk => hh k (by simp [hk]))
        simpa using htot
      have hineq : ∀ᶠ M : ℝ in atTop,
          (R.eval₂ Complex.ofRealHom ((M : ℂ) * u) / (M : ℂ) ^ R.natDegree).im ≤
            ∑ k : Fin s, c k / (M - |μ k|) := by
        filter_upwards [eventually_gt_atTop M0] with M hM
        have hMpos : 0 < M := lt_of_le_of_lt (by positivity) (lt_of_le_of_lt (le_max_right _ _) hM)
        have hMge1 : 1 ≤ M := by
          have : Bμ + 1 < M := lt_of_le_of_lt (le_max_right _ _) hM
          have : 0 ≤ Bμ := Finset.sum_nonneg fun k _ => abs_nonneg _
          linarith
        have hnorm : ‖(M : ℂ) * u‖ = M := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hMpos.le, hu_norm, mul_one]
        have hGne : G.eval₂ Complex.ofRealHom ((M : ℂ) * u) ≠ 0 := by
          apply hRG
          rw [hnorm]
          exact lt_of_le_of_lt ((le_max_left RG RQ).trans (le_max_left _ _)) hM
        have hQne : Q0.eval₂ Complex.ofRealHom ((M : ℂ) * u) ≠ 0 := by
          apply hRQ
          rw [hnorm]
          exact lt_of_le_of_lt ((le_max_right RG RQ).trans (le_max_left _ _)) hM
        have hw_im : 0 < ((M : ℂ) * u).im := by
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_pos hMpos hu_im
        have hp := hpick _ hw_im
        rw [hratio _ hGne, hfrac _ hQne, Complex.add_im] at hp
        have hRim : (R.eval₂ Complex.ofRealHom ((M : ℂ) * u)).im ≤
            -(∑ k : Fin s, (c k : ℂ) / ((M : ℂ) * u - (μ k : ℂ))).im := by linarith
        have hRim_div : (R.eval₂ Complex.ofRealHom ((M : ℂ) * u) / (M : ℂ) ^ R.natDegree).im =
            (R.eval₂ Complex.ofRealHom ((M : ℂ) * u)).im / M ^ R.natDegree := by
          rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
        rw [hRim_div]
        have hpow_ge : 1 ≤ M ^ R.natDegree := one_le_pow₀ hMge1
        have hpow_pos : 0 < M ^ R.natDegree := by positivity
        have hsum_bd : -(∑ k : Fin s, (c k : ℂ) / ((M : ℂ) * u - (μ k : ℂ))).im ≤
            ∑ k : Fin s, c k / (M - |μ k|) := by
          rw [Complex.im_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun k _ => ?_
          have hsub_pos : 0 < M - |μ k| := by
            have hkB : |μ k| ≤ Bμ := Finset.single_le_sum (fun j _ => abs_nonneg (μ j)) (Finset.mem_univ k)
            have : Bμ + 1 < M := lt_of_le_of_lt (le_max_right _ _) hM
            linarith
          have hdenom_ge : M - |μ k| ≤ ‖(M : ℂ) * u - (μ k : ℂ)‖ := by
            have htri := norm_sub_norm_le ((M : ℂ) * u) (μ k : ℂ)
            rw [hnorm, Complex.norm_real, Real.norm_eq_abs] at htri
            exact htri
          have hterm_eq : -((c k : ℂ) / ((M : ℂ) * u - (μ k : ℂ))).im =
              c k * (M * u.im) / ‖(M : ℂ) * u - (μ k : ℂ)‖ ^ 2 := by
            rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.inv_im, Complex.normSq_eq_norm_sq]
            have : ((M : ℂ) * u - (μ k : ℂ)).im = M * u.im := by
              simp [Complex.mul_im]
            rw [this]
            ring
          rw [hterm_eq]
          have h1 : M * u.im ≤ M := by
            have hle1 : u.im ≤ 1 := by
              rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_le_one θ
            nlinarith
          have h2 : M ≤ ‖(M : ℂ) * u - (μ k : ℂ)‖ ∨ 0 < M := Or.inr hMpos
          have hns_pos : 0 < ‖(M : ℂ) * u - (μ k : ℂ)‖ := lt_of_lt_of_le hsub_pos hdenom_ge
          have hle_ns : M * u.im ≤ ‖(M : ℂ) * u - (μ k : ℂ)‖ * 1 := by
            have hle_sin : u.im ≤ 1 := by
              rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_le_one θ
            nlinarith [Complex.abs_im_le_norm ((M : ℂ) * u - (μ k : ℂ)),
              show ((M : ℂ) * u - (μ k : ℂ)).im = M * u.im by simp [Complex.mul_im],
              le_abs_self ((M : ℂ) * u - (μ k : ℂ)).im]
          rw [mul_one] at hle_ns
          have hfrac_le : (M * u.im) / ‖(M : ℂ) * u - (μ k : ℂ)‖ ^ 2 ≤ 1 / (M - |μ k|) := by
            rw [div_le_div_iff₀ (pow_pos hns_pos 2) hsub_pos]
            nlinarith
          have := mul_le_mul_of_nonneg_left hfrac_le (hc_pos k).le
          simpa [div_eq_mul_inv, mul_assoc] using this
        have hstep1 : (R.eval₂ Complex.ofRealHom ((M : ℂ) * u)).im / M ^ R.natDegree ≤
            (∑ k : Fin s, c k / (M - |μ k|)) / M ^ R.natDegree :=
          div_le_div_of_nonneg_right (hRim.trans hsum_bd) hpow_pos.le
        have hsum_nn : 0 ≤ ∑ k : Fin s, c k / (M - |μ k|) := by
          refine Finset.sum_nonneg fun k _ => div_nonneg (hc_pos k).le ?_
          have hkB : |μ k| ≤ Bμ := Finset.single_le_sum (fun j _ => abs_nonneg (μ j)) (Finset.mem_univ k)
          have : Bμ + 1 < M := lt_of_le_of_lt (le_max_right _ _) hM
          linarith
        exact hstep1.trans (div_le_self hsum_nn hpow_ge)
      exact le_of_tendsto_of_tendsto hLHS hRHS_zero hineq
    by_cases hR0 : R = 0
    · simp [hR0]
    by_cases hdeg2 : 2 ≤ R.natDegree
    · exfalso
      have hlc : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
      obtain ⟨θ, hθ0, hθpi, hpos⟩ := r2678_sin_pos_sign hdeg2 hlc
      have hle := hcoeff_nonpos θ hθ0 hθpi (by omega)
      linarith
    · have hle1 : R.natDegree ≤ 1 := by omega
      refine ⟨hle1, ?_⟩
      by_cases h1 : R.natDegree = 1
      · have hle := hcoeff_nonpos (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) (by omega)
        rw [h1] at hle
        simp [Polynomial.leadingCoeff, h1] at hle
        exact hle
      · have h0 : R.natDegree = 0 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < 1)]
  refine ⟨R.coeff 0, R.coeff 1, s, c, μ, hdeg_le.2, hc_pos, hμ_lt, ?_⟩
  intro y hy
  have hQne : Q.eval y ≠ 0 := by
    intro hz
    have hc : (y : ℂ) ∈ (Q.map Complex.ofRealHom).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hQ), Polynomial.IsRoot, Polynomial.eval_map]
      rw [show (y : ℂ) = Complex.ofRealHom y from rfl, Polynomial.eval₂_at_apply, hz, map_zero]
    have := (hroots (y : ℂ) hc).2
    simp at this
    linarith
  have hGne : G.eval y ≠ 0 := fun hz => hQne (by rw [hQ0, Polynomial.eval_mul, hz, zero_mul])
  have hQ0ne_y : Q0.eval y ≠ 0 := fun hz => hQne (by rw [hQ0, Polynomial.eval_mul, hz, mul_zero])
  have hratio_y : P.eval y / Q.eval y = P0.eval y / Q0.eval y := by
    rw [hP0, hQ0, Polynomial.eval_mul, Polynomial.eval_mul]
    exact mul_div_mul_left _ _ hGne
  rw [hratio_y, hP0_eq, Polynomial.eval_add, add_div, Polynomial.eval_mul,
    mul_div_cancel_left₀ _ hQ0ne_y]
  have hR_eval : R.eval y = R.coeff 0 + R.coeff 1 * y := by
    have hdeg := hdeg_le.1
    rw [Polynomial.eval_eq_sum_range]
    have hsub : R.natDegree + 1 ≤ 2 := by omega
    rw [Finset.sum_subset (Finset.range_mono hsub)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      ring
    · intro k _ hk
      have : R.natDegree < k := by
        rw [Finset.mem_range] at hk; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt this]
  rw [hR_eval]
  congr 1
  rw [show (∑ j : Fin s, Polynomial.C (c j) * Qk j).eval y =
      ∑ j : Fin s, (Polynomial.C (c j) * Qk j).eval y by
        simpa only [Polynomial.coe_evalRingHom] using
          map_sum (Polynomial.evalRingHom y) (fun j : Fin s => Polynomial.C (c j) * Qk j) Finset.univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hmul := congrArg (Polynomial.eval y) (hQ0_mul k)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hmul
  rw [hmul] at hQ0ne_y ⊢
  have h1 : y - μ k ≠ 0 := left_ne_zero_of_mul hQ0ne_y
  have h2 : (Qk k).eval y ≠ 0 := right_ne_zero_of_mul hQ0ne_y
  field_simp [h1, h2]

lemma r2678_pick_partial_fraction (P Q : Polynomial ℝ) (hQ : Q ≠ 0) (b : ℝ)
    (hroots : ∀ r ∈ (Q.map Complex.ofRealHom).roots, r.im = 0 ∧ r.re < b)
    (hpick : ∀ w : ℂ, 0 < w.im →
      (P.eval₂ Complex.ofRealHom w / Q.eval₂ Complex.ofRealHom w).im ≤ 0) :
    ∃ (c0 c1 : ℝ) (s : ℕ) (c μ : Fin s → ℝ),
      c1 ≤ 0 ∧ (∀ k, 0 < c k) ∧ (∀ k, μ k < b) ∧
      ∀ y : ℝ, b ≤ y → P.eval y / Q.eval y = c0 + c1 * y + ∑ k, c k / (y - μ k) := by
  let G := EuclideanDomain.gcd P Q
  have hG : G ≠ 0 := fun h0 => hQ (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨P0, hP0⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨Q0, hQ0⟩ := EuclideanDomain.gcd_dvd_right P Q
  have hQ0ne : Q0 ≠ 0 := fun h0 => hQ (by rw [hQ0, h0, mul_zero])
  have hcop : IsCoprime P0 Q0 := by
    let a := EuclideanDomain.gcdA P Q
    let bb := EuclideanDomain.gcdB P Q
    have hbez : G = P * a + Q * bb := EuclideanDomain.gcd_eq_gcd_ab P Q
    refine ⟨a, bb, ?_⟩
    have hmul : G * (a * P0 + bb * Q0) = G * 1 := by
      have h1 : G * (a * P0 + bb * Q0) = (G * P0) * a + (G * Q0) * bb := by ring
      rw [mul_one, h1, ← hP0, ← hQ0, ← hbez]
    exact mul_left_cancel₀ hG hmul
  exact r2678_pick_partial_fraction_aux P Q G P0 Q0 b hG hQ hP0 hQ0 hQ0ne hcop hroots hpick

-- === MODULE: M01_Barrier.lean ===
lemma r2678_im_sum_nonpos (z : ℂ) (s : Multiset ℂ)
    (hle : ∀ r ∈ s, r.im ≤ z.im) (hne : ∀ r ∈ s, r ≠ z) :
    ((s.map fun r => 1 / (z - r)).sum).im ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    have h1 : 0 ≤ (z - r).im := sub_nonneg.mpr (hle r (by simp))
    have h2 : z - r ≠ 0 := sub_ne_zero.mpr (hne r (by simp)).symm
    have hterm : (1 / (z - r)).im ≤ 0 := by
      rw [one_div, Complex.inv_im]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1) (Complex.normSq_nonneg _)
    exact add_nonpos hterm (ih (fun x hx => hle x (by simp [hx])) (fun x hx => hne x (by simp [hx])))

lemma r2678_realStable_sub_pderiv {m : ℕ} (p : Audit.A2678.Multi m) (i : Fin m)
    (hp : Audit.A2678.realStable p) :
    Audit.A2678.realStable (p - MvPolynomial.pderiv i p) := by
  intro z hz
  let q := Audit.A2678.linearSlice14 i z p
  have hval (a : Audit.A2678.Multi m) : (Audit.A2678.linearSlice14 i z a).eval (z i) =
      MvPolynomial.eval₂ Complex.ofRealHom z a := by
    simp [Audit.A2678.sliceEval14]
  have nz : q.eval (z i) ≠ 0 := by unfold q; rw [hval]; exact hp _ hz
  have hr : ∀ r ∈ q.roots, r.im < (z i).im := by
    intro r hr
    have qr : q.eval r = 0 := (Polynomial.mem_roots (by intro e; simp [e] at nz)).mp hr
    rw [show q = Audit.A2678.linearSlice14 i z p from rfl, Audit.A2678.sliceEval14] at qr
    by_contra! bad
    apply hp _ _ qr
    intro j
    by_cases hj : j = i
    · subst j; simpa using (hz i).trans_le bad
    · simpa [hj] using hz j
  have e := (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero nz
  intro bad
  have eq : q.eval (z i) = q.derivative.eval (z i) := by
    unfold q
    rw [Audit.A2678.sliceDeriv14, hval, hval]
    change MvPolynomial.eval₂Hom Complex.ofRealHom z (p - MvPolynomial.pderiv i p) = 0 at bad
    rw [map_sub] at bad
    exact sub_eq_zero.mp bad
  rw [← eq, div_self nz] at e
  rcases Audit.A2678.sumNegative14 (z i) q.roots hr with l | l <;> rw [← e] at l <;> simp at l

lemma r2678_isAbove_add_nonneg {m : ℕ} {p : Audit.A2678.Multi m} {z t : Audit.A2678.RV m}
    (hz : Audit.A2678.isAbove p z) (ht : ∀ k, 0 ≤ t k) :
    Audit.A2678.isAbove p (z + t) := by
  intro s hs
  rw [add_assoc]
  exact hz (t + s) (fun k => add_nonneg (ht k) (hs k))

lemma r2678_isAbove_update_ge {m : ℕ} {p : Audit.A2678.Multi m} {z : Audit.A2678.RV m}
    {j : Fin m} {y : ℝ} (hz : Audit.A2678.isAbove p z) (hy : z j ≤ y) :
    0 < Audit.A2678.valR p (Function.update z j y) := by
  have heq : Function.update z j y = z + Pi.single j (y - z j) := by
    funext k
    by_cases hk : k = j
    · subst k; simp
    · simp [hk]
  rw [heq]
  exact hz (Pi.single j (y - z j)) fun k => by
    by_cases hk : k = j
    · subst k; simp [sub_nonneg.mpr hy]
    · simp [hk]

lemma r2678_im_barrier_nonpos {m : ℕ} (p : Audit.A2678.Multi m) (z : Audit.A2678.RV m)
    (i j : Fin m) (hij : i ≠ j)
    (hp : Audit.A2678.realStable p) (hz : Audit.A2678.isAbove p z)
    (w : ℂ) (hw : 0 < w.im) :
    let zW : Audit.A2678.Vec m := Function.update (fun k => (z k : ℂ)) j w
    (MvPolynomial.eval₂ Complex.ofRealHom zW (MvPolynomial.pderiv i p) /
      MvPolynomial.eval₂ Complex.ofRealHom zW p).im ≤ 0 := by
  intro zW
  have hpz_ne : Audit.A2678.valR p z ≠ 0 := by
    have := hz 0 (fun _ => le_rfl)
    simp at this
    exact this.ne'
  have hQne : MvPolynomial.eval₂ Complex.ofRealHom zW p ≠ 0 := by
    have h1 := Audit.A2678.sliceUpper35 j p z hp hpz_ne w hw
    rw [Audit.A2678.sliceEval14] at h1
    exact h1
  let q := Audit.A2678.linearSlice14 i zW p
  have hupdate_self : Function.update zW i (z i : ℂ) = zW := by
    funext k
    by_cases hk : k = i
    · subst k; simp [zW, hij]
    · simp [hk]
  have hq_at (P : Audit.A2678.Multi m) :
      (Audit.A2678.linearSlice14 i zW P).eval (z i : ℂ) =
        MvPolynomial.eval₂ Complex.ofRealHom zW P := by
    rw [Audit.A2678.sliceEval14, hupdate_self]
  have hq_ne : q.eval (z i : ℂ) ≠ 0 := by
    change (Audit.A2678.linearSlice14 i zW p).eval (z i : ℂ) ≠ 0
    rw [hq_at p]; exact hQne
  have hq_roots_im : ∀ r ∈ q.roots, r.im ≤ 0 := by
    intro r hr
    by_contra! hrim
    have hqr : q.eval r = 0 := (Polynomial.mem_roots (by intro e; simp [e] at hq_ne)).mp hr
    let v : ℝ → Audit.A2678.Vec m := fun t k =>
      if k = j then w else (z k : ℂ) + (t : ℂ) * Complex.I
    let F : ℂ → ℝ → ℂ := fun x t => (Audit.A2678.linearSlice14 i (v t) p).eval x
    have hcont (x : ℂ) : Continuous (F x) := by
      unfold F
      simp_rw [Audit.A2678.sliceEval14]
      apply Audit.A2678.continuousEval35
      intro k
      by_cases hk1 : k = i
      · subst k; simp; exact continuous_const
      · by_cases hk2 : k = j
        · subst k; simp [v, hk1]; exact continuous_const
        · simp [v, hk1, hk2]; fun_prop
    obtain ⟨n, hn⟩ := Audit.A2678.sliceDegree35 i p
    let B : ℝ := 1 + ‖(z i : ℂ) - r‖ / r.im
    have hB1 : 1 ≤ B := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hrim.le)
    have hbd (t : ℝ) (ht : 0 < t) : ‖F (z i : ℂ) t‖ ≤ ‖F r t‖ * B ^ n := by
      have hno (x : ℂ) (hx : 0 < x.im) : F x t ≠ 0 := by
        unfold F
        rw [Audit.A2678.sliceEval14]
        apply hp
        intro k
        by_cases hk1 : k = i
        · subst k; simpa using hx
        · by_cases hk2 : k = j
          · subst k; simpa [v, hk1] using hw
          · simp [v, hk1, hk2, ht]
      exact (Audit.A2678.upperBound35 _ (z i : ℂ) r hrim hno).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (hn (v t))) (norm_nonneg _))
    have hzero : ‖F (z i : ℂ) 0‖ ≤ ‖F r 0‖ * B ^ n := by
      have hcl := isClosed_le (hcont (z i : ℂ)).norm
        ((hcont r).norm.mul (continuous_const (y := B ^ n)))
      exact (closure_minimal (s := Set.Ioi 0) (fun t ht => hbd t ht) hcl)
        (show (0 : ℝ) ∈ closure (Set.Ioi 0) by simp [closure_Ioi])
    have hv0 : v 0 = zW := by
      funext k
      by_cases hk : k = j <;> simp [v, zW, hk]
    have hF0_r : F r 0 = 0 := by
      unfold F; rw [hv0]; exact hqr
    have hF0_zi : F (z i : ℂ) 0 = q.eval (z i : ℂ) := by
      unfold F; rw [hv0]
    rw [hF0_r, hF0_zi, norm_zero, zero_mul] at hzero
    exact hq_ne (norm_le_zero_iff.mp hzero)
  have hq_roots_ne : ∀ r ∈ q.roots, r ≠ (z i : ℂ) := by
    intro r hr heq
    subst r
    exact hq_ne ((Polynomial.mem_roots (by intro e; simp [e] at hq_ne)).mp hr)
  have hlog : MvPolynomial.eval₂ Complex.ofRealHom zW (MvPolynomial.pderiv i p) /
      MvPolynomial.eval₂ Complex.ofRealHom zW p =
      (q.roots.map fun r => 1 / ((z i : ℂ) - r)).sum := by
    rw [← hq_at p, ← hq_at (MvPolynomial.pderiv i p), ← Audit.A2678.sliceDeriv14]
    exact (IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hq_ne
  rw [hlog]
  exact r2678_im_sum_nonpos (z i : ℂ) q.roots (fun r hr => by simpa using hq_roots_im r hr) hq_roots_ne

lemma r2678_sliceR_eval {m : ℕ} (j : Fin m) (z : Audit.A2678.RV m) (P : Audit.A2678.Multi m) :
    ∃ Q : Polynomial ℝ,
      (∀ t : ℝ, Q.eval t = Audit.A2678.valR P (Function.update z j t)) ∧
      (∀ w : ℂ, Q.eval₂ Complex.ofRealHom w =
        MvPolynomial.eval₂ Complex.ofRealHom (Function.update (fun k => (z k : ℂ)) j w) P) := by
  let φ : Audit.A2678.Multi m →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun k => if k = j then Polynomial.X else Polynomial.C (z k))
  refine ⟨φ P, ?_, ?_⟩
  · intro t
    induction P using MvPolynomial.induction_on with
    | C a => simp [φ, Audit.A2678.valR]
    | add p q hp hq => simp [map_add, hp, hq, Audit.A2678.valR]
    | mul_X p k hp =>
      rw [map_mul, Polynomial.eval_mul, hp]
      by_cases hk : k = j <;> simp [φ, hk, Audit.A2678.valR]
  · intro w
    induction P using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, Polynomial.eval₂_mul, hp]
      by_cases hk : k = j <;> simp [φ, hk]

lemma r2678_barrier_pick_repr {m : ℕ} (p : Audit.A2678.Multi m) (z : Audit.A2678.RV m)
    (i j : Fin m) (hp : Audit.A2678.realStable p) (hz : Audit.A2678.isAbove p z) :
    ∃ (c0 c1 : ℝ) (s : ℕ) (c μ : Fin s → ℝ),
      c1 ≤ 0 ∧ (∀ k, 0 < c k) ∧ (∀ k, μ k < z j) ∧
      ∀ y : ℝ, z j ≤ y →
        Audit.A2678.barrier p i (Function.update z j y) =
          c0 + c1 * y + ∑ k, c k / (y - μ k) := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨r, l, a, ha, hprod, _, _, hsum⟩ := Audit.A2678.prove_claim_35 m p z i hp hz
    have hl_lt : ∀ k : Fin r, l k < z i := by
      intro k
      by_contra! hge
      have hpos := r2678_isAbove_update_ge hz hge
      have hpr := hprod (l k)
      dsimp only at hpr
      rw [hpr, Finset.prod_eq_zero (Finset.mem_univ k) (by simp), mul_zero] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨0, 0, r, fun _ => 1, l, le_rfl, fun _ => one_pos, hl_lt, ?_⟩
    intro y hy
    have hz' : Audit.A2678.isAbove p (Function.update z i y) := by
      have heq : Function.update z i y = z + Pi.single i (y - z i) := by
        funext k; by_cases hk : k = i <;> simp [hk]
      rw [heq]
      exact r2678_isAbove_add_nonneg hz fun k => by
        by_cases hk : k = i
        · subst k; simp [sub_nonneg.mpr hy]
        · simp [hk]
    obtain ⟨r', l', a', ha', hprod', hne', hb', hs'⟩ :=
      Audit.A2678.prove_claim_35 m p (Function.update z i y) i hp hz'
    have hlog_eq : Audit.A2678.barrier p i (Function.update z i y) =
        ∑ k : Fin r, 1 / (y - l k) := by
      have hfun : (fun t : ℝ => Audit.A2678.valR p (Function.update (Function.update z i y) i t)) =
          (fun t : ℝ => a * ∏ k : Fin r, (t - l k)) := by
        funext t
        rw [Function.update_idem]
        exact hprod t
      have hd1 : HasDerivAt (fun t : ℝ => a * ∏ k : Fin r, (t - l k))
          (a * ∑ k : Fin r, ∏ j ∈ Finset.univ.erase k, (y - l j)) y := by
        have hstep (k : Fin r) : HasDerivAt (fun t : ℝ => t - l k) 1 y :=
          (hasDerivAt_id' y).sub_const (l k)
        simpa using (HasDerivAt.fun_finsetProd (u := Finset.univ) fun k _ => hstep k).const_mul a
      have hsum_eq : deriv (fun t : ℝ => Audit.A2678.valR p (Function.update (Function.update z i y) i t)) y =
          a * ∑ k : Fin r, ∏ j ∈ Finset.univ.erase k, (y - l j) := by
        rw [hfun]; exact hd1.deriv
      have hval_eq : Audit.A2678.valR p (Function.update (Function.update z i y) i y) =
          a * ∏ k : Fin r, (y - l k) := by
        rw [Function.update_idem]
        exact hprod y
      rw [hb', Function.update_self]
      dsimp only
      rw [hsum_eq, hval_eq, mul_div_mul_left _ _ ha, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne_k : y - l k ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (hl_lt k) hy))
      have hprod_ne : (∏ j ∈ Finset.univ.erase k, (y - l j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ =>
          sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (hl_lt j) hy))
      rw [← Finset.mul_prod_erase Finset.univ (fun j => y - l j) (Finset.mem_univ k)]
      field_simp [hne_k, hprod_ne]
    simpa using hlog_eq
  · obtain ⟨P, hP_real, hP_c⟩ := r2678_sliceR_eval j z (MvPolynomial.pderiv i p)
    obtain ⟨Q, hQ_real, hQ_c⟩ := r2678_sliceR_eval j z p
    have hQne : Q ≠ 0 := by
      intro h0
      have hp0 := hz 0 (fun _ => le_rfl)
      simp at hp0
      have := hQ_real (z j)
      simp [h0] at this
      linarith
    have hQroots : ∀ r ∈ (Q.map Complex.ofRealHom).roots, r.im = 0 ∧ r.re < z j := by
      intro r hr
      have hqr : Q.eval₂ Complex.ofRealHom r = 0 := by
        have := (Polynomial.mem_roots (Polynomial.map_ne_zero hQne)).mp hr
        rwa [Polynomial.IsRoot, Polynomial.eval_map] at this
      rw [hQ_c r] at hqr
      have hpz_ne : Audit.A2678.valR p z ≠ 0 := by
        have := hz 0 (fun _ => le_rfl); simp at this; exact this.ne'
      have him : r.im = 0 := by
        apply le_antisymm
        · by_contra! hpos
          have := Audit.A2678.sliceUpper35 j p z hp hpz_ne r hpos
          rw [Audit.A2678.sliceEval14] at this
          exact this hqr
        · by_contra! hneg
          have hconj : Q.eval₂ Complex.ofRealHom (starRingEnd ℂ r) = 0 := by
            rw [← hQ_c r] at hqr
            have := congrArg (starRingEnd ℂ) hqr
            rw [map_zero] at this
            rw [Polynomial.eval₂_eq_sum_range]
            have hsr : ∀ (x : ℂ), (∑ k ∈ Finset.range (Q.natDegree + 1),
                Complex.ofRealHom (Q.coeff k) * (starRingEnd ℂ x) ^ k) =
                starRingEnd ℂ (Q.eval₂ Complex.ofRealHom x) := by
              intro x
              rw [Polynomial.eval₂_eq_sum_range, map_sum]
              refine Finset.sum_congr rfl fun k _ => by simp
            rw [hsr r, this]
          rw [hQ_c] at hconj
          have hpos : 0 < (starRingEnd ℂ r).im := by simpa using hneg
          have := Audit.A2678.sliceUpper35 j p z hp hpz_ne (starRingEnd ℂ r) hpos
          rw [Audit.A2678.sliceEval14] at this
          exact this hconj
      refine ⟨him, ?_⟩
      by_contra! hge
      have hpos := r2678_isAbove_update_ge hz hge
      have hr_eq : r = (r.re : ℂ) := Complex.ext rfl (by simpa using him)
      rw [hr_eq, ← hQ_c] at hqr
      rw [show (r.re : ℂ) = Complex.ofRealHom r.re from rfl, Polynomial.eval₂_at_apply] at hqr
      have hzero : Q.eval r.re = 0 := Complex.ofReal_eq_zero.mp hqr
      rw [hQ_real r.re] at hzero
      linarith
    have hpick : ∀ w : ℂ, 0 < w.im →
        (P.eval₂ Complex.ofRealHom w / Q.eval₂ Complex.ofRealHom w).im ≤ 0 := by
      intro w hw
      rw [hP_c, hQ_c]
      exact r2678_im_barrier_nonpos p z i j hij hp hz w hw
    obtain ⟨c0, c1, s, c, μ, hc1, hc, hμ, hrepr⟩ :=
      r2678_pick_partial_fraction P Q hQne (z j) hQroots hpick
    refine ⟨c0, c1, s, c, μ, hc1, hc, hμ, fun y hy => ?_⟩
    rw [Audit.A2678.barrier, ← hP_real y, ← hQ_real y]
    exact hrepr y hy

lemma r2678_barrier_props {m : ℕ} (p : Audit.A2678.Multi m) (z : Audit.A2678.RV m)
    (hp : Audit.A2678.realStable p) (hz : Audit.A2678.isAbove p z)
    (i j : Fin m) (δ : ℝ) (hδ : 0 ≤ δ) :
    Audit.A2678.barrier p i (z + Pi.single j δ) ≤ Audit.A2678.barrier p i z ∧
    Audit.A2678.barrier p i (z + Pi.single j δ) ≤ Audit.A2678.barrier p i z +
      δ * deriv (fun s : ℝ => Audit.A2678.barrier p i (z + Pi.single j s)) δ ∧
    deriv (fun s : ℝ => Audit.A2678.barrier p i (z + Pi.single j s)) δ ≤ 0 := by
  obtain ⟨c0, c1, s, c, μ, hc1, hc, hμ, hrepr⟩ := r2678_barrier_pick_repr p z i j hp hz
  let g : ℝ → ℝ := fun y => c0 + c1 * y + ∑ k : Fin s, c k / (y - μ k)
  let f : ℝ → ℝ := fun t => Audit.A2678.barrier p i (z + Pi.single j t)
  have hupd (t : ℝ) : z + Pi.single j t = Function.update z j (z j + t) := by
    funext k; by_cases hk : k = j <;> simp [hk]
  have hf_eq : ∀ t : ℝ, 0 ≤ t → f t = g (z j + t) := by
    intro t ht
    dsimp [f, g]
    rw [hupd t, hrepr (z j + t) (by linarith)]
  have hdg (y : ℝ) (hy : z j ≤ y) :
      HasDerivAt g (c1 - ∑ k : Fin s, c k / (y - μ k) ^ 2) y := by
    have h1 : HasDerivAt (fun y : ℝ => c0 + c1 * y) c1 y := by
      simpa using ((hasDerivAt_id' y).const_mul c1).const_add c0
    have h2 : HasDerivAt (fun y : ℝ => ∑ k : Fin s, c k / (y - μ k))
        (-(∑ k : Fin s, c k / (y - μ k) ^ 2)) y := by
      rw [← Finset.sum_neg_distrib]
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hne : y - μ k ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (hμ k) hy))
      have hd := ((hasDerivAt_id' y).sub_const (μ k)).inv hne
      simpa [div_eq_mul_inv, neg_div] using hd.const_mul (c k)
    have hadd : HasDerivAt (fun y : ℝ => (c0 + c1 * y) + ∑ k : Fin s, c k / (y - μ k))
        (c1 + -(∑ k : Fin s, c k / (y - μ k) ^ 2)) y := h1.add h2
    simpa [g, sub_eq_add_neg] using hadd
  have hdf : HasDerivAt f (c1 - ∑ k : Fin s, c k / (z j + δ - μ k) ^ 2) δ := by
    by_cases hδ0 : δ = 0
    · subst δ
      obtain ⟨P, hP_real, _⟩ := r2678_sliceR_eval j z (MvPolynomial.pderiv i p)
      obtain ⟨Q, hQ_real, _⟩ := r2678_sliceR_eval j z p
      have hQ0 : Q.eval (z j) ≠ 0 := by
        rw [hQ_real, Function.update_eq_self]
        have := hz 0 (fun _ => le_rfl); simp at this; exact this.ne'
      have hrat_diff : DifferentiableAt ℝ (fun t : ℝ => P.eval (z j + t) / Q.eval (z j + t)) 0 := by
        have h1 : DifferentiableAt ℝ (fun t : ℝ => P.eval (z j + t)) 0 :=
          (P.differentiableAt (x := z j + 0)).comp 0 (differentiableAt_const _ |>.add differentiableAt_id)
        have h2 : DifferentiableAt ℝ (fun t : ℝ => Q.eval (z j + t)) 0 :=
          (Q.differentiableAt (x := z j + 0)).comp 0 (differentiableAt_const _ |>.add differentiableAt_id)
        exact h1.div h2 (by simpa using hQ0)
      have hf_rat : f = fun t : ℝ => P.eval (z j + t) / Q.eval (z j + t) := by
        funext t
        dsimp [f]
        rw [hupd t, Audit.A2678.barrier, hP_real, hQ_real]
      have hd_f : HasDerivAt f (deriv f 0) 0 := by
        rw [hf_rat]; exact hrat_diff.hasDerivAt
      have hd_g : HasDerivAt (fun t : ℝ => g (z j + t))
          (c1 - ∑ k : Fin s, c k / (z j + 0 - μ k) ^ 2) 0 := by
        have hc := (hdg (z j + 0) (by simp)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (z j))
        simpa only [Function.comp_def, mul_one] using hc
      have heq_within : f =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (fun t : ℝ => g (z j + t)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hf_eq t (le_of_lt ht)
      have h1 := hd_f.hasDerivWithinAt (s := Set.Ioi 0)
      have h2 := (hd_g.hasDerivWithinAt (s := Set.Ioi 0)).congr_of_eventuallyEq heq_within
        (hf_eq 0 le_rfl)
      have huniq : deriv f 0 = c1 - ∑ k : Fin s, c k / (z j + 0 - μ k) ^ 2 :=
        (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h1 h2
      simpa [huniq] using hd_f
    · have hδp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
      have hd_g : HasDerivAt (fun t : ℝ => g (z j + t))
          (c1 - ∑ k : Fin s, c k / (z j + δ - μ k) ^ 2) δ := by
        have hc := (hdg (z j + δ) (by linarith)).comp δ ((hasDerivAt_id' δ).const_add (z j))
        simpa only [Function.comp_def, mul_one] using hc
      exact hd_g.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hδp] with t ht
        exact hf_eq t (le_of_lt ht))
  have hderiv_val : deriv f δ = c1 - ∑ k : Fin s, c k / (z j + δ - μ k) ^ 2 := hdf.deriv
  have hderiv_nonpos : deriv f δ ≤ 0 := by
    rw [hderiv_val]
    have hs_nn : 0 ≤ ∑ k : Fin s, c k / (z j + δ - μ k) ^ 2 :=
      Finset.sum_nonneg fun k _ => div_nonneg (hc k).le (sq_nonneg _)
    linarith
  have hmono : f δ ≤ f 0 := by
    rw [hf_eq δ hδ, hf_eq 0 le_rfl]
    dsimp [g]
    have hsum_le : ∑ k : Fin s, c k / (z j + δ - μ k) ≤ ∑ k : Fin s, c k / (z j + 0 - μ k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hpos : 0 < z j + 0 - μ k := by linarith [hμ k]
      exact div_le_div_of_nonneg_left (hc k).le hpos (by linarith)
    nlinarith
  have hconv : f δ ≤ f 0 + δ * deriv f δ := by
    rw [hf_eq δ hδ, hf_eq 0 le_rfl, hderiv_val]
    dsimp [g]
    have hdiff : (∑ k : Fin s, c k / (z j + δ - μ k)) - (∑ k : Fin s, c k / (z j + 0 - μ k)) ≤
        -(δ * ∑ k : Fin s, c k / (z j + δ - μ k) ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have ha : 0 < z j - μ k := sub_pos.mpr (hμ k)
      have hb : 0 < z j + δ - μ k := by linarith
      have hck : 0 < c k := hc k
      have h1 : c k / (z j + δ - μ k) - c k / (z j + 0 - μ k) =
          -(c k * δ) / ((z j + δ - μ k) * (z j - μ k)) := by
        rw [add_zero]
        field_simp [ha.ne', hb.ne']
        ring
      have h2 : -(δ * (c k / (z j + δ - μ k) ^ 2)) =
          -(c k * δ) / (z j + δ - μ k) ^ 2 := by ring
      rw [h1, h2]
      have hle_den : (z j + δ - μ k) * (z j - μ k) ≤ (z j + δ - μ k) ^ 2 := by
        nlinarith
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (mul_nonneg hck.le hδ) (mul_pos hb ha) hle_den
    linarith
  have hf0 : f 0 = Audit.A2678.barrier p i z := by
    dsimp [f]; simp
  exact ⟨hf0 ▸ hmono, hf0 ▸ hconv, hderiv_nonpos⟩

lemma r2678_barrier_mono_all {m : ℕ} (p : Audit.A2678.Multi m) (z t : Audit.A2678.RV m)
    (hp : Audit.A2678.realStable p) (hz : Audit.A2678.isAbove p z)
    (ht : ∀ k, 0 ≤ t k) (i : Fin m) :
    Audit.A2678.barrier p i (z + t) ≤ Audit.A2678.barrier p i z := by
  suffices h : ∀ (S : Finset (Fin m)),
      Audit.A2678.barrier p i (z + fun k => if k ∈ S then t k else 0) ≤
        Audit.A2678.barrier p i z by
    have := h Finset.univ
    simpa using this
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have : (fun _ : Fin m => (0 : ℝ)) = 0 := rfl
    simp [this]
  | @insert j S hj ih =>
    let zS : Audit.A2678.RV m := z + fun k => if k ∈ S then t k else 0
    have hzS : Audit.A2678.isAbove p zS :=
      r2678_isAbove_add_nonneg hz fun k => by split_ifs <;> [exact ht k; exact le_rfl]
    have heq : z + (fun k => if k ∈ insert j S then t k else 0) = zS + Pi.single j (t j) := by
      funext k
      by_cases hk : k = j
      · subst k; simp [zS, hj]
      · simp [zS, hk]
    rw [heq]
    exact (r2678_barrier_props p zS hp hzS i j (t j) (ht j)).1.trans ih

lemma r2678_claim_25 {m : ℕ} (p : Audit.A2678.Multi m) (z : Audit.A2678.RV m) (i : Fin m)
    (hp : Audit.A2678.realStable p) (hz : Audit.A2678.isAbove p z)
    (hb : Audit.A2678.barrier p i z < 1) :
    Audit.A2678.isAbove (p - MvPolynomial.pderiv i p) z := by
  intro t ht
  have hble : Audit.A2678.barrier p i (z + t) < 1 :=
    (r2678_barrier_mono_all p z t hp hz ht i).trans_lt hb
  have hpos : 0 < Audit.A2678.valR p (z + t) := hz t ht
  have hval : Audit.A2678.valR (p - MvPolynomial.pderiv i p) (z + t) =
      Audit.A2678.valR p (z + t) * (1 - Audit.A2678.barrier p i (z + t)) := by
    have hpne : MvPolynomial.eval (z + t) p ≠ 0 := hpos.ne'
    simp only [Audit.A2678.valR, Audit.A2678.barrier, map_sub]
    field_simp [hpne]
  rw [hval]
  exact mul_pos hpos (sub_pos.mpr hble)

lemma r2678_barrier_deriv_eq {m : ℕ} (p : Audit.A2678.Multi m) (z : Audit.A2678.RV m)
    (i j : Fin m) (δ : ℝ) (hpos : Audit.A2678.valR p (z + Pi.single j δ) ≠ 0) :
    let z' := z + Pi.single j δ
    deriv (fun s : ℝ => Audit.A2678.barrier p i (z + Pi.single j s)) δ =
      (Audit.A2678.valR (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) z' *
        Audit.A2678.valR p z' -
       Audit.A2678.valR (MvPolynomial.pderiv i p) z' *
        Audit.A2678.valR (MvPolynomial.pderiv j p) z') /
      (Audit.A2678.valR p z') ^ 2 := by
  intro z'
  have hd_eval (P : Audit.A2678.Multi m) :
      HasDerivAt (fun s : ℝ => Audit.A2678.valR P (z + Pi.single j s))
        (Audit.A2678.valR (MvPolynomial.pderiv j P) z') δ := by
    obtain ⟨Q, hQ_real, _⟩ := r2678_sliceR_eval j z P
    have hupd (s : ℝ) : z + Pi.single j s = Function.update z j (z j + s) := by
      funext k; by_cases hk : k = j <;> simp [hk]
    have hd_slice : HasDerivAt (fun t : ℝ => Audit.A2678.valR P (Function.update z j t))
        (Audit.A2678.valR (MvPolynomial.pderiv j P) z') (z j + δ) := by
      have h1 := Audit.A2678.sliceDeriv14 j (fun k => (z k : ℂ)) P
      have h2 := ((Audit.A2678.linearSlice14 j (fun k => (z k : ℂ)) P).hasDerivAt ((z j + δ : ℝ) : ℂ)).real_of_complex
      simp_rw [Audit.A2678.sliceReal35, Complex.ofReal_re, h1, Audit.A2678.sliceReal35,
        Complex.ofReal_re] at h2
      have hupd_eq : Function.update z j (z j + δ) = z' := (hupd δ).symm
      rwa [hupd_eq] at h2
    have hcomp := hd_slice.comp δ ((hasDerivAt_id' δ).const_add (z j))
    have hfun : (fun s : ℝ => Audit.A2678.valR P (z + Pi.single j s)) =
        (fun s : ℝ => Audit.A2678.valR P (Function.update z j (z j + s))) := by
      funext s; rw [hupd s]
    rw [hfun]
    simpa only [Function.comp_def, mul_one] using hcomp
  have hq := (hd_eval (MvPolynomial.pderiv i p)).div (hd_eval p) hpos
  have hqd := hq.deriv
  simpa only [Pi.div_def, Audit.A2678.barrier, z'] using hqd

lemma r2678_claim_26 {m : ℕ} (p : Audit.A2678.Multi m) (z : Audit.A2678.RV m)
    (j : Fin m) (δ : ℝ)
    (hp : Audit.A2678.realStable p) (hz : Audit.A2678.isAbove p z)
    (hδ : 0 < δ) (hbj : Audit.A2678.barrier p j z ≤ 1 - 1 / δ) (i : Fin m) :
    Audit.A2678.valR (p - MvPolynomial.pderiv j p) (z + Pi.single j δ) ≠ 0 ∧
      Audit.A2678.barrier (p - MvPolynomial.pderiv j p) i (z + Pi.single j δ) ≤
        Audit.A2678.barrier p i z := by
  let z' := z + Pi.single j δ
  have hbj_lt : Audit.A2678.barrier p j z < 1 := by
    have : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith
  have habove_q : Audit.A2678.isAbove (p - MvPolynomial.pderiv j p) z :=
    r2678_claim_25 p z j hp hz hbj_lt
  have hq_pos : 0 < Audit.A2678.valR (p - MvPolynomial.pderiv j p) z' :=
    habove_q (Pi.single j δ) fun k => by
      by_cases hk : k = j
      · subst k; simp [hδ.le]
      · simp [hk]
  refine ⟨hq_pos.ne', ?_⟩
  have hp_pos : 0 < Audit.A2678.valR p z' :=
    hz (Pi.single j δ) fun k => by
      by_cases hk : k = j
      · subst k; simp [hδ.le]
      · simp [hk]
  obtain ⟨hbj_mono, _, _⟩ := r2678_barrier_props p z hp hz j j δ hδ.le
  obtain ⟨_, hbi_conv, hbi_dnp⟩ := r2678_barrier_props p z hp hz i j δ hδ.le
  have hbj' : Audit.A2678.barrier p j z' ≤ 1 - 1 / δ := hbj_mono.trans hbj
  have hgap : 1 / δ ≤ 1 - Audit.A2678.barrier p j z' := by linarith
  have hgap_pos : 0 < 1 - Audit.A2678.barrier p j z' := lt_of_lt_of_le (one_div_pos.mpr hδ) hgap
  have hcomm : MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
    exact MvPolynomial.pderiv_comm i j p
  have hderiv := r2678_barrier_deriv_eq p z i j δ hp_pos.ne'
  set d := deriv (fun s : ℝ => Audit.A2678.barrier p i (z + Pi.single j s)) δ
  have hrel : Audit.A2678.barrier (p - MvPolynomial.pderiv j p) i z' =
      Audit.A2678.barrier p i z' - d / (1 - Audit.A2678.barrier p j z') := by
    have hq_val : Audit.A2678.valR (p - MvPolynomial.pderiv j p) z' =
        Audit.A2678.valR p z' * (1 - Audit.A2678.barrier p j z') := by
      have hpne : MvPolynomial.eval z' p ≠ 0 := hp_pos.ne'
      simp only [Audit.A2678.valR, Audit.A2678.barrier, map_sub]
      field_simp [hpne]
    rw [Audit.A2678.barrier, map_sub, hcomm, hq_val]
    simp only [Audit.A2678.valR, map_sub]
    change (MvPolynomial.eval z' (MvPolynomial.pderiv i p) -
        MvPolynomial.eval z' (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))) /
        (MvPolynomial.eval z' p * (1 - Audit.A2678.barrier p j z')) =
      Audit.A2678.barrier p i z' - d / (1 - Audit.A2678.barrier p j z')
    have hd_eq : d = (MvPolynomial.eval z' (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) *
        MvPolynomial.eval z' p -
        MvPolynomial.eval z' (MvPolynomial.pderiv i p) *
        MvPolynomial.eval z' (MvPolynomial.pderiv j p)) / (MvPolynomial.eval z' p) ^ 2 := hderiv
    rw [hd_eq]
    have hpne : MvPolynomial.eval z' p ≠ 0 := hp_pos.ne'
    have hsub_ne : MvPolynomial.eval z' p - MvPolynomial.eval z' (MvPolynomial.pderiv j p) ≠ 0 := by
      simpa [Audit.A2678.valR] using hq_pos.ne'
    simp only [Audit.A2678.barrier, Audit.A2678.valR]
    field_simp [hpne, hgap_pos.ne', hsub_ne]
    ring
  rw [hrel]
  have hinv_le : 1 / (1 - Audit.A2678.barrier p j z') ≤ δ := by
    rw [div_le_iff₀ hgap_pos]
    have := mul_le_mul_of_nonneg_left hgap hδ.le
    rw [mul_one_div_cancel hδ.ne'] at this
    linarith
  have hterm_le : (-d) / (1 - Audit.A2678.barrier p j z') ≤ (-d) * δ := by
    have := mul_le_mul_of_nonneg_left hinv_le (neg_nonneg.mpr hbi_dnp)
    simpa [div_eq_mul_inv] using this
  have hneg_eq : -(d / (1 - Audit.A2678.barrier p j z')) = (-d) / (1 - Audit.A2678.barrier p j z') := by ring
  linarith

-- === MODULE: M02_MixedBound.lean ===
open Matrix Polynomial Finset
open scoped ComplexOrder

lemma r2678_outerM_psd {d : ℕ} (u : Audit.A2678.Vec d) : (Audit.A2678.outerM u).PosSemidef := by
  have hh : (Audit.A2678.outerM u).IsHermitian := by
    ext i j
    simp [Audit.A2678.outerM, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh, fun x => ?_⟩
  have hval : star x ⬝ᵥ (Audit.A2678.outerM u *ᵥ x) =
      star (star u ⬝ᵥ x) * (star u ⬝ᵥ x) := by
    simp only [Audit.A2678.outerM, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Pi.star_apply, Finset.mul_sum, star_sum, star_mul', star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hval]
  rw [show star (star u ⬝ᵥ x) * (star u ⬝ᵥ x) = ((Complex.normSq (star u ⬝ᵥ x) : ℝ) : ℂ) by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]]
  exact_mod_cast Complex.normSq_nonneg (star u ⬝ᵥ x)

lemma r2678_trace_outerM {d : ℕ} (u : Audit.A2678.Vec d) :
    Matrix.trace (Audit.A2678.outerM u) = ((∑ k : Fin d, Complex.normSq (u k) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Audit.A2678.outerM, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

lemma r2678_psd_sum {ι : Type*} {d : ℕ} (s : Finset ι) (M : ι → Audit.A2678.Mat d)
    (hM : ∀ i ∈ s, (M i).PosSemidef) : (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (by simp)).add (ih fun i hi => hM i (by simp [hi]))

lemma r2678_psd_smul_real {d : ℕ} {M : Audit.A2678.Mat d} {c : ℝ}
    (hM : M.PosSemidef) (hc : 0 ≤ c) : ((c : ℂ) • M).PosSemidef :=
  hM.smul (by exact_mod_cast hc)

lemma r2678_mvpoly_eq_zero_of_eval_real : ∀ {m : ℕ} (p : MvPolynomial (Fin m) ℂ),
    (∀ x : Fin m → ℝ, MvPolynomial.eval (fun i => (x i : ℂ)) p = 0) → p = 0
  | 0, p, hp => by
    have h0 : p = MvPolynomial.C (MvPolynomial.eval (fun i => ((Fin.elim0 i : ℝ) : ℂ)) p) := by
      have : p = MvPolynomial.C (p.coeff 0) := by
        ext s
        have hs : s = 0 := Subsingleton.elim _ _
        subst s
        simp
      rw [this]
      simp
    rw [h0, hp Fin.elim0, map_zero]
  | m + 1, p, hp => by
    apply (MvPolynomial.finSuccEquiv ℂ m).injective
    rw [map_zero]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    change ((MvPolynomial.finSuccEquiv ℂ m) p).coeff k = 0
    apply r2678_mvpoly_eq_zero_of_eval_real
    intro x
    let q : Polynomial ℂ :=
      (MvPolynomial.finSuccEquiv ℂ m p).map (MvPolynomial.eval (fun i => (x i : ℂ)))
    have hq_root : ∀ t : ℝ, q.eval (t : ℂ) = 0 := by
      intro t
      have h1 := hp (Fin.cons t x)
      have h2 := MvPolynomial.eval_eq_eval_mv_eval' (fun i => (x i : ℂ)) (t : ℂ) p
      have hcons : Fin.cons (t : ℂ) (fun i => (x i : ℂ)) = fun i => ((Fin.cons (α := fun _ => ℝ) t x i) : ℂ) := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons, h1] at h2
      simpa [q, Polynomial.eval_map] using h2.symm
    have hq0 : q = 0 := by
      by_contra hne
      have hinf : Set.Infinite (Set.range (Complex.ofReal : ℝ → ℂ)) :=
        Set.infinite_range_of_injective Complex.ofReal_injective
      have hsub : Set.range (Complex.ofReal : ℝ → ℂ) ⊆ (q.roots.toFinset : Set ℂ) := by
        rintro _ ⟨t, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hq_root t))
      exact hinf ((Finset.finite_toSet _).subset hsub)
    have hcoeff := congrArg (fun r : Polynomial ℂ => r.coeff k) hq0
    simpa [q, Polynomial.coeff_map] using hcoeff

lemma r2678_pencilPoly {d m : ℕ} (A : Fin m → Audit.A2678.Mat d)
    (hA : ∀ i, (A i).PosSemidef) :
    ∃ q : Audit.A2678.Multi m,
      ∀ z : Audit.A2678.Vec m,
        MvPolynomial.eval₂ Complex.ofRealHom z q = (∑ i, z i • A i).det := by
  let Mpoly : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) ℂ) :=
    Matrix.of fun r c => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i r c)
  let qC : MvPolynomial (Fin m) ℂ := Mpoly.det
  have hqC_eval : ∀ z : Audit.A2678.Vec m,
      MvPolynomial.eval z qC = (∑ i, z i • A i).det := by
    intro z
    change MvPolynomial.eval z Mpoly.det = _
    rw [RingHom.map_det]
    congr 1
    ext r c
    simp [Mpoly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hqC_conj : MvPolynomial.map (starRingEnd ℂ) qC = qC := by
    have hdiff : MvPolynomial.map (starRingEnd ℂ) qC - qC = 0 := by
      apply r2678_mvpoly_eq_zero_of_eval_real
      intro x
      rw [map_sub, sub_eq_zero]
      have hmap_ev : MvPolynomial.eval (fun i => (x i : ℂ)) (MvPolynomial.map (starRingEnd ℂ) qC) =
          starRingEnd ℂ (MvPolynomial.eval (fun i => (x i : ℂ)) qC) := by
        induction qC using MvPolynomial.induction_on with
        | C a => simp
        | add p1 p2 h1 h2 => simp [h1, h2]
        | mul_X p1 j h1 => simp [h1]
      rw [hmap_ev, hqC_eval]
      have hct : (∑ i, (x i : ℂ) • A i)ᴴ = ∑ i, (x i : ℂ) • A i := by
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_smul, (hA i).isHermitian.eq]
        simp
      have hdet := Matrix.det_conjTranspose (∑ i, (x i : ℂ) • A i)
      rw [hct] at hdet
      simpa [Complex.star_def] using hdet.symm
    exact sub_eq_zero.mp hdiff
  let q : Audit.A2678.Multi m :=
    ∑ s ∈ qC.support, MvPolynomial.monomial s (qC.coeff s).re
  have hq_map : MvPolynomial.map Complex.ofRealHom q = qC := by
    ext s
    rw [MvPolynomial.coeff_map]
    dsimp [q]
    rw [MvPolynomial.coeff_sum]
    by_cases hs : s ∈ qC.support
    · rw [Finset.sum_eq_single s]
      · simp only [MvPolynomial.coeff_monomial, ite_true]
        have hfix := congrArg (fun p : MvPolynomial (Fin m) ℂ => p.coeff s) hqC_conj
        rw [MvPolynomial.coeff_map] at hfix
        have him : (qC.coeff s).im = 0 := by
          have := congrArg Complex.im hfix
          simp at this
          linarith
        exact Complex.ext rfl (by simpa using him.symm)
      · intro t _ hts
        simp [MvPolynomial.coeff_monomial, hts]
      · intro h; exact (h hs).elim
    · rw [Finset.sum_eq_zero]
      · change (0 : ℂ) = qC.coeff s
        exact (MvPolynomial.notMem_support_iff.mp hs).symm
      · intro t ht
        have hts : t ≠ s := fun h => hs (h ▸ ht)
        simp [MvPolynomial.coeff_monomial, hts]
  refine ⟨q, fun z => ?_⟩
  rw [MvPolynomial.eval₂_eq_eval_map, hq_map, hqC_eval]

lemma r2678_pencil_realStable {d m : ℕ} (A : Fin m → Audit.A2678.Mat d)
    (q : Audit.A2678.Multi m)
    (hq : ∀ z : Audit.A2678.Vec m,
      MvPolynomial.eval₂ Complex.ofRealHom z q = (∑ i, z i • A i).det)
    (hm : 0 < m) (hA : ∀ i, (A i).PosSemidef) (hsum : ∑ i, A i = 1) :
    Audit.A2678.realStable q := by
  intro z hz
  rw [hq z]
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i0, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => (z i).im) Finset.univ_nonempty
  let c : ℝ := (z i0).im
  have hc : 0 < c := hz i0
  have hup : Audit.A2678.upper18 1 (∑ i, z i • A i) := by
    intro v hv
    rw [one_mul, Matrix.sum_mulVec, dotProduct_sum, Complex.im_sum]
    have hterm : ∀ i : Fin m, c * (star v ⬝ᵥ (A i *ᵥ v)).re ≤ (star v ⬝ᵥ ((z i • A i) *ᵥ v)).im := by
      intro i
      obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp ((hA i).dotProduct_mulVec_nonneg v)
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_im, ← him,
        mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ i)) hre
    have hsum_le : c * (∑ i, (star v ⬝ᵥ (A i *ᵥ v)).re) ≤
        ∑ i, (star v ⬝ᵥ ((z i • A i) *ᵥ v)).im := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hterm i
    have hsum_eq : ∑ i, (star v ⬝ᵥ (A i *ᵥ v)).re = (star v ⬝ᵥ v).re := by
      rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
    have hpos : 0 < (star v ⬝ᵥ v).re := by
      have := (Matrix.PosDef.one (n := Fin d) (R := ℂ)).dotProduct_mulVec_pos hv
      rw [Matrix.one_mulVec] at this
      exact (Complex.pos_iff.mp this).1
    rw [hsum_eq] at hsum_le
    exact lt_of_lt_of_le (mul_pos hc hpos) hsum_le
  exact Audit.A2678.neverZero18 hup

lemma r2678_pencil_isAbove {d m : ℕ} (A : Fin m → Audit.A2678.Mat d)
    (q : Audit.A2678.Multi m)
    (hq : ∀ z : Audit.A2678.Vec m,
      MvPolynomial.eval₂ Complex.ofRealHom z q = (∑ i, z i • A i).det)
    (hA : ∀ i, (A i).PosSemidef) (hsum : ∑ i, A i = 1) {t : ℝ} (ht : 0 < t) :
    Audit.A2678.isAbove q (fun _ => t) := by
  intro s hs
  have hev : (Audit.A2678.valR q ((fun _ => t) + s) : ℂ) =
      (∑ i, ((t + s i : ℝ) : ℂ) • A i).det := by
    rw [Audit.A2678.valR, ← Audit.A2678.evalReal35, hq]
    rfl
  have hmat : ∑ i, ((t + s i : ℝ) : ℂ) • A i =
      (t : ℂ) • (1 : Audit.A2678.Mat d) + ∑ i, (s i : ℂ) • A i := by
    simp_rw [Complex.ofReal_add, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hsum]
  have hpd1 : ((t : ℂ) • (1 : Audit.A2678.Mat d)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast ht)
  have hpsd2 : (∑ i, (s i : ℂ) • A i).PosSemidef :=
    r2678_psd_sum Finset.univ (fun i => (s i : ℂ) • A i) fun i _ =>
      r2678_psd_smul_real (hA i) (hs i)
  have hpd : (∑ i, ((t + s i : ℝ) : ℂ) • A i).PosDef := by
    rw [hmat]
    exact hpd1.add_posSemidef hpsd2
  have hdet_pos : 0 < (∑ i, ((t + s i : ℝ) : ℂ) • A i).det := hpd.det_pos
  rw [← hev] at hdet_pos
  exact (Complex.pos_iff.mp hdet_pos).1

lemma r2678_pencil_barrier {d m : ℕ} (A : Fin m → Audit.A2678.Mat d)
    (q : Audit.A2678.Multi m)
    (hq : ∀ z : Audit.A2678.Vec m,
      MvPolynomial.eval₂ Complex.ofRealHom z q = (∑ i, z i • A i).det)
    (hsum : ∑ i, A i = 1) {t : ℝ} (ht : 0 < t) (i : Fin m) :
    Audit.A2678.barrier q i (fun _ => t) = (Matrix.trace (A i)).re / t := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hval : (Audit.A2678.valR q (fun _ => t) : ℂ) = (t : ℂ) ^ d := by
    rw [Audit.A2678.valR, ← Audit.A2678.evalReal35, hq, ← Finset.smul_sum, hsum, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_one, mul_one]
  have hM : ((t : ℂ) • (1 : Audit.A2678.Mat d)).det = (t : ℂ) ^ d := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hunit : IsUnit ((t : ℂ) • (1 : Audit.A2678.Mat d)).det := by
    rw [hM]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero d htc)
  have hinv : ((t : ℂ) • (1 : Audit.A2678.Mat d))⁻¹ = (t : ℂ)⁻¹ • (1 : Audit.A2678.Mat d) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, mul_inv_cancel₀ htc, one_smul, mul_one]
  have hd1 := Audit.A2678.jacobiAtZero15 ((t : ℂ) • (1 : Audit.A2678.Mat d)) (A i) hunit
  have hd2 : HasDerivAt (fun s : ℝ => (Audit.A2678.valR q (Function.update (fun _ => t) i (t + s)) : ℂ))
      ((Audit.A2678.valR (MvPolynomial.pderiv i q) (fun _ => t) : ℂ)) 0 := by
    have hs := (Audit.A2678.linearSlice14 i (fun _ => (t : ℂ)) q).hasDerivAt (t : ℂ)
    have hcomp := hs.comp_of_eq (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_add (t : ℂ)) (by simp)
    have hfun : (fun s : ℝ => (Audit.A2678.linearSlice14 i (fun _ => (t : ℂ)) q).eval ((t : ℂ) + (s : ℂ))) =
        (fun s : ℝ => (Audit.A2678.valR q (Function.update (fun _ => t) i (t + s)) : ℂ)) := by
      funext s
      rw [← Complex.ofReal_add, Audit.A2678.sliceReal35]
    rw [show ((fun x => (Audit.A2678.linearSlice14 i (fun _ => (t : ℂ)) q).eval x) ∘ fun x : ℝ => (t : ℂ) + (x : ℂ)) =
      (fun s : ℝ => (Audit.A2678.valR q (Function.update (fun _ => t) i (t + s)) : ℂ)) from hfun] at hcomp
    have hder : (Audit.A2678.linearSlice14 i (fun _ => (t : ℂ)) q).derivative.eval (t : ℂ) =
        (Audit.A2678.valR (MvPolynomial.pderiv i q) (fun _ => t) : ℂ) := by
      rw [Audit.A2678.sliceDeriv14, Audit.A2678.sliceReal35, Function.update_eq_self]
    simpa [hder] using hcomp
  have heq_fun : (fun s : ℝ => (Audit.A2678.valR q (Function.update (fun _ => t) i (t + s)) : ℂ)) =
      (fun s : ℝ => ((t : ℂ) • (1 : Audit.A2678.Mat d) + (s : ℂ) • A i).det) := by
    funext s
    rw [Audit.A2678.valR, ← Audit.A2678.evalReal35, hq]
    congr 1
    have : ∑ j : Fin m, ((Function.update (fun _ => t) i (t + s)) j : ℂ) • A j =
        (∑ j : Fin m, (t : ℂ) • A j) + (s : ℂ) • A i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => (t : ℂ) • A j) (Finset.mem_univ i)]
      simp only [Function.update_self, Complex.ofReal_add, add_smul]
      have hrest : ∑ j ∈ Finset.univ.erase i, ((Function.update (fun _ => t) i (t + s)) j : ℂ) • A j =
          ∑ j ∈ Finset.univ.erase i, (t : ℂ) • A j :=
        Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [hrest]; abel
    rw [this, ← Finset.smul_sum, hsum]
  rw [heq_fun] at hd2
  have hd1' : HasDerivAt (fun s : ℝ => ((t : ℂ) • (1 : Audit.A2678.Mat d) + (s : ℂ) • A i).det)
      (((t : ℂ) • (1 : Audit.A2678.Mat d)).det * Matrix.trace (((t : ℂ) • (1 : Audit.A2678.Mat d))⁻¹ * A i)) 0 := by
    simpa using hd1.comp_ofReal
  have hpderiv : (Audit.A2678.valR (MvPolynomial.pderiv i q) (fun _ => t) : ℂ) =
      (t : ℂ) ^ d * ((t : ℂ)⁻¹ * Matrix.trace (A i)) := by
    have hu := hd2.unique hd1'
    rw [hu, hM, hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have hbar_c : (Audit.A2678.barrier q i (fun _ => t) : ℂ) =
      Matrix.trace (A i) / (t : ℂ) := by
    rw [Audit.A2678.barrier, Complex.ofReal_div, hpderiv, hval]
    rw [mul_div_cancel_left₀ _ (pow_ne_zero d htc), div_eq_mul_inv, mul_comm]
  have hre := congrArg Complex.re hbar_c
  rw [Complex.ofReal_re, div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal] at hre
  have hsim : (Matrix.trace (A i)).re * (t / (t * t)) - (Matrix.trace (A i)).im * (-(0 : ℝ) / (t * t)) =
      (Matrix.trace (A i)).re / t := by
    field_simp [ht.ne']
    ring
  exact hre.trans hsim

lemma r2678_foldr_varAct_poly {m : ℕ} (is : List (Fin m)) (q : Audit.A2678.Multi m)
    (y : Audit.A2678.Vec m) :
    MvPolynomial.eval₂ Complex.ofRealHom y (is.foldr (fun i f => f - MvPolynomial.pderiv i f) q) =
      (is.foldr Audit.A2678.varAct (fun w => MvPolynomial.eval₂ Complex.ofRealHom w q)) y := by
  induction is generalizing y with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, Audit.A2678.varAct, MvPolynomial.eval₂_sub]
    rw [ih y]
    congr 1
    let P := l.foldr (fun j f => f - MvPolynomial.pderiv j f) q
    change MvPolynomial.eval₂ Complex.ofRealHom y (MvPolynomial.pderiv i P) =
      deriv (fun t : ℂ => (l.foldr Audit.A2678.varAct
        (fun w => MvPolynomial.eval₂ Complex.ofRealHom w q)) (y + Pi.single i t)) 0
    have hfun : (fun t : ℂ => (l.foldr Audit.A2678.varAct
        (fun w => MvPolynomial.eval₂ Complex.ofRealHom w q)) (y + Pi.single i t)) =
        (fun t : ℂ => (Audit.A2678.linearSlice14 i y P).eval (y i + t)) := by
      funext t
      rw [Audit.A2678.sliceEval14]
      have heq : Function.update y i (y i + t) = y + Pi.single i t := by
        funext k
        by_cases hk : k = i
        · subst k; simp
        · simp [hk]
      rw [heq]
      exact (ih (y + Pi.single i t)).symm
    rw [hfun]
    have hd := Audit.A2678.shiftPolyD (Audit.A2678.linearSlice14 i y P) (y i)
    rw [hd.deriv, Audit.A2678.sliceDeriv14, Audit.A2678.sliceEval14, Function.update_eq_self]

lemma r2678_claim_20 {d m : ℕ} (A : Fin m → Audit.A2678.Mat d) (ε : ℝ)
    (hd : 0 < d) (hm : 0 < m) (hε : 0 < ε)
    (hA : ∀ i, (A i).PosSemidef) (hsum : ∑ i, A i = 1)
    (htr : ∀ i, Matrix.trace (A i) ≤ (ε : ℂ)) :
    ∃ r : ℝ, Audit.A2678.maxroot (Audit.A2678.mixed A) r ∧ r ≤ (1 + Real.sqrt ε) ^ 2 := by
  obtain ⟨q, hq⟩ := r2678_pencilPoly A hA
  have hstable : Audit.A2678.realStable q := r2678_pencil_realStable A q hq hm hA hsum
  let t : ℝ := Real.sqrt ε + ε
  let δ : ℝ := 1 + Real.sqrt ε
  have ht : 0 < t := by positivity
  have hδ : 0 < δ := by positivity
  have htd : t + δ = (1 + Real.sqrt ε) ^ 2 := by
    dsimp [t, δ]; nlinarith [Real.sq_sqrt hε.le]
  have hratio : ε / t = 1 - 1 / δ := by
    dsimp [t, δ]
    have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    field_simp [hδ.ne', ht.ne']
    nlinarith [Real.sq_sqrt hε.le]
  have hstep : ∀ k : ℕ, k ≤ m →
      let pk := ((List.finRange m).drop k).foldr (fun i f => f - MvPolynomial.pderiv i f) q
      let zk : Audit.A2678.RV m := fun i => if k ≤ i.val then t + δ else t
      Audit.A2678.realStable pk ∧ Audit.A2678.isAbove pk zk ∧
        ∀ i : Fin m, Audit.A2678.barrier pk i zk ≤ 1 - 1 / δ := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      have hdropm : (List.finRange m).drop m = [] := by simp
      refine ⟨?_, ?_, ?_⟩
      · simpa [hdropm] using hstable
      · have hz : (fun i : Fin m => if m ≤ i.val then t + δ else t) = fun _ => t := by
          funext i; simp [Nat.not_le_of_gt i.isLt]
        simpa [hdropm, hz] using r2678_pencil_isAbove A q hq hA hsum ht
      · intro i
        have hz : (fun j : Fin m => if m ≤ j.val then t + δ else t) = fun _ => t := by
          funext j; simp [Nat.not_le_of_gt j.isLt]
        simp only [hdropm, List.foldr_nil, hz]
        rw [r2678_pencil_barrier A q hq hsum ht i, ← hratio]
        exact div_le_div_of_nonneg_right (Complex.le_def.mp (htr i)).1 ht.le
    | of_succ k hk ih =>
      obtain ⟨hsk, hak, hbk⟩ := ih
      let j : Fin m := ⟨k, hk⟩
      let pk1 := ((List.finRange m).drop (k + 1)).foldr (fun i f => f - MvPolynomial.pderiv i f) q
      let zk1 : Audit.A2678.RV m := fun i => if k + 1 ≤ i.val then t + δ else t
      have hdrop : (List.finRange m).drop k = j :: (List.finRange m).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hk])]
        simp [j]
      have hpk : ((List.finRange m).drop k).foldr (fun i f => f - MvPolynomial.pderiv i f) q =
          pk1 - MvPolynomial.pderiv j pk1 := by
        rw [hdrop, List.foldr_cons]
      have hzk : (fun i : Fin m => if k ≤ i.val then t + δ else t) = zk1 + Pi.single j δ := by
        funext i
        by_cases hi : i = j
        · subst i; simp [zk1, j]
        · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
          simp only [zk1, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
          have hiff : k ≤ i.val ↔ k + 1 ≤ i.val := by omega
          simp [hiff]
      rw [hpk, hzk]
      refine ⟨r2678_realStable_sub_pderiv pk1 j hsk, ?_, ?_⟩
      · have hbj_lt : Audit.A2678.barrier pk1 j zk1 < 1 := by
          have := hbk j
          have : 0 < 1 / δ := one_div_pos.mpr hδ
          linarith
        have hab := r2678_claim_25 pk1 zk1 j hsk hak hbj_lt
        exact r2678_isAbove_add_nonneg hab fun i => by
          by_cases hi : i = j
          · subst i; simp [hδ.le]
          · simp [hi]
      · intro i
        exact (r2678_claim_26 pk1 zk1 j δ hsk hak hδ (hbk j) i).2.trans (hbk i)
  obtain ⟨_, hab0, _⟩ := hstep 0 (Nat.zero_le m)
  have hpos_ge : ∀ x : ℝ, (1 + Real.sqrt ε) ^ 2 ≤ x → Audit.A2678.mixed A (x : ℂ) ≠ 0 := by
    intro x hx
    have hval_pos : 0 < Audit.A2678.valR
        ((List.finRange m).foldr (fun i f => f - MvPolynomial.pderiv i f) q) (fun _ => x) := by
      have hadd := hab0 (fun _ => x - (1 + Real.sqrt ε) ^ 2) (fun _ => sub_nonneg.mpr hx)
      have heq : (fun i : Fin m => if 0 ≤ i.val then t + δ else t) +
          (fun _ => x - (1 + Real.sqrt ε) ^ 2) = fun _ => x := by
        funext i
        simp [htd]
      rw [heq] at hadd
      exact hadd
    have hmix : Audit.A2678.mixed A (x : ℂ) =
        (Audit.A2678.valR ((List.finRange m).foldr (fun i f => f - MvPolynomial.pderiv i f) q)
          (fun _ => x) : ℂ) := by
      rw [Audit.A2678.prove_claim_21 d m A hA hsum (x : ℂ)]
      rw [Audit.A2678.valR, ← Audit.A2678.evalReal35]
      rw [r2678_foldr_varAct_poly]
      have hfn : (fun y : Audit.A2678.Vec m => (∑ i, y i • A i).det) =
          (fun w => MvPolynomial.eval₂ Complex.ofRealHom w q) :=
        funext fun w => (hq w).symm
      rw [hfn]
    rw [hmix]
    exact_mod_cast hval_pos.ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  subst d
  obtain ⟨a, ha⟩ := Audit.A2678.prove_claim_18 (n + 1) m A hA
  have hmax := Audit.A2678.atLast ha
  refine ⟨a (Fin.last n), hmax, ?_⟩
  by_contra! hgt
  exact hpos_ge (a (Fin.last n)) hgt.le hmax.1

-- === MODULE: M03_Interlace.lean ===
lemma r2678_sorted_roots_of_monic (p : Polynomial ℝ) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n)
    (hreal : ∀ z : ℂ, p.eval₂ Complex.ofRealHom z = 0 → z.im = 0) :
    ∃ a : Fin n → ℝ, Monotone a ∧
      (∀ x : ℝ, p.eval x = ∏ i, (x - a i)) ∧
      (Multiset.ofList (List.ofFn a) = p.roots) := by
  have hsp : p.Splits := r2678_splits_of_all_real_roots p hp.ne_zero fun z hz => by
    have hev := (Polynomial.mem_roots (Polynomial.map_ne_zero hp.ne_zero)).mp hz
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hev
    exact hreal z hev
  let l : List ℝ := p.roots.sort (· ≤ ·)
  have hl : (↑l : Multiset ℝ) = p.roots := Multiset.sort_eq _ _
  have hs : l.SortedLE := List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
  have hlen : l.length = n := by
    rw [Multiset.length_sort, ← hsp.natDegree_eq_card_roots, hd]
  let a : Fin n → ℝ := fun i => l.get (i.cast hlen.symm)
  have hof : List.ofFn a = l := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp [a]
  refine ⟨a, fun i j hij => hs.monotone_get hij, ?_, ?_⟩
  · intro x
    have he := hsp.eval_eq_prod_roots x
    rw [hp.leadingCoeff, one_mul, ← hl, Multiset.map_coe, Multiset.prod_coe] at he
    rw [he, ← hof, List.map_ofFn, Fin.prod_ofFn]; rfl
  · rw [hof, ← hl]

lemma r2678_exists_eps_mono_around_root (P Q : Polynomial ℝ)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q)
    (y : ℝ) (hy : P.eval y = 0) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ x : ℝ, |x - y| ≤ ε → Q.eval x ≠ 0) ∧
      (∀ x : ℝ, |x - y| ≤ ε → x ≠ y → P.eval x ≠ 0) ∧
      (∀ x : ℝ, |x - y| ≤ ε → x ≠ y →
        P.derivative.eval x * Q.eval x - P.eval x * Q.derivative.eval x ≠ 0) := by
  let W : Polynomial ℝ := P.derivative * Q - P * Q.derivative
  have hW_ne : W ≠ 0 := by
    intro h0
    have heq : P.derivative * Q = P * Q.derivative := sub_eq_zero.mp h0
    have hdvd' : P ∣ P.derivative := hcop.dvd_of_dvd_mul_right ⟨Q.derivative, heq⟩
    by_cases hder : P.derivative = 0
    · have hc := Polynomial.eq_C_of_derivative_eq_zero hder
      have hP0 : P.coeff 0 = 0 := by
        have := hy; rw [hc, Polynomial.eval_C] at this; exact this
      exact hP (by rw [hc, hP0, map_zero])
    · have hle := Polynomial.natDegree_le_of_dvd hdvd' hder
      have hdeg_ne : P.natDegree ≠ 0 := fun hz => hder (by rw [Polynomial.eq_C_of_natDegree_eq_zero hz]; simp)
      have hlt := Polynomial.natDegree_derivative_lt hdeg_ne
      omega
  have hQy : Q.eval y ≠ 0 := by
    intro hz
    have h1 : Polynomial.X - Polynomial.C y ∣ P := Polynomial.dvd_iff_isRoot.mpr hy
    have h2 : Polynomial.X - Polynomial.C y ∣ Q := Polynomial.dvd_iff_isRoot.mpr hz
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd' h1 h2)
    simp at hdeg
  have havoid : ∀ (H : Polynomial ℝ), H ≠ 0 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x - y| ≤ ε → x ≠ y → H.eval x ≠ 0 := by
    intro H hH
    let S := H.roots.toFinset.erase y
    by_cases hS : S.Nonempty
    · obtain ⟨z0, hz0, hmin⟩ := S.exists_min_image (fun z => |z - y|) hS
      have hpos : 0 < |z0 - y| := abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hz0).1)
      refine ⟨|z0 - y| / 2, half_pos hpos, fun x hx hxy hev => ?_⟩
      have hmem : x ∈ S := Finset.mem_erase.mpr ⟨hxy, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hH).mpr hev)⟩
      linarith [hmin x hmem]
    · refine ⟨1, one_pos, fun x _ hxy hev => ?_⟩
      have hmem : x ∈ S := Finset.mem_erase.mpr ⟨hxy, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hH).mpr hev)⟩
      exact hS ⟨x, hmem⟩
  obtain ⟨εQ, hεQ, hQav⟩ := havoid Q hQ
  obtain ⟨εP, hεP, hPav⟩ := havoid P hP
  obtain ⟨εW, hεW, hWav⟩ := havoid W hW_ne
  refine ⟨min εQ (min εP εW), by positivity, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxy : x = y
    · subst x; exact hQy
    · exact hQav x (hx.trans (min_le_left _ _)) hxy
  · intro x hx hxy
    exact hPav x (hx.trans ((min_le_right _ _).trans (min_le_left _ _))) hxy
  · intro x hx hxy hev
    exact hWav x (hx.trans ((min_le_right _ _).trans (min_le_right _ _))) hxy (by dsimp [W]; simp [hev])

lemma r2678_strict_mono_or_anti_of_deriv_ne_zero {f : ℝ → ℝ} {a b : ℝ}
    (hdiff : ∀ x ∈ Set.Icc a b, HasDerivAt f (deriv f x) x)
    (hcont_d : ContinuousOn (deriv f) (Set.Ioo a b))
    (hne : ∀ x ∈ Set.Ioo a b, deriv f x ≠ 0) :
    StrictMonoOn f (Set.Icc a b) ∨ StrictAntiOn f (Set.Icc a b) := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  have hsign : (∀ x ∈ Set.Ioo a b, 0 < deriv f x) ∨ (∀ x ∈ Set.Ioo a b, deriv f x < 0) := by
    by_cases hne_Ioo : (Set.Ioo a b).Nonempty
    · obtain ⟨x0, hx0⟩ := hne_Ioo
      rcases lt_or_gt_of_ne (hne x0 hx0) with hneg | hpos
      · right
        intro x hx
        by_contra! hge
        have hgt : 0 < deriv f x := lt_of_le_of_ne hge (hne x hx).symm
        have hsub : Set.uIcc x0 x ⊆ Set.Ioo a b := fun t ht => by
          rcases ht with ⟨h1, h2⟩
          exact ⟨lt_of_lt_of_le (lt_min hx0.1 hx.1) h1, lt_of_le_of_lt h2 (max_lt hx0.2 hx.2)⟩
        obtain ⟨z, hz, hdz⟩ := intermediate_value_uIcc (hcont_d.mono hsub)
          (Set.mem_uIcc_of_le hneg.le hgt.le)
        exact hne z (hsub hz) hdz
      · left
        intro x hx
        by_contra! hle
        have hlt : deriv f x < 0 := lt_of_le_of_ne hle (hne x hx)
        have hsub : Set.uIcc x x0 ⊆ Set.Ioo a b := fun t ht => by
          rcases ht with ⟨h1, h2⟩
          exact ⟨lt_of_lt_of_le (lt_min hx.1 hx0.1) h1, lt_of_le_of_lt h2 (max_lt hx.2 hx0.2)⟩
        obtain ⟨z, hz, hdz⟩ := intermediate_value_uIcc (hcont_d.mono hsub)
          (Set.mem_uIcc_of_le hlt.le hpos.le)
        exact hne z (hsub hz) hdz
    · left; intro x hx; exact (hne_Ioo ⟨x, hx⟩).elim
  rcases hsign with hpos | hneg
  · left
    exact strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun x hx =>
      hpos x (by simpa [interior_Icc] using hx)
  · right
    exact strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun x hx =>
      hneg x (by simpa [interior_Icc] using hx)

lemma r2678_ratio_hasDerivAt {P Q : Polynomial ℝ} {x : ℝ} (hQx : Q.eval x ≠ 0) :
    HasDerivAt (fun t : ℝ => P.eval t / Q.eval t)
      ((P.derivative.eval x * Q.eval x - P.eval x * Q.derivative.eval x) / (Q.eval x) ^ 2) x :=
  (P.hasDerivAt x).div (Q.hasDerivAt x) hQx

lemma r2678_ratio_sign_near_root (P Q : Polynomial ℝ) (hP : P ≠ 0) (y : ℝ)
    (hQy : Q.eval y ≠ 0) :
    let m := P.rootMultiplicity y
    ∃ ε : ℝ, 0 < ε ∧ ∃ s : ℝ, s ≠ 0 ∧
      ∀ x : ℝ, |x - y| ≤ ε → x ≠ y → 0 < (P.eval x / Q.eval x) / ((x - y) ^ m * s) := by
  intro m
  obtain ⟨P2, hP2eq, hP2ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP y
  have hP2y : P2.eval y ≠ 0 := fun hz => hP2ndvd (Polynomial.dvd_iff_isRoot.mpr hz)
  let s : ℝ := P2.eval y / Q.eval y
  have hs : s ≠ 0 := div_ne_zero hP2y hQy
  have hcont : ContinuousAt (fun x : ℝ => (P2.eval x / Q.eval x) / s) y :=
    ((P2.continuous.continuousAt.div Q.continuous.continuousAt hQy).div_const s)
  have hpos_ev : ∀ᶠ x in nhds y, 0 < (P2.eval x / Q.eval x) / s :=
    hcont.eventually (by
      show ∀ᶠ w in nhds ((P2.eval y / Q.eval y) / s), 0 < w
      rw [div_self hs]; exact Ioi_mem_nhds one_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hpos_ev
  refine ⟨ε / 2, half_pos hε, s, hs, fun x hx hxy => ?_⟩
  have h1 := hball (by rw [Real.dist_eq]; linarith)
  have hpow_ne : (x - y) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hxy)
  have hrew : (P.eval x / Q.eval x) / ((x - y) ^ m * s) = (P2.eval x / Q.eval x) / s := by
    rw [hP2eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    change ((x - y) ^ m * P2.eval x / Q.eval x) / ((x - y) ^ m * s) = (P2.eval x / Q.eval x) / s
    field_simp [hpow_ne, hs]
  rwa [hrew]

lemma r2678_comb_pos_large {d : ℕ} (P Q : Polynomial ℝ)
    (hPd : P.natDegree = d) (hPlc : 0 < P.leadingCoeff)
    (hQd : Q.natDegree = d) (δ0' : ℝ) (hδ0' : 0 < δ0')
    (hlc_end : 0 < P.leadingCoeff + δ0' * Q.leadingCoeff) :
    ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ0' → ∀ x : ℝ, B < |x| →
      0 < (P.eval x + δ * Q.eval x) / x ^ d := by
  let ηc : ℝ := min P.leadingCoeff (P.leadingCoeff + δ0' * Q.leadingCoeff)
  have hηc : 0 < ηc := lt_min hPlc hlc_end
  let C1 : ℝ := ∑ k ∈ Finset.range d, (|P.coeff k| + δ0' * |Q.coeff k|)
  let B : ℝ := max 1 (2 * C1 / ηc + 1)
  refine ⟨B, by positivity, fun δ hδp hδle x hx => ?_⟩
  have hx1 : 1 < |x| := lt_of_le_of_lt (le_max_left _ _) hx
  have hxne : x ≠ 0 := fun h0 => by simp [h0] at hx1; linarith
  have hlc_ge : ηc ≤ P.leadingCoeff + δ * Q.leadingCoeff := by
    by_cases hq : 0 ≤ Q.leadingCoeff
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have hsum : (P.eval x + δ * Q.eval x) / x ^ d =
      (P.leadingCoeff + δ * Q.leadingCoeff) +
      ∑ k ∈ Finset.range d, (P.coeff k + δ * Q.coeff k) / x ^ (d - k) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hPd, hQd,
      Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show P.coeff d = P.leadingCoeff by rw [Polynomial.leadingCoeff, hPd],
      show Q.coeff d = Q.leadingCoeff by rw [Polynomial.leadingCoeff, hQd]]
    have hcomb : (∑ k ∈ Finset.range d, P.coeff k * x ^ k) +
        δ * (∑ k ∈ Finset.range d, Q.coeff k * x ^ k) =
        ∑ k ∈ Finset.range d, (P.coeff k + δ * Q.coeff k) * x ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have htop : (P.leadingCoeff + δ * Q.leadingCoeff) * x ^ d / x ^ d =
        P.leadingCoeff + δ * Q.leadingCoeff :=
      mul_div_cancel_right₀ _ (pow_ne_zero d hxne)
    have hlow : (∑ k ∈ Finset.range d, (P.coeff k + δ * Q.coeff k) * x ^ k) / x ^ d =
        ∑ k ∈ Finset.range d, (P.coeff k + δ * Q.coeff k) / x ^ (d - k) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt' : k < d := Finset.mem_range.mp hk
      rw [show x ^ d = x ^ k * x ^ (d - k) by rw [← pow_add, Nat.add_sub_of_le hlt'.le]]
      field_simp [hxne]
    calc
      ((∑ k ∈ Finset.range d, P.coeff k * x ^ k) + P.leadingCoeff * x ^ d +
          δ * ((∑ k ∈ Finset.range d, Q.coeff k * x ^ k) + Q.leadingCoeff * x ^ d)) / x ^ d
          = ((P.leadingCoeff + δ * Q.leadingCoeff) * x ^ d +
              ((∑ k ∈ Finset.range d, P.coeff k * x ^ k) +
                δ * ∑ k ∈ Finset.range d, Q.coeff k * x ^ k)) / x ^ d := by ring
      _ = (P.leadingCoeff + δ * Q.leadingCoeff) * x ^ d / x ^ d +
            (∑ k ∈ Finset.range d, (P.coeff k + δ * Q.coeff k) * x ^ k) / x ^ d := by
            rw [add_div, hcomb]
      _ = _ := by rw [htop, hlow]
  rw [hsum]
  have hbd : |∑ k ∈ Finset.range d, (P.coeff k + δ * Q.coeff k) / x ^ (d - k)| ≤ C1 / |x| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp [C1]; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have hlt' : k < d := Finset.mem_range.mp hk
    rw [abs_div, abs_pow]
    have hge : |x| ≤ |x| ^ (d - k) := by
      calc |x| = |x| ^ 1 := (pow_one _).symm
        _ ≤ |x| ^ (d - k) := pow_le_pow_right₀ hx1.le (by omega)
    have hnum : |P.coeff k + δ * Q.coeff k| ≤ |P.coeff k| + δ0' * |Q.coeff k| := by
      calc |P.coeff k + δ * Q.coeff k| ≤ |P.coeff k| + |δ * Q.coeff k| := abs_add_le _ _
        _ = |P.coeff k| + δ * |Q.coeff k| := by rw [abs_mul, abs_of_pos hδp]
        _ ≤ |P.coeff k| + δ0' * |Q.coeff k| := by nlinarith [abs_nonneg (Q.coeff k)]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hge)
  have hC_lt : C1 / |x| < ηc / 2 := by
    have h2 : 2 * C1 / ηc < |x| :=
      lt_of_le_of_lt (by linarith [le_max_right (1 : ℝ) (2 * C1 / ηc + 1)]) hx
    have h3 := (div_lt_iff₀ hηc).mp h2
    rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith [neg_abs_le (∑ k ∈ Finset.range d, (P.coeff k + δ * Q.coeff k) / x ^ (d - k))]

lemma r2678_card_roots_in_side {P Q : Polynomial ℝ} {δ a b : ℝ}
    (hab : a ≤ b)
    (hQne : ∀ x ∈ Set.Icc a b, Q.eval x ≠ 0)
    (hmono : StrictMonoOn (fun x => P.eval x / Q.eval x) (Set.Icc a b) ∨
      StrictAntiOn (fun x => P.eval x / Q.eval x) (Set.Icc a b))
    (hW : ∀ x ∈ Set.Ioo a b,
      P.derivative.eval x * Q.eval x - P.eval x * Q.derivative.eval x ≠ 0)
    (hHne : P + Polynomial.C δ * Q ≠ 0) :
    ((P + Polynomial.C δ * Q).roots.filter (fun x => x ∈ Set.Ioo a b)).card ≤ 1 := by
  let H := P + Polynomial.C δ * Q
  have hsub : ∀ r ∈ H.roots.filter (fun x => x ∈ Set.Ioo a b),
      H.rootMultiplicity r = 1 := by
    intro r hr
    have hrm := Multiset.mem_filter.mp hr
    have hHr : H.eval r = 0 := (Polynomial.mem_roots hHne).mp hrm.1
    have hQr : Q.eval r ≠ 0 := hQne r (Set.Ioo_subset_Icc_self hrm.2)
    have hPeq : P.eval r = -δ * Q.eval r := by
      have : P.eval r + δ * Q.eval r = 0 := by simpa [H] using hHr
      linarith
    have hHder : H.derivative.eval r ≠ 0 := by
      have h1 : H.derivative.eval r = P.derivative.eval r + δ * Q.derivative.eval r := by
        simp [H]
      have h2 := hW r hrm.2
      rw [h1]
      intro hz
      apply h2
      have : P.derivative.eval r = -δ * Q.derivative.eval r := by linarith
      rw [hPeq, this]; ring
    have hpos : 0 < H.rootMultiplicity r :=
      (Polynomial.rootMultiplicity_pos hHne).mpr hHr
    have hle : H.rootMultiplicity r ≤ 1 := by
      by_contra! hge
      have h2 : (Polynomial.X - Polynomial.C r) ^ 2 ∣ H :=
        dvd_trans (pow_dvd_pow _ hge) (Polynomial.pow_rootMultiplicity_dvd H r)
      rcases h2 with ⟨T, hT⟩
      apply hHder
      rw [hT, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub]
    omega
  have hinj : ∀ r1 ∈ H.roots.filter (fun x => x ∈ Set.Ioo a b),
      ∀ r2 ∈ H.roots.filter (fun x => x ∈ Set.Ioo a b), r1 = r2 := by
    intro r1 hr1 r2 hr2
    have h1 := Multiset.mem_filter.mp hr1
    have h2 := Multiset.mem_filter.mp hr2
    have hf1 : P.eval r1 / Q.eval r1 = -δ := by
      have hHr : P.eval r1 + δ * Q.eval r1 = 0 := by
        simpa [H] using (Polynomial.mem_roots hHne).mp h1.1
      have hQr := hQne r1 (Set.Ioo_subset_Icc_self h1.2)
      field_simp [hQr]; linarith
    have hf2 : P.eval r2 / Q.eval r2 = -δ := by
      have hHr : P.eval r2 + δ * Q.eval r2 = 0 := by
        simpa [H] using (Polynomial.mem_roots hHne).mp h2.1
      have hQr := hQne r2 (Set.Ioo_subset_Icc_self h2.2)
      field_simp [hQr]; linarith
    rcases hmono with hm | hm
    · exact hm.injOn (Set.Ioo_subset_Icc_self h1.2) (Set.Ioo_subset_Icc_self h2.2)
        (hf1.trans hf2.symm)
    · exact hm.injOn (Set.Ioo_subset_Icc_self h1.2) (Set.Ioo_subset_Icc_self h2.2)
        (hf1.trans hf2.symm)
  by_cases hemp : (H.roots.filter (fun x => x ∈ Set.Ioo a b)) = 0
  · change (H.roots.filter (fun x => x ∈ Set.Ioo a b)).card ≤ 1
    rw [hemp]; exact Nat.zero_le _
  · obtain ⟨r0, hr0⟩ := Multiset.exists_mem_of_ne_zero hemp
    have hall : H.roots.filter (fun x => x ∈ Set.Ioo a b) = Multiset.replicate
        (Multiset.count r0 (H.roots.filter (fun x => x ∈ Set.Ioo a b))) r0 := by
      ext x
      rw [Multiset.count_replicate]
      by_cases hxr : x = r0
      · subst x; simp
      · simp only [Ne.symm hxr, ite_false]
        exact Multiset.count_eq_zero.mpr fun hm => hxr (hinj x hm r0 hr0)
    change (H.roots.filter (fun x => x ∈ Set.Ioo a b)).card ≤ 1
    rw [hall, Multiset.card_replicate]
    have hcnt : Multiset.count r0 (H.roots.filter (fun x => x ∈ Set.Ioo a b)) ≤
        Multiset.count r0 H.roots := Multiset.count_le_of_le r0 (Multiset.filter_le _ _)
    rw [Polynomial.count_roots] at hcnt
    exact hcnt.trans (hsub r0 hr0).le

lemma r2678_mult_le_two_of_perturb {d : ℕ} (P Q : Polynomial ℝ)
    (hPd : P.natDegree = d) (hPlc : 0 < P.leadingCoeff) (hPsp : P.Splits)
    (hQd : Q.natDegree = d) (hQlc : Q.leadingCoeff ≠ 0)
    (hcop : IsCoprime P Q)
    (δ0 : ℝ) (hδ0 : 0 < δ0)
    (hdeg_lc : ∀ δ : ℝ, 0 < δ → δ < δ0 → 0 < P.leadingCoeff + δ * Q.leadingCoeff)
    (hpert : ∀ δ : ℝ, 0 < δ → δ < δ0 → (P + Polynomial.C δ * Q).Splits)
    (x0 : ℝ) (hx0 : P.eval x0 = 0) :
    P.rootMultiplicity x0 ≤ 2 ∧
    (P.rootMultiplicity x0 = 2 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x - x0| ≤ ε → x ≠ x0 → P.eval x / Q.eval x < 0) := by
  classical
  have hPne : P ≠ 0 := fun h0 => by simp [h0] at hPlc
  have hQne : Q ≠ 0 := fun h0 => hQlc (by simp [h0])
  let S : Finset ℝ := P.roots.toFinset
  have hx0S : x0 ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hx0)
  have hε_ex : ∀ y ∈ S, ∃ ε : ℝ, 0 < ε ∧
      (∀ z ∈ S, z ≠ y → 2 * ε < |z - y|) ∧
      (∀ x : ℝ, |x - y| ≤ ε → Q.eval x ≠ 0) ∧
      (∀ x : ℝ, |x - y| ≤ ε → x ≠ y → P.eval x ≠ 0) ∧
      (∀ x : ℝ, |x - y| ≤ ε → x ≠ y →
        P.derivative.eval x * Q.eval x - P.eval x * Q.derivative.eval x ≠ 0) ∧
      (∃ s : ℝ, s ≠ 0 ∧ ∀ x : ℝ, |x - y| ≤ ε → x ≠ y →
        0 < (P.eval x / Q.eval x) / ((x - y) ^ P.rootMultiplicity y * s)) := by
    intro y hy
    have hPy : P.eval y = 0 := (Polynomial.mem_roots hPne).mp (Multiset.mem_toFinset.mp hy)
    obtain ⟨ε1, hε1, hQav, hPav, hWav⟩ := r2678_exists_eps_mono_around_root P Q hPne hQne hcop y hPy
    have hQy : Q.eval y ≠ 0 := hQav y (by simp [hε1.le])
    obtain ⟨ε2, hε2, s, hs, hsign⟩ := r2678_ratio_sign_near_root P Q hPne y hQy
    let S' := S.erase y
    obtain ⟨ε3, hε3, hsep⟩ : ∃ ε3 : ℝ, 0 < ε3 ∧ ∀ z ∈ S, z ≠ y → 2 * ε3 < |z - y| := by
      by_cases hS' : S'.Nonempty
      · obtain ⟨z0, hz0, hmin⟩ := S'.exists_min_image (fun z => |z - y|) hS'
        have hpos : 0 < |z0 - y| := abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hz0).1)
        refine ⟨|z0 - y| / 3, by linarith, fun z hz hzy => ?_⟩
        linarith [hmin z (Finset.mem_erase.mpr ⟨hzy, hz⟩)]
      · refine ⟨1, one_pos, fun z hz hzy => (hS' ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩⟩).elim⟩
    refine ⟨min ε3 (min ε1 ε2), by positivity, ?_, ?_, ?_, ?_, s, hs, ?_⟩
    · intro z hz hzy; linarith [hsep z hz hzy, min_le_left ε3 (min ε1 ε2)]
    · intro x hx; exact hQav x (hx.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · intro x hx hxy; exact hPav x (hx.trans ((min_le_right _ _).trans (min_le_left _ _))) hxy
    · intro x hx hxy; exact hWav x (hx.trans ((min_le_right _ _).trans (min_le_left _ _))) hxy
    · intro x hx hxy; exact hsign x (hx.trans ((min_le_right _ _).trans (min_le_right _ _))) hxy
  choose ε hε_pos hε_sep hε_Q hε_P hε_W s hs_ne hε_sign using hε_ex
  have hdisj : ∀ y1 (hy1 : y1 ∈ S) y2 (hy2 : y2 ∈ S), y1 ≠ y2 →
      Disjoint (Set.Ioo (y1 - ε y1 hy1) (y1 + ε y1 hy1))
               (Set.Ioo (y2 - ε y2 hy2) (y2 + ε y2 hy2)) := by
    intro y1 hy1 y2 hy2 hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : |x - y1| < ε y1 hy1 := abs_lt.mpr ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
    have h2 : |x - y2| < ε y2 hy2 := abs_lt.mpr ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
    have htri : |y2 - y1| ≤ |x - y1| + |x - y2| := by
      have : y2 - y1 = (x - y1) - (x - y2) := by ring
      rw [this]; exact abs_sub _ _
    have hs1 := hε_sep y1 hy1 y2 hy2 hne.symm
    have hs2 := hε_sep y2 hy2 y1 hy1 hne
    rw [abs_sub_comm y1 y2] at hs2
    linarith
  let δ0' : ℝ := δ0 / 2
  have hδ0' : 0 < δ0' := half_pos hδ0
  obtain ⟨B0, hB0, hlarge⟩ := r2678_comb_pos_large P Q hPd hPlc hQd δ0' hδ0'
    (hdeg_lc δ0' hδ0' (by dsimp [δ0']; linarith))
  let B : ℝ := max B0 ((∑ y ∈ S.attach, (|y.1| + ε y.1 y.2)) + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le hB0 (le_max_left _ _)
  let U : Set ℝ := ⋃ y ∈ S.attach, Set.Ioo (y.1 - ε y.1 y.2) (y.1 + ε y.1 y.2)
  have hU_open : IsOpen U := isOpen_biUnion fun y _ => isOpen_Ioo
  let K : Set ℝ := Set.Icc (-B) B \ U
  have hK_comp : IsCompact K := isCompact_Icc.diff hU_open
  have hK_Pne : ∀ x ∈ K, P.eval x ≠ 0 := by
    intro x hx hz
    have hxS : x ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hz)
    apply hx.2
    exact Set.mem_biUnion (Finset.mem_attach S ⟨x, hxS⟩)
      ⟨by linarith [hε_pos x hxS], by linarith [hε_pos x hxS]⟩
  obtain ⟨δ, hδp, hδle, hK_ne⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ0' ∧
      ∀ x ∈ K, (P + Polynomial.C δ * Q).eval x ≠ 0 := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x1, hx1, hmin⟩ := hK_comp.exists_isMinOn hKne P.continuous.norm.continuousOn
      obtain ⟨x2, hx2, hmax⟩ := hK_comp.exists_isMaxOn hKne Q.continuous.norm.continuousOn
      have hη : 0 < |P.eval x1| := abs_pos.mpr (hK_Pne x1 hx1)
      let M : ℝ := |Q.eval x2|
      let δ := min δ0' (|P.eval x1| / (2 * (M + 1)))
      refine ⟨δ, by positivity, min_le_left _ _, fun x hx hz => ?_⟩
      have hPx : |P.eval x1| ≤ |P.eval x| := hmin hx
      have hQx : |Q.eval x| ≤ M := hmax hx
      have hev : P.eval x + δ * Q.eval x = 0 := by simpa using hz
      have h1 : |P.eval x| = δ * |Q.eval x| := by
        have : P.eval x = -(δ * Q.eval x) := by linarith
        rw [this, abs_neg, abs_mul, abs_of_pos (by positivity)]
      have h2 : δ * |Q.eval x| ≤ (|P.eval x1| / (2 * (M + 1))) * M :=
        mul_le_mul (min_le_right _ _) hQx (abs_nonneg _) (by positivity)
      have h3 : (|P.eval x1| / (2 * (M + 1))) * M < |P.eval x1| := by
        have hMnn : 0 ≤ M := abs_nonneg _
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    · exact ⟨δ0', hδ0', le_rfl, fun x hx => (hKne ⟨x, hx⟩).elim⟩
  let H := P + Polynomial.C δ * Q
  have hHdeg_lc : H.natDegree = d ∧ H.leadingCoeff = P.leadingCoeff + δ * Q.leadingCoeff := by
    have hle : H.natDegree ≤ d :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le hPd.le ((Polynomial.natDegree_C_mul_le _ _).trans hQd.le))
    have hc : H.coeff d = P.leadingCoeff + δ * Q.leadingCoeff := by
      dsimp [H]
      rw [Polynomial.coeff_C_mul]
      rw [show P.coeff d = P.leadingCoeff by rw [Polynomial.leadingCoeff, hPd],
          show Q.coeff d = Q.leadingCoeff by rw [Polynomial.leadingCoeff, hQd]]
    have hcp : 0 < H.coeff d := by rw [hc]; exact hdeg_lc δ hδp (by dsimp [δ0'] at hδle; linarith)
    have hdeg : H.natDegree = d :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hcp.ne'
    exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hc]⟩
  have hHdeg : H.natDegree = d := hHdeg_lc.1
  have hHlc : 0 < H.leadingCoeff := by
    rw [hHdeg_lc.2]; exact hdeg_lc δ hδp (by dsimp [δ0'] at hδle; linarith)
  have hHne : H ≠ 0 := fun h0 => by simp [h0] at hHlc
  have hHsp : H.Splits := hpert δ hδp (by dsimp [δ0'] at hδle; linarith)
  have hHcard : H.roots.card = d := by
    rw [← hHsp.natDegree_eq_card_roots, hHdeg]
  have hPcard : ∑ y ∈ S, P.rootMultiplicity y = d := by
    have h1 : ∑ y ∈ P.roots.toFinset, Multiset.count y P.roots = P.roots.card :=
      Multiset.toFinset_sum_count_eq P.roots
    rw [← hPsp.natDegree_eq_card_roots, hPd] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun y _ => (Polynomial.count_roots P).symm
  have hall_in_U : ∀ r ∈ H.roots, r ∈ U := by
    intro r hr
    have hHr : H.eval r = 0 := (Polynomial.mem_roots hHne).mp hr
    by_contra hnot
    by_cases hB : r ∈ Set.Icc (-B) B
    · exact hK_ne r ⟨hB, hnot⟩ hHr
    · have hgt : B < |r| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hB
        rcases hB with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hpos := hlarge δ hδp hδle r (lt_of_le_of_lt (le_max_left _ _) hgt)
      have hev0 : P.eval r + δ * Q.eval r = 0 := by simpa [H] using hHr
      rw [hev0, zero_div] at hpos
      exact lt_irrefl 0 hpos
  let cnt : ∀ y : {x // x ∈ S}, ℕ := fun y =>
    (H.roots.filter (fun x => x ∈ Set.Ioo (y.1 - ε y.1 y.2) (y.1 + ε y.1 y.2))).card
  have hsum_eq : ∑ y ∈ S.attach, cnt y = H.roots.card := by
    have hpart : ∀ r : ℝ, r ∈ H.roots →
        (∑ y ∈ S.attach, if r ∈ Set.Ioo (y.1 - ε y.1 y.2) (y.1 + ε y.1 y.2) then 1 else 0) = 1 := by
      intro r hr
      have hU := hall_in_U r hr
      obtain ⟨y0, hy0, hry0⟩ := Set.mem_iUnion₂.mp hU
      rw [Finset.sum_eq_single y0]
      · simp [hry0]
      · intro y hy hne
        have hdis := hdisj y.1 y.2 y0.1 y0.2 (fun h => hne (Subtype.ext h))
        have : r ∉ Set.Ioo (y.1 - ε y.1 y.2) (y.1 + ε y.1 y.2) :=
          Set.disjoint_right.mp hdis hry0
        simp [this]
      · intro h; exact (h hy0).elim
    have hfc : ∀ (s : Multiset ℝ) (q : ℝ → Prop) [DecidablePred q],
        (s.filter q).card = (s.map fun r => if q r then 1 else 0).sum := by
      intro s q _
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        by_cases ha : q a <;> simp [Multiset.filter_cons_of_pos, Multiset.filter_cons_of_neg, ha, ih] <;> omega
    calc
      ∑ y ∈ S.attach, cnt y
          = ∑ y ∈ S.attach, (H.roots.map fun r =>
              if r ∈ Set.Ioo (y.1 - ε y.1 y.2) (y.1 + ε y.1 y.2) then 1 else 0).sum :=
            Finset.sum_congr rfl fun y _ => hfc H.roots _
      _ = (H.roots.map fun r => ∑ y ∈ S.attach,
              if r ∈ Set.Ioo (y.1 - ε y.1 y.2) (y.1 + ε y.1 y.2) then 1 else 0).sum :=
            (Multiset.sum_map_sum).symm
      _ = (H.roots.map fun _ => 1).sum := by
            congr 1; exact Multiset.map_congr rfl fun r hr => hpart r hr
      _ = H.roots.card := by simp
  have hside_le : ∀ (y : {x // x ∈ S}),
      (H.roots.filter (fun x => x ∈ Set.Ioo (y.1 - ε y.1 y.2) y.1)).card ≤ 1 ∧
      (H.roots.filter (fun x => x ∈ Set.Ioo y.1 (y.1 + ε y.1 y.2))).card ≤ 1 ∧
      ((∀ x ∈ Set.Ioo (y.1 - ε y.1 y.2) y.1, 0 < P.eval x / Q.eval x) →
        (H.roots.filter (fun x => x ∈ Set.Ioo (y.1 - ε y.1 y.2) y.1)).card = 0) ∧
      ((∀ x ∈ Set.Ioo y.1 (y.1 + ε y.1 y.2), 0 < P.eval x / Q.eval x) →
        (H.roots.filter (fun x => x ∈ Set.Ioo y.1 (y.1 + ε y.1 y.2))).card = 0) := by
    intro y
    have hQy := fun x (hx : |x - y.1| ≤ ε y.1 y.2) => hε_Q y.1 y.2 x hx
    have hWy := fun x (hx : |x - y.1| ≤ ε y.1 y.2) (hne : x ≠ y.1) => hε_W y.1 y.2 x hx hne
    have hdiff_side : ∀ a b, a ≤ b → (∀ x ∈ Set.Icc a b, |x - y.1| ≤ ε y.1 y.2) →
        (∀ x ∈ Set.Ioo a b, x ≠ y.1) →
        (H.roots.filter (fun x => x ∈ Set.Ioo a b)).card ≤ 1 := by
      intro a b hab hIcc hne
      have hmono : StrictMonoOn (fun x => P.eval x / Q.eval x) (Set.Icc a b) ∨
          StrictAntiOn (fun x => P.eval x / Q.eval x) (Set.Icc a b) := by
        apply r2678_strict_mono_or_anti_of_deriv_ne_zero
        · intro x hx
          have hd := r2678_ratio_hasDerivAt (P := P) (Q := Q) (hQy x (hIcc x hx))
          simpa [hd.deriv] using hd
        · have hce : ContinuousOn (fun x =>
              (P.derivative.eval x * Q.eval x - P.eval x * Q.derivative.eval x) /
                (Q.eval x) ^ 2) (Set.Ioo a b) := by
            intro x hx
            have hq := hQy x (hIcc x (Set.Ioo_subset_Icc_self hx))
            exact (((P.derivative.continuous.mul Q.continuous).sub
              (P.continuous.mul Q.derivative.continuous)).continuousAt.div
              (Q.continuous.pow 2).continuousAt (pow_ne_zero 2 hq)).continuousWithinAt
          exact hce.congr fun x hx =>
            (r2678_ratio_hasDerivAt (P := P) (Q := Q) (hQy x (hIcc x (Set.Ioo_subset_Icc_self hx)))).deriv
        · intro x hx
          have hq := hQy x (hIcc x (Set.Ioo_subset_Icc_self hx))
          rw [(r2678_ratio_hasDerivAt (P := P) (Q := Q) hq).deriv]
          exact div_ne_zero (hWy x (hIcc x (Set.Ioo_subset_Icc_self hx)) (hne x hx)) (pow_ne_zero 2 hq)
      exact r2678_card_roots_in_side hab (fun x hx => hQy x (hIcc x hx)) hmono
        (fun x hx => hWy x (hIcc x (Set.Ioo_subset_Icc_self hx)) (hne x hx)) hHne
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hdiff_side _ _ (by linarith [hε_pos y.1 y.2])
        (fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2, hε_pos y.1 y.2]⟩)
        (fun x hx => ne_of_lt hx.2)
    · exact hdiff_side _ _ (by linarith [hε_pos y.1 y.2])
        (fun x hx => abs_le.mpr ⟨by linarith [hx.1, hε_pos y.1 y.2], by linarith [hx.2]⟩)
        (fun x hx => ne_of_gt hx.1)
    · intro hpos
      have hemp : H.roots.filter (fun x => x ∈ Set.Ioo (y.1 - ε y.1 y.2) y.1) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro r hr hmem
        have hHr : P.eval r + δ * Q.eval r = 0 := by simpa [H] using (Polynomial.mem_roots hHne).mp hr
        have hQr := hQy r (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2, hε_pos y.1 y.2]⟩)
        have hpr := hpos r hmem
        have : P.eval r / Q.eval r = -δ := by field_simp [hQr]; linarith
        linarith
      rw [hemp]; exact Multiset.card_zero
    · intro hpos
      have hemp : H.roots.filter (fun x => x ∈ Set.Ioo y.1 (y.1 + ε y.1 y.2)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro r hr hmem
        have hHr : P.eval r + δ * Q.eval r = 0 := by simpa [H] using (Polynomial.mem_roots hHne).mp hr
        have hQr := hQy r (abs_le.mpr ⟨by linarith [hmem.1, hε_pos y.1 y.2], by linarith [hmem.2]⟩)
        have hpr := hpos r hmem
        have : P.eval r / Q.eval r = -δ := by field_simp [hQr]; linarith
        linarith
      rw [hemp]; exact Multiset.card_zero
  have hcnt_split : ∀ y : {x // x ∈ S},
      cnt y = (H.roots.filter (fun x => x ∈ Set.Ioo (y.1 - ε y.1 y.2) y.1)).card +
              (H.roots.filter (fun x => x ∈ Set.Ioo y.1 (y.1 + ε y.1 y.2))).card := by
    intro y
    have hny : y.1 ∉ H.roots := by
      intro hmem
      have hHy : H.eval y.1 = 0 := (Polynomial.mem_roots hHne).mp hmem
      have hPy : P.eval y.1 = 0 := (Polynomial.mem_roots hPne).mp (Multiset.mem_toFinset.mp y.2)
      have hQy : Q.eval y.1 ≠ 0 := hε_Q y.1 y.2 y.1 (by simp [(hε_pos y.1 y.2).le])
      simp [H, hPy] at hHy
      exact hQy (hHy.resolve_left hδp.ne')
    dsimp [cnt]
    have heq : H.roots.filter (fun x => x ∈ Set.Ioo (y.1 - ε y.1 y.2) (y.1 + ε y.1 y.2)) =
        H.roots.filter (fun x => x ∈ Set.Ioo (y.1 - ε y.1 y.2) y.1) +
        H.roots.filter (fun x => x ∈ Set.Ioo y.1 (y.1 + ε y.1 y.2)) := by
      ext r
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      by_cases hrr : r = y.1
      · subst r; simp [hny]
      · by_cases h1 : r ∈ Set.Ioo (y.1 - ε y.1 y.2) y.1
        · have h2 : r ∉ Set.Ioo y.1 (y.1 + ε y.1 y.2) := fun h => by linarith [h1.2, h.1]
          have h3 : r ∈ Set.Ioo (y.1 - ε y.1 y.2) (y.1 + ε y.1 y.2) :=
            ⟨h1.1, by linarith [h1.2, hε_pos y.1 y.2]⟩
          simp [h1, h2, h3]
        · by_cases h2 : r ∈ Set.Ioo y.1 (y.1 + ε y.1 y.2)
          · have h3 : r ∈ Set.Ioo (y.1 - ε y.1 y.2) (y.1 + ε y.1 y.2) :=
              ⟨by linarith [h2.1, hε_pos y.1 y.2], h2.2⟩
            simp [h1, h2, h3]
          · have h3 : r ∉ Set.Ioo (y.1 - ε y.1 y.2) (y.1 + ε y.1 y.2) := by
              intro h
              rcases lt_or_gt_of_ne hrr with hl | hg
              · exact h1 ⟨h.1, hl⟩
              · exact h2 ⟨hg, h.2⟩
            simp [h1, h2, h3]
    rw [heq, Multiset.card_add]
  have hcnt_le_mult : ∀ y : {x // x ∈ S}, cnt y ≤ P.rootMultiplicity y.1 := by
    intro y
    have hsp_y := hside_le y
    rw [hcnt_split y]
    have hpos_m : 0 < P.rootMultiplicity y.1 :=
      (Polynomial.rootMultiplicity_pos hPne).mpr
        ((Polynomial.mem_roots hPne).mp (Multiset.mem_toFinset.mp y.2))
    by_cases hm1 : P.rootMultiplicity y.1 = 1
    · rw [hm1]
      rcases lt_or_gt_of_ne (hs_ne y.1 y.2) with hsneg | hspos
      · have hleft : ∀ x ∈ Set.Ioo (y.1 - ε y.1 y.2) y.1, 0 < P.eval x / Q.eval x := by
          intro x hx
          have hs' := hε_sign y.1 y.2 x
            (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2, hε_pos y.1 y.2]⟩) (ne_of_lt hx.2)
          rw [hm1, pow_one] at hs'
          have hden : (x - y.1) * s y.1 y.2 > 0 := mul_pos_of_neg_of_neg (by linarith [hx.2]) hsneg
          exact (div_pos_iff_of_pos_right hden).mp hs'
        rw [hsp_y.2.2.1 hleft, zero_add]; exact hsp_y.2.1
      · have hright : ∀ x ∈ Set.Ioo y.1 (y.1 + ε y.1 y.2), 0 < P.eval x / Q.eval x := by
          intro x hx
          have hs' := hε_sign y.1 y.2 x
            (abs_le.mpr ⟨by linarith [hx.1, hε_pos y.1 y.2], by linarith [hx.2]⟩) (ne_of_gt hx.1)
          rw [hm1, pow_one] at hs'
          have hden : (x - y.1) * s y.1 y.2 > 0 := mul_pos (by linarith [hx.1]) hspos
          exact (div_pos_iff_of_pos_right hden).mp hs'
        rw [hsp_y.2.2.2 hright, add_zero]; exact hsp_y.1
    · omega
  have hcnt_eq_mult : ∀ y : {x // x ∈ S}, cnt y = P.rootMultiplicity y.1 := by
    have hsum_mult : ∑ y ∈ S.attach, P.rootMultiplicity y.1 = d := by
      simpa using (Finset.sum_attach S (fun y => P.rootMultiplicity y)).trans hPcard
    have htot : ∑ y ∈ S.attach, cnt y = ∑ y ∈ S.attach, P.rootMultiplicity y.1 := by
      rw [hsum_eq, hHcard, hsum_mult]
    intro y
    by_contra hne
    have hlt : cnt y < P.rootMultiplicity y.1 := lt_of_le_of_ne (hcnt_le_mult y) hne
    have hsum_lt : ∑ z ∈ S.attach, cnt z < ∑ z ∈ S.attach, P.rootMultiplicity z.1 :=
      Finset.sum_lt_sum (fun z _ => hcnt_le_mult z) ⟨y, Finset.mem_attach _ _, hlt⟩
    linarith
  let y0 : {x // x ∈ S} := ⟨x0, hx0S⟩
  have hcnt_y0 : cnt y0 = P.rootMultiplicity x0 := hcnt_eq_mult y0
  have hle2 : P.rootMultiplicity x0 ≤ 2 := by
    rw [← hcnt_y0, hcnt_split y0]
    exact Nat.add_le_add (hside_le y0).1 (hside_le y0).2.1
  refine ⟨hle2, fun hm2 => ?_⟩
  have hs_neg : s x0 hx0S < 0 := by
    by_contra! hge
    have hspos : 0 < s x0 hx0S := lt_of_le_of_ne hge (hs_ne x0 hx0S).symm
    have hleft : ∀ x ∈ Set.Ioo (x0 - ε x0 hx0S) x0, 0 < P.eval x / Q.eval x := by
      intro x hx
      have hs' := hε_sign x0 hx0S x
        (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2, hε_pos x0 hx0S]⟩) (ne_of_lt hx.2)
      rw [hm2] at hs'
      have hden : 0 < (x - x0) ^ 2 * s x0 hx0S := mul_pos (sq_pos_of_ne_zero (by linarith [hx.2])) hspos
      exact (div_pos_iff_of_pos_right hden).mp hs'
    have hright : ∀ x ∈ Set.Ioo x0 (x0 + ε x0 hx0S), 0 < P.eval x / Q.eval x := by
      intro x hx
      have hs' := hε_sign x0 hx0S x
        (abs_le.mpr ⟨by linarith [hx.1, hε_pos x0 hx0S], by linarith [hx.2]⟩) (ne_of_gt hx.1)
      rw [hm2] at hs'
      have hden : 0 < (x - x0) ^ 2 * s x0 hx0S := mul_pos (sq_pos_of_ne_zero (by linarith [hx.1])) hspos
      exact (div_pos_iff_of_pos_right hden).mp hs'
    have hc0 : cnt y0 = 0 := by
      rw [hcnt_split y0, (hside_le y0).2.2.1 hleft, (hside_le y0).2.2.2 hright]
    omega
  refine ⟨ε x0 hx0S, hε_pos x0 hx0S, fun x hx hne => ?_⟩
  have hs' := hε_sign x0 hx0S x hx hne
  rw [hm2] at hs'
  have hden : (x - x0) ^ 2 * s x0 hx0S < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hs_neg
  exact (div_pos_iff.mp hs').elim (fun ⟨_, hp⟩ => (not_lt_of_ge hp.le hden).elim) (fun ⟨hn, _⟩ => hn)

-- === MODULE: M04_Obreschkoff.lean ===
lemma r2678_same_sign_on_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b)) (hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < f x) ∨ (∀ x ∈ Set.Ioo a b, f x < 0) := by
  by_cases hne_Ioo : (Set.Ioo a b).Nonempty
  · obtain ⟨x0, hx0⟩ := hne_Ioo
    rcases lt_or_gt_of_ne (hne x0 hx0) with hneg | hpos
    · right; intro x hx; by_contra! hge
      have hgt : 0 < f x := lt_of_le_of_ne hge (hne x hx).symm
      have hsub : Set.uIcc x0 x ⊆ Set.Ioo a b := fun t ht =>
        ⟨lt_of_lt_of_le (lt_min hx0.1 hx.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hx0.2 hx.2)⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (hcont.mono hsub)
        (Set.mem_uIcc_of_le hneg.le hgt.le)
      exact hne z (hsub hz) hz0
    · left; intro x hx; by_contra! hle
      have hlt : f x < 0 := lt_of_le_of_ne hle (hne x hx)
      have hsub : Set.uIcc x x0 ⊆ Set.Ioo a b := fun t ht =>
        ⟨lt_of_lt_of_le (lt_min hx.1 hx0.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hx.2 hx0.2)⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (hcont.mono hsub)
        (Set.mem_uIcc_of_le hlt.le hpos.le)
      exact hne z (hsub hz) hz0
  · left; intro x hx; exact (hne_Ioo ⟨x, hx⟩).elim

lemma r2678_monic_ratio_pos_outside {d : ℕ} {f g : Polynomial ℝ}
    (hf : f.Monic) (hfd : f.natDegree = d) (hfsp : f.Splits)
    (hg : g.Monic) (hgd : g.natDegree = d) (hgsp : g.Splits)
    {x : ℝ}
    (hout : (∀ r ∈ f.roots, x < r) ∧ (∀ r ∈ g.roots, x < r) ∨
            (∀ r ∈ f.roots, r < x) ∧ (∀ r ∈ g.roots, r < x)) :
    0 < f.eval x / g.eval x := by
  have hfe : f.eval x = (f.roots.map (x - ·)).prod := by
    have := hfsp.eval_eq_prod_roots x; rwa [hf.leadingCoeff, one_mul] at this
  have hge : g.eval x = (g.roots.map (x - ·)).prod := by
    have := hgsp.eval_eq_prod_roots x; rwa [hg.leadingCoeff, one_mul] at this
  have hfcard : f.roots.card = d := by rw [← hfsp.natDegree_eq_card_roots, hfd]
  have hgcard : g.roots.card = d := by rw [← hgsp.natDegree_eq_card_roots, hgd]
  rw [hfe, hge]
  rcases hout with ⟨hf_gt, hg_gt⟩ | ⟨hf_lt, hg_lt⟩
  · have hpos_neg : ∀ (s : Multiset ℝ), (∀ r ∈ s, x < r) →
        0 < (-1 : ℝ) ^ s.card * (s.map (x - ·)).prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons r s ih =>
        simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons]
        have h1 : 0 < (-1 : ℝ) * (x - r) := by linarith [hs r (by simp)]
        have h2 := ih (fun t ht => hs t (by simp [ht]))
        have : (-1 : ℝ) ^ s.card * -1 * ((x - r) * (s.map (x - ·)).prod) =
            ((-1 : ℝ) * (x - r)) * ((-1 : ℝ) ^ s.card * (s.map (x - ·)).prod) := by ring
        rw [this]; exact mul_pos h1 h2
    have h1 := hpos_neg f.roots hf_gt
    have h2 := hpos_neg g.roots hg_gt
    rw [hfcard] at h1; rw [hgcard] at h2
    rw [← mul_div_mul_left _ _ (pow_ne_zero d (by norm_num : (-1 : ℝ) ≠ 0))]
    exact div_pos h1 h2
  · have hpos_id : ∀ (s : Multiset ℝ), (∀ r ∈ s, r < x) → 0 < (s.map (x - ·)).prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons r s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact mul_pos (by linarith [hs r (by simp)]) (ih (fun t ht => hs t (by simp [ht])))
    exact div_pos (hpos_id f.roots hf_lt) (hpos_id g.roots hg_lt)

lemma r2678_no_shared_zero_of_coprime {f g : Polynomial ℝ} (hcop : IsCoprime f g) (p : ℝ) :
    ¬ (f.eval p = 0 ∧ g.eval p = 0) := fun ⟨h1, h2⟩ => by
  have hd := Polynomial.natDegree_eq_zero_of_isUnit
    (hcop.isUnit_of_dvd' (Polynomial.dvd_iff_isRoot.mpr h1) (Polynomial.dvd_iff_isRoot.mpr h2))
  simp at hd

lemma r2678_card_filter_le_succ_of_interlace {d : ℕ} (a b : Fin d → ℝ)
    (hstep : ∀ j1 j2 : Fin d, j1.val + 1 = j2.val → b j1 ≤ a j2) (x : ℝ) :
    ((Multiset.ofList (List.ofFn a)).filter (· ≤ x)).card ≤
    ((Multiset.ofList (List.ofFn b)).filter (· ≤ x)).card + 1 := by
  have hcard : ∀ (c : Fin d → ℝ),
      ((Multiset.ofList (List.ofFn c)).filter (· ≤ x)).card =
        (Finset.univ.filter fun j : Fin d => c j ≤ x).card := fun c => by
    have h1 : Multiset.ofList (List.ofFn c) = (Finset.univ : Finset (Fin d)).val.map c := by
      rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl
    rw [h1, Multiset.filter_map, Multiset.card_map]; rfl
  rw [hcard a, hcard b]
  let Sa := Finset.univ.filter fun j : Fin d => a j ≤ x
  let Sb := Finset.univ.filter fun j : Fin d => b j ≤ x
  by_cases hd0 : d = 0
  · subst d; simp
  let z0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
  have hsub : (Sa.erase z0).image (fun j : Fin d => (⟨j.val - 1, by omega⟩ : Fin d)) ⊆ Sb := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hstep ⟨j.val - 1, by omega⟩ j (by dsimp; omega)).trans (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2⟩
  have hinj : Set.InjOn (fun j : Fin d => (⟨j.val - 1, by omega⟩ : Fin d)) (Sa.erase z0 : Set (Fin d)) := by
    intro j1 hj1 j2 hj2 heq
    have h1 : 0 < j1.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hj1).1 (Fin.ext h)
    have h2 : 0 < j2.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hj2).1 (Fin.ext h)
    have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
  have hcard_le : (Sa.erase z0).card ≤ Sb.card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  have her : Sa.card ≤ (Sa.erase z0).card + 1 := by
    by_cases h : z0 ∈ Sa
    · have := Finset.card_erase_of_mem h; have := Finset.card_pos.mpr ⟨z0, h⟩; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  exact her.trans (Nat.add_le_add_right hcard_le 1)

lemma r2678_obreschkoff_count_side {d r : ℕ} (hr : 2 ≤ r) (pts : Fin r → ℝ)
    (hpts_strict : StrictMono pts)
    (negSet : Finset (Fin (r - 1)))
    (P Q : Polynomial ℝ) (hPd : P.natDegree = d) (hPm : P.Monic) (hPsp : P.Splits)
    (hQd : Q.natDegree = d) (hQm : Q.Monic) (hQsp : Q.Splits)
    (hPQcop : IsCoprime P Q)
    (hPQconv : ∀ c : ℝ, 0 < c → (P + Polynomial.C c * Q).Splits)
    (hneg_iff : ∀ k : Fin (r - 1), ∀ x ∈ Set.Ioo (pts ⟨k.val, by omega⟩) (pts ⟨k.val + 1, by omega⟩),
      k ∈ negSet ↔ P.eval x / Q.eval x < 0)
    (hPQout : ∀ x : ℝ, (x < pts ⟨0, by omega⟩ ∨ pts ⟨r - 1, by omega⟩ < x) → 0 < P.eval x / Q.eval x)
    (i : Fin r) (hPi : P.eval (pts i) = 0) :
    (if h : 0 < i.val then
      (if (⟨i.val - 1, by omega⟩ : Fin (r - 1)) ∈ negSet then 1 else 0) else 0) +
    (if h : i.val + 1 < r then
      (if (⟨i.val, by omega⟩ : Fin (r - 1)) ∈ negSet then 1 else 0) else 0) =
    P.rootMultiplicity (pts i) := by
  let u : Fin (r - 1) → ℝ := fun k => pts ⟨k.val, by omega⟩
  let v : Fin (r - 1) → ℝ := fun k => pts ⟨k.val + 1, by omega⟩
  have huv : ∀ k : Fin (r - 1), u k < v k := fun k =>
    hpts_strict (show (⟨k.val, by omega⟩ : Fin r) < ⟨k.val + 1, by omega⟩ by simp)
  have hQpi : Q.eval (pts i) ≠ 0 := fun h => r2678_no_shared_zero_of_coprime hPQcop _ ⟨hPi, h⟩
  obtain ⟨ε, hε, s, hs, hsign⟩ := r2678_ratio_sign_near_root P Q hPm.ne_zero (pts i) hQpi
  have hpert := r2678_mult_le_two_of_perturb P Q hPd (by rw [hPm.leadingCoeff]; norm_num) hPsp
    hQd (by rw [hQm.leadingCoeff]; norm_num) hPQcop 1 one_pos
    (fun δ hδ _ => by rw [hPm.leadingCoeff, hQm.leadingCoeff]; linarith)
    (fun δ hδ _ => hPQconv δ hδ) (pts i) hPi
  have hpos_m : 0 < P.rootMultiplicity (pts i) := (Polynomial.rootMultiplicity_pos hPm.ne_zero).mpr hPi
  have hleft_pt : ∃ xL : ℝ, xL < pts i ∧ |xL - pts i| ≤ ε ∧
      (if h : 0 < i.val then xL ∈ Set.Ioo (u ⟨i.val - 1, by omega⟩) (v ⟨i.val - 1, by omega⟩)
       else xL < pts ⟨0, by omega⟩) := by
    by_cases hi0 : 0 < i.val
    · let kL : Fin (r - 1) := ⟨i.val - 1, by omega⟩
      have hvkL : v kL = pts i := congrArg pts (Fin.ext (by change i.val - 1 + 1 = i.val; omega))
      let δL := min ((v kL - u kL) / 2) (ε / 2)
      have hδL : 0 < δL := lt_min (half_pos (sub_pos.mpr (huv kL))) (half_pos hε)
      refine ⟨pts i - δL, by linarith, ?_, ?_⟩
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδL]; linarith [min_le_right ((v kL - u kL) / 2) (ε / 2)]
      · rw [dif_pos hi0]; exact ⟨by linarith [min_le_left ((v kL - u kL) / 2) (ε / 2)], by linarith [hvkL]⟩
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      refine ⟨pts i - ε / 2, by linarith, ?_, ?_⟩
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]; linarith
      · rw [dite_eq_right hi0, ← hi_eq]; linarith
  have hright_pt : ∃ xR : ℝ, pts i < xR ∧ |xR - pts i| ≤ ε ∧
      (if h : i.val + 1 < r then xR ∈ Set.Ioo (u ⟨i.val, by omega⟩) (v ⟨i.val, by omega⟩)
       else pts ⟨r - 1, by omega⟩ < xR) := by
    by_cases hir : i.val + 1 < r
    · let kR : Fin (r - 1) := ⟨i.val, by omega⟩
      have hukR : u kR = pts i := rfl
      let δR := min ((v kR - u kR) / 2) (ε / 2)
      have hδR : 0 < δR := lt_min (half_pos (sub_pos.mpr (huv kR))) (half_pos hε)
      refine ⟨pts i + δR, by linarith, ?_, ?_⟩
      · rw [add_sub_cancel_left, abs_of_pos hδR]; linarith [min_le_right ((v kR - u kR) / 2) (ε / 2)]
      · rw [dite_eq_left hir]; exact ⟨by linarith [hukR], by linarith [min_le_left ((v kR - u kR) / 2) (ε / 2)]⟩
    · have hi_eq : i = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      refine ⟨pts i + ε / 2, by linarith, ?_, ?_⟩
      · rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
      · rw [dite_eq_right hir, ← hi_eq]; linarith
  obtain ⟨xL, hxL_lt, hxL_ε, hxL_in⟩ := hleft_pt
  obtain ⟨xR, hxR_gt, hxR_ε, hxR_in⟩ := hright_pt
  by_cases hm2 : P.rootMultiplicity (pts i) = 2
  · rw [hm2]
    obtain ⟨ε2, hε2, hneg2⟩ := hpert.2 hm2
    have hsign_of_neg : s < 0 := by
      let x' := pts i + min ε ε2
      have hne' : x' ≠ pts i := by dsimp [x']; linarith [lt_min hε hε2]
      have h1 := hsign x' (by dsimp [x']; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact min_le_left _ _) hne'
      have h2 := hneg2 x' (by dsimp [x']; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact min_le_right _ _) hne'
      rw [hm2] at h1
      by_contra! hge
      linarith [(div_pos_iff_of_pos_right (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne'))
        (lt_of_le_of_ne hge hs.symm))).mp h1]
    have hxL_neg : P.eval xL / Q.eval xL < 0 := by
      have h1 := hsign xL hxL_ε (ne_of_lt hxL_lt); rw [hm2] at h1
      have hden : (xL - pts i) ^ 2 * s < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith)) hsign_of_neg
      exact (div_pos_iff.mp h1).elim (fun ⟨_, hp⟩ => (not_lt_of_ge hp.le hden).elim) (fun ⟨hn, _⟩ => hn)
    have hxR_neg : P.eval xR / Q.eval xR < 0 := by
      have h1 := hsign xR hxR_ε (ne_of_gt hxR_gt); rw [hm2] at h1
      have hden : (xR - pts i) ^ 2 * s < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith)) hsign_of_neg
      exact (div_pos_iff.mp h1).elim (fun ⟨_, hp⟩ => (not_lt_of_ge hp.le hden).elim) (fun ⟨hn, _⟩ => hn)
    have hi0 : 0 < i.val := by
      by_contra h; rw [dif_neg h] at hxL_in; linarith [hPQout xL (Or.inl hxL_in)]
    have hir : i.val + 1 < r := by
      by_contra h; rw [dif_neg h] at hxR_in; linarith [hPQout xR (Or.inr hxR_in)]
    rw [dif_pos hi0] at hxL_in ⊢; rw [dif_pos hir] at hxR_in ⊢
    rw [if_pos ((hneg_iff _ xL hxL_in).mpr hxL_neg), if_pos ((hneg_iff _ xR hxR_in).mpr hxR_neg)]
  · have hm1 : P.rootMultiplicity (pts i) = 1 := by omega
    rw [hm1]
    have hsL := hsign xL hxL_ε (ne_of_lt hxL_lt); have hsR := hsign xR hxR_ε (ne_of_gt hxR_gt)
    rw [hm1, pow_one] at hsL hsR
    rcases lt_or_gt_of_ne hs with hsneg | hspos
    · have hxL_pos : 0 < P.eval xL / Q.eval xL :=
        (div_pos_iff_of_pos_right (mul_pos_of_neg_of_neg (by linarith) hsneg)).mp hsL
      have hxR_neg : P.eval xR / Q.eval xR < 0 :=
        (div_pos_iff.mp hsR).elim (fun ⟨_, hp⟩ => (not_lt_of_ge hp.le (mul_neg_of_pos_of_neg (by linarith) hsneg)).elim) (fun ⟨hn, _⟩ => hn)
      have hir : i.val + 1 < r := by
        by_contra h; rw [dif_neg h] at hxR_in; linarith [hPQout xR (Or.inr hxR_in)]
      rw [dif_pos hir] at hxR_in ⊢; rw [if_pos ((hneg_iff _ xR hxR_in).mpr hxR_neg)]
      by_cases hi0 : 0 < i.val
      · rw [dif_pos hi0] at hxL_in ⊢
        rw [if_neg (fun hm => not_lt_of_ge hxL_pos.le ((hneg_iff _ xL hxL_in).mp hm))]
      · rw [dif_neg hi0]
    · have hxL_neg : P.eval xL / Q.eval xL < 0 :=
        (div_pos_iff.mp hsL).elim (fun ⟨_, hp⟩ => (not_lt_of_ge hp.le (mul_neg_of_neg_of_pos (by linarith) hspos)).elim) (fun ⟨hn, _⟩ => hn)
      have hxR_pos : 0 < P.eval xR / Q.eval xR :=
        (div_pos_iff_of_pos_right (mul_pos (by linarith) hspos)).mp hsR
      have hi0 : 0 < i.val := by
        by_contra h; rw [dif_neg h] at hxL_in; linarith [hPQout xL (Or.inl hxL_in)]
      rw [dif_pos hi0] at hxL_in ⊢; rw [if_pos ((hneg_iff _ xL hxL_in).mpr hxL_neg)]
      by_cases hir : i.val + 1 < r
      · rw [dif_pos hir] at hxR_in ⊢
        rw [if_neg (fun hm => not_lt_of_ge hxR_pos.le ((hneg_iff _ xR hxR_in).mp hm))]
      · rw [dif_neg hir]

lemma r2678_obreschkoff_coprime {d : ℕ} (f g : Polynomial ℝ)
    (hf : f.Monic) (hfd : f.natDegree = d) (hfsp : f.Splits)
    (hg : g.Monic) (hgd : g.natDegree = d) (hgsp : g.Splits)
    (hcop : IsCoprime f g)
    (hconv : ∀ c : ℝ, 0 < c → (f + Polynomial.C c * g).Splits) :
    ∀ x : ℝ, (f.roots.filter (· ≤ x)).card ≤ (g.roots.filter (· ≤ x)).card + 1 := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    have hf0 : f.roots = 0 := Multiset.card_eq_zero.mp (by rw [← hfsp.natDegree_eq_card_roots, hfd])
    rw [hf0]; simp
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hfne : f ≠ 0 := hf.ne_zero
  have hgne : g ≠ 0 := hg.ne_zero
  let S : Finset ℝ := (f * g).roots.toFinset
  have hS_mem : ∀ p : ℝ, p ∈ S ↔ f.eval p = 0 ∨ g.eval p = 0 := fun p => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hfne hgne),
      Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]
  let L : List ℝ := S.sort (· ≤ ·)
  let r : ℕ := L.length
  let pts : Fin r → ℝ := fun i => L.get i
  have hpts_strict : StrictMono pts := fun i j hij =>
    lt_of_le_of_ne ((List.sortedLE_iff_pairwise.mpr (S.pairwise_sort (· ≤ ·))).monotone_get hij.le)
      (fun h => hij.ne (List.nodup_iff_injective_get.mp (S.sort_nodup (· ≤ ·)) h))
  have hpts_mem : ∀ p : ℝ, p ∈ S ↔ ∃ i : Fin r, pts i = p := fun p =>
    ⟨fun hp => List.mem_iff_get.mp ((S.mem_sort (· ≤ ·)).mpr hp),
     fun ⟨i, hi⟩ => hi ▸ (S.mem_sort (· ≤ ·)).mp (List.get_mem L i)⟩
  have hr_ge2 : 2 ≤ r := by
    obtain ⟨pf, hpf⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [← hfsp.natDegree_eq_card_roots, hfd]; exact hdpos)
    obtain ⟨pg, hpg⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [← hgsp.natDegree_eq_card_roots, hgd]; exact hdpos)
    have hne : pf ≠ pg := fun h => r2678_no_shared_zero_of_coprime hcop pf
      ⟨(Polynomial.mem_roots hfne).mp hpf, h ▸ (Polynomial.mem_roots hgne).mp hpg⟩
    have hsc : 2 ≤ S.card := Finset.one_lt_card.mpr
      ⟨pf, (hS_mem pf).mpr (Or.inl ((Polynomial.mem_roots hfne).mp hpf)),
       pg, (hS_mem pg).mpr (Or.inr ((Polynomial.mem_roots hgne).mp hpg)), hne⟩
    have : L.length = S.card := S.length_sort (· ≤ ·)
    omega
  let u : Fin (r - 1) → ℝ := fun k => pts ⟨k.val, by omega⟩
  let v : Fin (r - 1) → ℝ := fun k => pts ⟨k.val + 1, by omega⟩
  have huv : ∀ k : Fin (r - 1), u k < v k := fun k =>
    hpts_strict (show (⟨k.val, by omega⟩ : Fin r) < ⟨k.val + 1, by omega⟩ by simp)
  have hI_no_root : ∀ (k : Fin (r - 1)) (x : ℝ), x ∈ Set.Ioo (u k) (v k) →
      f.eval x ≠ 0 ∧ g.eval x ≠ 0 := fun k x hx => by
    have hnot : x ∉ S := fun hmem => by
      obtain ⟨i, rfl⟩ := (hpts_mem x).mp hmem
      have h1 : k.val < i.val := by
        by_contra! hle; exact not_lt_of_ge (hpts_strict.monotone (show i ≤ ⟨k.val, by omega⟩ from hle)) hx.1
      have h2 : i.val < k.val + 1 := by
        by_contra! hle; exact not_lt_of_ge (hpts_strict.monotone (show (⟨k.val + 1, by omega⟩ : Fin r) ≤ i from hle)) hx.2
      omega
    exact not_or.mp ((hS_mem x).not.mp hnot)
  have hI_sign : ∀ k : Fin (r - 1),
      (∀ x ∈ Set.Ioo (u k) (v k), f.eval x / g.eval x < 0) ∨
      (∀ x ∈ Set.Ioo (u k) (v k), 0 < f.eval x / g.eval x) := fun k =>
    (r2678_same_sign_on_Ioo
      (fun x hx => (f.continuous.continuousAt.div g.continuous.continuousAt (hI_no_root k x hx).2).continuousWithinAt)
      (fun x hx => div_ne_zero (hI_no_root k x hx).1 (hI_no_root k x hx).2)).symm
  let negSet : Finset (Fin (r - 1)) := Finset.univ.filter fun k =>
    ∀ x ∈ Set.Ioo (u k) (v k), f.eval x / g.eval x < 0
  have hneg_iff : ∀ k : Fin (r - 1), k ∈ negSet ↔
      ∀ x ∈ Set.Ioo (u k) (v k), f.eval x / g.eval x < 0 := fun k => by simp [negSet]
  have hneg_iff_pt : ∀ k : Fin (r - 1), ∀ x ∈ Set.Ioo (u k) (v k),
      k ∈ negSet ↔ f.eval x / g.eval x < 0 := fun k x hx =>
    ⟨fun h => (hneg_iff k).mp h x hx, fun hneg => (hneg_iff k).mpr <| by
      rcases hI_sign k with h | h
      · exact h
      · exact (not_lt_of_ge (h x hx).le hneg).elim⟩
  have hW_ne : ∀ k ∈ negSet, ∀ x ∈ Set.Ioo (u k) (v k),
      f.derivative.eval x * g.eval x - f.eval x * g.derivative.eval x ≠ 0 := by
    intro k hk x hx hW0
    have hgx := (hI_no_root k x hx).2
    let c : ℝ := -(f.eval x / g.eval x)
    have hc : 0 < c := by linarith [(hneg_iff k).mp hk x hx]
    let P : Polynomial ℝ := f + Polynomial.C c * g
    have hPc : P.coeff d = 1 + c := by
      dsimp [P]; rw [Polynomial.coeff_C_mul,
        show f.coeff d = 1 by rw [← hfd]; exact hf.coeff_natDegree,
        show g.coeff d = 1 by rw [← hgd]; exact hg.coeff_natDegree, mul_one]
    have hP_deg : P.natDegree = d :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((Polynomial.natDegree_add_le _ _).trans (max_le hfd.le ((Polynomial.natDegree_C_mul_le _ _).trans hgd.le)))
        (by rw [hPc]; linarith)
    have hP_lc : P.leadingCoeff = 1 + c := by
      rw [Polynomial.leadingCoeff, hP_deg, hPc]
    have hP_cop : IsCoprime P g := by
      rcases hcop with ⟨a, b, hab⟩; exact ⟨a, b - a * Polynomial.C c, by dsimp [P]; linear_combination hab⟩
    have hPx : P.eval x = 0 := by
      dsimp [P, c]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; field_simp [hgx]; ring
    have hPder : P.derivative.eval x = 0 := by
      have hf_eq : f.eval x = -c * g.eval x := by dsimp [c]; field_simp [hgx]
      rw [hf_eq] at hW0
      exact (by simp [P] : P.derivative.eval x = _).trans
        ((mul_eq_zero.mp (by linarith : (f.derivative.eval x + c * g.derivative.eval x) * g.eval x = 0)).resolve_right hgx)
    have hPne : P ≠ 0 := fun h0 => by simp [h0] at hP_lc; linarith
    have hge2 : 2 ≤ P.rootMultiplicity x := by
      have hpos := (Polynomial.rootMultiplicity_pos hPne).mpr hPx
      by_contra! hlt
      obtain ⟨T, hTeq, hTndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hPne x
      rw [show P.rootMultiplicity x = 1 by omega, pow_one] at hTeq
      apply fun hz => hTndvd (Polynomial.dvd_iff_isRoot.mpr hz)
      rw [hTeq, Polynomial.derivative_mul] at hPder; simpa using hPder
    have hpert1 := r2678_mult_le_two_of_perturb P g hP_deg (by linarith) (hconv c hc)
      hgd (by rw [hg.leadingCoeff]; norm_num) hP_cop 1 one_pos
      (fun δ hδ _ => by rw [hP_lc, hg.leadingCoeff]; linarith)
      (fun δ hδ _ => by
        rw [show P + Polynomial.C δ * g = f + Polynomial.C (c + δ) * g by dsimp [P]; rw [map_add]; ring]
        exact hconv (c + δ) (by linarith)) x hPx
    have hm2 : P.rootMultiplicity x = 2 := le_antisymm hpert1.1 hge2
    obtain ⟨ε1, hε1, hneg1⟩ := hpert1.2 hm2
    obtain ⟨ε2, hε2, hneg2⟩ := (r2678_mult_le_two_of_perturb P (-g) hP_deg (by linarith) (hconv c hc)
      (by rw [Polynomial.natDegree_neg, hgd]) (by rw [Polynomial.leadingCoeff_neg, hg.leadingCoeff]; norm_num)
      hP_cop.neg_right c hc
      (fun δ hδ hδlt => by rw [hP_lc, Polynomial.leadingCoeff_neg, hg.leadingCoeff]; linarith)
      (fun δ hδ hδlt => by
        rw [show P + Polynomial.C δ * (-g) = f + Polynomial.C (c - δ) * g by dsimp [P]; rw [map_sub]; ring]
        exact hconv (c - δ) (by linarith)) x hPx).2 hm2
    let y : ℝ := x + min ε1 ε2
    have h1 := hneg1 y (by dsimp [y]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact min_le_left _ _)
      (by dsimp [y]; linarith [lt_min hε1 hε2])
    have h2 := hneg2 y (by dsimp [y]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact min_le_right _ _)
      (by dsimp [y]; linarith [lt_min hε1 hε2])
    rw [Polynomial.eval_neg, div_neg] at h2; linarith
  have hneg_end : ∀ k ∈ negSet,
      (f.eval (u k) = 0 ∧ g.eval (v k) = 0) ∨ (g.eval (u k) = 0 ∧ f.eval (v k) = 0) := by
    intro k hk
    have huS := (hS_mem (u k)).mp ((hpts_mem (u k)).mpr ⟨⟨k.val, by omega⟩, rfl⟩)
    have hvS := (hS_mem (v k)).mp ((hpts_mem (v k)).mpr ⟨⟨k.val + 1, by omega⟩, rfl⟩)
    rcases huS with hfu | hgu <;> rcases hvS with hfv | hgv
    · exfalso
      have hdc : ∀ x ∈ Set.Icc (u k) (v k), g.eval x ≠ 0 := fun x hx => by
        by_cases h1 : x = u k; · exact h1 ▸ fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨hfu, h⟩
        by_cases h2 : x = v k; · exact h2 ▸ fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨hfv, h⟩
        exact (hI_no_root k x ⟨lt_of_le_of_ne hx.1 (Ne.symm h1), lt_of_le_of_ne hx.2 h2⟩).2
      obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero (huv k)
        (fun x hx => (f.continuous.continuousAt.div g.continuous.continuousAt (hdc x hx)).continuousWithinAt)
        (by simp [hfu, hfv])
      have hdr := (r2678_ratio_hasDerivAt (P := f) (Q := g) (hdc c (Set.Ioo_subset_Icc_self hc))).deriv
      rw [show deriv ((fun x => f.eval x) / fun x => g.eval x) c = deriv (fun x => f.eval x / g.eval x) c from rfl, hdr] at hd
      exact hW_ne k hk c hc ((div_eq_zero_iff.mp hd).resolve_right (pow_ne_zero 2 (hdc c (Set.Ioo_subset_Icc_self hc))))
    · exact Or.inl ⟨hfu, hgv⟩
    · exact Or.inr ⟨hgu, hfv⟩
    · exfalso
      have hdc : ∀ x ∈ Set.Icc (u k) (v k), f.eval x ≠ 0 := fun x hx => by
        by_cases h1 : x = u k; · exact h1 ▸ fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨h, hgu⟩
        by_cases h2 : x = v k; · exact h2 ▸ fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨h, hgv⟩
        exact (hI_no_root k x ⟨lt_of_le_of_ne hx.1 (Ne.symm h1), lt_of_le_of_ne hx.2 h2⟩).1
      obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero (huv k)
        (fun x hx => (g.continuous.continuousAt.div f.continuous.continuousAt (hdc x hx)).continuousWithinAt)
        (by simp [hgu, hgv])
      have hdr := (r2678_ratio_hasDerivAt (P := g) (Q := f) (hdc c (Set.Ioo_subset_Icc_self hc))).deriv
      rw [show deriv ((fun x => g.eval x) / fun x => f.eval x) c = deriv (fun x => g.eval x / f.eval x) c from rfl, hdr] at hd
      have hz := (div_eq_zero_iff.mp hd).resolve_right (pow_ne_zero 2 (hdc c (Set.Ioo_subset_Icc_self hc)))
      exact hW_ne k hk c hc (by linarith)
  have hout : ∀ x : ℝ, (x < pts ⟨0, by omega⟩ ∨ pts ⟨r - 1, by omega⟩ < x) → 0 < f.eval x / g.eval x := by
    intro x hx
    apply r2678_monic_ratio_pos_outside hf hfd hfsp hg hgd hgsp
    rcases hx with hl | hr
    · left; refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · obtain ⟨i, rfl⟩ := (hpts_mem q).mp ((hS_mem q).mpr (Or.inl ((Polynomial.mem_roots hfne).mp hq)))
        exact lt_of_lt_of_le hl (hpts_strict.monotone (show (⟨0, by omega⟩ : Fin r) ≤ i from Nat.zero_le _))
      · obtain ⟨i, rfl⟩ := (hpts_mem q).mp ((hS_mem q).mpr (Or.inr ((Polynomial.mem_roots hgne).mp hq)))
        exact lt_of_lt_of_le hl (hpts_strict.monotone (show (⟨0, by omega⟩ : Fin r) ≤ i from Nat.zero_le _))
    · right; refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · obtain ⟨i, rfl⟩ := (hpts_mem q).mp ((hS_mem q).mpr (Or.inl ((Polynomial.mem_roots hfne).mp hq)))
        exact lt_of_le_of_lt (hpts_strict.monotone (show i ≤ ⟨r - 1, by omega⟩ by change i.val ≤ r - 1; omega)) hr
      · obtain ⟨i, rfl⟩ := (hpts_mem q).mp ((hS_mem q).mpr (Or.inr ((Polynomial.mem_roots hgne).mp hq)))
        exact lt_of_le_of_lt (hpts_strict.monotone (show i ≤ ⟨r - 1, by omega⟩ by change i.val ≤ r - 1; omega)) hr
  have hneg_card : negSet.card = d := by
    let H : Polynomial ℝ := f + Polynomial.C 1 * g
    have hHdeg : H.natDegree = d := by
      have hc : H.coeff d = 2 := by
        dsimp [H]; rw [Polynomial.coeff_C_mul,
          show f.coeff d = 1 by rw [← hfd]; exact hf.coeff_natDegree,
          show g.coeff d = 1 by rw [← hgd]; exact hg.coeff_natDegree]; norm_num
      exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((Polynomial.natDegree_add_le _ _).trans (max_le hfd.le ((Polynomial.natDegree_C_mul_le _ _).trans hgd.le)))
        (by rw [hc]; norm_num)
    have hHne : H ≠ 0 := fun h0 => by simp [h0] at hHdeg; omega
    have hHcard : H.roots.card = d := by rw [← (hconv 1 one_pos).natDegree_eq_card_roots, hHdeg]
    have hmem_neg : ∀ p ∈ H.roots, ∃ k ∈ negSet, p ∈ Set.Ioo (u k) (v k) := by
      intro p hp
      have hHp : f.eval p + g.eval p = 0 := by simpa [H] using (Polynomial.mem_roots hHne).mp hp
      have hfp_ne : f.eval p ≠ 0 := fun hz => r2678_no_shared_zero_of_coprime hcop p ⟨hz, by linarith⟩
      have hgp_ne : g.eval p ≠ 0 := fun hz => hfp_ne (by linarith)
      have hrat : f.eval p / g.eval p = -1 := by field_simp [hgp_ne]; linarith
      have hlo : pts ⟨0, by omega⟩ < p := by
        by_contra! hle
        have hlt : p < pts ⟨0, by omega⟩ := lt_of_le_of_ne hle fun h => by
          rcases (hS_mem p).mp ((hpts_mem p).mpr ⟨⟨0, by omega⟩, h.symm⟩) with h1 | h2 <;> [exact hfp_ne h1; exact hgp_ne h2]
        linarith [hout p (Or.inl hlt)]
      have hhi : p < pts ⟨r - 1, by omega⟩ := by
        by_contra! hge
        have hgt : pts ⟨r - 1, by omega⟩ < p := lt_of_le_of_ne hge fun h => by
          rcases (hS_mem p).mp ((hpts_mem p).mpr ⟨⟨r - 1, by omega⟩, h⟩) with h1 | h2 <;> [exact hfp_ne h1; exact hgp_ne h2]
        linarith [hout p (Or.inr hgt)]
      obtain ⟨i0, hi0A, hi0max⟩ := (Finset.univ.filter fun i : Fin r => pts i < p).exists_max_image Fin.val
        ⟨⟨0, by omega⟩, by simp [hlo]⟩
      have hi0_lt : i0.val + 1 < r := by
        by_contra! hge
        have heq0 : i0 = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlt0 := (Finset.mem_filter.mp hi0A).2
        rw [heq0] at hlt0
        linarith
      have hgt_p : p < pts ⟨i0.val + 1, hi0_lt⟩ := by
        by_contra! hle
        have hne : pts ⟨i0.val + 1, hi0_lt⟩ ≠ p := fun h => by
          rcases (hS_mem p).mp ((hpts_mem p).mpr ⟨⟨i0.val + 1, hi0_lt⟩, h⟩) with h1 | h2 <;> [exact hfp_ne h1; exact hgp_ne h2]
        have := hi0max ⟨i0.val + 1, hi0_lt⟩ (by simp [lt_of_le_of_ne hle hne]); dsimp at this; omega
      exact ⟨⟨i0.val, by omega⟩, (hneg_iff_pt _ p ⟨(Finset.mem_filter.mp hi0A).2, hgt_p⟩).mpr (by linarith),
        ⟨(Finset.mem_filter.mp hi0A).2, hgt_p⟩⟩
    have heach_one : ∀ k ∈ negSet, (H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k))).card = 1 := by
      intro k hk
      have hle : (H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k))).card ≤ 1 := by
        have hsub : ∀ p1 ∈ H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k)),
            ∀ p2 ∈ H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k)), p1 = p2 := by
          intro p1 hp1 p2 hp2
          have h1 := Multiset.mem_filter.mp hp1; have h2 := Multiset.mem_filter.mp hp2
          have hcc : Set.Icc (min p1 p2) (max p1 p2) ⊆ Set.Ioo (u k) (v k) := fun x hx =>
            ⟨lt_of_lt_of_le (lt_min h1.2.1 h2.2.1) hx.1, lt_of_le_of_lt hx.2 (max_lt h1.2.2 h2.2.2)⟩
          have hmo := r2678_strict_mono_or_anti_of_deriv_ne_zero (f := fun x => f.eval x / g.eval x)
            (fun x hx => by
              have hd := r2678_ratio_hasDerivAt (P := f) (Q := g) (hI_no_root k x (hcc hx)).2
              simpa [hd.deriv] using hd)
            (fun x hx => by
              have hq := (hI_no_root k x (hcc (Set.Ioo_subset_Icc_self hx))).2
              exact ((((f.derivative.continuous.mul g.continuous).sub
                (f.continuous.mul g.derivative.continuous)).continuousAt.div
                (g.continuous.pow 2).continuousAt (pow_ne_zero 2 hq)).continuousWithinAt).congr
                (fun y hy => (r2678_ratio_hasDerivAt (P := f) (Q := g)
                  (hI_no_root k y (hcc (Set.Ioo_subset_Icc_self hy))).2).deriv)
                ((r2678_ratio_hasDerivAt (P := f) (Q := g) hq).deriv))
            (fun x hx => by
              have hq := (hI_no_root k x (hcc (Set.Ioo_subset_Icc_self hx))).2
              rw [(r2678_ratio_hasDerivAt (P := f) (Q := g) hq).deriv]
              exact div_ne_zero (hW_ne k hk x (hcc (Set.Ioo_subset_Icc_self hx))) (pow_ne_zero 2 hq))
          have hr1 : f.eval p1 / g.eval p1 = -1 := by
            have : f.eval p1 + g.eval p1 = 0 := by simpa [H] using (Polynomial.mem_roots hHne).mp h1.1
            field_simp [(hI_no_root k p1 h1.2).2]; linarith
          have hr2 : f.eval p2 / g.eval p2 = -1 := by
            have : f.eval p2 + g.eval p2 = 0 := by simpa [H] using (Polynomial.mem_roots hHne).mp h2.1
            field_simp [(hI_no_root k p2 h2.2).2]; linarith
          rcases hmo with hm | hm
          · exact hm.injOn ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ (hr1.trans hr2.symm)
          · exact hm.injOn ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ (hr1.trans hr2.symm)
        by_cases hemp : H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k)) = 0
        · rw [hemp]; exact Nat.zero_le _
        · obtain ⟨p0, hp0⟩ := Multiset.exists_mem_of_ne_zero hemp
          have hp0m := Multiset.mem_filter.mp hp0
          have hm1 : H.rootMultiplicity p0 = 1 := by
            have hpos := (Polynomial.rootMultiplicity_pos hHne).mpr ((Polynomial.mem_roots hHne).mp hp0m.1)
            by_contra! hne1
            rcases dvd_trans (pow_dvd_pow _ (show 2 ≤ H.rootMultiplicity p0 by omega))
              (Polynomial.pow_rootMultiplicity_dvd H p0) with ⟨T, hT⟩
            have hd0 : H.derivative.eval p0 = 0 := by
              rw [hT, Polynomial.derivative_mul, Polynomial.derivative_pow]; simp
            have hHp0 : f.eval p0 + g.eval p0 = 0 := by simpa [H] using (Polynomial.mem_roots hHne).mp hp0m.1
            have hHd0 : f.derivative.eval p0 + g.derivative.eval p0 = 0 := by simpa [H] using hd0
            exact hW_ne k hk p0 hp0m.2 (by
              have h1 : f.eval p0 = -g.eval p0 := by linarith
              have h2 : f.derivative.eval p0 = -g.derivative.eval p0 := by linarith
              rw [h1, h2]; ring)
          have hall : H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k)) =
              Multiset.replicate (Multiset.count p0 (H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k)))) p0 := by
            ext x; rw [Multiset.count_replicate]
            by_cases hxr : x = p0; · subst x; simp
            · simp only [Ne.symm hxr, ite_false]; exact Multiset.count_eq_zero.mpr fun hm => hxr (hsub x hm p0 hp0)
          rw [hall, Multiset.card_replicate]
          exact ((Multiset.count_le_of_le p0 (Multiset.filter_le _ _)).trans_eq (Polynomial.count_roots H)).trans hm1.le
      have hge1 : 1 ≤ (H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k))).card := by
        let mid := (u k + v k) / 2
        have hmid : mid ∈ Set.Ioo (u k) (v k) := ⟨by dsimp [mid]; linarith [huv k], by dsimp [mid]; linarith [huv k]⟩
        have hfg_opp : f.eval mid * g.eval mid < 0 := by
          have := mul_lt_mul_of_pos_right ((hneg_iff k).mp hk mid hmid) (sq_pos_of_ne_zero (hI_no_root k mid hmid).2)
          field_simp [(hI_no_root k mid hmid).2] at this; linarith
        have hfs := r2678_same_sign_on_Ioo f.continuous.continuousOn (fun x hx => (hI_no_root k x hx).1)
        have hgs := r2678_same_sign_on_Ioo g.continuous.continuousOn (fun x hx => (hI_no_root k x hx).2)
        have hnbu : (nhdsWithin (u k) (Set.Ioo (u k) (v k))).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (huv k).ne]; exact ⟨le_rfl, (huv k).le⟩)
        have hnbv : (nhdsWithin (v k) (Set.Ioo (u k) (v k))).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (huv k).ne]; exact ⟨(huv k).le, le_rfl⟩)
        have hle_lim : ∀ (p : Polynomial ℝ) (a : ℝ), (nhdsWithin a (Set.Ioo (u k) (v k))).NeBot →
            (∀ x ∈ Set.Ioo (u k) (v k), 0 ≤ p.eval x) → 0 ≤ p.eval a := fun p a _ hnn =>
          ge_of_tendsto ((p.continuous.tendsto a).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall hnn)
        have hge_lim : ∀ (p : Polynomial ℝ) (a : ℝ), (nhdsWithin a (Set.Ioo (u k) (v k))).NeBot →
            (∀ x ∈ Set.Ioo (u k) (v k), p.eval x ≤ 0) → p.eval a ≤ 0 := fun p a _ hnp =>
          le_of_tendsto ((p.continuous.tendsto a).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall hnp)
        have hfg_end_opp : H.eval (u k) * H.eval (v k) < 0 := by
          rcases hneg_end k hk with ⟨hfu, hgv⟩ | ⟨hgu, hfv⟩
          · rw [show H.eval (u k) = g.eval (u k) by simp [H, hfu], show H.eval (v k) = f.eval (v k) by simp [H, hgv]]
            rcases hfs with hfp | hfn <;> rcases hgs with hgp | hgn
            · linarith [mul_pos (hfp mid hmid) (hgp mid hmid)]
            · exact mul_neg_of_neg_of_pos
                (lt_of_le_of_ne (hge_lim g _ hnbu fun x hx => (hgn x hx).le) fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨hfu, h⟩)
                (lt_of_le_of_ne (hle_lim f _ hnbv fun x hx => (hfp x hx).le) fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨h.symm, hgv⟩)
            · exact mul_neg_of_pos_of_neg
                (lt_of_le_of_ne (hle_lim g _ hnbu fun x hx => (hgp x hx).le) fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨hfu, h.symm⟩)
                (lt_of_le_of_ne (hge_lim f _ hnbv fun x hx => (hfn x hx).le) fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨h, hgv⟩)
            · linarith [mul_pos_of_neg_of_neg (hfn mid hmid) (hgn mid hmid)]
          · rw [show H.eval (u k) = f.eval (u k) by simp [H, hgu], show H.eval (v k) = g.eval (v k) by simp [H, hfv]]
            rcases hfs with hfp | hfn <;> rcases hgs with hgp | hgn
            · linarith [mul_pos (hfp mid hmid) (hgp mid hmid)]
            · exact mul_neg_of_pos_of_neg
                (lt_of_le_of_ne (hle_lim f _ hnbu fun x hx => (hfp x hx).le) fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨h.symm, hgu⟩)
                (lt_of_le_of_ne (hge_lim g _ hnbv fun x hx => (hgn x hx).le) fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨hfv, h⟩)
            · exact mul_neg_of_neg_of_pos
                (lt_of_le_of_ne (hge_lim f _ hnbu fun x hx => (hfn x hx).le) fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨h, hgu⟩)
                (lt_of_le_of_ne (hle_lim g _ hnbv fun x hx => (hgp x hx).le) fun h => r2678_no_shared_zero_of_coprime hcop _ ⟨hfv, h.symm⟩)
            · linarith [mul_pos_of_neg_of_neg (hfn mid hmid) (hgn mid hmid)]
        have h0mem : (0 : ℝ) ∈ Set.uIcc (H.eval (u k)) (H.eval (v k)) := by
          rcases mul_neg_iff.mp hfg_end_opp with ⟨hp, hn⟩ | ⟨hn, hp⟩
          · exact Set.mem_uIcc_of_ge hn.le hp.le
          · exact Set.mem_uIcc_of_le hn.le hp.le
        obtain ⟨z, hz, hHz⟩ := intermediate_value_uIcc H.continuous.continuousOn h0mem
        rw [Set.uIcc_of_le (huv k).le] at hz
        have hzI : z ∈ Set.Ioo (u k) (v k) :=
          ⟨lt_of_le_of_ne hz.1 fun h => by
              have : H.eval (u k) = 0 := h ▸ hHz
              rw [this, zero_mul] at hfg_end_opp; linarith,
           lt_of_le_of_ne hz.2 fun h => by
              have : H.eval (v k) = 0 := h.symm ▸ hHz
              rw [this, mul_zero] at hfg_end_opp; linarith⟩
        exact Multiset.card_pos_iff_exists_mem.mpr ⟨z, Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hHne).mpr hHz, hzI⟩⟩
      omega
    have hsum : ∑ k ∈ negSet, (H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k))).card = H.roots.card := by
      have hdisj : ∀ k1 k2 : Fin (r - 1), k1 ≠ k2 → ∀ p, p ∈ Set.Ioo (u k1) (v k1) → p ∉ Set.Ioo (u k2) (v k2) := by
        intro k1 k2 hne p h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [h1.2, h2.1, hpts_strict.monotone (show (⟨k1.val + 1, by omega⟩ : Fin r) ≤ ⟨k2.val, by omega⟩ by change k1.val + 1 ≤ k2.val; omega)]
        · linarith [h2.2, h1.1, hpts_strict.monotone (show (⟨k2.val + 1, by omega⟩ : Fin r) ≤ ⟨k1.val, by omega⟩ by change k2.val + 1 ≤ k1.val; omega)]
      have hfc : ∀ (s : Multiset ℝ) (q : ℝ → Prop) [DecidablePred q],
          (s.filter q).card = (s.map fun r => if q r then 1 else 0).sum := fun s q _ => by
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons a s ih => by_cases ha : q a <;> simp [Multiset.filter_cons_of_pos, Multiset.filter_cons_of_neg, ha, ih] <;> omega
      calc ∑ k ∈ negSet, (H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k))).card
          = ∑ k ∈ negSet, (H.roots.map fun p => if p ∈ Set.Ioo (u k) (v k) then 1 else 0).sum :=
            Finset.sum_congr rfl fun k _ => hfc H.roots _
        _ = (H.roots.map fun p => ∑ k ∈ negSet, if p ∈ Set.Ioo (u k) (v k) then 1 else 0).sum := (Multiset.sum_map_sum).symm
        _ = (H.roots.map fun _ => 1).sum := by
            congr 1; refine Multiset.map_congr rfl fun p hp => ?_
            obtain ⟨k0, hk0, hp0⟩ := hmem_neg p hp
            rw [Finset.sum_eq_single k0]; · simp [hp0]
            · intro k _ hne; simp [hdisj k0 k hne.symm p hp0]
            · intro h; exact (h hk0).elim
        _ = H.roots.card := by simp
    have hsum1 : ∑ k ∈ negSet, (H.roots.filter (fun p => p ∈ Set.Ioo (u k) (v k))).card = negSet.card := by
      rw [Finset.sum_congr rfl heach_one]; simp
    omega
  let negL : List (Fin (r - 1)) := negSet.sort (· ≤ ·)
  have hnegL_len : negL.length = d := by rw [Finset.length_sort, hneg_card]
  let idx : Fin d → Fin (r - 1) := fun j => negL.get (j.cast hnegL_len.symm)
  have hidx_strict : StrictMono idx := fun j1 j2 hj =>
    lt_of_le_of_ne ((List.sortedLE_iff_pairwise.mpr (negSet.pairwise_sort (· ≤ ·))).monotone_get hj.le)
      (fun h => hj.ne (Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp (negSet.sort_nodup (· ≤ ·))) h))))
  have hidx_mem : ∀ k : Fin (r - 1), k ∈ negSet ↔ ∃ j : Fin d, idx j = k := fun k =>
    ⟨fun hk => by
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((negSet.mem_sort (· ≤ ·)).mpr hk)
      exact ⟨j.cast hnegL_len, by simpa [idx] using hj⟩,
     fun ⟨j, hj⟩ => hj ▸ (negSet.mem_sort (· ≤ ·)).mp (List.get_mem negL _)⟩
  let fEnd : Fin d → ℝ := fun j => if f.eval (u (idx j)) = 0 then u (idx j) else v (idx j)
  let gEnd : Fin d → ℝ := fun j => if g.eval (u (idx j)) = 0 then u (idx j) else v (idx j)
  have hcount_end : ∀ (P : Polynomial ℝ) (pEnd : Fin d → ℝ),
      (∀ j, P.eval (pEnd j) = 0) →
      (∀ j, pEnd j = if P.eval (u (idx j)) = 0 then u (idx j) else v (idx j)) →
      (∀ k ∈ negSet, ¬ (P.eval (u k) = 0 ∧ P.eval (v k) = 0)) →
      (∀ p : ℝ, P.eval p = 0 → p ∈ S) →
      (∀ i : Fin r, P.eval (pts i) = 0 →
        (if h : 0 < i.val then
          (if (⟨i.val - 1, by omega⟩ : Fin (r - 1)) ∈ negSet then 1 else 0) else 0) +
        (if h : i.val + 1 < r then
          (if (⟨i.val, by omega⟩ : Fin (r - 1)) ∈ negSet then 1 else 0) else 0) =
        P.rootMultiplicity (pts i)) →
      Multiset.ofList (List.ofFn pEnd) = P.roots := by
    intro P pEnd hP_mem hP_def hP_notboth hP_in_S hP_cnt
    ext p
    have hlhs : Multiset.count p (Multiset.ofList (List.ofFn pEnd)) =
        (Finset.univ.filter fun j : Fin d => pEnd j = p).card := by
      have h1 : Multiset.ofList (List.ofFn pEnd) = (Finset.univ : Finset (Fin d)).val.map pEnd := by
        rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl
      rw [h1, Multiset.count_map]
      simp only [Finset.card_def, Finset.filter_val]
      congr 1; apply Multiset.filter_congr; intro j _; exact eq_comm
    rw [hlhs, Polynomial.count_roots]
    by_cases hPp : P.eval p = 0
    · obtain ⟨i, rfl⟩ := (hpts_mem p).mp (hP_in_S p hPp)
      rw [← hP_cnt i hPp]
      let T := negSet.filter fun k : Fin (r - 1) => u k = pts i ∨ v k = pts i
      have hbij : (Finset.univ.filter fun j : Fin d => pEnd j = pts i).card = T.card := by
        refine Finset.card_bij (fun j _ => idx j) ?_ (fun _ _ _ _ h => hidx_strict.injective h) ?_
        · intro j hj
          have hjeq := (Finset.mem_filter.mp hj).2
          rw [hP_def j] at hjeq
          refine Finset.mem_filter.mpr ⟨(hidx_mem (idx j)).mpr ⟨j, rfl⟩, ?_⟩
          split_ifs at hjeq <;> [exact Or.inl hjeq; exact Or.inr hjeq]
        · intro k hk
          obtain ⟨hkneg, hkuv⟩ := Finset.mem_filter.mp hk
          obtain ⟨j, hj⟩ := (hidx_mem k).mp hkneg
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
          rw [hP_def j, hj]
          rcases hkuv with hu | hv
          · rw [if_pos (hu.symm ▸ hPp)]; exact hu
          · rw [if_neg (fun hu => hP_notboth k hkneg ⟨hu, hv.symm ▸ hPp⟩)]; exact hv
      rw [hbij]
      let A := if h : 0 < i.val then ({⟨i.val - 1, by omega⟩} : Finset (Fin (r - 1))) else ∅
      let B := if h : i.val + 1 < r then ({⟨i.val, by omega⟩} : Finset (Fin (r - 1))) else ∅
      have hT_eq : T = (A ∪ B).filter (· ∈ negSet) := by
        ext k; simp only [T, Finset.mem_filter, Finset.mem_union, A, B]
        constructor
        · rintro ⟨hkneg, hkuv⟩; refine ⟨?_, hkneg⟩
          rcases hkuv with hu | hv
          · right; have hki : k.val = i.val := congrArg Fin.val (hpts_strict.injective hu)
            rw [dite_eq_left (by omega : i.val + 1 < r)]; simp [Fin.ext_iff, hki]
          · left; have hki : k.val + 1 = i.val := congrArg Fin.val (hpts_strict.injective hv)
            rw [dite_eq_left (by omega : 0 < i.val)]; simp [Fin.ext_iff]; omega
        · rintro ⟨hAB, hkneg⟩; refine ⟨hkneg, ?_⟩
          rcases hAB with hA | hB
          · by_cases hi0 : 0 < i.val
            · rw [dif_pos hi0, Finset.mem_singleton] at hA
              right; subst k; exact congrArg pts (Fin.ext (by change i.val - 1 + 1 = i.val; omega))
            · rw [dif_neg hi0] at hA; exact (Finset.notMem_empty _ hA).elim
          · by_cases hir : i.val + 1 < r
            · rw [dif_pos hir, Finset.mem_singleton] at hB
              left; subst k; rfl
            · rw [dif_neg hir] at hB; exact (Finset.notMem_empty _ hB).elim
      have hAB_disj : Disjoint (A.filter (· ∈ negSet)) (B.filter (· ∈ negSet)) := by
        rw [Finset.disjoint_left]; intro k hA hB
        have h1 := (Finset.mem_filter.mp hA).1; have h2 := (Finset.mem_filter.mp hB).1
        dsimp [A] at h1; dsimp [B] at h2
        by_cases hi0 : 0 < i.val <;> by_cases hir : i.val + 1 < r
        · rw [dite_eq_left hi0, Finset.mem_singleton] at h1; rw [dite_eq_left hir, Finset.mem_singleton] at h2
          have := congrArg Fin.val (h1.symm.trans h2); dsimp at this; omega
        · rw [dite_eq_right hir] at h2; exact Finset.notMem_empty _ h2
        · rw [dite_eq_right hi0] at h1; exact Finset.notMem_empty _ h1
        · rw [dite_eq_right hi0] at h1; exact Finset.notMem_empty _ h1
      rw [hT_eq, Finset.filter_union, Finset.card_union_of_disjoint hAB_disj]
      congr 1
      · by_cases hi0 : 0 < i.val
        · by_cases hmem : (⟨i.val - 1, by omega⟩ : Fin (r - 1)) ∈ negSet
          · dsimp [A]; rw [dite_eq_left hi0, Finset.filter_singleton, ite_eq_left hmem, Finset.card_singleton, dite_eq_left hi0, ite_eq_left hmem]
          · dsimp [A]; rw [dite_eq_left hi0, Finset.filter_singleton, ite_eq_right hmem, Finset.card_empty, dite_eq_left hi0, ite_eq_right hmem]
        · dsimp [A]; rw [dite_eq_right hi0, Finset.filter_empty, Finset.card_empty, dite_eq_right hi0]
      · by_cases hir : i.val + 1 < r
        · by_cases hmem : (⟨i.val, by omega⟩ : Fin (r - 1)) ∈ negSet
          · dsimp [B]; rw [dite_eq_left hir, Finset.filter_singleton, ite_eq_left hmem, Finset.card_singleton, dite_eq_left hir, ite_eq_left hmem]
          · dsimp [B]; rw [dite_eq_left hir, Finset.filter_singleton, ite_eq_right hmem, Finset.card_empty, dite_eq_left hir, ite_eq_right hmem]
        · dsimp [B]; rw [dite_eq_right hir, Finset.filter_empty, Finset.card_empty, dite_eq_right hir]
    · have hemp : Finset.univ.filter (fun j : Fin d => pEnd j = p) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h => hPp (h ▸ hP_mem j)
      rw [hemp, Finset.card_empty]; exact (Polynomial.rootMultiplicity_eq_zero hPp).symm
  have hf_roots_eq : Multiset.ofList (List.ofFn fEnd) = f.roots :=
    hcount_end f fEnd
      (fun j => by
        dsimp [fEnd]; split_ifs with h; · exact h
        · rcases hneg_end (idx j) ((hidx_mem _).mpr ⟨j, rfl⟩) with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact (h hu).elim
          · exact hv)
      (fun _ => rfl)
      (fun k hk ⟨hu, hv⟩ => by
        rcases hneg_end k hk with ⟨_, hg⟩ | ⟨hg, _⟩
        · exact r2678_no_shared_zero_of_coprime hcop _ ⟨hv, hg⟩
        · exact r2678_no_shared_zero_of_coprime hcop _ ⟨hu, hg⟩)
      (fun p hp => (hS_mem p).mpr (Or.inl hp))
      (r2678_obreschkoff_count_side hr_ge2 pts hpts_strict negSet f g hfd hf hfsp hgd hg hgsp hcop hconv
        hneg_iff_pt hout)
  have hg_roots_eq : Multiset.ofList (List.ofFn gEnd) = g.roots :=
    hcount_end g gEnd
      (fun j => by
        dsimp [gEnd]; split_ifs with h; · exact h
        · rcases hneg_end (idx j) ((hidx_mem _).mpr ⟨j, rfl⟩) with ⟨_, hv⟩ | ⟨hu, _⟩
          · exact hv
          · exact (h hu).elim)
      (fun _ => rfl)
      (fun k hk ⟨hu, hv⟩ => by
        rcases hneg_end k hk with ⟨hf', _⟩ | ⟨_, hf'⟩
        · exact r2678_no_shared_zero_of_coprime hcop _ ⟨hf', hu⟩
        · exact r2678_no_shared_zero_of_coprime hcop _ ⟨hf', hv⟩)
      (fun p hp => (hS_mem p).mpr (Or.inr hp))
      (r2678_obreschkoff_count_side hr_ge2 pts hpts_strict negSet g f hgd hg hgsp hfd hf hfsp hcop.symm
        (fun c hc => by
          rw [show g + Polynomial.C c * f = Polynomial.C c * (f + Polynomial.C c⁻¹ * g) by
            rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc.ne', map_one, one_mul, add_comm]]
          exact Polynomial.Splits.mul (Polynomial.Splits.C _) (hconv c⁻¹ (inv_pos.mpr hc)))
        (fun k x hx => (hneg_iff_pt k x hx).trans <| by
          rw [show g.eval x / f.eval x = (f.eval x / g.eval x)⁻¹ from (inv_div _ _).symm, inv_lt_zero])
        (fun x hx => by
          rw [show g.eval x / f.eval x = (f.eval x / g.eval x)⁻¹ from (inv_div _ _).symm]
          exact inv_pos.mpr (hout x hx)))
  intro x
  rw [← hf_roots_eq, ← hg_roots_eq]
  exact r2678_card_filter_le_succ_of_interlace fEnd gEnd (fun j1 j2 hjj => by
    have hlt := hidx_strict (by change j1.val < j2.val; omega)
    have hvu : v (idx j1) ≤ u (idx j2) :=
      hpts_strict.monotone (show (⟨(idx j1).val + 1, by omega⟩ : Fin r) ≤ ⟨(idx j2).val, by omega⟩ by
        change (idx j1).val + 1 ≤ (idx j2).val; omega)
    have h1 : gEnd j1 ≤ v (idx j1) := by dsimp [gEnd]; split_ifs <;> linarith [huv (idx j1)]
    have h2 : u (idx j2) ≤ fEnd j2 := by dsimp [fEnd]; split_ifs <;> linarith [huv (idx j2)]
    linarith) x

-- === MODULE: M04b_ObreschkoffAll.lean ===
lemma r2678_splits_of_dvd {a b : Polynomial ℝ} (hb : b.Splits) (hdvd : a ∣ b) (hbne : b ≠ 0) :
    a.Splits := by
  have hane : a ≠ 0 := fun h0 => hbne (by rw [h0] at hdvd; exact zero_dvd_iff.mp hdvd)
  apply r2678_splits_of_all_real_roots a hane
  intro z hz
  have haz : a.eval₂ Complex.ofRealHom z = 0 := by
    have := (Polynomial.mem_roots (Polynomial.map_ne_zero hane)).mp hz
    rwa [Polynomial.IsRoot, Polynomial.eval_map] at this
  have hbz : b.eval₂ Complex.ofRealHom z = 0 := by
    rcases hdvd with ⟨T, hT⟩
    rw [hT, Polynomial.eval₂_mul, haz, zero_mul]
  have hbm : (b.map Complex.ofRealHom).eval z = 0 := by rwa [Polynomial.eval_map]
  have hb_roots : b.roots.map Complex.ofRealHom = (b.map Complex.ofRealHom).roots := by
    refine le_antisymm ?_ ?_
    · rw [Multiset.le_iff_count]; intro w
      by_cases hw : w.im = 0
      · have hw' : w = Complex.ofRealHom w.re := Complex.ext rfl (by simpa using hw)
        rw [hw', Multiset.count_map_eq_count' Complex.ofRealHom b.roots Complex.ofReal_injective w.re,
          Polynomial.count_roots, Polynomial.count_roots]
        exact (r2678_rootMultiplicity_map_ofReal b w.re).symm.le
      · rw [Multiset.count_eq_zero.mpr]; · exact Nat.zero_le _
        intro hm; rcases Multiset.mem_map.mp hm with ⟨x, _, rfl⟩; exact hw (by simp)
    · have hcard : (b.roots.map Complex.ofRealHom).card = (b.map Complex.ofRealHom).roots.card := by
        rw [Multiset.card_map, ← hb.natDegree_eq_card_roots,
          ← (IsAlgClosed.splits (b.map Complex.ofRealHom)).natDegree_eq_card_roots,
          Polynomial.natDegree_map]
      have hle : b.roots.map Complex.ofRealHom ≤ (b.map Complex.ofRealHom).roots := by
        rw [Multiset.le_iff_count]; intro w
        by_cases hw : w.im = 0
        · have hw' : w = Complex.ofRealHom w.re := Complex.ext rfl (by simpa using hw)
          rw [hw', Multiset.count_map_eq_count' Complex.ofRealHom b.roots Complex.ofReal_injective w.re,
            Polynomial.count_roots, Polynomial.count_roots]
          exact (r2678_rootMultiplicity_map_ofReal b w.re).symm.le
        · rw [Multiset.count_eq_zero.mpr]; · exact Nat.zero_le _
          intro hm; rcases Multiset.mem_map.mp hm with ⟨x, _, rfl⟩; exact hw (by simp)
      exact (Multiset.eq_of_le_of_card_le hle hcard.ge).ge
  have hmem : z ∈ b.roots.map Complex.ofRealHom := by
    rw [hb_roots]
    exact (Polynomial.mem_roots (Polynomial.map_ne_zero hbne)).mpr hbm
  rcases Multiset.mem_map.mp hmem with ⟨x, _, rfl⟩
  simp

lemma r2678_obreschkoff_two : ∀ (d : ℕ) (f g : Polynomial ℝ),
    f.Monic → f.natDegree = d → f.Splits →
    g.Monic → g.natDegree = d → g.Splits →
    (∀ c : ℝ, 0 < c → (f + Polynomial.C c * g).Splits) →
    ∀ x : ℝ, (f.roots.filter (· ≤ x)).card ≤ (g.roots.filter (· ≤ x)).card + 1 := by
  intro d
  induction d with
  | zero =>
    intro f g hf hfd hfsp _ _ _ _ x
    have hf0 : f.roots = 0 := Multiset.card_eq_zero.mp (by rw [← hfsp.natDegree_eq_card_roots, hfd])
    simp [hf0]
  | succ d ih =>
    intro f g hf hfd hfsp hg hgd hgsp hconv x
    by_cases hcommon : ∃ ρ : ℝ, f.eval ρ = 0 ∧ g.eval ρ = 0
    · obtain ⟨ρ, hfρ, hgρ⟩ := hcommon
      obtain ⟨f1, hf1eq⟩ := Polynomial.dvd_iff_isRoot.mpr hfρ
      obtain ⟨g1, hg1eq⟩ := Polynomial.dvd_iff_isRoot.mpr hgρ
      have hlin_monic : (Polynomial.X - Polynomial.C ρ).Monic := Polynomial.monic_X_sub_C ρ
      have hlin_ne : Polynomial.X - Polynomial.C ρ ≠ 0 := hlin_monic.ne_zero
      have hf1m : f1.Monic := by
        have := hf; rw [hf1eq, Polynomial.Monic, Polynomial.leadingCoeff_mul, hlin_monic.leadingCoeff, one_mul] at this
        exact this
      have hg1m : g1.Monic := by
        have := hg; rw [hg1eq, Polynomial.Monic, Polynomial.leadingCoeff_mul, hlin_monic.leadingCoeff, one_mul] at this
        exact this
      have hf1d : f1.natDegree = d := by
        have := hfd; rw [hf1eq, Polynomial.natDegree_mul hlin_ne hf1m.ne_zero, Polynomial.natDegree_X_sub_C] at this
        omega
      have hg1d : g1.natDegree = d := by
        have := hgd; rw [hg1eq, Polynomial.natDegree_mul hlin_ne hg1m.ne_zero, Polynomial.natDegree_X_sub_C] at this
        omega
      have hf1sp : f1.Splits := r2678_splits_of_dvd hfsp ⟨_, by rw [hf1eq, mul_comm]⟩ hf.ne_zero
      have hg1sp : g1.Splits := r2678_splits_of_dvd hgsp ⟨_, by rw [hg1eq, mul_comm]⟩ hg.ne_zero
      have hconv1 : ∀ c : ℝ, 0 < c → (f1 + Polynomial.C c * g1).Splits := by
        intro c hc
        have hsp := hconv c hc
        have hmul : f + Polynomial.C c * g = (Polynomial.X - Polynomial.C ρ) * (f1 + Polynomial.C c * g1) := by
          rw [hf1eq, hg1eq]; ring
        have hne_c : f + Polynomial.C c * g ≠ 0 := by
          intro h0
          have hc' := congrArg (fun p : Polynomial ℝ => p.coeff (d + 1)) h0
          rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
            show f.coeff (d + 1) = 1 by rw [← hfd]; exact hf.coeff_natDegree,
            show g.coeff (d + 1) = 1 by rw [← hgd]; exact hg.coeff_natDegree,
            mul_one, Polynomial.coeff_zero] at hc'
          linarith
        exact r2678_splits_of_dvd hsp ⟨_, by rw [hmul, mul_comm]⟩ hne_c
      have hih := ih f1 g1 hf1m hf1d hf1sp hg1m hg1d hg1sp hconv1 x
      have hf_roots : f.roots = ρ ::ₘ f1.roots := by
        rw [hf1eq, Polynomial.roots_mul (mul_ne_zero hlin_ne hf1m.ne_zero), Polynomial.roots_X_sub_C]
        simp
      have hg_roots : g.roots = ρ ::ₘ g1.roots := by
        rw [hg1eq, Polynomial.roots_mul (mul_ne_zero hlin_ne hg1m.ne_zero), Polynomial.roots_X_sub_C]
        simp
      rw [hf_roots, hg_roots]
      by_cases hρx : ρ ≤ x
      · rw [Multiset.filter_cons_of_pos (p := fun t => t ≤ x) f1.roots hρx,
          Multiset.filter_cons_of_pos (p := fun t => t ≤ x) g1.roots hρx,
          Multiset.card_cons, Multiset.card_cons]
        exact Nat.add_le_add_right hih 1
      · rw [Multiset.filter_cons_of_neg (p := fun t => t ≤ x) f1.roots hρx,
          Multiset.filter_cons_of_neg (p := fun t => t ≤ x) g1.roots hρx]
        exact hih
    · have hcop : IsCoprime f g := by
        let G := EuclideanDomain.gcd f g
        have hGf : G ∣ f := EuclideanDomain.gcd_dvd_left f g
        have hGg : G ∣ g := EuclideanDomain.gcd_dvd_right f g
        have hGne : G ≠ 0 := fun h0 => hf.ne_zero (by rw [h0] at hGf; exact zero_dvd_iff.mp hGf)
        have hGsp : G.Splits := r2678_splits_of_dvd hfsp hGf hf.ne_zero
        have hGdeg0 : G.natDegree = 0 := by
          by_contra hne
          have hpos : 0 < G.roots.card := by rw [← hGsp.natDegree_eq_card_roots]; omega
          obtain ⟨ρ, hρ⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
          have hGρ : G.eval ρ = 0 := (Polynomial.mem_roots hGne).mp hρ
          have hfρ : f.eval ρ = 0 := by rcases hGf with ⟨T, hT⟩; rw [hT, Polynomial.eval_mul, hGρ, zero_mul]
          have hgρ : g.eval ρ = 0 := by rcases hGg with ⟨T, hT⟩; rw [hT, Polynomial.eval_mul, hGρ, zero_mul]
          exact hcommon ⟨ρ, hfρ, hgρ⟩
        have hGunit : IsUnit G :=
          Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_iff_natDegree_eq hGne |>.mpr hGdeg0)
        rcases hGunit with ⟨u, hu⟩
        refine ⟨EuclideanDomain.gcdA f g * (↑u⁻¹ : Polynomial ℝ),
                EuclideanDomain.gcdB f g * (↑u⁻¹ : Polynomial ℝ), ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
        calc
          EuclideanDomain.gcdA f g * (↑u⁻¹ : Polynomial ℝ) * f +
              EuclideanDomain.gcdB f g * (↑u⁻¹ : Polynomial ℝ) * g
              = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * (↑u⁻¹ : Polynomial ℝ) := by ring
          _ = G * (↑u⁻¹ : Polynomial ℝ) := by rw [← hbez]
          _ = 1 := by rw [← hu]; exact u.mul_inv
      exact r2678_obreschkoff_coprime f g hf hfd hfsp hg hgd hgsp hcop hconv x

lemma r2678_common_of_convex_real_rooted {n k : ℕ} (f : Fin k → Polynomial ℝ)
    (hk : 0 < k)
    (hmonic : ∀ i, (f i).Monic)
    (hdeg : ∀ i, (f i).natDegree = n + 1)
    (hconv : ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
      ∀ z : ℂ, (∑ i, Polynomial.C (c i) * f i).eval₂ Complex.ofRealHom z = 0 → z.im = 0) :
    Audit.A2678.common n (fun i z => (f i).eval₂ Complex.ofRealHom z) := by
  have hreal_i : ∀ i : Fin k, ∀ z : ℂ, (f i).eval₂ Complex.ofRealHom z = 0 → z.im = 0 := by
    intro i z hz
    refine hconv (Pi.single i 1) (fun j => by by_cases h : j = i <;> simp [h]) (by simp) z ?_
    rw [Finset.sum_eq_single i]
    · simpa using hz
    · intro j _ hji; simp [hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hsorted : ∀ i : Fin k, ∃ a : Fin (n + 1) → ℝ, Monotone a ∧
      (∀ x : ℝ, (f i).eval x = ∏ j, (x - a j)) ∧
      Multiset.ofList (List.ofFn a) = (f i).roots :=
    fun i => r2678_sorted_roots_of_monic (f i) (n + 1) (hmonic i) (hdeg i) (hreal_i i)
  choose a ha_mono ha_eval ha_roots using hsorted
  have hsp_i : ∀ i : Fin k, (f i).Splits := fun i =>
    Polynomial.splits_iff_card_roots.mpr (by rw [← ha_roots i]; simp [hdeg i])
  have hpair : ∀ i1 i2 : Fin k, ∀ j : Fin n, a i1 j.castSucc ≤ a i2 j.succ := by
    intro i1 i2 j
    have hcomb_sp : ∀ c : ℝ, 0 < c → (f i2 + Polynomial.C c * f i1).Splits := by
      intro c hc
      let t : ℝ := c / (1 + c)
      let w : Fin k → ℝ := fun r =>
        (if r = i2 then 1 / (1 + c) else 0) + (if r = i1 then t else 0)
      have hw_nn : ∀ r, 0 ≤ w r := fun r => add_nonneg
        (by split_ifs <;> positivity) (by split_ifs <;> positivity)
      have hw_sum : ∑ r, w r = 1 := by
        dsimp [w]; rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        dsimp [t]; field_simp [show (1 + c : ℝ) ≠ 0 by linarith]
      let Q : Polynomial ℝ := ∑ r, Polynomial.C (w r) * f r
      have hQeq : Q = Polynomial.C (1 / (1 + c)) * (f i2 + Polynomial.C c * f i1) := by
        dsimp [Q, w]
        conv_lhs =>
          arg 2; ext r
          rw [map_add, add_mul]
        rw [Finset.sum_add_distrib]
        have hsum1 : ∑ r : Fin k, Polynomial.C (if r = i2 then 1 / (1 + c) else 0) * f r =
            Polynomial.C (1 / (1 + c)) * f i2 := by
          rw [Finset.sum_eq_single i2]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hsum2 : ∑ r : Fin k, Polynomial.C (if r = i1 then t else 0) * f r =
            Polynomial.C t * f i1 := by
          rw [Finset.sum_eq_single i1]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum1, hsum2]
        dsimp [t]
        rw [mul_add, ← mul_assoc, ← map_mul]
        congr 2; congr 1; field_simp [show (1 + c : ℝ) ≠ 0 by linarith]
      have hQdeg : Q.natDegree = n + 1 ∧ Q.leadingCoeff = 1 := by
        have hle : Q.natDegree ≤ n + 1 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ =>
            (Polynomial.natDegree_C_mul_le _ _).trans (hdeg r).le
        have hcoef : Q.coeff (n + 1) = 1 := by
          dsimp [Q]; rw [Polynomial.finsetSum_coeff]
          have : ∀ r, (Polynomial.C (w r) * f r).coeff (n + 1) = w r := fun r => by
            rw [Polynomial.coeff_C_mul, ← hdeg r, (hmonic r).coeff_natDegree, mul_one]
          simp_rw [this]; exact hw_sum
        have hdg := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcoef]; norm_num)
        exact ⟨hdg, by rw [Polynomial.leadingCoeff, hdg, hcoef]⟩
      obtain ⟨_, _, _, hQr⟩ := r2678_sorted_roots_of_monic Q (n + 1) hQdeg.2 hQdeg.1 (hconv w hw_nn hw_sum)
      have hQsp : Q.Splits := Polynomial.splits_iff_card_roots.mpr (by rw [← hQr]; simp [hQdeg.1])
      have hQne : Q ≠ 0 := fun h0 => by have := hQdeg.2; simp [h0] at this
      exact r2678_splits_of_dvd hQsp ⟨_, by rw [hQeq, mul_comm]⟩ hQne
    have hcard := r2678_obreschkoff_two (n + 1) (f i2) (f i1) (hmonic i2) (hdeg i2) (hsp_i i2)
      (hmonic i1) (hdeg i1) (hsp_i i1) hcomb_sp (a i2 j.succ)
    rw [← ha_roots i2, ← ha_roots i1] at hcard
    have hc_eq : ∀ (b : Fin (n + 1) → ℝ),
        ((Multiset.ofList (List.ofFn b)).filter (· ≤ a i2 j.succ)).card =
          (Finset.univ.filter fun m : Fin (n + 1) => b m ≤ a i2 j.succ).card := by
      intro b
      have h1 : Multiset.ofList (List.ofFn b) = (Finset.univ : Finset (Fin (n + 1))).val.map b := by
        rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl
      rw [h1, Multiset.filter_map, Multiset.card_map]
      rfl
    rw [hc_eq (a i2), hc_eq (a i1)] at hcard
    have hge : j.val + 2 ≤ (Finset.univ.filter fun m : Fin (n + 1) => a i2 m ≤ a i2 j.succ).card := by
      let T : Finset (Fin (n + 1)) := Finset.univ.filter fun m => m.val ≤ j.val + 1
      have hsub : T ⊆ Finset.univ.filter fun m => a i2 m ≤ a i2 j.succ := fun m hm =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_mono i2 (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hm).2)⟩
      have hTcard : T.card = j.val + 2 := by
        have : T = Finset.Iic j.succ := by ext m; simp [T, Fin.le_iff_val_le_val]
        rw [this, Fin.card_Iic]
        simp [Fin.val_succ]
      exact hTcard ▸ Finset.card_le_card hsub
    have h1_ge : j.val + 1 ≤ (Finset.univ.filter fun m : Fin (n + 1) => a i1 m ≤ a i2 j.succ).card := by omega
    by_contra! hlt
    have hsub : (Finset.univ.filter fun m : Fin (n + 1) => a i1 m ≤ a i2 j.succ) ⊆
        Finset.Iio j.castSucc := by
      intro m hm
      rw [Finset.mem_Iio]
      by_contra! hge_m
      linarith [ha_mono i1 hge_m, (Finset.mem_filter.mp hm).2]
    have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j.castSucc)
    simp at hle
    omega
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let b : Fin n → ℝ := fun j => Finset.univ.sup' hne fun i => a i j.castSucc
  refine ⟨b, ?_, ?_⟩
  · intro j1 j2 hj
    exact Finset.sup'_le hne _ fun i _ =>
      (ha_mono i (Fin.castSucc_le_castSucc_iff.mpr hj)).trans
        (Finset.le_sup' (fun i => a i j2.castSucc) (Finset.mem_univ i))
  · intro i
    refine ⟨a i, ⟨ha_mono i, 1, one_pos, fun z => ?_⟩, fun j => ⟨?_, ?_⟩⟩
    · simp only [Complex.ofReal_one, one_mul]
      have hfi_eq : f i = ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (a i j)) := by
        have h1 := (hsp_i i).eq_prod_roots
        rw [(hmonic i).leadingCoeff, map_one, one_mul, ← ha_roots i] at h1
        rw [h1, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
        exact Fin.prod_ofFn fun j => Polynomial.X - Polynomial.C (a i j)
      rw [hfi_eq]
      change (Polynomial.eval₂RingHom Complex.ofRealHom z) (∏ j, (Polynomial.X - Polynomial.C (a i j))) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => by simp
    · exact Finset.le_sup' (fun r => a r j.castSucc) (Finset.mem_univ i)
    · exact Finset.sup'_le hne _ fun r _ => hpair r i j

-- === MODULE: M05_Claim6.lean ===
lemma r2678_common_scale_pos {n k : ℕ} {f : Fin k → Audit.A2678.CR} (α : Fin k → ℝ)
    (hα : ∀ i, 0 < α i) (hc : Audit.A2678.common n f) :
    Audit.A2678.common n (fun i z => (α i : ℂ) * f i z) := by
  obtain ⟨b, hb, hfa⟩ := hc
  refine ⟨b, hb, fun i => ?_⟩
  obtain ⟨a, ⟨hmono, c, hcpos, heq⟩, hinter⟩ := hfa i
  refine ⟨a, ⟨hmono, α i * c, mul_pos (hα i) hcpos, fun z => ?_⟩, hinter⟩
  dsimp only
  rw [heq z, Complex.ofReal_mul, mul_assoc]

lemma r2678_charPolyR_of_psd {d : ℕ} (M : Audit.A2678.Mat d) (hM : M.PosSemidef) :
    ∃ p : Polynomial ℝ, p.Monic ∧ p.natDegree = d ∧
      ∀ z : ℂ, p.eval₂ Complex.ofRealHom z = Audit.A2678.charF M z := by
  have hreal : ∀ z : ℂ, Audit.A2678.charF M z = 0 → z.im = 0 := by
    intro z hz
    by_contra hne
    have hup : Audit.A2678.upper18 z.im (z • (1 : Audit.A2678.Mat d) - M) := by
      intro v hv
      have h1 := Audit.A2678.upperI18 (d := d) (z := z) (b := z.im) (mul_self_pos.mpr hne) v hv
      obtain ⟨_, him⟩ := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, ← him, sub_zero]
      exact h1
    exact Audit.A2678.neverZero18 hup hz
  have hchar : ∃ pC : Polynomial ℂ, pC.Monic ∧ pC.natDegree = d ∧
      ∀ z : ℂ, Audit.A2678.charF M z = pC.eval z := by
    refine ⟨M.charpoly, Matrix.charpoly_monic M, ?_, fun z => ?_⟩
    · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    · rw [Matrix.eval_charpoly]
      have hsc : Matrix.scalar (Fin d) z = z • (1 : Audit.A2678.Mat d) := by
        ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
      rw [Audit.A2678.charF, hsc]
  obtain ⟨pC, hpCm, hpCd, hpCev⟩ := hchar
  obtain ⟨a, _, w, _, ha_eq⟩ := Audit.A2678.sortedRoots18 d pC hpCm hpCd (fun z hz => hreal z ((hpCev z).trans hz))
  let p : Polynomial ℝ := ∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))
  have hpm : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hpd : p.natDegree = d := by
    dsimp [p]
    rw [Polynomial.natDegree_prod _ _ (fun i _ => (Polynomial.monic_X_sub_C _).ne_zero)]
    simp
  have hw1 : (w : ℂ) = 1 := by
    have hpoly : pC = Polynomial.C (w : ℂ) * p.map Complex.ofRealHom := by
      apply Polynomial.funext
      intro z
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
      have h1 := ha_eq z
      dsimp only at h1
      rw [h1]
      congr 1
      change ∏ i : Fin d, (z - (a i : ℂ)) =
        (Polynomial.eval₂RingHom Complex.ofRealHom z) (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i)))
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => by simp
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff d) hpoly
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map,
      show pC.coeff d = 1 by rw [← hpCd]; exact hpCm.coeff_natDegree,
      show p.coeff d = 1 by rw [← hpd]; exact hpm.coeff_natDegree, map_one, mul_one] at hc
    exact hc.symm
  refine ⟨p, hpm, hpd, fun z => ?_⟩
  rw [hpCev z]
  have h1 := ha_eq z
  dsimp only at h1
  rw [h1, hw1, one_mul]
  change (Polynomial.eval₂RingHom Complex.ofRealHom z) (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by simp

lemma r2678_tail_mixed_eq {d m : ℕ} (l : Fin m → ℕ)
    (v : (i : Fin m) → Fin (l i) → Audit.A2678.Vec d)
    (p : (i : Fin m) → Fin (l i) → ℝ) (hp : ∀ i, ∑ j, p i j = 1)
    (s : Audit.A2678.ChoiceAt l) (i : Fin m) (j : Fin (l i)) (x : ℂ) :
    let m_suf := m - 1 - i.val
    let l_suf : Fin m_suf → ℕ := fun r => l ⟨i.val + 1 + r.val, by omega⟩
    let v_suf : (r : Fin m_suf) → Fin (l_suf r) → Audit.A2678.Vec d :=
      fun r => v ⟨i.val + 1 + r.val, by omega⟩
    let p_suf : (r : Fin m_suf) → Fin (l_suf r) → ℝ :=
      fun r => p ⟨i.val + 1 + r.val, by omega⟩
    let A_suf : Fin m_suf → Audit.A2678.Mat d :=
      fun r => ∑ q, (p_suf r q : ℂ) • Audit.A2678.outerM (v_suf r q)
    let M_pref : Audit.A2678.Mat d :=
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < i), Audit.A2678.outerM (v k (s k))
    let w_pref : ℂ :=
      ∏ k ∈ Finset.univ.filter (fun k : Fin m => k < i), (p k (s k) : ℂ)
    (∑ t : Audit.A2678.ChoiceAt l,
      if (∀ k : Fin m, k < i → t k = s k) ∧ t i = j then
        Audit.A2678.leaf v p t x
      else 0) =
    (w_pref * (p i j : ℂ)) *
      (∑ u : Audit.A2678.ChoiceAt l_suf,
        (∏ r : Fin m_suf, (p_suf r (u r) : ℂ)) *
          ((x • (1 : Audit.A2678.Mat d) - M_pref - Audit.A2678.outerM (v i j)) -
            ∑ r : Fin m_suf, Audit.A2678.outerM (v_suf r (u r))).det) := by
  intro m_suf l_suf v_suf p_suf A_suf M_pref w_pref
  let merge : Audit.A2678.ChoiceAt l_suf → Audit.A2678.ChoiceAt l := fun u k =>
    if hk : k < i then s k
    else if he : k = i then he ▸ j
    else
      have hgt : i.val < k.val := by
        have h1 : ¬ k.val < i.val := hk
        have h2 : k.val ≠ i.val := fun h => he (Fin.ext h)
        omega
      have hsub_lt : k.val - (i.val + 1) < m_suf := by omega
      have hidx_eq : (⟨i.val + 1 + (k.val - (i.val + 1)), by omega⟩ : Fin m) = k :=
        Fin.ext (by dsimp; omega)
      Fin.cast (congrArg l hidx_eq) (u ⟨k.val - (i.val + 1), hsub_lt⟩)
  have hmerge_pref : ∀ u (k : Fin m), k < i → merge u k = s k := fun u k hk => by
    simp [merge, hk]
  have hmerge_at : ∀ u, merge u i = j := fun u => by simp [merge]
  have hmerge_suf : ∀ u (r : Fin m_suf),
      merge u ⟨i.val + 1 + r.val, by omega⟩ = u r := fun u r => by
    have h1 : ¬ (⟨i.val + 1 + r.val, by omega⟩ : Fin m) < i := by
      change ¬ i.val + 1 + r.val < i.val; omega
    have h2 : (⟨i.val + 1 + r.val, by omega⟩ : Fin m) ≠ i := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [merge, dite_eq_right h1, dite_eq_right h2]
    apply Fin.ext
    simp only [Fin.val_cast]
    have hsub : i.val + 1 + r.val - (i.val + 1) = r.val := by omega
    have heq : (⟨i.val + 1 + r.val - (i.val + 1), by omega⟩ : Fin m_suf) = r := Fin.ext hsub
    have hdep : ∀ (a b : Fin m_suf), a = b → (u a).val = (u b).val := by
      rintro a _ rfl; rfl
    exact hdep _ _ heq
  have hfilter : (∑ t : Audit.A2678.ChoiceAt l,
      if (∀ k : Fin m, k < i → t k = s k) ∧ t i = j then
        Audit.A2678.leaf v p t x
      else 0) =
    ∑ u : Audit.A2678.ChoiceAt l_suf, Audit.A2678.leaf v p (merge u) x := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun u _ => merge u) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hmerge_pref u, hmerge_at u⟩⟩
    · intro u1 _ u2 _ heq
      funext r
      let idx : Fin m := ⟨i.val + 1 + r.val, by omega⟩
      exact (hmerge_suf u1 r).symm.trans ((congrFun heq idx).trans (hmerge_suf u2 r))
    · intro t ht
      obtain ⟨hpref, hat⟩ := (Finset.mem_filter.mp ht).2
      let u : Audit.A2678.ChoiceAt l_suf := fun r => t ⟨i.val + 1 + r.val, by omega⟩
      refine ⟨u, Finset.mem_univ _, ?_⟩
      funext k
      by_cases hk1 : k < i
      · simp [merge, hk1, hpref k hk1]
      · by_cases hk2 : k = i
        · subst k; simp [merge, hat]
        · have hkgt : i.val < k.val := by
            have h1 : ¬ k.val < i.val := hk1
            have h2 : k.val ≠ i.val := fun h => hk2 (Fin.ext h)
            omega
          simp only [merge, dite_eq_right hk1, dite_eq_right hk2, u]
          apply Fin.ext
          simp only [Fin.val_cast]
          have hk_eq : (⟨i.val + 1 + (k.val - (i.val + 1)), by omega⟩ : Fin m) = k :=
            Fin.ext (by dsimp; omega)
          have hdep : ∀ (a b : Fin m), a = b → (t a).val = (t b).val := by
            rintro a _ rfl; rfl
          exact hdep _ _ hk_eq
  rw [hfilter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp [Audit.A2678.leaf, Audit.A2678.charF]
  have hpart : (Finset.univ : Finset (Fin m)) =
      insert i (Finset.univ.filter (fun k : Fin m => k < i) ∪
        Finset.univ.filter (fun k : Fin m => i < k)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy k i with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hdisj1 : i ∉ Finset.univ.filter (fun k : Fin m => k < i) ∪
      Finset.univ.filter (fun k : Fin m => i < k) := by
    simp
  have hdisj2 : Disjoint (Finset.univ.filter (fun k : Fin m => k < i))
      (Finset.univ.filter (fun k : Fin m => i < k)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsuf_bij_prod :
      ∏ k ∈ Finset.univ.filter (fun k : Fin m => i < k), (p k (merge u k) : ℂ) =
      ∏ r : Fin m_suf, (p_suf r (u r) : ℂ) := by
    symm
    refine Finset.prod_bij (fun r _ => (⟨i.val + 1 + r.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val < i.val + 1 + r.val; omega⟩
    · intro r1 _ r2 _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro k hk
      have hgt : i.val < k.val := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.val - (i.val + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro r _; rw [hmerge_suf u r]
  have hsuf_bij_sum :
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => i < k), Audit.A2678.outerM (v k (merge u k)) =
      ∑ r : Fin m_suf, Audit.A2678.outerM (v_suf r (u r)) := by
    symm
    refine Finset.sum_bij (fun r _ => (⟨i.val + 1 + r.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val < i.val + 1 + r.val; omega⟩
    · intro r1 _ r2 _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro k hk
      have hgt : i.val < k.val := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.val - (i.val + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro r _; rw [hmerge_suf u r]
  have hprod_eq : ∏ k : Fin m, (p k (merge u k) : ℂ) =
      w_pref * (p i j : ℂ) * ∏ r : Fin m_suf, (p_suf r (u r) : ℂ) := by
    conv_lhs => rw [hpart]
    rw [Finset.prod_insert hdisj1, Finset.prod_union hdisj2, hmerge_at u, hsuf_bij_prod]
    have hpr : ∏ k ∈ Finset.univ.filter (fun k : Fin m => k < i), (p k (merge u k) : ℂ) = w_pref :=
      Finset.prod_congr rfl fun k hk => by rw [hmerge_pref u k (Finset.mem_filter.mp hk).2]
    rw [hpr]; ring
  have hsum_eq : ∑ k : Fin m, Audit.A2678.outerM (v k (merge u k)) =
      M_pref + Audit.A2678.outerM (v i j) + ∑ r : Fin m_suf, Audit.A2678.outerM (v_suf r (u r)) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hdisj1, Finset.sum_union hdisj2, hmerge_at u, hsuf_bij_sum]
    have hpr : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < i), Audit.A2678.outerM (v k (merge u k)) = M_pref :=
      Finset.sum_congr rfl fun k hk => by rw [hmerge_pref u k (Finset.mem_filter.mp hk).2]
    rw [hpr]; abel
  rw [hprod_eq, hsum_eq]
  rw [mul_assoc]
  congr 2
  congr 1
  abel

lemma r2678_family_leaf {n m : ℕ} (l : Fin m → ℕ)
    (v : (i : Fin m) → Fin (l i) → Audit.A2678.Vec (n + 1))
    (p : (i : Fin m) → Fin (l i) → ℝ) (hp : Audit.A2678.weights p) :
    Audit.A2678.family n l (Audit.A2678.leaf v p) := by
  have hl_pos : ∀ i : Fin m, 0 < l i := fun i => by
    by_contra h0
    have hz : l i = 0 := by omega
    have hsum := hp.2 i
    have : (∑ j : Fin (l i), p i j) = 0 :=
      Finset.sum_eq_zero fun j _ => (Fin.elim0 (Fin.cast hz j))
    linarith
  refine ⟨?_, ?_⟩
  · intro s
    let M : Audit.A2678.Mat (n + 1) := ∑ i, Audit.A2678.outerM (v i (s i))
    have hMpsd : M.PosSemidef := r2678_psd_sum Finset.univ _ fun i _ => r2678_outerM_psd _
    obtain ⟨q, hqm, hqd, hqev⟩ := r2678_charPolyR_of_psd M hMpsd
    have hreal : ∀ z : ℂ, q.eval₂ Complex.ofRealHom z = 0 → z.im = 0 := by
      intro z hz
      rw [hqev z] at hz
      by_contra hne
      have hup : Audit.A2678.upper18 z.im (z • (1 : Audit.A2678.Mat (n + 1)) - M) := by
        intro w hw
        have h1 := Audit.A2678.upperI18 (d := n + 1) (z := z) (b := z.im) (mul_self_pos.mpr hne) w hw
        obtain ⟨_, him⟩ := Complex.nonneg_iff.mp (hMpsd.dotProduct_mulVec_nonneg w)
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, ← him, sub_zero]
        exact h1
      exact Audit.A2678.neverZero18 hup hz
    obtain ⟨a, ha_mono, ha_eval, ha_roots⟩ := r2678_sorted_roots_of_monic q (n + 1) hqm hqd hreal
    have hα_pos : 0 < ∏ i : Fin m, p i (s i) := Finset.prod_pos fun i _ => hp.1 i (s i)
    refine ⟨a, ha_mono, ∏ i : Fin m, p i (s i), hα_pos, fun z => ?_⟩
    dsimp [Audit.A2678.leaf]
    rw [← Complex.ofReal_prod, ← hqev z]
    congr 1
    have hsp : q.Splits := Polynomial.splits_iff_card_roots.mpr (by rw [← ha_roots]; simp [hqd])
    have hq_eq : q = ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (a i)) := by
      have h1 := hsp.eq_prod_roots
      rw [hqm.leadingCoeff, map_one, one_mul, ← ha_roots] at h1
      rw [h1, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
      exact Fin.prod_ofFn fun j => Polynomial.X - Polynomial.C (a j)
    rw [hq_eq]
    change (Polynomial.eval₂RingHom Complex.ofRealHom z)
      (∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (a i))) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => by simp
  · intro s i
    let m_suf := m - 1 - i.val
    let l_suf : Fin m_suf → ℕ := fun r => l ⟨i.val + 1 + r.val, by omega⟩
    let v_suf : (r : Fin m_suf) → Fin (l_suf r) → Audit.A2678.Vec (n + 1) :=
      fun r => v ⟨i.val + 1 + r.val, by omega⟩
    let p_suf : (r : Fin m_suf) → Fin (l_suf r) → ℝ :=
      fun r => p ⟨i.val + 1 + r.val, by omega⟩
    let A_suf : Fin m_suf → Audit.A2678.Mat (n + 1) :=
      fun r => ∑ q, (p_suf r q : ℂ) • Audit.A2678.outerM (v_suf r q)
    let M_pref : Audit.A2678.Mat (n + 1) :=
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < i), Audit.A2678.outerM (v k (s k))
    let w_pref : ℝ := ∏ k ∈ Finset.univ.filter (fun k : Fin m => k < i), p k (s k)
    have hMpref_psd : M_pref.PosSemidef := r2678_psd_sum _ _ fun _ _ => r2678_outerM_psd _
    have hAsuf_psd : ∀ r, (A_suf r).PosSemidef := fun r =>
      r2678_psd_sum _ _ fun q _ => r2678_psd_smul_real (r2678_outerM_psd _) (hp.1 _ q).le
    have hchar_ex : ∀ (j : Fin (l i)) (u : Audit.A2678.ChoiceAt l_suf),
        ∃ q : Polynomial ℝ, q.Monic ∧ q.natDegree = n + 1 ∧
          ∀ z : ℂ, q.eval₂ Complex.ofRealHom z =
            ((z • (1 : Audit.A2678.Mat (n + 1)) - M_pref - Audit.A2678.outerM (v i j)) -
              ∑ r : Fin m_suf, Audit.A2678.outerM (v_suf r (u r))).det := by
      intro j u
      let Mtot : Audit.A2678.Mat (n + 1) :=
        M_pref + Audit.A2678.outerM (v i j) + ∑ r : Fin m_suf, Audit.A2678.outerM (v_suf r (u r))
      have hpsd : Mtot.PosSemidef :=
        (hMpref_psd.add (r2678_outerM_psd _)).add (r2678_psd_sum _ _ fun _ _ => r2678_outerM_psd _)
      obtain ⟨q, hqm, hqd, hqev⟩ := r2678_charPolyR_of_psd Mtot hpsd
      refine ⟨q, hqm, hqd, fun z => ?_⟩
      rw [hqev z, Audit.A2678.charF]
      congr 1; dsimp [Mtot]; abel
    choose qju hqju_m hqju_d hqju_ev using hchar_ex
    let gj : Fin (l i) → Polynomial ℝ := fun j =>
      ∑ u : Audit.A2678.ChoiceAt l_suf, Polynomial.C (∏ r : Fin m_suf, p_suf r (u r)) * qju j u
    have hw_suf_sum : ∑ u : Audit.A2678.ChoiceAt l_suf, ∏ r : Fin m_suf, p_suf r (u r) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun r _ => hp.2 _
    have hgj_deg_m : ∀ j : Fin (l i), (gj j).natDegree = n + 1 ∧ (gj j).Monic := by
      intro j
      have hle : (gj j).natDegree ≤ n + 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun u _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (hqju_d j u).le
      have hc : (gj j).coeff (n + 1) = 1 := by
        dsimp [gj]; rw [Polynomial.finsetSum_coeff]
        have : ∀ u, (Polynomial.C (∏ r, p_suf r (u r)) * qju j u).coeff (n + 1) =
            ∏ r, p_suf r (u r) := fun u => by
          rw [Polynomial.coeff_C_mul, ← hqju_d j u, (hqju_m j u).coeff_natDegree, mul_one]
        simp_rw [this]; exact hw_suf_sum
      have hdg := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; norm_num)
      exact ⟨hdg, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdg, hc]⟩
    have hgj_eval : ∀ (j : Fin (l i)) (z : ℂ),
        (gj j).eval₂ Complex.ofRealHom z =
          ∑ u : Audit.A2678.ChoiceAt l_suf,
            (∏ r : Fin m_suf, (p_suf r (u r) : ℂ)) *
              ((z • (1 : Audit.A2678.Mat (n + 1)) - M_pref - Audit.A2678.outerM (v i j)) -
                ∑ r : Fin m_suf, Audit.A2678.outerM (v_suf r (u r))).det := by
      intro j z
      change (Polynomial.eval₂RingHom Complex.ofRealHom z) (gj j) = _
      rw [show gj j = ∑ u : Audit.A2678.ChoiceAt l_suf,
          Polynomial.C (∏ r : Fin m_suf, p_suf r (u r)) * qju j u from rfl, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_mul]
      congr 1
      · simp
      · exact hqju_ev j u z
    have hconv_real : ∀ c : Fin (l i) → ℝ, (∀ j, 0 ≤ c j) → ∑ j, c j = 1 →
        ∀ z : ℂ, (∑ j, Polynomial.C (c j) * gj j).eval₂ Complex.ofRealHom z = 0 → z.im = 0 := by
      intro c hc_nn hc_sum z hz
      by_contra hzim
      let B : Audit.A2678.Mat (n + 1) := ∑ j : Fin (l i), (c j : ℂ) • Audit.A2678.outerM (v i j)
      have hBpsd : B.PosSemidef := r2678_psd_sum _ _ fun j _ =>
        r2678_psd_smul_real (r2678_outerM_psd _) (hc_nn j)
      let Fsuf : Audit.A2678.Mat (n + 1) → ℂ :=
        (List.finRange m_suf).foldr (fun r F => Audit.A2678.act (A_suf r) F) Matrix.det
      have heq_act : (∑ j, Polynomial.C (c j) * gj j).eval₂ Complex.ofRealHom z =
          Audit.A2678.act B Fsuf (z • (1 : Audit.A2678.Mat (n + 1)) - M_pref) := by
        change (Polynomial.eval₂RingHom Complex.ofRealHom z) (∑ j, Polynomial.C (c j) * gj j) = _
        rw [map_sum]
        have hrew : ∑ j : Fin (l i), (Polynomial.eval₂RingHom Complex.ofRealHom z) (Polynomial.C (c j) * gj j) =
            ∑ j : Fin (l i), (c j : ℂ) * (gj j).eval₂ Complex.ofRealHom z :=
          Finset.sum_congr rfl fun j _ => by rw [map_mul]; simp
        rw [hrew]
        simp_rw [hgj_eval]
        have hpeel := Audit.A2678.peel16 (z • (1 : Audit.A2678.Mat (n + 1)) - M_pref)
          (v i) c hc_sum
          (fun u : Audit.A2678.ChoiceAt l_suf => ∏ r : Fin m_suf, (p_suf r (u r) : ℂ))
          (fun u : Audit.A2678.ChoiceAt l_suf => ∑ r : Fin m_suf, Audit.A2678.outerM (v_suf r (u r)))
        have hfn : (fun X : Audit.A2678.Mat (n + 1) =>
            ∑ u : Audit.A2678.ChoiceAt l_suf,
              (∏ r : Fin m_suf, (p_suf r (u r) : ℂ)) *
                (X - ∑ r : Fin m_suf, Audit.A2678.outerM (v_suf r (u r))).det) = Fsuf := by
          funext X
          exact Audit.A2678.iter16 l_suf v_suf p_suf (fun r => hp.2 _) X
        rw [hfn] at hpeel
        rw [← hpeel]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hsub : z • (1 : Audit.A2678.Mat (n + 1)) - M_pref -
            (Audit.A2678.outerM (v i j) + ∑ r : Fin m_suf, Audit.A2678.outerM (v_suf r (u r))) =
            (z • (1 : Audit.A2678.Mat (n + 1)) - M_pref - Audit.A2678.outerM (v i j)) -
            ∑ r : Fin m_suf, Audit.A2678.outerM (v_suf r (u r)) := by abel
        rw [hsub]; ring
      rw [heq_act] at hz
      have hFsuf := Audit.A2678.mixedNZ18 A_suf hAsuf_psd z.im (List.finRange m_suf)
      have hup : Audit.A2678.upper18 z.im (z • (1 : Audit.A2678.Mat (n + 1)) - M_pref) := by
        intro w hw
        have h1 := Audit.A2678.upperI18 (d := n + 1) (z := z) (b := z.im) (mul_self_pos.mpr hzim) w hw
        obtain ⟨_, him⟩ := Complex.nonneg_iff.mp (hMpref_psd.dotProduct_mulVec_nonneg w)
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, ← him, sub_zero]
        exact h1
      exact Audit.A2678.actNZ18 hFsuf.1 hFsuf.2 hBpsd hup hz
    have hcomm := r2678_common_of_convex_real_rooted gj (hl_pos i)
      (fun j => (hgj_deg_m j).2) (fun j => (hgj_deg_m j).1) hconv_real
    have hscaled := r2678_common_scale_pos (fun j : Fin (l i) => w_pref * p i j)
      (fun j => mul_pos (Finset.prod_pos fun k _ => hp.1 k (s k)) (hp.1 i j)) hcomm
    have htarget : (fun j : Fin (l i) => fun z : ℂ =>
        ((w_pref * p i j : ℝ) : ℂ) * (gj j).eval₂ Complex.ofRealHom z) =
      (fun j : Fin (l i) => fun z : ℂ =>
        ∑ t : Audit.A2678.ChoiceAt l,
          if (∀ k : Fin m, k < i → t k = s k) ∧ t i = j then Audit.A2678.leaf v p t z else 0) := by
      funext j z
      rw [Complex.ofReal_mul, hgj_eval j z,
        show (w_pref : ℂ) = ∏ k ∈ Finset.univ.filter (fun k : Fin m => k < i), (p k (s k) : ℂ) by
          simp [w_pref]]
      exact (r2678_tail_mixed_eq l v p hp.2 s i j z).symm
    rwa [htarget] at hscaled

lemma r2678_opBound_of_psd_maxroot {d : ℕ} (M : Audit.A2678.Mat d) (r : ℝ)
    (hd : 0 < d) (hM : M.PosSemidef) (hmax : Audit.A2678.maxroot (Audit.A2678.charF M) r) :
    Audit.A2678.opBound M r := by
  have hH : M.IsHermitian := hM.isHermitian
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  have hev_nn : ∀ k : Fin d, 0 ≤ ev k := fun k => hM.eigenvalues_nonneg k
  have hev_le : ∀ k : Fin d, ev k ≤ r := by
    intro k
    apply hmax.2 (ev k)
    change ((ev k : ℂ) • (1 : Audit.A2678.Mat d) - M).det = 0
    have hmul : ((ev k : ℂ) • (1 : Audit.A2678.Mat d) - M) *ᵥ (b k).ofLp = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hspec := hH.mulVec_eigenvectorBasis k
      rw [show (b k).ofLp = (hH.eigenvectorBasis k).ofLp from rfl, hspec]
      funext i
      simp [Complex.real_smul, ev]
    have hne : (b k).ofLp ≠ 0 := by
      intro hz
      have hnorm := b.orthonormal.1 k
      have heq0 : b k = 0 := (WithLp.equiv 2 (Fin d → ℂ)).injective hz
      simp [heq0] at hnorm
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨(b k).ofLp, hne, hmul⟩
  have hr_nn : 0 ≤ r := (hev_nn ⟨0, hd⟩).trans (hev_le ⟨0, hd⟩)
  intro x hx
  let xE : EuclideanSpace ℂ (Fin d) := WithLp.equiv 2 (Fin d → ℂ) |>.symm x
  have hxE_sq : ‖xE‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [xE, Complex.normSq_eq_norm_sq] using hx
  let yE : EuclideanSpace ℂ (Fin d) := WithLp.equiv 2 (Fin d → ℂ) |>.symm (M.mulVec x)
  have hyE_sq : ∑ i : Fin d, Complex.normSq ((M.mulVec x) i) = ‖yE‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [yE, Complex.normSq_eq_norm_sq]
  rw [hyE_sq]
  have hparseval_x : ‖xE‖ ^ 2 = ∑ k : Fin d, ‖inner ℂ (b k) xE‖ ^ 2 := by
    simpa using (b.sum_sq_norm_inner_right xE).symm
  have hparseval_y : ‖yE‖ ^ 2 = ∑ k : Fin d, ‖inner ℂ (b k) yE‖ ^ 2 := by
    simpa using (b.sum_sq_norm_inner_right yE).symm
  have hinner_eq : ∀ k : Fin d, inner ℂ (b k) yE = (ev k : ℂ) * inner ℂ (b k) xE := by
    intro k
    have hdot : ∀ u v : EuclideanSpace ℂ (Fin d), inner ℂ u v = star u.ofLp ⬝ᵥ v.ofLp := by
      intro u v
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hdot, hdot]
    have h1 : star (b k).ofLp ⬝ᵥ (M *ᵥ xE.ofLp) = star (Mᴴ *ᵥ (b k).ofLp) ⬝ᵥ xE.ofLp := by
      calc star (b k).ofLp ⬝ᵥ (M *ᵥ xE.ofLp)
          = ∑ i : Fin d, ∑ j : Fin d, star ((b k).ofLp i) * (M i j * xE.ofLp j) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        _ = ∑ j : Fin d, ∑ i : Fin d, star ((b k).ofLp i) * (M i j * xE.ofLp j) :=
            Finset.sum_comm
        _ = ∑ j : Fin d, (∑ i : Fin d, star (Mᴴ j i * (b k).ofLp i)) * xE.ofLp j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.conjTranspose_apply, star_mul', star_star]
            ring
        _ = star (Mᴴ *ᵥ (b k).ofLp) ⬝ᵥ xE.ofLp := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum]
    change star (b k).ofLp ⬝ᵥ (M *ᵥ xE.ofLp) = _
    rw [h1, hH.eq, hH.mulVec_eigenvectorBasis k, star_smul, smul_dotProduct]
    change (star (ev k) : ℝ) • (star (b k).ofLp ⬝ᵥ xE.ofLp) = (ev k : ℂ) * (star (b k).ofLp ⬝ᵥ xE.ofLp)
    rw [star_trivial, Complex.real_smul]
  have hle_sq : ‖yE‖ ^ 2 ≤ r ^ 2 := by
    rw [hparseval_y, ← mul_one (r ^ 2), ← hxE_sq, hparseval_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hinner_eq k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hev_nn k), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hev_nn k) (hev_le k) 2) (sq_nonneg _)
  calc Real.sqrt (‖yE‖ ^ 2) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hle_sq
    _ = r := Real.sqrt_sq hr_nn

theorem solution : Audit.A2678.claim_6 := by
  intro d m ε n v p hd hm hε hp_pos hp_sum hsum_id hnorm_le
  obtain ⟨d0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let A : Fin m → Audit.A2678.Mat (d0 + 1) :=
    fun i => ∑ j, (p i j : ℂ) • Audit.A2678.outerM (v i j)
  have hA_psd : ∀ i, (A i).PosSemidef := fun i =>
    r2678_psd_sum Finset.univ _ fun j _ => r2678_psd_smul_real (r2678_outerM_psd _) (hp_pos i j).le
  have hA_tr : ∀ i, Matrix.trace (A i) ≤ (ε : ℂ) := by
    intro i
    have htr_eq : Matrix.trace (A i) =
        ((∑ j, p i j * ∑ k, Complex.normSq (v i j k) : ℝ) : ℂ) := by
      dsimp [A]
      rw [Matrix.trace_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.trace_smul, Complex.real_smul, r2678_trace_outerM, Complex.ofReal_mul]
    rw [htr_eq]
    exact_mod_cast hnorm_le i
  obtain ⟨r_mix, hmax_mix, hr_mix⟩ := r2678_claim_20 A ε hd hm hε hA_psd hsum_id hA_tr
  have hweights : Audit.A2678.weights p := ⟨hp_pos, hp_sum⟩
  have hfam : Audit.A2678.family d0 n (Audit.A2678.leaf v p) :=
    r2678_family_leaf n v p hweights
  have hn_pos : ∀ i, 0 < n i := fun i => by
    by_contra h0
    have hz : n i = 0 := by omega
    have hs := hp_sum i
    have : (∑ j : Fin (n i), p i j) = 0 :=
      Finset.sum_eq_zero fun j _ => Fin.elim0 (Fin.cast hz j)
    linarith
  obtain ⟨s, xs, ym, hxs_max, hym_max, hle_xy⟩ :=
    Audit.A2678.prove_claim_11 d0 m n (Audit.A2678.leaf v p) hn_pos hfam
  have hsum_leaf : (fun z : ℂ => ∑ t : Audit.A2678.ChoiceAt n, Audit.A2678.leaf v p t z) =
      Audit.A2678.mixed A := by
    funext z
    exact Audit.A2678.prove_claim_16 (d0 + 1) m n v p hweights z
  rw [hsum_leaf] at hym_max
  have hxs_le : xs ≤ (1 + Real.sqrt ε) ^ 2 :=
    (hle_xy.trans (hmax_mix.2 ym hym_max.1)).trans hr_mix
  let M : Audit.A2678.Mat (d0 + 1) := ∑ i, Audit.A2678.outerM (v i (s i))
  have hM_psd : M.PosSemidef := r2678_psd_sum Finset.univ _ fun i _ => r2678_outerM_psd _
  have hα_pos : 0 < ∏ i : Fin m, p i (s i) := Finset.prod_pos fun i _ => hp_pos i (s i)
  have hα_ne : (∏ i : Fin m, (p i (s i) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_prod]; exact_mod_cast hα_pos.ne'
  have hmax_char : Audit.A2678.maxroot (Audit.A2678.charF M) xs := by
    refine ⟨?_, fun y hy => hxs_max.2 y ?_⟩
    · have := hxs_max.1
      dsimp [Audit.A2678.leaf] at this
      exact (mul_eq_zero.mp this).resolve_left hα_ne
    · dsimp [Audit.A2678.leaf]
      rw [hy, mul_zero]
  refine ⟨s, fun x hx => (r2678_opBound_of_psd_maxroot M xs hd hM_psd hmax_char x hx).trans hxs_le⟩

end Sub.S8864
