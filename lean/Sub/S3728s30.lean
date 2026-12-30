import Mathlib
import Audit.A3728
import Audit.A3728s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3728s30

open Audit.A3728 Audit.A3728s30

open Filter Topology

set_option maxHeartbeats 6000000 in
theorem solution : Audit.A3728.claim_30 ↔ Audit.A3728s30.claim_1 := by
  have toFamily (h : Audit.A3728.claim_30) : Audit.A3728s30.claim_1 := by
    intro d ι fi p F L m μ γ B ε D w u hp ht hL hF hf hm hH hμ hγ hg hB hn hd hb hu
    let e := (Fintype.equivFin ι).symm
    let q : FedWeights (Fin (Fintype.card ι)) := ⟨fun i => p (e i), fun i => hp _, (e.sum_comp p).trans ht⟩
    let g := fun i => gradient (F i)
    have hgF (i : ι) : fedGradient (F i) (g i) :=
      fun x => ((hF i).1 x).hasGradientAt
    have hgrad : gradient (globalObj p F) w = meanVec p (fun i => g i w) := by
      apply HasGradientAt.gradient
      change HasFDerivAt (globalObj p F) (innerSL ℝ (∑ i, p i • g i w)) w
      have key : innerSL ℝ (∑ i, p i • g i w) = ∑ i, p i • innerSL ℝ (g i w) := by
        ext v
        simp [ContinuousLinearMap.sum_apply, innerSL_apply_apply, sum_inner, real_inner_smul_left]
      rw [key]
      convert (HasFDerivAt.sum (u := Finset.univ) (A := fun i x => p i * F i x)
          (A' := fun i => p i • innerSL ℝ (g i w)) (fun i _ => (hgF i w).const_mul (p i))) using 1
      all_goals funext x; simp [globalObj, Finset.sum_apply]
    have hc : fedMean q (fun i => g (e i) w) = gradient (globalObj p F) w :=
      (e.sum_comp (fun i => p i • g i w)).trans hgrad.symm
    have hy : fedMean q (fun i => u (e i)) = meanVec p u :=
      e.sum_comp (fun i => p i • u i)
    have hobj (x : Euc d) : fedGlobal q (fun i => F (e i)) x = globalObj p F x :=
      e.sum_comp (fun i => p i * F i x)
    have hM : fedMean q (fun i => g (e i) (u (e i)) - g (e i) w -
        fedProxGrad (g (e i)) μ w (u (e i))) = Mvec p F μ w u :=
      e.sum_comp (fun i => p i • (g i (u i) - g i w - localErr (F i) μ w (u i)))
    have hdis : fedBLocal q (fun i => g (e i) w) B := by
      unfold fedBLocal
      rw [hc, mul_comm _ (B ^ 2)]
      exact le_trans (e.sum_comp (fun i => p i * ‖g i w‖ ^ 2)).le hd
    have hlo (i : ι) : fedLowerHessian (g i) m := by
      intro x
      refine ⟨fderiv ℝ (g i) x, ((hH i).1 x).hasFDerivAt, fun v => ?_⟩
      rw [real_inner_comm]
      exact (hH i).2 x v
    have hin (i : ι) : fedInexact (g i) μ γ w (u i) := by
      refine ⟨hγ, hg, ?_⟩
      unfold fedProxGrad
      rw [sub_self, smul_zero, add_zero]
      exact hu i
    have r := h _ d q (fun i => F (e i)) (fun i => g (e i)) L m μ γ B w (fun i => u (e i))
      (fun i => hgF _) (fun i => ⟨hL, fun x y => (hF (e i)).2 y x⟩)
      (fun i => hlo _) hL hm.le hμ hγ (by linarith) (fun i => hin _) hdis
    dsimp only at r
    simp only [hc, hy, hM, hobj] at r
    exact r

  have clientStep (h : Audit.A3728s30.claim_1) {d : ℕ} {F : Euc d → ℝ} {g : Euc d → Euc d}
      {L m μ γ : ℝ} {w v : Euc d}
      (hF : fedGradient F g) (hs : fedGradSmooth g L) (hh : fedLowerHessian g m)
      (hm : 0 < m) (hμ : 0 < μ - m) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
      (hn : g w ≠ 0) (hu : ‖g v + μ • (v - w)‖ ≤ γ * ‖g w‖) :
      F v ≤ F w + inner ℝ (g w) (v-w) + L/2 * ‖v-w‖^2 ∧
      (0 < L → (μ-m) * ‖v-w‖ ≤ (1+γ) * ‖g w‖) := by
    have ge : gradient F = g :=
      funext fun x => (show HasGradientAt F (g x) x from hF x).gradient
    have hs' : SmoothL L F := by
      refine ⟨fun x => (hF x).differentiableAt, ?_⟩
      rw [ge]
      exact fun x y => hs.2 y x
    have hh' : HessianLower m F := by
      unfold HessianLower
      rw [ge]
      constructor
      · intro x
        obtain ⟨D, hD, _⟩ := hh x
        exact hD.differentiableAt
      · intro x v
        obtain ⟨D, hD, hv⟩ := hh x
        change _ ≤ inner ℝ (fderiv ℝ g x v) v
        rw [hD.fderiv, real_inner_comm]
        exact hv v
    let p := fun _ : Unit => (1 : ℝ)
    let A := fun _ : Unit => F
    have eq : globalObj p A = F := by
      funext x
      simp [globalObj, p, A]
    have hd (x : Euc d) : Dissimilar p A 1 x := by
      unfold Dissimilar
      rw [eq]
      simp [p, A]
    have hf : SmoothL L (globalObj p A) := by rw [eq]; exact hs'
    have hn' : gradient (globalObj p A) w ≠ 0 := by rwa [eq, ge]
    have hi : Inexact F μ γ w v := by rwa [Inexact, ge]
    have r := h d Unit p A L m μ γ 1 1 1 w (fun _ => v)
      (fun _ => zero_le_one) (by simp [p]) hs.1 (fun _ => hs') hf hm (fun _ => hh')
      hμ hγ hg le_rfl hn' (hd w) ⟨one_pos, one_pos, fun x _ => hd x⟩ (fun _ => hi)
    have r₁ := r.1
    have r₂ := r.2.1
    rw [eq, ge] at r₁ r₂
    simp only [meanVec, Mvec, localErr, p, A, ge, Fintype.sum_unique, one_smul] at r₁ r₂
    refine ⟨r₁, fun hL => ?_⟩
    have hpos : 0 < μ := by linarith
    have hmvec : g v - g w - (g v + μ • (v-w)) = -(g w) - μ • (v-w) := by abel
    rw [hmvec, inner_sub_right (g w) (-(g w)) (μ • (v-w)), inner_neg_right, real_inner_self_eq_norm_sq,
      real_inner_smul_right] at r₂
    have hc : F w - 1/μ * ‖g w‖^2 - 1/μ * (-‖g w‖^2 - μ * inner ℝ (g w) (v-w)) =
        F w + inner ℝ (g w) (v-w) := by field_simp <;> ring
    rw [hc] at r₂
    have ht := le_of_add_le_add_left r₂
    apply le_of_sq_le_sq _ (by positivity)
    have hq : L/2 * ‖v-w‖^2 ≤ L/2 * (((1+γ) * ‖g w‖)^2 / (μ-m)^2) :=
      ht.trans_eq (by field_simp <;> ring)
    have hdv := (mul_le_mul_iff_right₀ (show 0 < L/2 by positivity)).mp hq
    rw [mul_pow, mul_comm ((μ-m)^2)]
    exact (le_div_iff₀ (show 0 < (μ-m)^2 by positivity)).mp hdv

  have shiftedClient (h : Audit.A3728s30.claim_1) {d : ℕ} {F : Euc d → ℝ} {g : Euc d → Euc d}
      {L m m' μ : ℝ} {w v : Euc d}
      (hF : fedGradient F g) (hs : fedGradSmooth g L) (hh : fedLowerHessian g m)
      (hmm : m ≤ m') (hm : 0 < m') (hμ : 0 < μ - m')
      (a : Euc d) (hn : g w + a ≠ 0) (hv : g v + a + μ • (v-w) = 0) :
      F v ≤ F w + inner ℝ (g w) (v-w) + L/2 * ‖v-w‖^2 ∧
      (0 < L → (μ-m') * ‖v-w‖ ≤ ‖g w + a‖) := by
    have hf : fedGradient (fun x => F x + inner ℝ a x) (fun x => g x + a) := by
      intro x
      change HasFDerivAt (fun y => F y + inner ℝ a y) (innerSL ℝ (g x + a)) x
      rw [map_add]
      exact (hF x).add (innerSL ℝ a).hasFDerivAt
    have hs' : fedGradSmooth (fun x => g x + a) L :=
      ⟨hs.1, fun x y => by simpa only [add_sub_add_right_eq_sub] using hs.2 x y⟩
    have hh' : fedLowerHessian (fun x => g x + a) m' := by
      intro x
      obtain ⟨D, hD, hD'⟩ := hh x
      exact ⟨D, hD.add_const a, fun z =>
        (mul_le_mul_of_nonneg_right (neg_le_neg hmm) (sq_nonneg ‖z‖)).trans (hD' z)⟩
    have r := clientStep h (w := w) (v := v) hf hs' hh' hm hμ
      (le_refl (0:ℝ)) zero_le_one hn (by rw [hv, norm_zero, zero_mul])
    constructor
    · have r₁ := r.1
      simp only [inner_add_left, inner_sub_right] at r₁ ⊢
      linarith only [r₁]
    · intro hL
      simpa using r.2 hL

  have clientUpper (h : Audit.A3728s30.claim_1) {d : ℕ} {F : Euc d → ℝ} {g : Euc d → Euc d}
      {L m : ℝ} (hF : fedGradient F g) (hs : fedGradSmooth g L)
      (hh : fedLowerHessian g m) (hm : 0 ≤ m) (w v : Euc d) :
      F v ≤ F w + inner ℝ (g w) (v-w) + L/2 * ‖v-w‖^2 := by
    by_cases he : v = w
    · simp [he]
    let r := L+m+2
    let a := -g v - r • (v-w)
    have hL := hs.1
    have hr : 0 < r := by unfold r; linarith
    have hn : g w + a ≠ 0 := by
      intro hz
      have eq : r • (v-w) = g w - g v := by
        calc
          _ = g w - g v - (g w + a) := by unfold a; abel
          _ = _ := by rw [hz, sub_zero]
      have heq := congrArg norm eq
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_sub_rev (g w)] at heq
      have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have ht : L < r := by unfold r; linarith
      have hl := mul_lt_mul_of_pos_right ht hp
      rw [heq] at hl
      exact (not_lt_of_ge (hs.2 w v)) hl
    exact (shiftedClient h (m' := m+1) (μ := r) (w := w) (v := v) hF hs hh
      (by linarith) (by linarith) (by unfold r; linarith) a hn (by unfold a; abel)).1

  have clientMove (h : Audit.A3728s30.claim_1) {d : ℕ} {F : Euc d → ℝ} {g : Euc d → Euc d}
      {L m μ γ : ℝ} {w v : Euc d}
      (hF : fedGradient F g) (hs : fedGradSmooth g L) (hh : fedLowerHessian g m)
      (hm : 0 ≤ m) (hμ : 0 < μ-m) (hi : fedInexact g μ γ w v) :
      ‖v-w‖ ≤ ((1+γ)/(μ-m)) * ‖g w‖ := by
    obtain ⟨hγ,hg,hu⟩ := hi
    unfold fedProxGrad at hu
    rw [sub_self, smul_zero, add_zero] at hu
    have hL := hs.1
    have hs' : fedGradSmooth g (L+1) :=
      ⟨by linarith, fun x y => (hs.2 x y).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ, mul_comm ‖v-w‖]
    by_cases hn : g w = 0
    · by_cases he : v = w
      · simp [he, hn]
      rw [hn, norm_zero, mul_zero] at hu ⊢
      have hv := norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))
      let t := (μ-m)/4
      have ht : 0 < t := by unfold t; positivity
      have ha : g w + t • (v-w) ≠ 0 := by
        rw [hn, zero_add]
        exact smul_ne_zero ht.ne' (sub_ne_zero.mpr he)
      have heq : g v + t • (v-w) + (μ-t) • (v-w) = 0 := by
        rw [sub_smul]
        calc
          _ = g v + μ • (v-w) := by abel
          _ = _ := hv
      have hb := (shiftedClient h (w := w) (v := v) (m' := m+t) (μ := μ-t) hF hs' hh
        (by linarith) (by linarith) (by unfold t; linarith) _ ha heq).2 (by linarith)
      rw [hn, zero_add, norm_smul, Real.norm_of_nonneg ht.le] at hb
      unfold t at hb
      linarith only [hb]
    · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (μ-(m+t)) * ‖v-w‖ ≤ (1+γ) * ‖g w‖ := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hμ)]
          with t ht ht'
        change 0 < t at ht
        change t < μ-m at ht'
        have hh' : fedLowerHessian g (m+t) := by
          intro x
          obtain ⟨D, hD, hD'⟩ := hh x
          exact ⟨D, hD, fun z =>
            (mul_le_mul_of_nonneg_right (show -(m+t) ≤ -m by linarith) (sq_nonneg ‖z‖)).trans (hD' z)⟩
        exact (clientStep h (v := v) (w := w) (μ := μ) hF hs' hh'
          (by linarith) (by linarith) hγ hg hn hu).2 (by linarith)
      have hc : Continuous (fun t : ℝ => (μ-(m+t)) * ‖v-w‖) := by fun_prop
      simpa using le_of_tendsto (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto hev

  have meanEstimate {N d : ℕ} (p : FedWeights (Fin N)) (z v : Fin N → Euc d)
      {B a : ℝ} (hB : 0 ≤ B) (hd : fedBLocal p z B) (ha : 0 ≤ a)
      (hv : ∀ i, ‖v i‖ ≤ a * ‖z i‖) :
      ‖fedMean p v‖ ≤ a * (B * ‖fedMean p z‖) := by
    let b := ∑ i, p.weight i * ‖z i‖
    have hsq : b ^ 2 ≤ fedSquare p z := by
      have h : (∑ i, (p.weight i * ‖z i‖ * (2*b) - p.weight i * b^2)) ≤ fedSquare p z := by
        unfold fedSquare fedExpect
        apply Finset.sum_le_sum
        intro i _
        nlinarith only [mul_nonneg (p.nonnegative i) (sq_nonneg (‖z i‖ - b))]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, p.total] at h
      change b * (2*b) - 1*b^2 ≤ _ at h
      linarith only [h]
    have hb : b ≤ B * ‖fedMean p z‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_comm (B^2)]
      exact hsq.trans hd
    calc
      ‖fedMean p v‖ ≤ ∑ i, ‖p.weight i • v i‖ := norm_sum_le _ _
      _ ≤ ∑ i, a * (p.weight i * ‖z i‖) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_of_nonneg (p.nonnegative i), mul_left_comm a]
        exact mul_le_mul_of_nonneg_left (hv i) (p.nonnegative i)
      _ = a * b := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb ha

  have meanUpper (h : Audit.A3728s30.claim_1) {N d : ℕ} (p : FedWeights (Fin N))
      {F : Fin N → Euc d → ℝ} {g : Fin N → Euc d → Euc d} {L m : ℝ}
      (hF : ∀ i, fedGradient (F i) (g i)) (hs : ∀ i, fedGradSmooth (g i) L)
      (hh : ∀ i, fedLowerHessian (g i) m) (hm : 0 ≤ m) (w y : Euc d) :
      fedGlobal p F y ≤ fedGlobal p F w +
        inner ℝ (fedMean p (fun i => g i w)) (y-w) + L/2 * ‖y-w‖^2 := by
    have r := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (clientUpper h (hF i) (hs i) (hh i) hm w y) (p.nonnegative i)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul] at r
    unfold fedGlobal fedExpect fedMean
    rw [sum_inner]
    simp only [real_inner_smul_left]
    exact r

  have toFinite (h : Audit.A3728s30.claim_1) : Audit.A3728.claim_30 := by
    intro N d p F g L m μ γ B w u hF hs hh hL hm hμ hγ hB hu hd
    let z := fun i => g i w
    let c := fedMean p z
    let y := fedMean p u
    let e := fun i => fedProxGrad (g i) μ w (u i)
    let V := fun i => g i (u i) - g i w - e i
    let M := fedMean p V
    let A := (1+γ)/(μ-m)
    let R := L*(1+γ)^2*B^2/(2*(μ-m)^2)
    have hpos : 0 < μ := by linarith
    have hA : 0 ≤ A := by unfold A; positivity
    have hmove (i : Fin N) : ‖u i-w‖ ≤ A * ‖z i‖ :=
      clientMove h (hF i) (hs i) (hh i) hm hμ (hu i)
    have hy : y-w = fedMean p (fun i => u i-w) := by
      simp only [y, fedMean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, p.total, one_smul]
    have hyb : ‖y-w‖ ≤ A * (B * ‖c‖) := by
      rw [hy]
      exact meanEstimate p z _ hB hd hA hmove
    have he (i : Fin N) : ‖e i‖ ≤ γ * ‖z i‖ := by
      have r := (hu i).2.2
      unfold fedProxGrad at r
      rw [sub_self, smul_zero, add_zero] at r
      exact r
    have hV (i : Fin N) : ‖V i‖ ≤ (L*A + γ) * ‖z i‖ := by
      calc
        _ ≤ ‖g i (u i) - g i w‖ + ‖e i‖ := norm_sub_le _ _
        _ ≤ L * (A * ‖z i‖) + γ * ‖z i‖ :=
          add_le_add (((hs i).2 w (u i)).trans (mul_le_mul_of_nonneg_left (hmove i) hL)) (he i)
        _ = _ := by ring
    have hMb : ‖M‖ ≤ (L*A + γ) * (B * ‖c‖) :=
      meanEstimate p z V hB hd (by positivity) hV
    have hM : M = -c - μ • (y-w) := by
      calc
        M = ∑ i, (-(p.weight i • z i) - μ • (p.weight i • (u i-w))) := by
          unfold M fedMean
          apply Finset.sum_congr rfl
          intro i _
          have eq : V i = -z i - μ • (u i-w) := by
            unfold V z e fedProxGrad
            abel
          rw [eq, smul_sub, smul_neg, smul_comm (p.weight i) μ]
        _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum, hy] <;> rfl
    have hMinner : -inner ℝ c M ≤ ‖c‖ * ((L*A + γ) * (B * ‖c‖)) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hMb (norm_nonneg _)))
    refine ⟨meanUpper h p hF hs hh hm w y, ?_, ?_⟩
    · change fedGlobal p F w + inner ℝ c (y-w) + L/2*‖y-w‖^2 ≤
        fedGlobal p F w - 1/μ*‖c‖^2 - 1/μ*inner ℝ c M + R*‖c‖^2
      rw [hM, inner_sub_right c (-c) (μ • (y-w)), inner_neg_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
      have hc : fedGlobal p F w - 1/μ*‖c‖^2 - 1/μ*(-‖c‖^2 - μ*inner ℝ c (y-w)) =
          fedGlobal p F w + inner ℝ c (y-w) := by field_simp <;> ring
      rw [hc]
      refine add_le_add le_rfl ?_
      calc
        _ ≤ L/2 * (A * (B * ‖c‖))^2 := by gcongr
        _ = R * ‖c‖^2 := by unfold R A; field_simp <;> ring
    · change fedGlobal p F w - 1/μ*‖c‖^2 - 1/μ*inner ℝ c M + R*‖c‖^2 ≤
        fedGlobal p F w - fedRhoBase L m μ γ B * ‖c‖^2
      rw [sub_eq_add_neg _ (1/μ*inner ℝ c M), ← mul_neg]
      calc
        _ ≤ fedGlobal p F w - 1/μ*‖c‖^2 +
            1/μ*(‖c‖ * ((L*A + γ) * (B * ‖c‖))) + R*‖c‖^2 :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMinner (by positivity))) le_rfl
        _ = _ := by unfold fedRhoBase R A; field_simp <;> ring

  exact ⟨toFamily, toFinite⟩

end Sub.S3728s30
