import Mathlib
import Audit.A8707

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9335

open Finset
open Audit.A8707
open Topology

theorem prove_claim_7 : Audit.A8707.claim_7 := by
  intro lam hlam hlam3 alg hcons γ hrob
  set Y : Fin 2 → ℝ := fun _ => 1 with hYdef
  have hYpos : ∀ i, 0 < Y i := fun _ => one_pos
  have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by
    intro k
    have hk := k.isLt
    have hval : k.val = 0 ∨ k.val = 1 := by omega
    rcases hval with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hmem : ∀ i j : Fin 2, i ≠ j → ∀ k : Fin 2, k = i ∨ k = j := by
    intro i j hij k
    rcases h01 i with rfl | rfl <;> rcases h01 j with rfl | rfl <;>
      rcases h01 k with rfl | rfl <;> simp_all
  have hsum2 : ∀ i j : Fin 2, i ≠ j → ∀ f : Fin 2 → ℝ,
      f i + f j = ∑ k : Fin 2, f k := by
    intro i j hij f
    rw [Fin.sum_univ_two]
    rcases h01 i with rfl | rfl <;> rcases h01 j with rfl | rfl <;>
      simp_all [add_comm]
  have hoptY : ncOpt Y = 3 := by
    unfold ncOpt
    apply le_antisymm
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ (1 : Equiv.Perm (Fin 2)))) ?_
      rw [Fin.sum_univ_two]
      norm_num [hYdef]
    · apply Finset.le_inf'
      intro σ _
      rw [Fin.sum_univ_two]
      norm_num [hYdef]
  have key : ∀ i j : Fin 2, i ≠ j →
      alg.comp Y Y i ≤ alg.comp Y Y j →
      1 + 1 / (1 + 6 * lam) ≤ γ := by
    intro i j hij hle
    set t : ℝ := alg.comp Y Y i with htdef
    set w : ℝ := alg.work Y Y t j with hwdef
    have ht_nonneg : 0 ≤ t := alg.comp_nonneg Y Y i hYpos hYpos
    have hwork_i : alg.work Y Y t i = 1 := by
      have h := alg.comp_eq Y Y i hYpos hYpos
      rw [htdef]
      exact h
    have hw_nonneg : 0 ≤ w := by
      have h := alg.work_mono Y Y j 0 t hYpos hYpos le_rfl ht_nonneg
      rw [alg.work_zero Y Y j hYpos hYpos] at h
      exact h
    have ht_ge : 1 + w ≤ t := by
      have h := alg.rate_le_one Y Y 0 t hYpos hYpos le_rfl ht_nonneg
      rw [← hsum2 i j hij] at h
      rw [alg.work_zero Y Y i hYpos hYpos,
        alg.work_zero Y Y j hYpos hYpos, hwork_i] at h
      simp only [sub_zero] at h
      rw [← hwdef] at h
      linarith
    have hcompj_ge : 2 ≤ alg.comp Y Y j := by
      have hc_nonneg : 0 ≤ alg.comp Y Y j :=
        alg.comp_nonneg Y Y j hYpos hYpos
      have h := alg.rate_le_one Y Y 0 (alg.comp Y Y j) hYpos hYpos le_rfl hc_nonneg
      rw [← hsum2 i j hij] at h
      rw [alg.work_zero Y Y i hYpos hYpos,
        alg.work_zero Y Y j hYpos hYpos] at h
      simp only [sub_zero] at h
      have hwork_j : alg.work Y Y (alg.comp Y Y j) j = 1 :=
        alg.comp_eq Y Y j hYpos hYpos
      have hwork_i_ge : 1 ≤ alg.work Y Y (alg.comp Y Y j) i := by
        have hm := alg.work_mono Y Y i t (alg.comp Y Y j) hYpos hYpos
          ht_nonneg hle
        rw [hwork_i] at hm
        exact hm
      rw [hwork_j] at h
      linarith
    have hw_le : w ≤ 3 * lam := by
      have hc := hcons Y hYpos
      rw [hoptY] at hc
      unfold ncAlgCost at hc
      rw [← hsum2 i j hij] at hc
      rw [← htdef] at hc
      linarith
    have hw_lt : w < 1 := by linarith
    have ht_pos : 0 < t := by linarith
    have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 - w →
        2 + 2 * w + ε ≤ γ * (1 + 2 * w + 2 * ε) := by
      intro ε hε hεw
      set b : ℝ := w + ε with hbdef
      set x : Fin 2 → ℝ := Function.update Y j b with hxdef
      have hb_pos : 0 < b := by linarith
      have hb_lt : b < 1 := by linarith
      have hx_pos : ∀ k, 0 < x k := by
        intro k
        by_cases hk : k = j
        · rw [hxdef, hk, Function.update_self]
          exact hb_pos
        · rw [hxdef, Function.update_of_ne hk]
          exact one_pos
      have hx_i : x i = 1 := by
        rw [hxdef, Function.update_of_ne hij]
      have hx_j : x j = b := by
        rw [hxdef, Function.update_self]
      have hwork_eq_lt : ∀ t' : ℝ, 0 ≤ t' → t' < t → ∀ k : Fin 2,
          alg.work Y x t' k = alg.work Y Y t' k := by
        intro t' ht'0 ht' k
        apply alg.nonclairvoyant Y Y x t' hYpos hYpos hx_pos ht'0 _ t' ht'0 le_rfl k
        intro k'
        rcases hmem i j hij k' with hk' | hk' <;> rw [hk']
        · have hlt : alg.work Y Y t' i < 1 := by
            have h := alg.comp_minimal Y Y i t' hYpos hYpos ht'0 ht'
            exact h
          constructor
          · intro hge
            have hYi : Y i = 1 := rfl
            linarith
          · intro _
            rw [hx_i]
            exact hlt
        · have hle_w : alg.work Y Y t' j ≤ w := by
            have hm := alg.work_mono Y Y j t' t hYpos hYpos ht'0 ht'.le
            rw [← hwdef] at hm
            exact hm
          constructor
          · intro hge
            have : Y j = 1 := rfl
            linarith
          · intro _
            rw [hx_j, hbdef]
            linarith
      have hwork_eq_t : ∀ k : Fin 2,
          alg.work Y x t k = alg.work Y Y t k := by
        intro k
        have hcont_x : Continuous (fun s => alg.work Y x s k) :=
          alg.work_cont Y x k hYpos hx_pos
        have hcont_y : Continuous (fun s => alg.work Y Y s k) :=
          alg.work_cont Y Y k hYpos hYpos
        have hlim_x : Filter.Tendsto (fun s => alg.work Y x s k)
            (𝓝[Set.Iio t] t) (𝓝 (alg.work Y x t k)) :=
          hcont_x.continuousWithinAt
        have hlim_y : Filter.Tendsto (fun s => alg.work Y Y s k)
            (𝓝[Set.Iio t] t) (𝓝 (alg.work Y Y t k)) :=
          hcont_y.continuousWithinAt
        have heq : (fun s => alg.work Y x s k) =ᶠ[𝓝[Set.Iio t] t]
            (fun s => alg.work Y Y s k) := by
          have hpos_ev : ∀ᶠ s in 𝓝[Set.Iio t] t, 0 < s :=
            eventually_nhdsWithin_of_eventually_nhds
              (Ioi_mem_nhds ht_pos)
          filter_upwards [hpos_ev, self_mem_nhdsWithin] with s hs0 hslt
          exact hwork_eq_lt s hs0.le hslt k
        have hlim_x' := Filter.Tendsto.congr' heq.symm hlim_y
        exact tendsto_nhds_unique hlim_x hlim_x'
      have hcomp_i_eq : alg.comp Y x i = t := by
        apply le_antisymm
        · by_contra hgt
          push_neg at hgt
          have hlt := alg.comp_minimal Y x i t hYpos hx_pos ht_nonneg hgt
          rw [hwork_eq_t i, hwork_i, hx_i] at hlt
          linarith
        · by_contra hlt
          push_neg at hlt
          have hc_nonneg : 0 ≤ alg.comp Y x i :=
            alg.comp_nonneg Y x i hYpos hx_pos
          have heq1 : alg.work Y x (alg.comp Y x i) i = 1 := by
            have h := alg.comp_eq Y x i hYpos hx_pos
            rw [hx_i] at h
            exact h
          rw [hwork_eq_lt _ hc_nonneg hlt i] at heq1
          have hlt2 := alg.comp_minimal Y Y i (alg.comp Y x i) hYpos hYpos
            hc_nonneg hlt
          linarith
      have hcomp_j_ge : t + ε ≤ alg.comp Y x j := by
        have ht_le : t ≤ alg.comp Y x j := by
          by_contra hlt
          push_neg at hlt
          have hc_nonneg : 0 ≤ alg.comp Y x j :=
            alg.comp_nonneg Y x j hYpos hx_pos
          have heq1 : alg.work Y x (alg.comp Y x j) j = b := by
            have h := alg.comp_eq Y x j hYpos hx_pos
            rw [hx_j] at h
            exact h
          rw [hwork_eq_lt _ hc_nonneg hlt j] at heq1
          have hle_w : alg.work Y Y (alg.comp Y x j) j ≤ w := by
            have hm := alg.work_mono Y Y j (alg.comp Y x j) t hYpos hYpos
              hc_nonneg hlt.le
            rw [← hwdef] at hm
            exact hm
          rw [hbdef] at heq1
          linarith
        have h := alg.rate_le_one Y x t (alg.comp Y x j) hYpos hx_pos
          ht_nonneg ht_le
        rw [← hsum2 i j hij] at h
        have hwork_j : alg.work Y x (alg.comp Y x j) j = b := by
          have hh := alg.comp_eq Y x j hYpos hx_pos
          rw [hx_j] at hh
          exact hh
        have hwork_i_mono : alg.work Y x t i ≤
            alg.work Y x (alg.comp Y x j) i :=
          alg.work_mono Y x i t (alg.comp Y x j) hYpos hx_pos ht_nonneg ht_le
        rw [hwork_eq_t j, hwork_j] at h
        rw [← hwdef] at h
        rw [hbdef] at h
        linarith
      have hoptx : ncOpt x = 1 + 2 * b := by
        unfold ncOpt
        apply le_antisymm
        · have hf_bij : Function.Bijective (fun k : Fin 2 => ![j, i] k) := by
            rw [Fintype.bijective_iff_injective_and_card]
            constructor
            · intro a b hab
              rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
                simp_all
            · simp
          set σ : Equiv.Perm (Fin 2) :=
            Equiv.ofBijective _ hf_bij with hσdef
          have hσ0 : σ 0 = j := by simp [hσdef]
          have hσ1 : σ 1 = i := by simp [hσdef]
          calc Finset.univ.inf' Finset.univ_nonempty
                (fun σ : Equiv.Perm (Fin 2) =>
                  ∑ k : Fin 2, ((2 - k.val : ℕ) : ℝ) * x (σ k))
              ≤ ∑ k : Fin 2, ((2 - k.val : ℕ) : ℝ) * x (σ k) :=
                Finset.inf'_le _ (Finset.mem_univ σ)
            _ = 1 + 2 * b := by
                rw [Fin.sum_univ_two, hσ0, hσ1, hx_j, hx_i]
                show ((2 : ℕ) : ℝ) * b + ((1 : ℕ) : ℝ) * 1 = 1 + 2 * b
                norm_num
                ring
        · apply Finset.le_inf'
          intro σ _
          rw [Fin.sum_univ_two]
          have hσ_ne : σ 0 ≠ σ 1 := by
            intro he
            have := σ.injective he
            simp at this
          rcases hmem i j hij (σ 0) with h0 | h0 <;>
            rcases hmem i j hij (σ 1) with h1 | h1
          · exact absurd (h0.trans h1.symm) hσ_ne
          · rw [h0, h1, hx_i, hx_j]
            norm_num
            linarith
          · rw [h0, h1, hx_j, hx_i]
            norm_num
            linarith
          · exact absurd (h0.trans h1.symm) hσ_ne
      have hrobx := hrob Y x hYpos hx_pos
      rw [hoptx] at hrobx
      unfold ncAlgCost at hrobx
      rw [← hsum2 i j hij, hcomp_i_eq] at hrobx
      rw [hbdef] at hrobx
      linarith
    have hγw : 2 + 2 * w ≤ γ * (1 + 2 * w) := by
      by_contra hlt
      push_neg at hlt
      set δ : ℝ := γ * (1 + 2 * w) - (2 + 2 * w) with hδdef
      have hδ : δ < 0 := by linarith
      set ε : ℝ := min ((1 - w) / 2) (-δ / (2 * (2 * |γ| + 2))) with hεdef
      have hε_pos : 0 < ε := by
        rw [hεdef]
        apply lt_min
        · linarith
        · apply div_pos (by linarith)
          have : 0 ≤ |γ| := abs_nonneg γ
          linarith
      have hε_lt : ε < 1 - w := by
        have h1 : ε ≤ (1 - w) / 2 := min_le_left _ _
        linarith
      have h := hineq ε hε_pos hε_lt
      have hε_bound : ε * (2 * |γ| + 2) ≤ -δ / 2 := by
        have h1 : ε ≤ -δ / (2 * (2 * |γ| + 2)) := min_le_right _ _
        have hpos : (0 : ℝ) < 2 * |γ| + 2 := by
          have := abs_nonneg γ
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
        have heq : (-δ / (2 * (2 * |γ| + 2))) * (2 * |γ| + 2) = -δ / 2 := by
          field_simp
        rw [heq] at h2
        exact h2
      have hγ_le : γ ≤ |γ| := le_abs_self γ
      have hγε : γ * ε ≤ |γ| * ε :=
        mul_le_mul_of_nonneg_right hγ_le hε_pos.le
      have hδeq : δ = γ * (1 + 2 * w) - (2 + 2 * w) := rfl
      linarith [h, hε_bound, hγε, hε_pos, hδ, hδeq]
    have hγ_pos : 0 < γ := by
      by_contra hle
      push_neg at hle
      have : γ * (1 + 2 * w) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
      linarith
    have hden : (0 : ℝ) < 1 + 6 * lam := by linarith
    have h1 : (2 + 2 * w) / (1 + 2 * w) ≤ γ := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * w)]
      linarith [hγw]
    have h2 : (2 + 6 * lam) / (1 + 6 * lam) ≤ (2 + 2 * w) / (1 + 2 * w) := by
      rw [div_le_iff₀ hden, div_mul_eq_mul_div,
        le_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * w)]
      nlinarith [hw_le, hlam]
    have h3 : (2 + 6 * lam) / (1 + 6 * lam) ≤ γ := le_trans h2 h1
    rw [div_le_iff₀ hden] at h3
    have heq : (1 + 1 / (1 + 6 * lam)) * (1 + 6 * lam) = 2 + 6 * lam := by
      rw [add_mul, one_mul, div_mul_cancel₀ 1 hden.ne']
      ring
    apply le_of_mul_le_mul_right _ hden
    rw [heq]
    exact h3
  rcases le_total (alg.comp Y Y 0) (alg.comp Y Y 1) with h | h
  · exact key 0 1 (by decide) h
  · exact key 1 0 (by decide) h

end Sub.S9335
