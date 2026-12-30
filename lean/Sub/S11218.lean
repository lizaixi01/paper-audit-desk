import Audit.A10905
import Audit.A10905s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11218

theorem solution : Audit.A10905.claim_7 ↔ Audit.A10905s7.claim_1 := by
  constructor
  · intro h d m c b α R
    dsimp only
    intro hα hR hb hreg hsum x y hx hy v hv hunit
    have hroot : R⁻¹ = Real.sqrt (∑ i, b i ^ 2 / α ^ 2) := by
      rw [hsum, one_div, ← inv_pow, Real.sqrt_sq (inv_pos.mpr hR).le]
    have hp := h d m c b α R⁻¹ ⟨hα, hb, hreg, hroot⟩ x y hx hy v hv hunit
    rw [div_eq_mul_inv, mul_comm]
    exact hp
  · intro h d m c b α k hg x y hx hy v hv hunit
    obtain ⟨hα, hb, hreg, hk⟩ := hg
    have hnonneg : 0 ≤ k := hk.symm ▸ Real.sqrt_nonneg _
    have hsum : (∑ i, b i ^ 2 / α ^ 2) = k ^ 2 := by
      rw [hk, Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
        div_nonneg (sq_nonneg (b i)) (sq_nonneg α))]
    rcases hnonneg.eq_or_lt with hz | hpos
    · have heq : Audit.A10905.eqNormal c x = Audit.A10905.eqNormal c y := by
        have hgxy : (fun i => gradient (c i) x) = (fun i => gradient (c i) y) := by
          funext i
          have hi := Finset.single_le_sum
            (f := fun j => b j ^ 2 / α ^ 2)
            (fun j _ => div_nonneg (sq_nonneg (b j)) (sq_nonneg α))
            (Finset.mem_univ i)
          rw [hsum, ← hz, zero_pow (by decide : 2 ≠ 0)] at hi
          have hbi : b i = 0 := by
            by_contra hn
            exact (div_pos (sq_pos_of_ne_zero hn) (sq_pos_of_pos hα)).not_ge hi
          have hl := (hb i).2.2 x y
          rw [hbi, zero_mul] at hl
          exact sub_eq_zero.mp (norm_le_zero_iff.mp hl)
        unfold Audit.A10905.eqNormal
        rw [hgxy]
      rw [heq] at hv
      rw [← hz, zero_mul, norm_le_zero_iff]
      have ho := (Audit.A10905.eqNormal c y).le_orthogonal_orthogonal hv
      let T := (Audit.A10905.eqNormal c y).orthogonal
      have hres : v - T.starProjection v ∈ T.orthogonal :=
        T.sub_starProjection_mem_orthogonal v
      have hproj : T.starProjection v ∈ T.orthogonal := by
        simpa only [sub_sub_cancel] using T.orthogonal.sub_mem ho hres
      exact inner_self_eq_zero.mp (hproj _ (T.orthogonalProjectionOnto v).property)
    · have hR : (∑ i, b i ^ 2 / α ^ 2) = 1 / (k⁻¹) ^ 2 := by
        rw [hsum, one_div, inv_pow, inv_inv]
      have hp := h d m c b α k⁻¹ hα (inv_pos.mpr hpos) hb hreg hR x y hx hy v hv hunit
      rw [div_eq_mul_inv, inv_inv, mul_comm] at hp
      exact hp

end Sub.S11218
