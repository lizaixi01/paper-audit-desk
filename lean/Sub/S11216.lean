import Audit.A10905
import Audit.A10905s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11216

theorem tangent_iff {d m : ℕ} (c : Fin m → Audit.A10905.OptVec d → ℝ)
    (x v : Audit.A10905.OptVec d) :
    v ∈ (Audit.A10905.eqNormal c x).orthogonal ↔
      ∀ i, inner ℝ (gradient (c i) x) v = 0 := by
  rw [Audit.A10905.eqNormal, Submodule.mem_orthogonal]
  constructor
  · intro h i
    exact h _ (Submodule.subset_span (Set.mem_range_self i))
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact h i
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [inner_smul_left, ha, mul_zero]

theorem solution : Audit.A10905.claim_6 ↔ Audit.A10905s6.claim_1 := by
  constructor
  · intro h d m c b α R hα hR hb hc hsum x y hx hy v ht hv
    have hs : Real.sqrt (∑ i, b i ^ 2 / α ^ 2) = 1 / R := by
      rw [hsum, one_div, ← inv_pow, Real.sqrt_sq (inv_pos.mpr hR).le, one_div]
    have hp := h d m c b α (1 / R) ⟨hα, hb, hc, hs.symm⟩ x y hx hy v
      ((tangent_iff c x v).mpr ht) hv
    rw [mul_comm, ← mul_div_assoc, mul_one] at hp
    exact hp
  · intro h d m c b α k hg x y hx hy v ht hv
    obtain ⟨hα, hb, hc, rfl⟩ := hg
    have hn : ∀ i : Fin m, 0 ≤ b i ^ 2 / α ^ 2 :=
      fun i => div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hs : 0 ≤ ∑ i, b i ^ 2 / α ^ 2 := Finset.sum_nonneg (fun i _ => hn i)
    rcases hs.eq_or_lt with hz | hp
    · have he : ∀ i, b i = 0 := by
        intro i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz.symm i
          (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hi).resolve_right (pow_ne_zero _ hα.ne'))
      have heq : v ∈ (Audit.A10905.eqNormal c y).orthogonal := by
        apply (tangent_iff c y v).mpr
        intro i
        have hl := (hb i).2.2 y x
        rw [he i, zero_mul] at hl
        rw [sub_eq_zero.mp (norm_le_zero_iff.mp hl)]
        exact (tangent_iff c x v).mp ht i
      have hzero : (Audit.A10905.eqNormal c y).starProjection v = 0 := by
        let K := Audit.A10905.eqNormal c y
        have hres : v - K.starProjection v ∈ K.orthogonal :=
          K.sub_starProjection_mem_orthogonal v
        have hm : K.starProjection v ∈ K := K.starProjection_apply_mem v
        have hboth : K.starProjection v ∈ K.orthogonal := by
          simpa only [sub_sub_cancel] using K.orthogonal.sub_mem heq hres
        rw [Submodule.mem_orthogonal] at hboth
        have horth := hboth _ hm
        rw [inner_self_eq_zero] at horth
        exact horth
      rw [hzero, norm_zero, ← hz,
        Real.sqrt_zero, zero_mul]
    · have hr := Real.sqrt_pos.2 hp
      have H := h d m c b α (Real.sqrt (∑ i, b i ^ 2 / α ^ 2))⁻¹ hα (inv_pos.mpr hr)
        hb hc (by rw [inv_pow, Real.sq_sqrt hs, one_div, inv_inv]) x y hx hy v
        ((tangent_iff c x v).mp ht) hv
      rw [div_inv_eq_mul, mul_comm] at H
      exact H

end Sub.S11216
