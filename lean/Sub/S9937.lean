import Mathlib
import Audit.A4250

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9937

theorem prove_claim_2 : Audit.A4250.claim_2 := by
  intro P p₁ p₂ p₃ p₄ _ _ _ _ hlen hne
  have hdiff : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  -- 两条有向线段之比给出旋转系数，第一对端点确定平移量。
  let a := (p₄ - p₃) / (p₂ - p₁)
  let b := p₃ - a * p₁
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_div, ← hlen, div_self (norm_ne_zero_iff.mpr hdiff)]
  have hrot : a * (p₂ - p₁) = p₄ - p₃ := div_mul_cancel₀ _ hdiff
  have h₁ : a * p₁ + b = p₃ := by unfold b; ring
  have h₂ : a * p₂ + b = p₄ := by
    calc
      a * p₂ + b = a * (p₂ - p₁) + p₃ := by unfold b; ring
      _ = p₄ := by rw [hrot, sub_add_cancel]
  refine ⟨⟨fun z => a * z + b, a, b, ha, fun _ => rfl⟩, ⟨h₁, h₂⟩, ?_⟩
  -- 任意另一个运动的端点等式相减后，平移量消去。
  rintro g ⟨hg₁, hg₂⟩
  obtain ⟨c, d, _, hg⟩ := g.2
  rw [hg] at hg₁ hg₂
  have hc : c = a := by
    apply (eq_div_iff hdiff).mpr
    rw [mul_sub, ← hg₂, ← hg₁, add_sub_add_right_eq_sub]
  rw [hc] at hg₁
  have hd : d = b := add_left_cancel (hg₁.trans h₁.symm)
  apply Subtype.ext
  funext z
  exact (hg z).trans (by rw [hc, hd])

theorem motion_isometry (g : Audit.A4250.Mot) : Isometry g.1 := by
  obtain ⟨a, b, ha, hg⟩ := g.2
  apply Isometry.of_dist_eq
  intro x y
  rw [hg, hg, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub,
    ← mul_sub, norm_mul, ha, one_mul]

theorem prove_claim_7 : Audit.A4250.claim_7 := by
  classical
  intro P g k hk
  have hg := motion_isometry g
  let S := P ∩ Audit.A4250.motionImage P g
  have hS : S.card = k := hk
  -- 投影到像点对，得到交集中两个不同点组成的有序对。
  have hcard : (Audit.A4250.elekesFiber P g).card = S.offDiag.card := by
    unfold Audit.A4250.elekesFiber Audit.A4250.cQset
    refine Finset.card_bij (fun (q : (ℂ × ℂ) × (ℂ × ℂ)) _ => q.2) ?_ ?_ ?_
    · rintro ⟨⟨x, y⟩, u, v⟩ hq
      simp only [Finset.mem_filter] at hq
      obtain ⟨⟨hpoints, heq, hne⟩, hxu, hyv⟩ := hq
      obtain ⟨hxy, huv⟩ := Finset.mem_product.mp hpoints
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      simp only [S, Audit.A4250.motionImage, Finset.mem_offDiag, Finset.mem_inter,
        Finset.mem_image]
      exact ⟨⟨hu, x, hx, hxu⟩, ⟨hv, y, hy, hyv⟩, dist_ne_zero.mp (heq.symm.trans_ne hne)⟩
    -- 保距运动是单射，因此像点对唯一确定原点对。
    · intro q hq r hr hqr
      obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hr).2
      change q.2 = r.2 at hqr
      refine Prod.ext (Prod.ext (hg.injective ?_) (hg.injective ?_)) hqr
      · rw [hx, hu, hqr]
      · rw [hy, hv, hqr]
    -- 两个像点都在交集中，分别取原像即可恢复纤维中的四元组。
    · rintro ⟨u, v⟩ huv
      simp only [S, Audit.A4250.motionImage, Finset.mem_offDiag, Finset.mem_inter,
        Finset.mem_image] at huv
      obtain ⟨⟨hu, x, hx, hxu⟩, ⟨hv, y, hy, hyv⟩, hne⟩ := huv
      have heq : dist x y = dist u v := by rw [← hg.dist_eq x y, hxu, hyv]
      refine ⟨((x, y), (u, v)), ?_, rfl⟩
      simp only [Finset.mem_filter]
      refine ⟨⟨?_, heq, heq.trans_ne (dist_ne_zero.mpr hne)⟩, hxu, hyv⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩,
        Finset.mem_product.mpr ⟨hu, hv⟩⟩
  rw [hcard, Finset.offDiag_card, hS]
  simpa [Nat.descFactorial_succ, Nat.sub_mul, Nat.factorial_two] using
    Nat.descFactorial_eq_factorial_mul_choose k 2

end Sub.S9937
