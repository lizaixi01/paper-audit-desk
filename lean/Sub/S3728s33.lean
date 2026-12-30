import Mathlib
import Audit.A3728
import Audit.A3728s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3728s33

open Audit.A3728 Audit.A3728s33

set_option maxHeartbeats 4800000 in
theorem solution : Audit.A3728.claim_33 ↔ Audit.A3728s33.claim_1 := by
  classical
  let c : ClientVector 1 := EuclideanSpace.single 0 1
  have hc : ‖c‖ = 1 := by
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have scale (a : ℝ) (ha : 0 ≤ a) : ‖a • c‖ = a := by
    rw [norm_smul, Real.norm_of_nonneg ha, hc, mul_one]
  have quad {d : ℕ} (m : ℝ) (w x : ClientVector d) :
      HasFDerivAt (fun y => m / 2 * ‖y-w‖^2) (m • innerSL ℝ (x-w)) x := by
    have ht : HasFDerivAt (fun y => y-w) (ContinuousLinearMap.id ℝ (ClientVector d)) x :=
      (hasFDerivAt_id x).sub_const w
    convert ht.norm_sq.const_mul (m/2) using 1
    ext v
    simp [two_smul, ContinuousLinearMap.comp_apply] <;> ring
  have quad0 {d : ℕ} (m : ℝ) (x : ClientVector d) :
      HasFDerivAt (fun y => m / 2 * ‖y‖^2) (m • innerSL ℝ x) x := by
    simpa only [sub_zero] using quad m 0 x
  have loc {d : ℕ} (F : ClientVector d → ℝ) (mu : ℝ) (w x : ClientVector d)
      (hF : Differentiable ℝ F) :
      fderiv ℝ (localH F mu w) x = fderiv ℝ F x + mu • innerSL ℝ (x-w) :=
    ((hF x).hasFDerivAt.add (quad mu w x)).fderiv
  constructor
  · intro h d N p F mu gamma L m B w u hN hg hg' hL hm hmu hB hp ht hF hs hh hd hn hi
    have tangent (f : ClientVector d → ℝ) (hf : ConvexOn ℝ Set.univ f)
        (x y : ClientVector d) (D : ClientVector d →L[ℝ] ℝ) (hD : HasFDerivAt f D x) :
        D (y-x) ≤ f y - f x := by
      let z := fun t : ℝ => x + t • (y-x)
      have hz0 : z 0 = x := by simp [z]
      have hz1 : z 1 = y := by simp [z, add_comm x]
      have cv : ConvexOn ℝ Set.univ (fun t => f (z t)) := by
        refine ⟨convex_univ, ?_⟩
        intro a _ b _ r s hr hs hrs
        have eq : z (r • a + s • b) = r • z a + s • z b := by
          unfold z
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hrs, one_smul,
            smul_smul, smul_smul, ← add_smul] <;> rfl
        change f (z (r • a + s • b)) ≤ r • f (z a) + s • f (z b)
        rw [eq]
        exact hf.2 (Set.mem_univ _) (Set.mem_univ _) hr hs hrs
      have hz : HasDerivAt z (y-x) 0 := by
        simpa [z] using (((hasDerivAt_id' (0:ℝ)).smul_const (y-x)).const_add x)
      have hD' : HasFDerivAt f D (z 0) := by rwa [hz0]
      have hdz : HasDerivAt (fun t => f (z t)) (D (y-x)) 0 :=
        hD'.comp_hasDerivAt (0:ℝ) hz
      have hb := cv.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) zero_lt_one hdz
      simpa [slope_def_field, hz0, hz1] using hb
    have move (i : Fin N) :
        barMu mu m * ‖u i-w‖ ≤ (1+gamma) * gradNorm (F i) w := by
      let y := u i
      let f := F i
      let H := localH f mu w
      let g := fun x => f x + m/2 * ‖x‖^2
      have dg (x : ClientVector d) :
          HasFDerivAt g (fderiv ℝ f x + m • innerSL ℝ x) x :=
        ((hF i x).hasFDerivAt.add (quad0 m x))
      have t₁ := tangent g (hh i) w y _ (dg w)
      have t₂ := tangent g (hh i) y w _ (dg y)
      rw [← neg_sub y w, map_neg] at t₂
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, innerSL_apply_apply] at t₁ t₂
      have he : inner ℝ y (y-w) - inner ℝ w (y-w) = ‖y-w‖^2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have low : barMu mu m * ‖y-w‖^2 ≤
          fderiv ℝ H y (y-w) - fderiv ℝ f w (y-w) := by
        unfold H barMu
        rw [loc f mu w y (hF i)]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
        linarith only [t₁, t₂, congrArg (fun a : ℝ => m*a) he]
      have hi' : gradNorm H y ≤ gamma * gradNorm f w := by
        have eq : gradNorm H w = gradNorm f w := by
          unfold gradNorm H
          rw [loc f mu w w (hF i), sub_self, map_zero, smul_zero, add_zero]
        rw [← eq]
        exact hi i
      have op (A : ClientVector d →L[ℝ] ℝ) : |A (y-w)| ≤ ‖A‖ * ‖y-w‖ := by
        simpa only [Real.norm_eq_abs] using A.le_opNorm (y-w)
      have up : fderiv ℝ H y (y-w) - fderiv ℝ f w (y-w) ≤
          ((1+gamma) * gradNorm f w) * ‖y-w‖ := by
        have h₁ := (le_abs_self _).trans (op (fderiv ℝ H y))
        have h₂ := (neg_le_abs _).trans (op (fderiv ℝ f w))
        have h₃ := mul_le_mul_of_nonneg_right hi' (norm_nonneg (y-w))
        unfold gradNorm at h₃ ⊢
        linarith only [h₁, h₂, h₃]
      change barMu mu m * ‖y-w‖ ≤ (1+gamma) * gradNorm f w
      by_cases hy : y = w
      · rw [hy, sub_self, norm_zero, mul_zero]
        unfold gradNorm
        positivity
      · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy))).mp
        rw [mul_assoc, ← sq]
        exact low.trans up
    let q : FedWeights (Fin N) := ⟨p, hp, ht⟩
    let v := fun i => gradNorm (F i) w • c
    have hv (i : Fin N) : ‖v i‖ = gradNorm (F i) w := scale _ (norm_nonneg _)
    have hj : (∑ i, p i * gradNorm (F i) w) ≤ B * gradNorm (globF p F) w := by
      have hj' := h (Fin N) 1 q v
      simp only [fedSquare, fedExpect, q, hv] at hj'
      refine hj'.trans (Real.sqrt_le_iff.mpr ⟨mul_nonneg hB (norm_nonneg _), ?_⟩)
      rw [mul_pow]
      exact hd
    have hy : wBar p u - w = ∑ i, p i • (u i-w) := by
      simp only [wBar, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht, one_smul]
    rw [hy, div_mul_eq_mul_div, le_div_iff₀ hmu, mul_comm _ (barMu mu m)]
    calc
      _ ≤ barMu mu m * ∑ i, ‖p i • (u i-w)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hmu.le
      _ ≤ (1+gamma) * ∑ i, p i * gradNorm (F i) w := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_of_nonneg (hp i), mul_left_comm (barMu mu m),
          mul_left_comm (1+gamma)]
        exact mul_le_mul_of_nonneg_left (move i) (hp i)
      _ ≤ (1+gamma) * (B * gradNorm (globF p F) w) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      _ = _ := by ring
  · intro h J fi d q v
    let N := Fintype.card J
    let e : Fin N ≃ J := (Fintype.equivFin J).symm
    let p := fun i => q.weight (e i)
    let a := fun i => ‖v (e i)‖
    let M := ∑ i, p i * a i
    let S := ∑ i, p i * a i ^ 2
    have hp (i : Fin N) : 0 ≤ p i := q.nonnegative _
    have ht : ∑ i, p i = 1 := (e.sum_comp q.weight).trans q.total
    have ha (i : Fin N) : 0 ≤ a i := norm_nonneg _
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
    have hm : fedExpect q (fun j => ‖v j‖) = M :=
      (e.sum_comp (fun j => q.weight j * ‖v j‖)).symm
    have hs : fedSquare q v = S :=
      (e.sum_comp (fun j => q.weight j * ‖v j‖^2)).symm
    rw [hm, hs]
    by_cases hM : 0 < M
    · have hn : 0 < N := by
        have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
          apply Finset.nonempty_iff_ne_empty.mpr
          intro hempty
          have ht' := ht
          rw [hempty, Finset.sum_empty] at ht'
          exact zero_ne_one ht'
        obtain ⟨i, _⟩ := hne
        exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
      let z := fun i => a i • c
      let F := fun (i : Fin N) (x : ClientVector 1) =>
        inner ℝ (z i) x - (1:ℝ)/2 * ‖x‖^2
      let u := fun i => -z i
      let B := Real.sqrt S / M
      have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) hM.le
      have hBM : B * M = Real.sqrt S := div_mul_cancel₀ _ hM.ne'
      have hz : ∑ i, p i • z i = M • c := by
        simp only [z, M, Finset.sum_smul, smul_smul]
      have hbar : ‖wBar p u - 0‖ = M := by
        simp only [sub_zero, wBar, u, smul_neg, Finset.sum_neg_distrib, norm_neg, hz]
        exact scale _ hM.le
      have df (i : Fin N) (x : ClientVector 1) :
          HasFDerivAt (F i) (innerSL ℝ (z i) - innerSL ℝ x) x := by
        have hq := quad0 1 x
        rw [one_smul] at hq
        exact (innerSL ℝ (z i)).hasFDerivAt.sub hq
      have hF (i : Fin N) : Differentiable ℝ (F i) :=
        fun x => (df i x).differentiableAt
      have df0 (i : Fin N) : HasFDerivAt (F i) (innerSL ℝ (z i)) 0 := by
        simpa only [map_zero, sub_zero] using df i 0
      have hgrad (i : Fin N) : gradNorm (F i) 0 = a i := by
        rw [gradNorm, (df0 i).fderiv, innerSL_apply_norm]
        exact scale _ (ha i)
      have hglob : gradNorm (globF p F) 0 = M := by
        have hD : HasFDerivAt (globF p F) (∑ i, p i • innerSL ℝ (z i)) 0 := by
          convert (HasFDerivAt.sum (u := Finset.univ) (A := fun i x => p i * F i x)
            (A' := fun i => p i • innerSL ℝ (z i)) (fun i _ => (df0 i).const_mul (p i))) using 1
          all_goals funext x; simp [globF, Finset.sum_apply]
        have eq : (∑ i, p i • innerSL ℝ (z i)) = innerSL ℝ (∑ i, p i • z i) := by
          ext x
          simp [ContinuousLinearMap.sum_apply, innerSL_apply_apply, sum_inner, real_inner_smul_left]
        rw [gradNorm, hD.fderiv, eq, innerSL_apply_norm, hz]
        exact scale _ hM.le
      have hsmooth (i : Fin N) : IsLSmooth 1 (F i) := by
        intro x y
        have ed : innerSL ℝ (z i) - innerSL ℝ x - (innerSL ℝ (z i) - innerSL ℝ y) =
            innerSL ℝ (y-x) := by rw [map_sub]; abel
        rw [(df i x).fderiv, (df i y).fderiv, ed, innerSL_apply_norm, norm_sub_rev y x, one_mul]
      have hlow (i : Fin N) : HessianLowerBound 1 (F i) := by
        simp only [HessianLowerBound, F, sub_add_cancel]
        refine ⟨convex_univ, ?_⟩
        intro x _ y _ r s _ _ _
        simp only [inner_add_right, real_inner_smul_right, smul_eq_mul, le_refl]
      have hdis : BLocalDissimilar p F 0 B := by
        simp only [BLocalDissimilar, hgrad, hglob, ← mul_pow, hBM, Real.sq_sqrt hS]
        exact le_rfl
      have hne : fderiv ℝ (globF p F) 0 ≠ 0 := by
        apply norm_pos_iff.mp
        change 0 < gradNorm (globF p F) 0
        rwa [hglob]
      have hi (i : Fin N) : GammaInexactAt 2 0 (F i) 0 (u i) := by
        rw [GammaInexactAt, zero_mul, gradNorm, loc _ _ _ _ (hF i), (df i _).fderiv, sub_zero]
        have hz' : innerSL ℝ (z i) - innerSL ℝ (u i) + (2:ℝ) • innerSL ℝ (u i) = 0 := by
          unfold u
          rw [map_neg, two_smul]
          abel
        rw [hz', norm_zero]
      have r := h 1 N p F 2 0 1 1 B 0 u hn le_rfl zero_le_one one_pos one_pos
        (by norm_num [barMu]) hB hp ht hF hsmooth hlow hdis hne hi
      rw [hbar, hglob] at r
      norm_num [barMu, hBM] at r
      exact r
    · exact (le_of_not_gt hM).trans (Real.sqrt_nonneg _)

end Sub.S3728s33
