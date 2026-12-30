import Audit.A10905
import Audit.A10905s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11219

open Audit.A10905

theorem tangent_iff {d m : ℕ} (c : Fin m → OptVec d → ℝ) (y z : OptVec d) :
    z ∈ (eqNormal c y).orthogonal ↔ ∀ i, inner ℝ (gradient (c i) y) z = 0 := by
  constructor
  · intro h i
    exact h _ (Submodule.subset_span (Set.mem_range_self i))
  · intro h v hv
    change v ∈ Submodule.span ℝ (Set.range fun i => gradient (c i) y) at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

theorem proj_in {d : ℕ} (K : Submodule ℝ (OptVec d)) (v : OptVec d) :
    K.starProjection v ∈ K :=
  (K.orthogonalProjectionOnto v).property

theorem projection_sq {d : ℕ} (K : Submodule ℝ (OptVec d)) (v z : OptVec d)
    (hz : z ∈ K) :
    ‖v - z‖ ^ 2 = ‖v - K.starProjection v‖ ^ 2 + ‖K.starProjection v - z‖ ^ 2 := by
  have he : inner ℝ (v - K.starProjection v) (K.starProjection v - z) = 0 := by
    rw [real_inner_comm]
    exact K.sub_starProjection_mem_orthogonal v _ (K.sub_mem (proj_in K v) hz)
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he
  simpa only [sub_add_sub_cancel, sq] using hs

theorem proj_best {d : ℕ} (K : Submodule ℝ (OptVec d)) (v z : OptVec d)
    (hz : z ∈ K) : ‖v - K.starProjection v‖ ≤ ‖v - z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [projection_sq K v z hz]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem proj_unique {d : ℕ} (K : Submodule ℝ (OptVec d)) (v p : OptVec d)
    (hp : p ∈ K) (hb : ‖v - p‖ ≤ ‖v - K.starProjection v‖) :
    p = K.starProjection v := by
  have hl := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb
  rw [projection_sq K v p hp] at hl
  have hz : ‖K.starProjection v - p‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem solution : Audit.A10905.claim_8 ↔ Audit.A10905s8.claim_1 := by
  constructor
  · intro h
    unfold Audit.A10905s8.claim_1
    dsimp only
    intro d m c g b α hα hb hg hL hr y hy η v _ hv p hp hpb u hu hub
    have hge : g = fun i x => gradient (c i) x := by
      funext i x
      have hd : HasGradientAt (c i) (g i x) x := hg i x
      exact hd.gradient.symm
    subst g
    have hgeom : eqGeometry c b α (Real.sqrt (∑ i, b i ^ 2 / α ^ 2)) :=
      ⟨hα, fun i => ⟨hb i, fun x => (hg i x).differentiableAt, hL i⟩, hr, rfl⟩
    have hpe : p = (eqNormal c y).orthogonal.starProjection v :=
      proj_unique _ v p ((tangent_iff c y p).mpr hp)
        (hpb _ ((tangent_iff c y _).mp (proj_in _ v)))
    subst p
    apply h d m c b α _ hgeom y hy v hv η u hu
    intro z hz
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hub z hz)
  · intro h
    unfold Audit.A10905.claim_8
    dsimp only
    intro d m c b α k hgeom y hy v hv η u hu hub
    obtain ⟨hα, hb, hr, rfl⟩ := hgeom
    have hbest := h d m c (fun i x => gradient (c i) x) b α hα (fun i => (hb i).1)
      (fun i x => ((hb i).2.1 x).hasGradientAt) (fun i => (hb i).2.2) hr y hy
    have hstep (t : ℝ) (a : OptVec d) (ht : 0 ≤ t) (ha : ‖a‖ = 1) :=
      hbest t a ht ha _ ((tangent_iff c y _).mp (proj_in _ a))
        (fun z hz => proj_best _ a z ((tangent_iff c y z).mpr hz)) u hu
    have hm : ∀ z, eqFeas c z → ‖y + η • v - u‖ ≤ ‖y + η • v - z‖ :=
      fun z hz => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hub z hz)
    rcases le_total 0 η with he | he
    · exact hstep η v he hv hm
    · have hn := hstep (-η) (-v) (neg_nonneg.mpr he) (by rw [norm_neg, hv])
      simp only [map_neg, neg_smul, smul_neg, neg_neg, neg_sq] at hn
      exact hn hm

end Sub.S11219
