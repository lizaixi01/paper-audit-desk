import Mathlib
import Audit.A3307
import Audit.A3307s46

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s46

open Filter Audit.A3307 Audit.A3307s46
open scoped Topology ENNReal
variable {Y : Type} [Group Y] [Countable Y]

private abbrev Euc (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev UM (n : ℕ) := ↥(unitary (Matrix (Fin n) (Fin n) ℂ))
private noncomputable def bridge (n : ℕ) :
    UM n ≃* (Euc n ≃ₗᵢ[ℂ] Euc n) :=
  let x : Matrix (Fin n) (Fin n) ℂ ≃⋆* (Euc n →L[ℂ] Euc n) :=
    { toMulEquiv := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toStarRingEquiv.toRingEquiv.toMulEquiv
      map_star' := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toStarRingEquiv.map_star' }
  (Unitary.mapEquiv x).toMulEquiv.trans Unitary.linearIsometryEquiv

private theorem action {n : ℕ} (T : unitary (Euc n →L[ℂ] Euc n)) (w : Euc n) :
    Unitary.linearIsometryEquiv T w = T.val w := rfl

private theorem mat_eq {n : ℕ} (M : UM n) (v w : Euc n) :
    inner ℂ (bridge n M w) v =
      ∑ i : Fin n, v.ofLp i * star (∑ j : Fin n, M.val i j * w.ofLp j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hm : bridge n M w = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M.val w := by
    unfold bridge
    dsimp only [MulEquiv.trans_apply]
    rw [action]
    rfl
  rw [hm, Matrix.ofLp_toEuclideanCLM]
  rfl

private theorem matrix_match (a : Y → ℂ) :
    matrixCF a ↔ IsMatrixCoefficient Y a := by
  constructor
  · rintro ⟨n,v,w,M,hu,hm,ha⟩
    let U : Y →* (Euc n.val ≃ₗᵢ[ℂ] Euc n.val) :=
      { toFun := M
        map_one' := by
          apply DFunLike.ext
          intro u
          exact hu u
        map_mul' := by
          intro g h
          apply DFunLike.ext
          intro u
          exact hm g h u }
    let R := (bridge n.val).symm.toMonoidHom.comp U
    refine ⟨n.val,n.property,R,v.ofLp,w.ofLp,?_⟩
    intro g
    rw [← mat_eq (R g) v w]
    have h : bridge n.val (R g) = M g := (bridge n.val).apply_symm_apply (U g)
    rw [h]
    exact ha g
  · rintro ⟨n,hn,M,v,w,ha⟩
    let U := (bridge n).toMonoidHom.comp M
    refine ⟨⟨n,hn⟩,WithLp.toLp 2 v,WithLp.toLp 2 w,U,?_,?_,?_⟩
    · intro u
      rw [map_one]
      rfl
    · intro g h u
      rw [map_mul]
      rfl
    · intro g
      exact (ha g).trans (mat_eq (M g) (WithLp.toLp 2 v) (WithLp.toLp 2 w)).symm

private theorem norm_match (F : W Y) (f : Y → ℂ) :
    sn F f = besNorm Y F f := by
  let x := fun i => ENNReal.ofReal (energy F f i)
  have h : Monotone (fun r : ℝ≥0∞ => r ^ (1/2:ℝ)) :=
    fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)
  have he : (fun i => (1 / ((F i).card : ℝ)) * (∑ a ∈ F i, ‖f a‖ ^ 2)) = energy F f := by
    funext i
    unfold energy avgR
    rw [one_div, div_eq_mul_inv, mul_comm]
  unfold besNorm
  change sn F f = (limsup (ENNReal.ofReal ∘ (fun i => (1 / ((F i).card : ℝ)) * (∑ a ∈ F i, ‖f a‖ ^ 2))) atTop) ^ (1 / 2 : ℝ)
  rw [he]
  change sn F f = (limsup x atTop) ^ (1 / 2 : ℝ)
  rw [h.map_limsup_of_continuousAt (F := atTop) x ENNReal.continuous_rpow_const.continuousAt]
  unfold sn
  congr 1
  funext i
  have H : 0 ≤ energy F f i := by unfold energy avgR; positivity
  exact (congrArg ENNReal.ofReal (Real.sqrt_eq_rpow _)).trans
    (ENNReal.ofReal_rpow_of_nonneg H (by norm_num : 0 ≤ (1/2:ℝ))).symm

private theorem match_L (F : W Y) (f : Y → ℂ) : inL F f ↔ InL2 Y F f := by
  unfold inL InL2
  rw [norm_match]

private theorem match_B (F : W Y) (f : Y → ℂ) :
    gBes F f ↔ IsBesicovitchAlmostPeriodic Y F f := by
  unfold gBes nearC IsBesicovitchAlmostPeriodic
  simp only [Set.mem_ofPred_eq,matrix_match,norm_match]
  rfl

private theorem match_anti (F : W Y) (f : Y → ℂ) :
    gAnti F f ↔ InBesPerp Y F f := by
  unfold gAnti InBesPerp
  simp only [match_L,matrix_match]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  have he : avr F (fun n => f n * a n) = (fun i => 1 / ((F i).card : ℂ) * ∑ g ∈ F i, f g * a g) := by
    funext i
    unfold avr
    rw [one_div, div_eq_mul_inv, mul_comm]
  rw [he]

private theorem match_i (f : Y → ℂ) (a b : ℝ) :
    withinI f a b ↔ (∀ g, ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ f g = (x : ℂ)) := by
  constructor
  · rintro ⟨hr,hb⟩ g
    exact ⟨(f g).re,(hb g).1,(hb g).2,Complex.ext rfl (hr g)⟩
  · intro h
    constructor
    · intro g
      obtain ⟨x,_,_,hx⟩ := h g
      exact (congrArg Complex.im hx).trans (Complex.ofReal_im x)
    · intro g
      obtain ⟨x,l,r,hx⟩ := h g
      rw [hx,Complex.ofReal_re]
      exact ⟨l,r⟩

private theorem match_win (F : W Y) :
    folG F ↔ IsTwoSidedFolner Y F := by
  classical
  have q (g : Y) (i : ℕ) :
      gapSet (F i) ((F i).image (· * g)) =
      ((((F i).image (· * g) \ F i) ∪ (F i \ (F i).image (· * g))).card : ℝ) / (F i).card := by
    unfold gapSet
    rw [Finset.union_comm]
  unfold folG smallMove stableShifts IsTwoSidedFolner
  simp only [q]
  rfl

theorem solution : Audit.A3307.claim_46 ↔ Audit.A3307s46.claim_1 := by
  constructor
  · intro h Y _ _ F hF f hf
    obtain ⟨D,u,hD,hu,hb,hg,hi⟩ := h Y F ((match_win F).mpr hF) f ((match_L F f).mpr hf)
    refine ⟨D,hD,u,(match_L D u).mp hu,(match_B D u).mp hb,
      (match_anti D (f-u)).mp hg,?_⟩
    intro a b ha
    obtain ⟨x,l,r,_⟩ := ha 1
    exact (match_i u a b).mp (hi a b (l.trans r) ((match_i f a b).mpr ha))
  · intro h Y _ _ F hF f hf
    obtain ⟨D,hD,u,hu,hb,hg,hi⟩ := h Y F ((match_win F).mp hF) f ((match_L F f).mp hf)
    refine ⟨D,u,hD,(match_L D u).mpr hu,(match_B D u).mpr hb,
       (match_anti D (f-u)).mpr hg,?_⟩
    intro a b _ ha
    exact (match_i u a b).mpr (hi a b ((match_i f a b).mp ha))

end Sub.S3307s46
