import Audit.A4535
import Audit.A4535s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5461

open Audit.A4535 Audit.A4535s9 Matrix

variable {d : ℕ}

theorem sq_eq (x : Vec d) : (vnorm x)^2 = sz2 x := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem mat_lower (H : M d) (a : ℝ) (ha : 0 < a) :
    (H - a • (1 : M d)).PosSemidef ↔
      H.IsSymm ∧ HGeLam H a ∧ IsUnit H.det := by
  have idpos : (a • (1 : M d)).PosDef := Matrix.PosDef.one.smul ha
  have q (x : V d) : 0 ≤ star x ⬝ᵥ ((H - a • (1 : M d)) *ᵥ x) ↔
      a * (vnorm x)^2 ≤ vdot x (H.mulVec x) := by
    rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg,sq_eq]
    simp only [vdot,sz2,dotProduct,pow_two]
  constructor
  · intro h
    have p := idpos.add_posSemidef h
    rw [add_sub_cancel] at p
    exact ⟨isHermitian_iff_isSymm.mp p.isHermitian,fun x => (q x).mp
      (h.dotProduct_mulVec_nonneg x),(isUnit_iff_isUnit_det H).mp p.isUnit⟩
  · rintro ⟨s,t,_⟩
    exact posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(isHermitian_iff_isSymm.mpr s).sub idpos.isHermitian,fun x => (q x).mpr (t x)⟩

theorem sameSize (U : M d) (v : V d) : frobSq U + (vnorm v)^2 = total2 U v := by
  rw [sq_eq]
  rfl

theorem solution : Audit.A4535.claim_9 ↔ Audit.A4535s9.claim_1 := by
  constructor
  · intro t d H p k a ha hH
    obtain ⟨s,m,u⟩ := (mat_lower H a ha).mp hH
    obtain ⟨l,e,b⟩ := t d H p a k ha s m u
    refine ⟨l,e,fun U v h => ?_⟩
    rw [e]
    rw [← sameSize] at h ⊢
    exact b U v h
  · intro t d H p a k ha s m u
    obtain ⟨l,e,b⟩ := t H p k a ha ((mat_lower H a ha).mpr ⟨s,m,u⟩)
    refine ⟨l,e,fun U v h => ?_⟩
    rw [sameSize] at h ⊢
    have w := b U v h
    rw [e] at w
    exact w

end Sub.S5461
