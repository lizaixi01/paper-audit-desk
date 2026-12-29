import Mathlib
import Audit.A3024
import Audit.A3024s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3024s8

open Audit.A3024 Audit.A3024s8

noncomputable def planeMap : EuclideanSpace ℝ (Fin 2) ≃ ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun p := pt2 p.1 p.2
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

theorem plane_add (p q : EuclideanSpace ℝ (Fin 2)) :
    planeMap (p + q) = planeMap p + planeMap q := rfl

theorem plane_metric (p q : EuclideanSpace ℝ (Fin 2)) :
    planeDist (planeMap p) (planeMap q) = dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rfl

theorem plane_hex (k : Fin 6) : planeMap (hexPt k) = hexVertex k.val := by
  simp only [hexVertex, Int.cast_natCast, hexPt, ← mul_div_assoc]
  rfl

theorem edge_iff (w : ℝ × ℝ) :
    w ∈ vecV ↔ ∃ i j, w = planeMap (vEdge i j) := by
  constructor
  · rintro ⟨a, b, ha, ha', hb, hb', rfl⟩
    refine ⟨⟨a.toNat, by omega⟩, ⟨(b+2).toNat, by omega⟩, ?_⟩
    have ha0 : (a.toNat : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg ha
    have hb0 : ((b+2).toNat : ℝ) - 2 = b := by
      have he : ((b+2).toNat : ℝ) = (b:ℝ) + 2 := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ b + 2 by omega)
      linarith
    simp only [vEdge, ha0, hb0]
    rfl
  · rintro ⟨i, j, rfl⟩
    refine ⟨i.val, (j.val : ℤ) - 2, by omega, by omega, by omega, by omega, ?_⟩
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    rfl

theorem plane_W (p : EuclideanSpace ℝ (Fin 2)) : planeMap p ∈ W ↔ p ∈ W_set := by
  change (planeDist _ (planeMap (pt2 0 0)) ≤ _ ∧ _) ↔ _
  rw [plane_metric]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨v, hv, w, hw, he⟩
    obtain ⟨i, j, rfl⟩ := (edge_iff v).mp hv
    obtain ⟨k, l, rfl⟩ := (edge_iff w).mp hw
    exact ⟨i,j,k,l, planeMap.injective (he.trans (plane_add _ _).symm)⟩
  · rintro ⟨i, j, k, l, rfl⟩
    exact ⟨_, (edge_iff _).mpr ⟨i,j,rfl⟩, _, (edge_iff _).mpr ⟨k,l,rfl⟩, plane_add _ _⟩

theorem plane_H (p : EuclideanSpace ℝ (Fin 2)) : planeMap p ∈ H ↔ p ∈ H_set := by
  simp only [H, H_set, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_range]
  change (planeMap p = planeMap (pt2 0 0) ∨ _) ↔ _
  rw [planeMap.injective.eq_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨k, hk, hk', h⟩
    refine ⟨⟨k.toNat, by omega⟩, planeMap.injective ?_⟩
    rw [plane_hex, h, Int.toNat_of_nonneg hk]
  · rintro ⟨k, rfl⟩
    exact ⟨k.val, by omega, by omega, plane_hex _⟩

theorem plane_M (p : EuclideanSpace ℝ (Fin 2)) : planeMap p ∈ graphM ↔ p ∈ M_set := by
  simp only [graphM, M_set, Set.mem_union, plane_W, Set.mem_iUnion, Set.mem_image]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨k, ⟨hk,hk'⟩, w, hw, he⟩
    obtain ⟨q, rfl⟩ := planeMap.surjective w
    refine ⟨⟨k.toNat, by omega⟩, q, (plane_W _).mp hw, planeMap.injective ?_⟩
    rw [plane_add, plane_hex, Int.toNat_of_nonneg hk]
    exact he
  · rintro ⟨k,q,hq,rfl⟩
    exact ⟨k.val, ⟨by omega, by omega⟩, _, (plane_W _).mpr hq, by rw [plane_add, plane_hex]⟩

theorem solution : Audit.A3024.claim_8 ↔ Audit.A3024s8.claim_1 := by
  let f : M_set → ℝ × ℝ := fun p => planeMap p.1
  have fi : Function.Injective f := planeMap.injective.comp Subtype.val_injective
  apply not_congr
  constructor
  · rintro ⟨c, hc, x,y,z,hxy,hyz,hxz,h₁,h₂⟩
    let d := Function.extend f c (fun _ => (0 : Fin 4))
    have hd (p : M_set) : d (planeMap p.1) = c p := fi.extend_apply _ _ p
    refine ⟨d, ?_, planeMap x.1, (plane_H _).mpr x.2, planeMap y.1,
      (plane_H _).mpr y.2, planeMap z.1, (plane_H _).mpr z.2,
      planeMap.injective.ne (Subtype.val_injective.ne hxy),
      planeMap.injective.ne (Subtype.val_injective.ne hxz),
      planeMap.injective.ne (Subtype.val_injective.ne hyz), ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨p, rfl⟩ := planeMap.surjective a
      obtain ⟨q, rfl⟩ := planeMap.surjective b
      rw [plane_metric] at hab
      rw [hd ⟨p,(plane_M _).mp ha⟩, hd ⟨q,(plane_M _).mp hb⟩]
      exact hc _ _ hab
    · rw [hd ⟨x.1,H_sub_M x.2⟩, hd ⟨y.1,H_sub_M y.2⟩]
      exact h₁
    · rw [hd ⟨y.1,H_sub_M y.2⟩, hd ⟨z.1,H_sub_M z.2⟩]
      exact h₂
  · rintro ⟨d, hd, a,ha,b,hb,c,hc,hab,hac,hbc,h₁,h₂⟩
    obtain ⟨p, rfl⟩ := planeMap.surjective a
    obtain ⟨q, rfl⟩ := planeMap.surjective b
    obtain ⟨r, rfl⟩ := planeMap.surjective c
    refine ⟨fun x => d (planeMap x.1), ?_, ⟨p,(plane_H _).mp ha⟩,
      ⟨q,(plane_H _).mp hb⟩, ⟨r,(plane_H _).mp hc⟩, ?_, ?_, ?_, h₁, h₂⟩
    · exact fun x y h => hd _ ((plane_M _).mpr x.2) _ ((plane_M _).mpr y.2)
        ((plane_metric _ _).trans h)
    · exact fun e => hab (congrArg planeMap (congrArg Subtype.val e))
    · exact fun e => hbc (congrArg planeMap (congrArg Subtype.val e))
    · exact fun e => hac (congrArg planeMap (congrArg Subtype.val e))

end Sub.S3024s8
