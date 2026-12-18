import Mathlib
import Audit.A4552

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7041

theorem a4552_negX_comp_negX {K : Type*} [Field K] (p : Polynomial K) :
    Polynomial.compRingHom (-Polynomial.X) (Polynomial.compRingHom (-Polynomial.X) p) = p := by
  rw [Polynomial.coe_compRingHom_apply, Polynomial.coe_compRingHom_apply, Polynomial.comp_assoc]
  have h1 : (-Polynomial.X : Polynomial K).comp (-Polynomial.X) = Polynomial.X := by simp
  rw [h1, Polynomial.comp_X]

theorem a4552_negX_ne_zero {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0) :
    Polynomial.compRingHom (-Polynomial.X) p ≠ 0 := by
  intro h
  apply hp
  rw [← a4552_negX_comp_negX p, h]
  simp

noncomputable def a4552_negHom {K : Type*} [Field K] : RatFunc K →+* RatFunc K :=
  RatFunc.liftRingHom ((algebraMap (Polynomial K) (RatFunc K)).comp
    (Polynomial.compRingHom (-Polynomial.X))) (by
      intro p hp
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      exact RatFunc.algebraMap_ne_zero (a4552_negX_ne_zero (nonZeroDivisors.ne_zero hp)))

theorem a4552_negHom_algebraMap {K : Type*} [Field K] (p : Polynomial K) :
    a4552_negHom (algebraMap (Polynomial K) (RatFunc K) p) =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.compRingHom (-Polynomial.X) p) := by
  rw [a4552_negHom, RatFunc.liftRingHom_algebraMap]
  rfl

theorem a4552_negHom_negHom {K : Type*} [Field K] (z : RatFunc K) :
    a4552_negHom (a4552_negHom z) = z := by
  induction z using RatFunc.induction_on with
  | f p q hq =>
      rw [map_div₀, map_div₀, a4552_negHom_algebraMap, a4552_negHom_algebraMap,
        a4552_negHom_algebraMap, a4552_negHom_algebraMap, a4552_negX_comp_negX,
        a4552_negX_comp_negX]

noncomputable def a4552_negAut {K : Type*} [Field K] : RingAut (RatFunc K) :=
  RingEquiv.ofBijective (a4552_negHom (K := K))
    (Function.bijective_iff_has_inverse.mpr
      ⟨a4552_negHom, a4552_negHom_negHom, a4552_negHom_negHom⟩)

theorem a4552_negAut_C {K : Type*} [Field K] (c : K) :
    a4552_negAut (RatFunc.C c) = RatFunc.C c := by
  show a4552_negHom (RatFunc.C c) = RatFunc.C c
  rw [← RatFunc.algebraMap_C (K := K), a4552_negHom_algebraMap]
  have h1 : Polynomial.compRingHom (-Polynomial.X) (Polynomial.C c) = Polynomial.C c := by
    rw [Polynomial.coe_compRingHom_apply]
    simp
  rw [h1, RatFunc.algebraMap_C]

theorem a4552_negAut_X {K : Type*} [Field K] :
    a4552_negAut (K := K) (RatFunc.X : RatFunc K) = -RatFunc.X := by
  show a4552_negHom (K := K) (RatFunc.X : RatFunc K) = -RatFunc.X
  rw [← RatFunc.algebraMap_X (K := K), a4552_negHom_algebraMap]
  have h1 : Polynomial.compRingHom (-Polynomial.X) (Polynomial.X : Polynomial K) =
      (-Polynomial.X : Polynomial K) := by
    rw [Polynomial.coe_compRingHom_apply]
    simp
  rw [h1]
  simp

theorem solution : ¬ Audit.A4552.claim_2 := by
  intro h
  have h1 := h ℚ (RingEquiv.refl ℚ) (-1) 0 (by norm_num) (a4552_negAut (K := ℚ))
    (a4552_negAut_C (K := ℚ))
    (by rw [a4552_negAut_X (K := ℚ), map_neg, map_one, map_zero]; ring)
  have hB : ¬ ∃ g : ℚ, (RingEquiv.refl ℚ) g = g + 0 :=
    h1.1.mp (fun hh => absurd hh (by norm_num))
  exact hB ⟨0, by norm_num⟩

end Sub.S7041
