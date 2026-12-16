import Audit.A4552
import Audit.A4552s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4618

open Audit.A4552s1

variable {K : Type} [Field K] {σ : K ≃+* K} {a b : K}

theorem unique_extension {τ υ : RatFunc K ≃+* RatFunc K}
    (h : transports σ τ a b) (g : transports σ υ a b) : τ = υ := by
  let i := algebraMap (Polynomial K) (RatFunc K)
  have he : τ.toRingHom.comp i = υ.toRingHom.comp i := by
    apply Polynomial.ringHom_ext
    · intro z
      change τ (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C z)) =
        υ (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C z))
      rw [RatFunc.algebraMap_C,h.1,g.1]
    · change τ (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) =
        υ (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)
      rw [RatFunc.algebraMap_X,h.2,g.2]
  have eq (p : Polynomial K) : τ (i p) = υ (i p) := DFunLike.congr_fun he p
  ext z
  induction z using RatFunc.induction_on with
  | _ p q _ => rw [map_div₀,map_div₀,eq p,eq q]

theorem extend_equations {τ : RatFunc K ≃+* RatFunc K}
    (h : transports σ τ a b) : expands σ τ a b := by
  refine ⟨?_,fun _ _ _ => map_div₀ _ _ _⟩
  intro n u
  simp only [map_sum,map_mul,map_pow,h.1,h.2]

theorem solution : Audit.A4552.claim_1 ↔ Audit.A4552s1.claim_1 := by
  constructor
  · intro h K _ σ a b ha
    refine ⟨?_,fun _ => extend_equations⟩
    by_cases p : CharZero K
    · exact h K σ a b ha
    let := invertibleOfNonzero ha
    let m := (Polynomial.mapEquiv σ).trans (Polynomial.algEquivCMulXAddC a b).toRingEquiv
    let τ : RatFunc K ≃+* RatFunc K := IsFractionRing.ringEquivOfRingEquiv m
    have f (u : Polynomial K) : τ (algebraMap (Polynomial K) (RatFunc K) u) =
        algebraMap (Polynomial K) (RatFunc K) (m u) :=
      IsFractionRing.ringEquivOfRingEquiv_algebraMap m u
    have ht : transports σ τ a b := by
      constructor
      · intro c
        rw [← RatFunc.algebraMap_C,f]
        simp [m,Polynomial.mapEquiv_apply,Polynomial.algEquivCMulXAddC_apply]
      · rw [← RatFunc.algebraMap_X,f]
        simp [m,Polynomial.mapEquiv_apply,Polynomial.algEquivCMulXAddC_apply]
    exact ⟨τ,ht,fun _ hu => unique_extension hu ht⟩
  · intro h K _ _ σ a b ha
    exact (h K σ a b ha).1

end Sub.S4618
