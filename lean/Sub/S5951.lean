import Mathlib
import Audit.A5891
import Audit.A5891s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5951

theorem solution : Audit.A5891.claim_11 ↔ Audit.A5891s11.claim_1 := by
  constructor
  · intro h F A _ _ _ _ n _ x σ
    let _ : Algebra (ULift F) (ULift A) := ULift.algebra' F (ULift A)
    have he := h (F := ULift F) (A := ULift A) σ (fun i => ULift.up (x i))
    have hd := congrArg (ULift.ringEquiv : ULift A ≃+* A) he
    simp only [Audit.A5891.evalPoly, map_sum, map_list_prod, List.map_map,
      Function.comp_def, Pi.single_apply] at hd
    refine Eq.trans ?_ hd
    apply Finset.sum_congr rfl
    intro τ _
    by_cases ht : τ = σ
    · simp only [ht, if_true, one_smul, map_list_prod, List.map_map, Function.comp_def,
        Audit.A5891s11.termValue]
      rfl
    · simp [ht]
  · intro h F A _ _ _ n σ x
    by_cases hn : 1 ≤ n
    · have cnt : (∑ τ : Equiv.Perm (Fin n), if τ = σ then (1 : ℕ) else 0) = 1 := by
        have hp := h ℚ ℚ n hn (fun _ => 1) σ
        simp only [Audit.A5891s11.evalPoly, Audit.A5891s11.termValue, List.map_const',
          List.prod_replicate, one_pow, smul_eq_mul, mul_one] at hp
        exact_mod_cast hp
      let v := ((List.finRange n).map (fun i => x (σ i))).prod
      calc
        _ = ∑ τ : Equiv.Perm (Fin n), (if τ = σ then (1 : ℕ) else 0) • v := by
          apply Finset.sum_congr rfl
          intro τ _
          by_cases ht : τ = σ <;> simp [ht, v]
        _ = v := by rw [← Finset.sum_smul, cnt, one_smul]
    · simp [Audit.A5891.evalPoly, Pi.single_apply]

end Sub.S5951
