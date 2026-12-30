import Mathlib
import Audit.A10232
import Audit.A10232s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s21

open Audit.A10232 Audit.A10232s21 Finset

private theorem proxy_least {p : ℕ} (x : V p) (σ : ℝ) :
    IsLeast (Set.range fun I : Idx p => e2 (x - cut x I) + I.card * σ^2)
      ((univ : Finset (Idx p)).inf' ⟨∅,mem_univ ∅⟩
        (fun I => l2Norm (x - truncVec x I)^2 + I.card * σ^2)) := by
  let cost : Idx p → ℝ := fun I => e2 (x - cut x I) + I.card * σ^2
  have h (I : Idx p) : l2Norm (x - truncVec x I)^2 + I.card * σ^2 = cost I := by
    unfold l2Norm cost
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), e2sum]
    rfl
  simp_rw [h]
  have ne : (univ : Finset (Idx p)).Nonempty := ⟨∅,mem_univ ∅⟩
  obtain ⟨I,_,he⟩ := exists_mem_eq_inf' ne cost
  refine ⟨⟨I,he.symm⟩,?_⟩
  rintro _ ⟨J,rfl⟩
  exact inf'_le cost (mem_univ J)

theorem solution : Audit.A10232.claim_21 ↔ Audit.A10232s21.claim_1 := by
  constructor
  · intro h p _ x σ hσ
    exact (h x σ hσ).unique (proxy_least x σ)
  · intro h p x σ hσ
    rcases p with _ | p
    · refine ⟨⟨∅,?_⟩,?_⟩
      · simp [proxy,e2sum]
      · rintro _ ⟨I,rfl⟩
        have hi : I = ∅ := by ext i; exact Fin.elim0 i
        simp [proxy,e2sum,hi]
    · unfold proxy
      rw [h (p+1) (Nat.succ_pos _) x σ hσ]
      exact proxy_least x σ

end Sub.S10232s21
