import Mathlib
import Audit.A9044

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9656

def aux635_fam : Fin 2 → Fin 2 → ℕ → ZMod 2 :=
  fun i n _ => if i = 1 then (n.val : ZMod 2) else 0

lemma aux635_xi_two : Audit.A9044.xi 2 = -1 := by
  unfold Audit.A9044.xi
  have harg : 2 * (Real.pi : ℂ) * Complex.I / (((2 : ℕ)) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [harg]
  exact Complex.exp_pi_mul_I

lemma aux635_corrSet_self (i : Fin 2) :
    Audit.A9044.corrSet
      (aux635_fam i)
      (aux635_fam i) 1 0 = 2 := by
  fin_cases i <;>
    simp [aux635_fam, Audit.A9044.corrSet, Audit.A9044.corr, Audit.A9044.corrPos,
      Fin.sum_univ_two]

lemma aux635_corrSet_shift (i : Fin 2) (τ : ℤ) (hτ : τ = 1 ∨ τ = -1) :
    Audit.A9044.corrSet
      (aux635_fam i)
      (aux635_fam i) 1 τ = 0 := by
  rcases hτ with rfl | rfl <;>
    simp [aux635_fam, Audit.A9044.corrSet, Audit.A9044.corr, Audit.A9044.corrPos]

lemma aux635_corrSet_cross (i j : Fin 2) (hij : i ≠ j) (τ : ℤ)
    (hτ : τ.natAbs < 2) :
    Audit.A9044.corrSet
      (aux635_fam i)
      (aux635_fam j) 1 τ = 0 := by
  have hτ' : τ = -1 ∨ τ = 0 ∨ τ = 1 := by omega
  rcases hτ' with rfl | rfl | rfl
  · simp [aux635_fam, Audit.A9044.corrSet, Audit.A9044.corr, Audit.A9044.corrPos]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [aux635_fam, Audit.A9044.corrSet, Audit.A9044.corr, Audit.A9044.corrPos,
        Fin.sum_univ_two, aux635_xi_two]
    · simp [aux635_fam, Audit.A9044.corrSet, Audit.A9044.corr, Audit.A9044.corrPos,
        Fin.sum_univ_two, aux635_xi_two]
    · exact absurd rfl hij
  · simp [aux635_fam, Audit.A9044.corrSet, Audit.A9044.corr, Audit.A9044.corrPos]

theorem refute_claim_2 : ¬ Audit.A9044.claim_2 := by
  intro h
  have h2 := h 2 2 2 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    aux635_fam
    ⟨aux635_corrSet_self,
      fun i τ hτ0 hτ => aux635_corrSet_shift i τ (by omega),
      fun i j hij τ hτ => aux635_corrSet_cross i j hij τ hτ⟩
  norm_num at h2

end Sub.S9656
