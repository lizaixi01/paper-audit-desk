import Audit.A4832
import Audit.A4832s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4832s4

theorem mass_agree (G : Type) [Group G] :
    Audit.A4832.mass G = Audit.A4832s4.sumInvOrder G := by
  unfold Audit.A4832.mass Audit.A4832s4.sumInvOrder
  congr 1
  funext a
  rw [one_div]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4832.claim_4 ↔ Audit.A4832s4.claim_1 := by
  unfold Audit.A4832.claim_4 Audit.A4832s4.claim_1
  constructor
  · intro h t l hl ht
    cases t with
    | zero => cases ht
    | succ t =>
      let P : Prop :=
        Audit.A4832.mass (Audit.A4832.Cn (2*l) × Audit.A4832.Cn (2^t)) =
          (3 + ((t+1 : ℕ) : ℝ))/2 * Audit.A4832.mass (Audit.A4832.Cn l) ∧
        Audit.A4832.mass (Audit.A4832.Cn (2*l) × Audit.A4832.Cn (2^t)) =
          (3 + ((t+1 : ℕ) : ℝ))/(2+(t+1 : ℕ)) * Audit.A4832.mass (Audit.A4832.Cn (2^(t+1)*l))
      have he : Audit.A4832.propPair (2^(t+1)*l) (t+1) l = some P := rfl
      have hh := h (2^(t+1)*l) (t+1) l hl rfl P he
      change Audit.A4832.mass (Audit.A4832.Cn (2*l) × Audit.A4832.Cn (2^t)) = _ ∧ _ = _ at hh
      rw [mass_agree, mass_agree, mass_agree] at hh
      exact hh
  · intro h n t l hl hn P hP
    subst n
    cases t with
    | zero => cases hP
    | succ t =>
      have hh := h (t+1) l hl (Nat.succ_le_succ (Nat.zero_le t))
      have he : Audit.A4832.propPair (2^(t+1)*l) (t+1) l = some (
        Audit.A4832.mass (Audit.A4832.Cn (2*l) × Audit.A4832.Cn (2^t)) =
          (3 + ((t+1 : ℕ) : ℝ))/2 * Audit.A4832.mass (Audit.A4832.Cn l) ∧
        Audit.A4832.mass (Audit.A4832.Cn (2*l) × Audit.A4832.Cn (2^t)) =
          (3 + ((t+1 : ℕ) : ℝ))/(2+(t+1 : ℕ)) * Audit.A4832.mass (Audit.A4832.Cn (2^(t+1)*l))) := rfl
      rw [he] at hP
      cases hP
      rw [mass_agree, mass_agree, mass_agree]
      exact hh

end Sub.S4832s4
