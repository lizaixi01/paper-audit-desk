import Mathlib
import Audit.A6820

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7620

abbrev V3 := ULift (Fin 3)

abbrev R3' (x y : Fin 3) : Prop :=
  (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 1)

def R3 (x y : V3) : Prop := R3' x.down y.down

instance : DecidableRel R3 := fun x y => by unfold R3 R3'; infer_instance

def Psi3' (m : Fin 3 → Fin 2) : Fin 2 :=
  match (m 0 : ℕ) + 2 * (m 1 : ℕ) + 4 * (m 2 : ℕ) with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 0
  | _ => 1

def Psi3 (φ : V3 → Fin 2) : Fin 2 := Psi3' (fun i => φ (ULift.up i))

theorem refute_claim_2 : ¬ Audit.A6820.claim_2 := by
  intro h
  have h2 : ∃ v : V3, (2 : ℝ) - (((1 : ℝ) ^ 3 * (2 : ℝ) ^ ((1 : ℝ) - 1)) ^ ((1 : ℝ)⁻¹)) ≤
      (Audit.A6820.robustCount R3 Psi3 v : ℝ) := by
    refine h (V := V3) R3 ?_ (W := ULift (Fin 1)) (⊥ : SimpleGraph (ULift (Fin 1))) 1 ?_ (c := 2) Psi3 ?_ ?_ ?_
    · decide
    · simp
    · norm_num
    · unfold Audit.A6820.ExpProper Audit.A6820.ExpAdj
      decide
    · unfold Audit.A6820.Suited
      decide
  obtain ⟨v, hv⟩ := h2
  have hzero : ∀ b : Fin 2, ¬ Audit.A6820.Robust R3 Psi3 v b := by
    obtain ⟨v0⟩ := v
    fin_cases v0 <;> intro b <;> fin_cases b <;> (unfold Audit.A6820.Robust; decide)
  have hrob : Audit.A6820.robustCount R3 Psi3 v = 0 := by
    rw [Audit.A6820.robustCount, Finite.card_eq_zero_iff]
    exact ⟨fun b => hzero b.1 b.2⟩
  rw [hrob] at hv
  simp [Real.rpow_zero, Real.rpow_one] at hv

end Sub.S7620
