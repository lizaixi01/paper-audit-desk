import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s10

open Finset

noncomputable def count {X : Type} [Fintype X] (P : X → Prop) : ℕ :=
  @Finset.card X (@Finset.filter X P (fun x => Classical.propDecidable (P x)) Finset.univ)

def noDuplicates {V E : Type} (I : V → E → Prop) : Prop :=
  ∀ A B, (∀ v, I v A ↔ I v B) → A = B

def matching {V E : Type} (I : V → E → Prop) (M : Finset E) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → ∀ v, I v A → ¬ I v B

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (d : ℕ) (I : V → E → Prop),
        N ≤ Fintype.card V ∧ N ≤ d →
        noDuplicates I →
        (∀ A, count (fun v => I v A) = r) →
        (∀ v, count (I v) = d) →
        (∀ u v, u ≠ v → (count (fun A => I u A ∧ I v A) : ℝ) ≤ δ * Fintype.card V) →
        ∃ M : Finset E, (1-ε) * Fintype.card V / r ≤ (M.card : ℝ) ∧ matching I M

end Audit.A2924s10
