import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s12

def UnionClosed {m : ℕ} (F : Finset (Finset (Fin m))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def CoversGround {m : ℕ} (F : Finset (Finset (Fin m))) : Prop :=
  ∀ x : Fin m, ∃ A ∈ F, x ∈ A

def Frequency {m : ℕ} (F : Finset (Finset (Fin m))) (x : Fin m) : ℕ :=
  (F.filter fun A => x ∈ A).card

def Frankl {m : ℕ} (F : Finset (Finset (Fin m))) : Prop :=
  ∃ x : Fin m,
    (Frequency F x : ℝ) / (F.card : ℝ) ≥ (1 : ℝ) / 2

def Nagel {m : ℕ} (F : Finset (Finset (Fin m))) : Prop :=
  ∀ k : Fin m,
    (Frequency F k : ℝ) / (F.card : ℝ) ≥
      (1 : ℝ) / ((2 : ℝ) ^ k.val + 1)

def claim_1 : Prop :=
  ∀ m : ℕ, ∀ F : Finset (Finset (Fin m)),
    UnionClosed F → CoversGround F → (Frankl F ↔ Nagel F)

end Audit.A2974s12
