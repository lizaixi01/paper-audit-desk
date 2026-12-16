import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s77

def qEval (Q : ℚ × ℚ × ℚ) (x y : ℚ) : ℚ :=
  Q.1 * x ^ 2 + Q.2.1 * x * y + Q.2.2 * y ^ 2

def qDisc (Q : ℚ × ℚ × ℚ) : ℚ := Q.2.1 ^ 2 - 4 * Q.1 * Q.2.2

def qPosDef (Q : ℚ × ℚ × ℚ) : Prop := 0 < Q.1 ∧ 0 < Q.2.2

def cQn (n C D : ℤ) : Set ((ℚ × ℚ × ℚ) × ℤ × ℤ) :=
  { t | ∃ α β γ r s : ℤ,
      t = (((n : ℚ) * (α : ℚ), (β : ℚ), (γ : ℚ)), r, n * s) ∧
      qPosDef ((n : ℚ) * (α : ℚ), (β : ℚ), (γ : ℚ)) ∧
      qDisc ((n : ℚ) * (α : ℚ), (β : ℚ), (γ : ℚ)) = (D : ℚ) ∧
      Int.gcd r (n * s) = 1 ∧
      qEval ((n : ℚ) * (α : ℚ), (β : ℚ), (γ : ℚ)) (r : ℚ) ((n * s : ℤ) : ℚ)
        = (n : ℚ) * (C : ℚ) }

def cQnh (n h C D : ℤ) : Set ((ℚ × ℚ × ℚ) × ℤ × ℤ) :=
  { t | ∃ α β γ r s : ℤ,
      t = (((n : ℚ) * (α : ℚ), (β : ℚ), (γ : ℚ) / (h : ℚ)), r, n * s) ∧
      qPosDef ((n : ℚ) * (α : ℚ), (β : ℚ), (γ : ℚ) / (h : ℚ)) ∧
      qDisc ((n : ℚ) * (α : ℚ), (β : ℚ), (γ : ℚ) / (h : ℚ)) = (D : ℚ) ∧
      γ ≡ α [ZMOD h] ∧
      Int.gcd r ((n / h) * s) = 1 ∧
      qEval ((n : ℚ) * (α : ℚ), (β : ℚ), (γ : ℚ) / (h : ℚ)) (r : ℚ) ((n * s : ℤ) : ℚ)
        = (C : ℚ) }

def claim_1 : Prop :=
  ∀ (n C D : ℤ), 1 ≤ n → 0 < C → D < 0 →
    (1 : ℤ) ∣ Int.gcd n 24 → Int.gcd (n / 1 - 1) 1 = 1 →
    cQnh n 1 C D = cQn n C D

end Audit.A2892s77
