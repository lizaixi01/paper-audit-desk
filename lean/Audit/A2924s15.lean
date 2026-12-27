import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s15

def edgeCount (n : ℕ) (col : Fin n → Fin n → ℕ) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ col p.1 p.2 = k)).card

def IsSymmetricColoring (n : ℕ) (col : Fin n → Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, col i j = col j i

def IsPrintedRainbowPath (n m : ℕ) (col : Fin n → Fin n → ℕ)
    (p : Fin (m + 1) → Fin n) : Prop :=
  Function.Injective p ∧
    ∀ i j : Fin m,
      col (p (Fin.castSucc i)) (p (Fin.succ i)) =
        col (p (Fin.castSucc j)) (p (Fin.succ j))

noncomputable def ColorClassBound (n : ℕ) (col : Fin n → Fin n → ℕ) : Prop :=
  ∀ k : ℕ, (edgeCount n col k : ℝ) ≤ (n : ℝ) / 2 - 1

noncomputable def NoLongPrintedRainbowPath (n : ℕ)
    (col : Fin n → Fin n → ℕ) : Prop :=
  ∀ (m : ℕ) (p : Fin (m + 1) → Fin n),
    IsPrintedRainbowPath n m col p →
      (m : ℝ) ≤ (n : ℝ) - Real.log (n : ℝ) / 42

noncomputable def claim_1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ col : Fin n → Fin n → ℕ,
      IsSymmetricColoring n col ∧
        ColorClassBound n col ∧
        NoLongPrintedRainbowPath n col

end Audit.A2924s15
