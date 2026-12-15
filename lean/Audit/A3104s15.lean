import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s15

def wt {n : ℕ} {K : Type} [DecidableEq K] [Zero K] (v : Fin n → K) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def ClassicalHermitianDualContainingCodeExists (L : Type) [Field L] [DecidableEq L]
    (conj : L → L) (n k d : ℕ) : Prop :=
  ∃ C : Submodule L (Fin n → L),
    Module.finrank L C = k ∧
    (∀ v ∈ C, v ≠ 0 → d ≤ wt v) ∧
    (∃ v ∈ C, v ≠ 0 ∧ wt v = d) ∧
    (∀ v : Fin n → L, (∀ w ∈ C, ∑ i, v i * conj (w i) = 0) → v ∈ C)

def QuantumCodeExists (F : Type) [Field F] [DecidableEq F]
    (n kk d : ℕ) : Prop :=
  ∃ C : Submodule F (Fin n → F),
    Module.finrank F C = kk ∧
    (∀ v ∈ C, v ≠ 0 → d ≤ wt v) ∧
    (∃ v ∈ C, v ≠ 0 ∧ wt v = d)

def CSSCodeExists (F : Type) [Field F] [DecidableEq F]
    (n kk d : ℕ) : Prop :=
  QuantumCodeExists F n kk d

def EAQECCExists (F : Type) [Field F] [DecidableEq F]
    (n kk d c : ℕ) : Prop :=
  QuantumCodeExists F n kk d ∧ c = c

def claim_1 : Prop :=
  ∀ (F L : Type) [Field F] [DecidableEq F] [Fintype F]
    [Field L] [DecidableEq L] [Fintype L] (n k d : ℕ),
    (∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ Fintype.card F = p ^ r) →
    2 < Fintype.card F →
    Fintype.card L = (Fintype.card F) ^ 2 →
    0 < n →
    0 < k →
    k ≤ n →
    0 < d →
    (CSSCodeExists F n (2 * k - n) d ↔
      ClassicalHermitianDualContainingCodeExists L
        (fun a : L => a ^ Fintype.card F) n k d) ∧
    (CSSCodeExists F n k d →
      (∀ c : ℕ, c ≤ n - k →
        ∃ d' : ℕ, d ≤ d' ∧ EAQECCExists F (n + c) (2 * k - n) d' c) ∧
      (∀ c : ℕ, 1 ≤ c → c ≤ n - k + 1 →
        ∃ d' : ℕ, d ≤ d' ∧ EAQECCExists F (n + 1) (2 * k - n - 1 + c) d' c))

end Audit.A3104s15
