import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9114

def mgrsGenOne {F : Type} [Field F] (k n : ℕ) (alpha : Fin (n - 1) → F)
    (v : Fin n → F) (eta : F) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j =>
    if h : j.val < n - 1 then v j * alpha ⟨j.val, h⟩ ^ i.val
    else if i.val = 0 then v j else if i.val = 1 then v j * eta else 0

def isMDSOne {F : Type} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∀ S : Finset (Fin n), S.card = k →
    LinearIndependent F (fun j : S => fun i : Fin k => G i j.1)

def isNMDSOne {F : Type} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) : Prop :=
  (∀ S : Finset (Fin n), S.card = k - 1 →
      LinearIndependent F (fun j : S => fun i : Fin k => G i j.1)) ∧
  (∃ S : Finset (Fin n), S.card = k ∧
      ¬ LinearIndependent F (fun j : S => fun i : Fin k => G i j.1)) ∧
  (∀ S : Finset (Fin n), S.card = k + 1 →
      Function.Surjective (fun c : S → F =>
        fun i : Fin k => ∑ j : S, c j * G i j.1))

def claim_1 : Prop :=
  ∀ (q n k : ℕ) (F : Type) [Field F] [Fintype F],
    (∃ p m : ℕ, Nat.Prime p ∧ Odd p ∧ 0 < m ∧ q = p ^ m) →
    Fintype.card F = q →
    2 ≤ k → k ≤ n → n ≤ q →
    ∀ (alpha : Fin (n - 1) → F) (v : Fin n → F) (eta : F),
      Function.Injective alpha → (∀ i, alpha i ≠ 0) → (∀ i, v i ≠ 0) →
      isNMDSOne (mgrsGenOne k n alpha v eta) ↔
        ∃ S : Finset (Fin (n - 1)), S.card = k - 1 ∧
          eta⁻¹ = ∑ i ∈ S, (alpha i)⁻¹

end Audit.A9114
