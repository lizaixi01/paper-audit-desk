import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9108

def claim_1 : Prop :=
  ∀ (q k μ : ℕ) (F : Type) [Field F] [Fintype F],
    Nat.Prime q → Odd q → Fintype.card F = q →
    2 ≤ k → k ∣ q - 1 → Nat.Coprime (3 * k) q →
    q - 1 ≠ k → q - 1 ≠ 2 * k → q - 1 ≠ 3 * k →
    1 ≤ μ → μ ≤ q - 1 →
    ∀ (γ : F), orderOf γ = q - 1 →
      (∀ (r s : Fin 3) (i j : Fin k), (r, i) ≠ (s, j) →
        γ ^ (μ + r.val) * γ ^ (((q - 1) / k) * (i.val + 1)) ≠
          γ ^ (μ + s.val) * γ ^ (((q - 1) / k) * (j.val + 1))) ∧
      (k : F) * (γ ^ (μ * k) + γ ^ ((μ + 1) * k) + γ ^ ((μ + 2) * k)) ≠ 0

def claim_2 : Prop :=
  ∀ (q n k : ℕ) (F : Type) [Field F] [Fintype F],
    Nat.Prime q → Odd q → Fintype.card F = q →
    2 ≤ k → k ≤ n → n ≤ q →
    ∀ (alpha : Fin (n - 1) → F) (v : Fin n → F) (eta : F),
      Function.Injective alpha → (∀ i, alpha i ≠ 0) → (∀ i, v i ≠ 0) →
      let G : Matrix (Fin k) (Fin n) F := fun i j =>
        if hj : j.val < n - 1 then v j * alpha ⟨j.val, hj⟩ ^ i.val
        else if i.val = 0 then v j else if i.val = 1 then v j * eta else 0
      ( (∀ S : Finset (Fin n), S.card = k →
            LinearIndependent F (fun j : S => fun i : Fin k => G i j.1)) ∨
        ((∀ S : Finset (Fin n), S.card = k - 1 →
            LinearIndependent F (fun j : S => fun i : Fin k => G i j.1)) ∧
         (∃ S : Finset (Fin n), S.card = k ∧
            ¬ LinearIndependent F (fun j : S => fun i : Fin k => G i j.1)) ∧
         (∀ S : Finset (Fin n), S.card = k + 1 →
            Function.Surjective (fun c : S → F =>
              fun i : Fin k => ∑ j : S, c j * G i j.1))))

end Audit.A9108
