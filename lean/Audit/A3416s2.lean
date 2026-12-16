import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s2

def primePi (r : ℕ) : ℕ :=
  (Finset.filter Nat.Prime (Finset.Iic r)).card

def IsRSCode (n k : ℕ) (E : Type) [Field E] (Ω : Fin n → E)
    (C : (Fin n → E) → Prop) : Prop :=
  ∀ c : Fin n → E,
    C c ↔ ∃ f : Polynomial E,
      f.degree ≤ (↑(k - 1) : WithBot ℕ) ∧ ∀ i : Fin n, c i = f.eval (Ω i)

def HasNontrivialOptimalRepair (n k : ℕ) (E : Type) [Field E] [Fintype E]
    (C : (Fin n → E) → Prop) (i : Fin n) : Prop :=
  ∃ d : ℕ, k < d ∧ d ≤ n - 1 ∧
    ∃ (F : Subfield E) (t : ℕ), 0 < t ∧
      t * (d + 1 - k) = Module.finrank F E ∧
      ∀ R : Finset (Fin n), i ∉ R → R.card = d →
        ∃ ψ : ∀ j : Fin n, j ∈ R → (E →ₗ[F] (Fin t → F)),
          ∀ c c' : Fin n → E, C c → C c' →
            (∀ j : Fin n, ∀ hj : j ∈ R, ψ j hj (c j) = ψ j hj (c' j)) →
            c i = c' i

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → k ≤ n →
    ∃ (E : Type) (instF : Field E) (instT : Fintype E),
      ∃ Ω : Fin n → E, Function.Injective Ω ∧
        ∃ C : (Fin n → E) → Prop,
          @IsRSCode n k E instF Ω C ∧
          ∃ S : Finset (Fin n), S.card = primePi (n - k) ∧
            ∀ i : Fin n, i ∈ S →
              @HasNontrivialOptimalRepair n k E instF instT C i

end Audit.A3416s2
