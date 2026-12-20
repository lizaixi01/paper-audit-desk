import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8653

noncomputable def capExpSet (F : Type) [Field F] [Fintype F] (n : ℕ) (d : ℝ) :
    Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (Fintype.card F)).filter
    fun e => (∑ i, e i : ℝ) ≤ d

noncomputable def capM (F : Type) [Field F] [Fintype F] (n : ℕ) (d : ℝ) : ℕ :=
  (capExpSet F n d).card

noncomputable def capMon (F : Type) [Field F] (n : ℕ) (e : Fin n → ℕ) :
    (Fin n → F) → F :=
  fun x => ∏ i, x i ^ e i

noncomputable def capSpace (F : Type) [Field F] [Fintype F] (n : ℕ) (d : ℝ) :
    Submodule F ((Fin n → F) → F) :=
  Submodule.span F (capMon F n '' ↑(capExpSet F n d))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (A : Finset (Fin n → F))
    (α β γ : F) (d : ℝ) (P : (Fin n → F) → F),
    α + β + γ = 0 →
    P ∈ capSpace F n d →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → P (α • a + β • b) = 0) →
    Nat.card {a // a ∈ A ∧ P (-γ • a) ≠ 0} ≤ 2 * capM F n (d / 2)

def claim_2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (A : Finset (Fin n → F))
    (α β γ : F),
    α + β + γ = 0 →
    γ ≠ 0 →
    (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A,
      α • a₁ + β • a₂ + γ • a₃ = 0 → a₁ = a₂ ∧ a₂ = a₃) →
    A.card ≤ 3 * capM F n (((Fintype.card F : ℝ) - 1) * n / 3)

def claim_3 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    ∃ c C : ℝ, 0 ≤ c ∧ c < Fintype.card F ∧
      ∀ (n : ℕ) (A : Finset (Fin n → F)),
        (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y ∧ y = z) →
        (A.card : ℝ) ≤ C * c ^ n

def claim_4 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ A : Finset (Fin n → ZMod 3),
        (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y ∧ y = z) →
        (A.card : ℝ) ≤ ε * (2756 / 1000 : ℝ) ^ n

end Audit.A8653
