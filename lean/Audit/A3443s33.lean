import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s33

noncomputable def tr81 {F : Type*} [Field F] [Fintype F] (x : F) : F :=
  ∑ i ∈ Finset.range 4, x ^ (3 ^ i : ℕ)

noncomputable def wt81 {F : Type*} [Field F] [Fintype F] (c : Fin 20 → F) : ℕ :=
  {i : Fin 20 | c i ≠ 0}.ncard

def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [CharP F 3],
    Fintype.card F = 81 →
    ∀ α : F,
      α ^ 80 = 1 →
      (∀ m : ℕ, 0 < m → m < 80 → α ^ m ≠ 1) →
      let θ : F := α ^ 4
      let c : F → (Fin 20 → F) := fun β i => tr81 (β * θ ^ (i : ℕ))
      (∀ β₁ β₂ : F, c (β₁ + β₂) = c β₁ + c β₂) ∧
      Function.Injective c ∧
      {β : F | wt81 (c β) = 0}.ncard = 1 ∧
      {β : F | wt81 (c β) = 12}.ncard = 60 ∧
      {β : F | wt81 (c β) = 18}.ncard = 20 ∧
      ∀ β : F, wt81 (c β) ≠ 0 → wt81 (c β) = 12 ∨ wt81 (c β) = 18

end Audit.A3443s33
