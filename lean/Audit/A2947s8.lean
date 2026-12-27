import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s8

structure MeshPattern where
  k : ℕ
  perm : Equiv.Perm (Fin k)
  shaded : Finset (Fin (k + 1) × Fin (k + 1))

def isOrderPreservingInjection {k n : ℕ} (f : Fin k → Fin n) : Prop :=
  ∀ i j : Fin k, i < j → f i < f j

def meshOccurs {n : ℕ} (p : MeshPattern) (τ : Equiv.Perm (Fin n)) : Prop :=
  ∃ α β : Fin p.k → Fin n,
    isOrderPreservingInjection α ∧
    isOrderPreservingInjection β ∧
    (∀ i : Fin p.k, τ (α i) = β (p.perm i)) ∧
    (∀ ij : Fin (p.k + 1) × Fin (p.k + 1),
      ij ∈ p.shaded →
      ∀ x : Fin n,
        (∀ i : Fin p.k, α i ≠ x) →
        (∀ j : Fin p.k, β j ≠ τ x) →
        ¬ ((Finset.univ.filter (fun i : Fin p.k => α i < x)).card = ij.1.val ∧
          (Finset.univ.filter (fun j : Fin p.k => β j < τ x)).card = ij.2.val))

def andrePattern : MeshPattern where
  k := 3
  perm := Equiv.swap (0 : Fin 3) (2 : Fin 3)
  shaded := ({(1, 0), (1, 3), (2, 0), (2, 3)} : Finset (Fin (3 + 1) × Fin (3 + 1)))

noncomputable def andreAvoidingCount (n : ℕ) : ℕ :=
  Nat.card ({ τ : Equiv.Perm (Fin n) // ¬ meshOccurs andrePattern τ })

def isAlternating {n : ℕ} (τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : Fin n) (h : i.val + 1 < n),
    if i.val % 2 = 0 then
      τ i > τ ⟨i.val + 1, h⟩
    else
      τ i < τ ⟨i.val + 1, h⟩

noncomputable def eulerNumber (n : ℕ) : ℕ :=
  Nat.card ({ τ : Equiv.Perm (Fin n) // isAlternating τ })

def claim_1 : Prop :=
  ∀ n : ℕ, andreAvoidingCount n = eulerNumber (n + 1)

end Audit.A2947s8
