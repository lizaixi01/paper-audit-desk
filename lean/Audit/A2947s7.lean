import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s7

structure MeshPattern where
  size : ℕ
  underlying : ℕ → ℕ
  shaded : ℕ → ℕ → Prop

def IsPermutation (n : ℕ) (π : ℕ → ℕ) : Prop :=
  (∀ i : ℕ, 1 ≤ i → i ≤ n → 1 ≤ π i ∧ π i ≤ n) ∧
  (∀ i : ℕ, ¬ (1 ≤ i ∧ i ≤ n) → π i = 0) ∧
  (∀ y : ℕ, 1 ≤ y → y ≤ n → ∃! i : ℕ, 1 ≤ i ∧ i ≤ n ∧ π i = y)

def IsOrderPreservingInjection (k n : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ f (k + 1) = n + 1 ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ k → 1 ≤ f i ∧ f i ≤ n) ∧
  (∀ i j : ℕ, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i < j → f i < f j)

def Occurs (p : MeshPattern) (n : ℕ) (τ : ℕ → ℕ) : Prop :=
  ∃ α β : ℕ → ℕ,
    IsOrderPreservingInjection p.size n α ∧
    IsOrderPreservingInjection p.size n β ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ p.size → τ (α i) = β (p.underlying i)) ∧
    (∀ u v : ℕ, p.shaded u v → ∀ q : ℕ,
      1 ≤ q → q ≤ n →
        ¬ (α u < q ∧ q < α (u + 1) ∧ β v < τ q ∧ τ q < β (v + 1)))

def Avoids (p : MeshPattern) (n : ℕ) (τ : ℕ → ℕ) : Prop :=
  ¬ Occurs p n τ

def perm321 : ℕ → ℕ :=
  fun i => if i = 1 then 3 else if i = 2 then 2 else if i = 3 then 1 else 0

def perm21 : ℕ → ℕ :=
  fun i => if i = 1 then 2 else if i = 2 then 1 else 0

def shadeAndre : ℕ → ℕ → Prop :=
  fun u v => (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3)

def shadeSecond : ℕ → ℕ → Prop :=
  fun u v => (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 2)

def AndreMesh : MeshPattern :=
  { size := 3, underlying := perm321, shaded := shadeAndre }

def secondMesh : MeshPattern :=
  { size := 2, underlying := perm21, shaded := shadeSecond }

def LambdaSet (n : ℕ) (π : ℕ → ℕ) (i : ℕ) : ℕ → Prop :=
  fun y => ∃ k : ℕ,
    1 ≤ k ∧ k < i ∧ k ≤ n ∧ y = π k ∧
    ∀ j : ℕ, k ≤ j → j < i → ¬ (π j < π i)

def RhoSet (n : ℕ) (π : ℕ → ℕ) (i : ℕ) : ℕ → Prop :=
  fun y => ∃ k : ℕ,
    i < k ∧ k ≤ n ∧ y = π k ∧
    ∀ j : ℕ, i < j → j ≤ k → ¬ (π j < π i)

def MaxLe (A B : ℕ → Prop) : Prop :=
  ∀ a : ℕ, A a → ∃ b : ℕ, B b ∧ a ≤ b

def AndrePermutation (n : ℕ) (π : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ n → MaxLe (LambdaSet n π i) (RhoSet n π i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (π : ℕ → ℕ),
    IsPermutation n π →
      (AndrePermutation n π ↔
        Avoids AndreMesh n π ∧ Avoids secondMesh n π)

end Audit.A2947s7
