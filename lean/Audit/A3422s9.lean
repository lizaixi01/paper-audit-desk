import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s9

universe u

structure RelationalStructure (α : Type u) where
  arities : Finset ℕ
  rel : (n : ℕ) → n ∈ arities → (Fin n → α) → Prop

def IsOrdered {α : Type u} (Δ : RelationalStructure α) : Prop :=
  ∃ h : 2 ∈ Δ.arities,
    let r : α → α → Prop := fun x y => Δ.rel 2 h (fun i => if i = 0 then x else y)
    (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
    (∀ x y, x ≠ y → r x y ∨ r y x)

def IsAutomorphism {α : Type u} (Δ : RelationalStructure α) (f : α → α) : Prop :=
  Function.Bijective f ∧
  ∀ (n : ℕ) (h : n ∈ Δ.arities) (t : Fin n → α),
    Δ.rel n h t ↔ Δ.rel n h (f ∘ t)

def IsHomogeneous {α : Type u} (Δ : RelationalStructure α) : Prop :=
  ∀ (F G : Finset α) (e : α → α),
    Set.InjOn e F → (∀ x ∈ F, e x ∈ G) → (∀ y ∈ G, ∃ x ∈ F, e x = y) →
    (∀ (n : ℕ) (h : n ∈ Δ.arities) (t : Fin n → α), (∀ i, t i ∈ F) →
      (Δ.rel n h t ↔ Δ.rel n h (e ∘ t))) →
    ∃ f : α → α, IsAutomorphism Δ f ∧ ∀ x ∈ F, f x = e x

def HasRamseyAge {α : Type u} (Δ : RelationalStructure α) : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k) (H P : Finset α),
    ∃ S : Finset α, H ⊆ S ∧
      ∀ c : (Finset α) → Fin k,
        ∃ H' : Finset α, H' ⊆ S ∧
          (∃ e : α → α, Set.InjOn e H ∧ (∀ x ∈ H, e x ∈ H') ∧
            (∀ y ∈ H', ∃ x ∈ H, e x = y) ∧
            (∀ (n : ℕ) (h : n ∈ Δ.arities) (t : Fin n → α), (∀ i, t i ∈ H) →
              (Δ.rel n h t ↔ Δ.rel n h (e ∘ t)))) ∧
          ∃ j : Fin k, ∀ P' : Finset α, P' ⊆ H' →
            (∃ e : α → α, Set.InjOn e P ∧ (∀ x ∈ P, e x ∈ P') ∧
              (∀ y ∈ P', ∃ x ∈ P, e x = y) ∧
              (∀ (n : ℕ) (h : n ∈ Δ.arities) (t : Fin n → α), (∀ i, t i ∈ P) →
                (Δ.rel n h t ↔ Δ.rel n h (e ∘ t)))) →
            c P' = j

def IsReduct {α : Type u} (Θ Δ : RelationalStructure α) : Prop :=
  ∀ (n : ℕ) (h : n ∈ Θ.arities),
    ∃ k : ℕ, ∃ hk : k ∈ Δ.arities, ∃ idx : Fin n → Fin k,
      ∀ t : Fin n → α, Θ.rel n h t ↔
        ∃ s : Fin k → α, (∀ i, s (idx i) = t i) ∧ Δ.rel k hk s

def IsClosedMonoid {α : Type u} (M : Set (α → α)) : Prop :=
  (id ∈ M) ∧
  (∀ f g : α → α, f ∈ M → g ∈ M → f ∘ g ∈ M) ∧
  (∀ g : α → α, (∀ F : Finset α, ∃ f ∈ M, ∀ x ∈ F, f x = g x) → g ∈ M)

def Endomorphisms {α : Type u} (Θ : RelationalStructure α) : Set (α → α) :=
  {f | ∀ (n : ℕ) (h : n ∈ Θ.arities) (t : Fin n → α),
    Θ.rel n h t → Θ.rel n h (f ∘ t)}

def MinimalAbove {α : Type u} (E N : Set (α → α)) : Prop :=
  IsClosedMonoid N ∧ E ⊂ N ∧
    ∀ R : Set (α → α), IsClosedMonoid R → E ⊂ R → R ⊆ N → R = N

def claim_1 : Prop :=
  ∀ (α : Type u) (Θ Δ : RelationalStructure α),
    IsReduct Θ Δ →
    IsOrdered Δ → IsHomogeneous Δ → HasRamseyAge Δ →
    (∃ s : Finset (Set (α → α)),
      ∀ N : Set (α → α), MinimalAbove (Endomorphisms Θ) N ↔ N ∈ s) ∧
    ∀ N : Set (α → α), IsClosedMonoid N → Endomorphisms Θ ⊆ N →
      ∃ M : Set (α → α), MinimalAbove (Endomorphisms Θ) M ∧ M ⊆ N

end Audit.A3422s9
