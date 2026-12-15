import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s11

structure RelStruct (D : Type) where
  sig : Type
  arity : sig → ℕ
  rel : ∀ i : sig, (Fin (arity i) → D) → Prop
  finiteSig : Fintype sig

def IsAut {D : Type} (Δ : RelStruct D) (α : D ≃ D) : Prop :=
  ∀ (i : Δ.sig) (a : Fin (Δ.arity i) → D), Δ.rel i a ↔ Δ.rel i (fun j => α (a j))

def IsHomogeneous {D : Type} (Δ : RelStruct D) : Prop :=
  ∀ (A B : Finset D) (f : A ≃ B),
    (∀ (i : Δ.sig) (a : Fin (Δ.arity i) → A),
      Δ.rel i (fun j => (a j : D)) ↔ Δ.rel i (fun j => ((f (a j) : B) : D))) →
    ∃ α : D ≃ D, IsAut Δ α ∧ ∀ x : A, α (x : D) = ((f x : B) : D)

def IsOrdered {D : Type} (Δ : RelStruct D) : Prop :=
  ∃ i : Δ.sig, Δ.arity i = 2 ∧
    ∀ x y : D,
      (Δ.rel i (fun j => if j.val = 0 then x else y) ∨ x = y ∨
        Δ.rel i (fun j => if j.val = 0 then y else x)) ∧
      ¬ (Δ.rel i (fun j => if j.val = 0 then x else y) ∧ x = y) ∧
      ¬ (Δ.rel i (fun j => if j.val = 0 then x else y) ∧
        Δ.rel i (fun j => if j.val = 0 then y else x))

def IsEmb {D : Type} (Δ : RelStruct D) (P S : Finset D) (f : D → D) : Prop :=
  (∀ x ∈ P, f x ∈ S) ∧ Set.InjOn f P ∧
    ∀ (i : Δ.sig) (a : Fin (Δ.arity i) → D), (∀ j, a j ∈ P) →
      (Δ.rel i a ↔ Δ.rel i (fun j => f (a j)))

def IsRamsey {D : Type} [DecidableEq D] (Δ : RelStruct D) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ H P : Finset D, ∃ S : Finset D,
    ∀ coloring : (D → D) → Fin k, ∃ e : D → D, IsEmb Δ H S e ∧
      ∃ c : Fin k, ∀ p : D → D, IsEmb Δ P (H.image e) p → coloring (e ∘ p) = c

inductive FOForm (σ : Type) (arity : σ → ℕ) : Type
  | relEq : ℕ → ℕ → FOForm σ arity
  | rel : (i : σ) → (Fin (arity i) → ℕ) → FOForm σ arity
  | not : FOForm σ arity → FOForm σ arity
  | and : FOForm σ arity → FOForm σ arity → FOForm σ arity
  | ex : ℕ → FOForm σ arity → FOForm σ arity

def evalFO {D σ : Type} {arity : σ → ℕ}
    (R : ∀ i : σ, (Fin (arity i) → D) → Prop) (env : ℕ → D) :
    FOForm σ arity → Prop
  | .relEq a b => env a = env b
  | .rel i args => R i (fun j => env (args j))
  | .not φ => ¬ evalFO R env φ
  | .and φ ψ => evalFO R env φ ∧ evalFO R env ψ
  | .ex v φ => ∃ d : D, evalFO R (Function.update env v d) φ

def IsReduct {D : Type} (Θ Δ : RelStruct D) : Prop :=
  ∀ i : Θ.sig, ∃ φ : FOForm Δ.sig Δ.arity,
    ∀ (a : Fin (Θ.arity i) → D) (env : ℕ → D),
      (∀ (j : ℕ) (h : j < Θ.arity i), env j = a ⟨j, h⟩) →
      (Θ.rel i a ↔ evalFO Δ.rel env φ)

def Op (D : Type) : Type := Σ n : ℕ, ((Fin n → D) → D)

def PolSet {D : Type} (Θ : RelStruct D) : Set (Op D) :=
  {f | ∀ (i : Θ.sig) (rows : Fin f.1 → (Fin (Θ.arity i) → D)),
    (∀ t, Θ.rel i (rows t)) → Θ.rel i (fun j => f.2 (fun t => rows t j))}

def IsClosedClone {D : Type} (C : Set (Op D)) : Prop :=
  (∀ (n : ℕ) (j : Fin n), (⟨n, fun x => x j⟩ : Op D) ∈ C) ∧
  (∀ (n m : ℕ) (f : (Fin n → D) → D) (g : Fin n → ((Fin m → D) → D)),
    (∀ j, (⟨m, g j⟩ : Op D) ∈ C) → (⟨n, f⟩ : Op D) ∈ C →
    (⟨m, fun x => f (fun j => g j x)⟩ : Op D) ∈ C) ∧
  ∀ (n : ℕ) (f : (Fin n → D) → D),
    (∀ F : Finset (Fin n → D), ∃ g : (Fin n → D) → D,
      (⟨n, g⟩ : Op D) ∈ C ∧ ∀ x ∈ F, g x = f x) →
    (⟨n, f⟩ : Op D) ∈ C

def MinimalAbove {D : Type} (Θ : RelStruct D) (M : Set (Op D)) : Prop :=
  IsClosedClone M ∧ IsClosedClone (PolSet Θ) ∧ PolSet Θ ⊂ M ∧
    ∀ E : Set (Op D), IsClosedClone E → PolSet Θ ⊂ E → E ⊆ M → E = M

def claim_1 : Prop :=
  ∀ (D : Type) [Countable D] [Infinite D] [DecidableEq D] (Δ Θ : RelStruct D),
    IsReduct Θ Δ → IsOrdered Δ → IsHomogeneous Δ → IsRamsey Δ →
    (∃ S : Finset (Set (Op D)), ∀ M : Set (Op D), MinimalAbove Θ M → M ∈ S) ∧
    ∀ C : Set (Op D), IsClosedClone C → PolSet Θ ⊂ C →
      ∃ M : Set (Op D), MinimalAbove Θ M ∧ M ⊆ C

end Audit.A3422s11
