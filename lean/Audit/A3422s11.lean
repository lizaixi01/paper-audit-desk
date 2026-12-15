import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s11

-- Finitary operations on a domain
def Op (D : Type) : Type := (n : ℕ) × ((Fin n → D) → D)

-- A relational structure with a finite relational signature on a domain D
structure Str (D : Type) where
  r : ℕ
  ar : Fin r → ℕ
  rel : (i : Fin r) → (Fin (ar i) → D) → Prop

-- First-order formulas over a structure
inductive Fo (D : Type) (S : Str D) : ℕ → Type where
  | atom : {n : ℕ} → (i : Fin S.r) → (Fin (S.ar i) → Fin n) → Fo D S n
  | eq : {n : ℕ} → Fin n → Fin n → Fo D S n
  | conj : {n : ℕ} → Fo D S n → Fo D S n → Fo D S n
  | neg : {n : ℕ} → Fo D S n → Fo D S n
  | ex : {n : ℕ} → Fo D S (n + 1) → Fo D S n

def sat {D : Type} {S : Str D} : {n : ℕ} → Fo D S n → (Fin n → D) → Prop
  | _, Fo.atom i t, v => S.rel i (fun x => v (t x))
  | _, Fo.eq a b, v => v a = v b
  | _, Fo.conj φ ψ, v => sat φ v ∧ sat ψ v
  | _, Fo.neg φ, v => ¬ sat φ v
  | _, Fo.ex φ, v => ∃ x : D, sat φ (Fin.snoc v x)

-- Reduct: every relation of T is first-order definable in S
def IsReductOf (D : Type) (T S : Str D) : Prop :=
  ∀ i : Fin T.r, ∃ φ : Fo D S (T.ar i),
    ∀ u : Fin (T.ar i) → D, T.rel i u ↔ sat φ u

-- Ordered: the signature contains a binary relation denoting a total order
def Ordered (D : Type) (S : Str D) : Prop :=
  ∃ (i : Fin S.r) (h : S.ar i = 2),
    IsStrictTotalOrder D (fun x y => S.rel i
      (fun t => (![x, y] : Fin 2 → D) (Fin.cast h t)))

-- Homogeneous: isomorphisms between finite induced substructures extend to automorphisms
def Homogeneous (D : Type) (S : Str D) : Prop :=
  ∀ (m : ℕ) (a b : Fin m → D), Function.Injective a → Function.Injective b →
    ∀ π : Fin m ≃ Fin m,
      (∀ (i : Fin S.r) (u : Fin (S.ar i) → Fin m),
          S.rel i (a ∘ u) ↔ S.rel i (fun x => b (π (u x)))) →
      ∃ α : D ≃ D,
        (∀ (i : Fin S.r) (u : Fin (S.ar i) → D),
            S.rel i u ↔ S.rel i (fun x => α (u x))) ∧
        ∀ j, α (a j) = b (π j)

-- e is a copy of the induced substructure given by p inside the set T
def CopyOf (D : Type) (S : Str D) {b : ℕ} (e p : Fin b → D) (T : Set D) : Prop :=
  Function.Injective e ∧ Set.range e ⊆ T ∧
    ∀ (i : Fin S.r) (u : Fin (S.ar i) → Fin b), S.rel i (e ∘ u) ↔ S.rel i (p ∘ u)

-- Ramsey class of the induced substructures of S
def Ramsey (D : Type) (S : Str D) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (a b : ℕ) (h : Fin a → D) (p : Fin b → D),
      Function.Injective h → Function.Injective p →
      ∃ (c : ℕ) (s : Fin c → D), Function.Injective s ∧
        ∀ χ : {e : Fin b → D // CopyOf D S e p (Set.range s)} → Fin k,
          ∃ h' : Fin a → D,
            CopyOf D S h' h (Set.range s) ∧
            ∀ e₁ e₂ : {e : Fin b → D // CopyOf D S e p (Set.range s)},
              Set.range (e₁ : Fin b → D) ⊆ Set.range h' →
              Set.range (e₂ : Fin b → D) ⊆ Set.range h' →
              χ e₁ = χ e₂

-- Preservation of a relation under a finitary operation
def Preserves (D : Type) {k : ℕ} (R : (Fin k → D) → Prop) (n : ℕ)
    (f : (Fin n → D) → D) : Prop :=
  ∀ v : Fin k → Fin n → D,
    (∀ j, R (fun t => v t j)) → R (fun t => f (fun j => v t j))

def IsPol (D : Type) (S : Str D) (o : Op D) : Prop :=
  ∀ i : Fin S.r, Preserves D (S.rel i) o.1 o.2

def PolSet (D : Type) (S : Str D) : Set (Op D) := {o | IsPol D S o}

-- Clones: contain projections, closed under composition
def IsClone (D : Type) (C : Set (Op D)) : Prop :=
  (∀ (n : ℕ) (i : Fin n), (⟨n, fun v => v i⟩ : Op D) ∈ C) ∧
    ∀ (n m : ℕ) (f : (Fin n → D) → D) (g : Fin n → ((Fin m → D) → D)),
      (⟨n, f⟩ : Op D) ∈ C → (∀ j, (⟨m, g j⟩ : Op D) ∈ C) →
      (⟨m, fun v => f (fun j => g j v)⟩ : Op D) ∈ C

def AgreesOn (D : Type) {m : ℕ} (g : (Fin m → D) → D)
    (F : Finset (Fin m → D)) (f : Op D) : Prop :=
  ∃ h : m = f.1, ∀ v ∈ F, f.2 (fun x => v (Fin.cast h.symm x)) = g v

-- Closed (locally closed) clones
def IsClosedClone (D : Type) (C : Set (Op D)) : Prop :=
  IsClone D C ∧
    ∀ (m : ℕ) (g : (Fin m → D) → D),
      (∀ F : Finset (Fin m → D), ∃ f ∈ C, AgreesOn D g F f) →
      (⟨m, g⟩ : Op D) ∈ C

-- Minimal closed clone above C
def MinAbove (D : Type) (C E : Set (Op D)) : Prop :=
  C ⊂ E ∧ ∀ R : Set (Op D), IsClosedClone D R → C ⊂ R → R ⊆ E → R = E

def claim_1 : Prop :=
  ∀ (D : Type) (Δ Θ : Str D),
    Ordered D Δ → Homogeneous D Δ → Ramsey D Δ →
    IsReductOf D Θ Δ →
    Set.Finite {C : Set (Op D) | IsClosedClone D C ∧ MinAbove D (PolSet D Θ) C} ∧
      ∀ C : Set (Op D), IsClosedClone D C → PolSet D Θ ⊆ C →
        ∃ M : Set (Op D), MinAbove D (PolSet D Θ) M ∧ M ⊆ C

end Audit.A3422s11
