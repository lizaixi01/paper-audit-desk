import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s3

universe u v

structure RelationalStructure where
  domain : Type u
  signature : Type v
  arity : signature → ℕ
  rel : (r : signature) → Set (Fin (arity r) → domain)

def Aut (Θ : RelationalStructure.{u, v}) : Set (Θ.domain → Θ.domain) :=
  {α : Θ.domain → Θ.domain |
    Function.Bijective α ∧
    ∀ (r : Θ.signature) (x : Fin (Θ.arity r) → Θ.domain),
      x ∈ Θ.rel r ↔ (fun i => α (x i)) ∈ Θ.rel r}

def Orbit (Θ : RelationalStructure.{u, v}) (n : ℕ)
    (a : Fin n → Θ.domain) : Set (Fin n → Θ.domain) :=
  {b : Fin n → Θ.domain |
    ∃ α ∈ Aut Θ, b = fun i => α (a i)}

def IntersectingOrbits (Θ : RelationalStructure.{u, v}) (n : ℕ)
    (R : Set (Fin n → Θ.domain)) : Set (Set (Fin n → Θ.domain)) :=
  {O : Set (Fin n → Θ.domain) |
    ∃ a : Fin n → Θ.domain,
      O = Orbit Θ n a ∧ (O ∩ R).Nonempty}

def Violates (Θ : RelationalStructure.{u, v}) (n p : ℕ)
    (R : Set (Fin n → Θ.domain))
    (f : (Fin p → Θ.domain) → Θ.domain) : Prop :=
  ∃ r : Fin p → Fin n → Θ.domain,
    (∀ i, r i ∈ R) ∧ (fun j => f (fun i => r i j)) ∉ R

inductive Term (Θ : RelationalStructure.{u, v}) (p m : ℕ) : Type (max u v)
  | proj (i : Fin m) : Term Θ p m
  | appF (args : Fin p → Term Θ p m) : Term Θ p m
  | appAut (α : Θ.domain → Θ.domain) (hα : α ∈ Aut Θ)
      (t : Term Θ p m) : Term Θ p m

def evalTerm {Θ : RelationalStructure.{u, v}} {p m : ℕ}
    (f : (Fin p → Θ.domain) → Θ.domain) :
    Term Θ p m → (Fin m → Θ.domain) → Θ.domain
  | .proj i, x => x i
  | .appF args, x => f (fun i => evalTerm f (args i) x)
  | .appAut α _ t, x => α (evalTerm f t x)

def GeneratesOver (Θ : RelationalStructure.{u, v}) (p m : ℕ)
    (f : (Fin p → Θ.domain) → Θ.domain)
    (g : (Fin m → Θ.domain) → Θ.domain) : Prop :=
  ∀ F : Set (Fin m → Θ.domain), F.Finite →
    ∃ t : Term Θ p m,
      ∀ x ∈ F, evalTerm f t x = g x

def claim_1 : Prop :=
  ∀ (Θ : RelationalStructure.{u, v}) (n m p : ℕ)
    (R : Set (Fin n → Θ.domain))
    (f : (Fin p → Θ.domain) → Θ.domain),
    1 ≤ m ∧
    Nat.card (IntersectingOrbits Θ n R) = m ∧
    Violates Θ n p R f →
    ∃ g : (Fin m → Θ.domain) → Θ.domain,
      Violates Θ n m R g ∧ GeneratesOver Θ p m f g

end Audit.A3422s3
