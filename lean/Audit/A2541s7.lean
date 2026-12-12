import Mathlib

set_option autoImplicit false

namespace Audit.A2541s7

def PythTriplesUpTo (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n))).filter
    (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2)

def OccursIn (v : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  v = t.1 ∨ v = t.2.1 ∨ v = t.2.2

def UniqueIn (S : Finset (ℕ × ℕ × ℕ)) (v : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  OccursIn v t ∧ ∀ u ∈ S, OccursIn v u → u = t

def BCEstep (S T : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∃ t ∈ S, (∃ v, UniqueIn S v t) ∧ T = S.erase t

def SatisfiesConstraint (τ : ℕ → Bool) (t : ℕ × ℕ × ℕ) : Prop :=
  (τ t.1 = true ∨ τ t.2.1 = true ∨ τ t.2.2 = true) ∧
    (τ t.1 = false ∨ τ t.2.1 = false ∨ τ t.2.2 = false)

def Satisfies (τ : ℕ → Bool) (S : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ S, SatisfiesConstraint τ t

def claim_1 : Prop :=
  ∀ n : ℕ, (n = 7824 ∨ n = 7825) →
    ∃ R : Finset (ℕ × ℕ × ℕ),
      Relation.ReflTransGen BCEstep (PythTriplesUpTo n) R ∧
      (∀ t ∈ R, ∀ v, OccursIn v t →
        ∃ u ∈ R, u ≠ t ∧ OccursIn v u) ∧
      (∀ τ : ℕ → Bool, Satisfies τ R →
        ∃ σ : ℕ → Bool, Satisfies σ (PythTriplesUpTo n) ∧
          ∀ v, (∃ t ∈ R, OccursIn v t) → σ v = τ v)

end Audit.A2541s7
