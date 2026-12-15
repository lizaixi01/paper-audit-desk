import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s1

def IsYoungDiagram (D : Set (ℕ × ℕ)) : Prop :=
  ∀ p ∈ D, ∀ a s : ℕ, a ≤ p.1 → s ≤ p.2 → (a, s) ∈ D

def UpperRightBoundary (D : Set (ℕ × ℕ)) (N M : ℕ) : Prop :=
  (N, M) ∈ D ∧
    ((N + 1, M) ∉ D ∨ (N, M + 1) ∉ D)

def IsPolynomialFunction (f : ℂ → ℂ) : Prop :=
  ∃ p : Polynomial ℂ, ∀ z : ℂ, f z = p.eval z

def PolynomialityLemmaStatement : Prop :=
  ∀ (D : Set (ℕ × ℕ)),
    IsYoungDiagram D →
    ∀ (N M : ℕ),
      UpperRightBoundary D N M →
      ∀ (Q : List Bool → ℂ → ℂ),
        (∀ a s : ℕ, (a, s) ∈ D →
          IsPolynomialFunction (Q (List.replicate a false ++ List.replicate s true))) →
        (∀ a s : ℕ, (a, s) ∈ D →
          ((a, s + 1) ∉ D ∨ (a + 1, s) ∉ D) →
          Q (List.replicate a false ++ List.replicate s true) = fun _ => 1) →
        ∀ I : List Bool, IsPolynomialFunction (Q I)

def claim_1 : Prop := PolynomialityLemmaStatement

end Audit.A3559s1
