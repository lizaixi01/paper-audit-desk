import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s1

open scoped BigOperators Classical

def coset (q m i : ℕ) : Finset ℕ :=
  (Finset.range m).image (fun j => (i*q^j)%(q^m-1))
noncomputable def generator (F : Type) [Field F] {K : Type} [Field K] [Algebra F K] (α : K)
    (δ : ℕ) : Polynomial F :=
  letI := Classical.decEq F
  (Finset.Ico 1 δ).lcm (fun i => minpoly F (α^i))
noncomputable def polynomialOf {F : Type} [Field F] {n : ℕ} (c : Fin n → F) : Polynomial F :=
  ∑ j : Fin n, Polynomial.C (c j)*Polynomial.X^(j:ℕ)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (q m δ δ' : ℕ), 1 < m → 2 ≤ δ → δ < q^m-1 → 2 ≤ δ' → δ' < q^m-1 →
    δ ≠ δ' → δ' ∈ coset q m δ →
    ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (α : K),
      Fintype.card F = q → Module.finrank F K = m → IsPrimitiveRoot α (q^m-1) →
      ∀ c : Fin (q^m-1) → F, generator F α δ ∣ polynomialOf c ↔ generator F α δ' ∣ polynomialOf c

end Audit.A3424s1
