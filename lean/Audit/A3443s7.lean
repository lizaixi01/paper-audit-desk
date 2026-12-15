import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s7

open Complex in
noncomputable def canonicalAddCharOfPrime (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F] (x : F) : ℂ :=
  exp (2 * ↑Real.pi * I * ((ZMod.val (Algebra.trace (ZMod p) F x) : ℂ)) / (p : ℂ))

noncomputable def cyclotomicClassOf (F : Type*) [Field F] [Fintype F] [DecidableEq F] (α : F) (N i : ℕ) :
    Finset F :=
  (Finset.range ((Fintype.card F - 1) / N)).image
    (fun k : ℕ => α ^ (i + N * k))

noncomputable def gaussianPeriodOf (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F] (α : F) (N i : ℕ) : ℂ :=
  ∑ x ∈ cyclotomicClassOf F α N i, canonicalAddCharOfPrime p F x

def claim_1 : Prop :=
  ∀ (p s m N n : ℕ) (F : Type) (_ : Fact p.Prime) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F p)
    (_ : Algebra (ZMod p) F) (_ : FiniteDimensional (ZMod p) F),
    p.Prime → 0 < s → 0 < m → 1 < N → 1 < n →
    Fintype.card F = p ^ (s * m) → n * N = p ^ (s * m) - 1 →
    ∀ (α : F), IsPrimitiveRoot α (Fintype.card F - 1) →
      let η : ℕ → ℂ := fun i => gaussianPeriodOf p F α N i
      let θ : ℕ → ℂ := fun k =>
        if (Even n ∧ k = 0) ∨ (Odd n ∧ (k : ℚ) = (N : ℚ) / 2) then 1 else 0
      (∑ i ∈ Finset.range N, η i = -1) ∧
      (∀ k ∈ Finset.range N,
        ∑ i ∈ Finset.range N, η i * η (i + k) =
          (p ^ (s * m) : ℂ) * θ k - ((p ^ (s * m) - 1) / N : ℕ)) ∧
      (∀ k ∈ Finset.range N, θ k = 1 ↔ (-1 : F) ∈ cyclotomicClassOf F α N k)

end Audit.A3443s7
