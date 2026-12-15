import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s37

noncomputable def codeWeight {K : Type*} [Fintype K] [Zero K]
    (c : Fin 21 → K) : ℕ := by
  classical
  exact Finset.card (Finset.univ.filter (fun i => c i ≠ 0))

noncomputable def weightDistribution {K : Type*} [Fintype K] [Zero K]
    (C : Finset (Fin 21 → K)) : Polynomial ℕ := by
  classical
  exact ∑ c ∈ C, (Polynomial.X : Polynomial ℕ) ^ codeWeight c

noncomputable def irreducibleCyclicCode
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F]
    (α : Fˣ) : Finset (Fin 21 → K) := by
  classical
  exact Finset.univ.image (fun β : F =>
    fun i : Fin 21 =>
      Algebra.trace K F (β * ((α ^ (3 : ℕ) : Fˣ) : F) ^ (i : ℕ)))

def claim_1 : Prop :=
  ∀ (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] (α : Fˣ),
    Fintype.card K = 4 →
    Fintype.card F = 64 →
    orderOf α = 63 →
    weightDistribution (irreducibleCyclicCode K F α) =
      1 + 21 * (Polynomial.X : Polynomial ℕ) ^ 12 +
        42 * (Polynomial.X : Polynomial ℕ) ^ 18

end Audit.A3443s37
