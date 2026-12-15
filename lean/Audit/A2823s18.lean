import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s18

open scoped Matrix

noncomputable def matrixRank {k m : ℕ} {Fq : Type*} [Field Fq]
    (M : Matrix (Fin k) (Fin m) Fq) : ℕ :=
  M.rank

noncomputable def maximumRank {k m : ℕ} {Fq : Type*} [Field Fq]
    (C : Submodule Fq (Matrix (Fin k) (Fin m) Fq)) : ℕ :=
  sSup {r : ℕ | ∃ M ∈ C, matrixRank M = r}

def claim_1 : Prop :=
  ∀ (q k m : ℕ), q.Prime → 0 < k → 0 < m →
    ∀ (Fq : Type*) [Field Fq] [Fintype Fq],
      Fintype.card Fq = q →
      ∀ C : Submodule Fq (Matrix (Fin k) (Fin m) Fq),
        Module.finrank Fq C ≤ max k m * maximumRank C ∧
        ∀ D : ℕ, 0 ≤ D → D ≤ min k m →
          ∃ C : Submodule Fq (Matrix (Fin k) (Fin m) Fq),
            maximumRank C = D ∧
            Module.finrank Fq C = max k m * D

end Audit.A2823s18
