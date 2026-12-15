import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s9

noncomputable def recoverableFrom (K : Type) [Field K] {n k : ℕ}
    (C : Fin n → Fin k → K) (i : Fin n) (m : ℕ) : Prop :=
  ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ m ∧
    ∃ μ : Fin n → K, C i = ∑ j ∈ R, μ j • C j

noncomputable def codeLocality (K : Type) [Field K] {n k : ℕ}
    (C : Fin n → Fin k → K) (r : ℕ) : Prop :=
  ∀ i : Fin n, recoverableFrom K C i r

noncomputable def codeWeight (K : Type) [Field K] {n k : ℕ}
    (C : Fin n → Fin k → K) (x : Fin k → K) : ℕ :=
  Set.ncard {i : Fin n | (∑ j : Fin k, C i j * x j) ≠ 0}

noncomputable def isNKDC (K : Type) [Field K] (n k d : ℕ)
    (C : Fin n → Fin k → K) : Prop :=
  Submodule.span K (Set.range C) = ⊤ ∧
  (∀ x : Fin k → K, x ≠ 0 → d ≤ codeWeight K C x) ∧
  (∃ x : Fin k → K, x ≠ 0 ∧ codeWeight K C x = d)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n k r d : ℕ),
    2 < d → d < r + 3 → r ∣ k →
    n = k + (k + r - 1) / r + d - 2 →
    ¬ ∃ C : Fin n → Fin k → K, isNKDC K n k d C ∧ codeLocality K C r

end Audit.A3663s9
