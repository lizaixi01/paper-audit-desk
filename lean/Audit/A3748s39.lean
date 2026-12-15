import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s39

noncomputable def paperSupp {K : Type} [Field K] {k : ℕ}
    (c : Fin k → K) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => c i ≠ 0)

noncomputable def paperLoc {K : Type} [Field K] {k : ℕ}
    (C : Finset (Fin k → K)) (c : Fin k → K) : ℕ := by
  classical
  exact sInf {m : ℕ | ∃ R : Finset (Fin k → K),
    R ⊆ C ∧ R.card = m ∧
      ∃ μ : (Fin k → K) → K, c = ∑ j ∈ R, μ j • j}

noncomputable def paperCanonicalCode {K : Type} [Field K] (n k r d : ℕ)
    (C I Cp Cpp : Finset (Fin k → K)) : Prop := by
  classical
  exact
    I = Finset.univ.image (fun i : Fin k => Pi.single i (1 : K)) ∧
    C = I ∪ Cp ∪ Cpp ∧
    I ∩ Cp = ∅ ∧ I ∩ Cpp = ∅ ∧ Cp ∩ Cpp = ∅ ∧
    C.card = n ∧
    n = k + k / r + d - 2 ∧
    Cp.card = k / r ∧
    Cpp.card = d - 2 ∧
    (∀ c ∈ Cp, (paperSupp c).card = r) ∧
    (∀ c ∈ Cpp, (paperSupp c).card = k) ∧
    (∀ a ∈ Cp, ∀ b ∈ Cp, a ≠ b → paperSupp a ∩ paperSupp b = ∅) ∧
    (∀ i : Fin k, ∃ c ∈ Cp, i ∈ paperSupp c) ∧
    (∀ c ∈ I, paperLoc C c ≤ r) ∧
    Module.finrank K (Submodule.span K (C : Set (Fin k → K))) = k ∧
    (∀ S : Finset (Fin k → K), S ⊆ C →
      Module.finrank K (Submodule.span K (S : Set (Fin k → K))) < k →
        S.card ≤ n - d)

noncomputable def claim_1 {K : Type} [Field K] [Fintype K] : Prop := by
  classical
  exact ∀ (n k r d : ℕ) (C I Cp Cpp : Finset (Fin k → K)),
    (∃ p m : ℕ, p.Prime ∧ 0 < m ∧ Fintype.card K = p ^ m) →
    0 < r → 0 < k → d < r + 3 → r < k → r ∣ k →
    paperCanonicalCode n k r d C I Cp Cpp →
    ∀ c ∈ Cpp,
      ∃ L : Finset (Fin k → K),
        L ⊆ C ∧
        L.card = paperLoc C c ∧
        c = ∑ i ∈ L, i

end Audit.A3748s39
