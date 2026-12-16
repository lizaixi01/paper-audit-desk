import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s18

def hamWeight {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (c : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => c i ≠ 0).card

noncomputable def codewordMap (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (θ : E) (n : ℕ) (β : E) : Fin n → F :=
  fun i => Algebra.trace F E (β * θ ^ (i : ℕ))

noncomputable def codeFinset (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Fintype E] [DecidableEq F] (θ : E) (n : ℕ) : Finset (Fin n → F) :=
  Finset.univ.image fun β : E => codewordMap F E θ n β

noncomputable def weightEnum (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Fintype E] [DecidableEq F] [DecidableEq E] (θ : E) (n : ℕ) : Polynomial ℤ :=
  ∑ c ∈ codeFinset F E θ n, Polynomial.X ^ hamWeight c

noncomputable def wLower (q r N : ℕ) : ℕ :=
  ⌊(((q : ℝ) - 1) * ((r : ℝ) - Real.sqrt (r : ℝ))) / ((N : ℝ) * (q : ℝ))⌋₊

noncomputable def wUpper (q r N : ℕ) : ℕ :=
  ⌊(((q : ℝ) - 1) * ((r : ℝ) + Real.sqrt (r : ℝ))) / ((q : ℝ) * (N : ℝ))⌋₊

def claim_1 : Prop :=
  ∀ (p s m N q r : ℕ) (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E],
    Nat.Prime p → 0 < s → 0 < m → 0 < N → q = p ^ s → r = q ^ m →
    Fintype.card F = q → Fintype.card E = r → Module.finrank F E = m →
    CharP F p → CharP E p → N ∣ r - 1 →
    Nat.gcd ((r - 1) / (q - 1)) N = 2 →
    ∀ α : E, orderOf α = r - 1 →
      (r - 1) / N = (q ^ m - 1) / N ∧
      Module.finrank F ↥(Submodule.span F (Set.range fun β : E => codewordMap F E (α ^ N) ((r - 1) / N) β)) = m ∧
      (wLower q r N : ℝ) = ((q : ℝ) - 1) * ((r : ℝ) - Real.sqrt (r : ℝ)) / ((N : ℝ) * (q : ℝ)) ∧
      (wUpper q r N : ℝ) = ((q : ℝ) - 1) * ((r : ℝ) + Real.sqrt (r : ℝ)) / ((q : ℝ) * (N : ℝ)) ∧
      (∀ c ∈ codeFinset F E (α ^ N) ((r - 1) / N), c ≠ 0 → wLower q r N ≤ hamWeight c) ∧
      (∃ c ∈ codeFinset F E (α ^ N) ((r - 1) / N), c ≠ 0 ∧ hamWeight c = wLower q r N) ∧
      weightEnum F E (α ^ N) ((r - 1) / N) =
        1 + Polynomial.C (((r - 1) / 2 : ℕ) : ℤ) * Polynomial.X ^ (wLower q r N) +
          Polynomial.C (((r - 1) / 2 : ℕ) : ℤ) * Polynomial.X ^ (wUpper q r N)

end Audit.A3443s18
