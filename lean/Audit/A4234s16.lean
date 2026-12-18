import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4234s16

open scoped Classical Pointwise

/-- Symmetrized n-fold product set A_n = {g_1 * ... * g_n : g_i ∈ A ∪ A⁻¹ ∪ {1}}. -/
noncomputable def symmPow {G : Type*} [Group G] (A : Finset G) (n : ℕ) : Finset G :=
  (A ∪ A⁻¹ ∪ ({1} : Finset G)) ^ n

/-- Lemma 2.2 (lem:furcht) of arXiv:math/0509024v4:
Let n > 2 be an integer, and let c > 0, ε > 0. There exist c' > 0, ε' > 0 depending only on
c, ε, n such that for every group G and every nonempty finite subset A ⊆ G,
if |A_n| > c |A|^{1 + ε} then |A · A · A| > c' |A|^{1 + ε'}. -/
def claim_1 : Prop :=
  ∀ (n : ℕ), 2 < n →
    ∀ (c ε : ℝ), 0 < c → 0 < ε →
      ∃ (c' ε' : ℝ), 0 < c' ∧ 0 < ε' ∧
        ∀ (G : Type) [Group G] (A : Finset G),
          A.Nonempty →
          ((symmPow A n).card : ℝ) > c * (A.card : ℝ) ^ (1 + ε) →
          ((A * A * A).card : ℝ) > c' * (A.card : ℝ) ^ (1 + ε')

end Audit.A4234s16
