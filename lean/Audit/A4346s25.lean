import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s25

open scoped Classical

/-- The lower shadow ∂^- A = {A \ {i} | i ∈ A}, i.e. the sets covered by A in 2^{[n]}. -/
def lowerShadow {n : ℕ} (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  A.image (fun i => A.erase i)

/-- Every set A ∈ F covers at most one set not in F, i.e. |∂^- A \ F| ≤ 1. -/
def CoversAtMostOneOutside {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, (lowerShadow A \ F).card ≤ 1

/-- An element i ∈ [n] is rare in F if |F_i| ≤ (1/2) |F|, where F_i = {A ∈ F | i ∈ A}. -/
def IsRare {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  ((F.filter (fun A => i ∈ A)).card : ℝ) ≤ (1 / 2 : ℝ) * (F.card : ℝ)

/-- Remark 3.1 of arXiv:1708.01434v1:
Theorem 1.3* also holds under the weaker assumption that every set in F covers
at most one set not in F: if |F| ≤ 2^{n-1} = (1/2) 2^n, then some i ∈ [n] is rare in F. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    CoversAtMostOneOutside F →
    (F.card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n →
    ∃ i : Fin n, IsRare F i

end Audit.A4346s25
