import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Operator.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5082s11

abbrev TableOfPairs (n : ℕ) := Fin n → Fin n → ℝ

def antiTable {n : ℕ} (X : TableOfPairs n) := ∀ i j, X i j = -X j i

noncomputable def preference {n : ℕ} (s : Fin n → ℝ) : TableOfPairs n :=
  fun i j => if s i < s j then 1 else if s j < s i then -1 else 0

noncomputable def oncePerPair {n : ℕ} (g : TableOfPairs n) : ℝ :=
  ∑ i, ∑ j, if i < j then g i j else 0

/-- Theorem 7.1. Use the displayed score sets verbatim. Compare optimal
values by the affine changes from (38); (i) counts both orientations.
A feedback deletion leaves a graph admitting a topological order. -/
def claim_1 : Prop :=
  ∀ (n m : ℕ) (w Y : Fin m → TableOfPairs n),
    (∀ a i j, 0 ≤ w a i j ∧ w a i j = w a j i) →
    (∀ a i, w a i i = 0) →
    (∀ a, antiTable (Y a)) →
    (∀ a i j, 0 < w a i j → |Y a i j| = 1) →
    let W := fun i j => ∑ a, w a i j
    let M := fun i j => ∑ a, w a i j * Y a i j
    let P := fun σ : Equiv.Perm (Fin n) => preference (fun i => ((σ i).val : ℝ))
    let K₁ := convexHull ℝ (Set.range P)
    let K₂ := {X : TableOfPairs n | antiTable X ∧ ∃ s : Fin n → ℝ,
      ∀ i j, 0 < W i j → 0 ≤ (s j - s i) * X i j}
    let feedback := fun D : Finset (Fin n × Fin n) =>
      (∀ e ∈ D, 0 < M e.1 e.2) ∧ ∃ σ : Equiv.Perm (Fin n),
        ∀ i j, 0 < M i j → (i,j) ∉ D → σ i < σ j
    ∃ v : ℝ,
      IsLeast {r : ℝ | ∃ s : Fin n → ℝ,
        r = ∑ a, ∑ i, ∑ j, w a i j * (preference s i j - Y a i j)^2}
        (4 * (oncePerPair W - v)) ∧
      IsGreatest {r : ℝ | ∃ X ∈ K₁, r = oncePerPair (fun i j => X i j * M i j)} v ∧
      IsLeast {r : ℝ | ∃ X ∈ K₂, r = oncePerPair (fun i j => |W i j * X i j - M i j|)}
        ((oncePerPair (fun i j => |M i j|) - v) / 2) ∧
      IsLeast {r : ℝ | ∃ D, feedback D ∧ r = ∑ e ∈ D, M e.1 e.2}
        ((oncePerPair (fun i j => |M i j|) - v) / 2)

end Audit.A5082s11
