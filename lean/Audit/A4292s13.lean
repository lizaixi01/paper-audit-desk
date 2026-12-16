import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s13

open Finset Filter
open scoped Classical Topology

open Matrix

noncomputable def quotientR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :=
  dotProduct x (A.mulVec x) / dotProduct x x

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ hn : 2 ≤ n, ∀ A : Matrix (Fin n) (Fin n) ℝ, ∀ h : A.IsHermitian,
    ∀ u v : Fin n → ℝ, u ≠ 0 → v ≠ 0 → dotProduct v u = 0 →
    dotProduct v (A.mulVec u) = 0 →
    min (quotientR A u) (quotientR A v) ≤
      h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨1,hn⟩)

end Audit.A4292s13
