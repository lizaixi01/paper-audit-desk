import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s10

open Finset Matrix

def laplacian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, W i j) - W

def incidentDifference {n : ℕ} (u v : Fin n) : Fin n → ℝ :=
  fun i => (if i = u then 1 else 0) - (if i = v then 1 else 0)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ),
    0 < n → (∀ i j, W i j = W j i) → (∀ i, W i i = 0) → (∀ i j, 0 ≤ W i j) →
    (∀ u v, Relation.ReflTransGen (fun i j => 0 < W i j) u v) →
    ∀ (w : ℝ), 0 < w → IsGreatest (Set.range (fun e : Fin n × Fin n => W e.1 e.2)) w →
      ∀ (P : Matrix (Fin n) (Fin n) ℝ),
        let L := laplacian W
        L * P * L = L → P * L * P = P →
        (L * P).transpose = L * P → (P * L).transpose = P * L →
        ∀ u v : Fin n,
          2 / ((n : ℝ) * w) ≤ incidentDifference u v ⬝ᵥ P.mulVec (incidentDifference u v)

end Audit.A3808s10
