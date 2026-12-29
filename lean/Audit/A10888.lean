import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10888

-- Zero-based first ports. Left factors are in elimination order,
-- right factors in reversed elimination order after solving for U.
def meshOrder (N : ℕ) : List ℕ :=
  let ds := List.range N
  let left := ds.flatMap fun i =>
    if i % 2 = 0 then (List.range i).map (fun t => N - i - 1 + t) else []
  let right := ds.flatMap fun i =>
    if i % 2 = 1 then (List.range i).reverse else []
  left ++ right.reverse

def meshSplitter {N : ℕ} (m : ℕ) (T : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  m + 1 < N ∧ ∃ θ φ : ℝ, θ ∈ Set.Icc 0 (Real.pi / 2) ∧ φ ∈ Set.Icc 0 (2 * Real.pi) ∧
    ∀ r c : Fin N, T r c =
      if r.val = m ∧ c.val = m then Complex.exp (Complex.I * φ) * Real.cos θ
      else if r.val = m ∧ c.val = m + 1 then -(Real.sin θ : ℂ)
      else if r.val = m + 1 ∧ c.val = m then Complex.exp (Complex.I * φ) * Real.sin θ
      else if r.val = m + 1 ∧ c.val = m + 1 then (Real.cos θ : ℂ)
      else if r = c then 1 else 0

-- [REPAIR] Domain: N counts optical channels, so it is positive. The one-channel case has no splitters.
def claim_1 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ U : Matrix (Fin N) (Fin N) ℂ, U ∈ Matrix.unitaryGroup (Fin N) ℂ →
    ∃ (d : Fin N → ℂ) (ts : List (Matrix (Fin N) (Fin N) ℂ)),
      (∀ k, ‖d k‖ = 1) ∧ List.Forall₂ meshSplitter (meshOrder N) ts ∧
      ts.length = N * (N - 1) / 2 ∧ U = Matrix.diagonal d * ts.prod

end Audit.A10888
