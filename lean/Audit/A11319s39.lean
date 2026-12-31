import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s39

open scoped Classical

-- On the retained vertices S, each ℓ² row satisfies G (H - z I) = I.
-- Extend the remaining coordinates by zero, so the neighbor sum restricts to S.
def wardGreenRows (V : Type) (d : ℕ) (nb : V → Finset V)
    (z : ℂ) (S : Set V) (G : V → V → ℂ) : Prop :=
  ∀ i : V, Summable (fun k : V => ‖G i k‖ ^ 2) ∧
    ∀ j : V,
      ((i ∉ S ∨ j ∉ S) → G i j = 0) ∧
      (i ∈ S → j ∈ S →
        (∑ k ∈ nb j, G i k) / (Real.sqrt ((d : ℝ) - 1) : ℂ) - z * G i j =
          if i = j then 1 else 0)

-- Lemma 14.5, with the standing degree parameter of §3.1.
def claim_1 : Prop :=
  ∀ (V : Type) (d ω : ℕ) (nb : V → Finset V) (z : ℂ)
    (G : V → V → ℂ) (minor : V → V → V → ℂ),
    8 ≤ ω →
    ((ω : ℝ) + 1) * 2 ^ (2 * ω + 45) ≤ Real.sqrt ((d : ℝ) - 1) →
    (∀ i : V, i ∉ nb i ∧ (nb i).card ≤ d) →
    (∀ i j : V, j ∈ nb i ↔ i ∈ nb j) →
    0 < z.im →
    wardGreenRows V d nb z Set.univ G →
    (∀ j : V, wardGreenRows V d nb z {v | v ≠ j} (minor j)) →
    (∀ i j : V, j ∈ nb i → ‖G i j‖ ≤ ‖G j j‖ ∧ ‖G j j‖ ≤ 2) →
    ∀ x : V, ∃ s : ℝ,
      HasSum (fun e : {p : V × V // p.2 ∈ nb p.1} =>
        ‖minor e.val.2 e.val.1 x‖ ^ 2) s ∧
      s ≤ 8 * (d : ℝ) / z.im

end Audit.A11319s39
