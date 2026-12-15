import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2914s1

open Filter Topology

def claim_1 : Prop :=
  ∀ (D : Type) [MetricSpace D] (I : Set ℝ) (f : D × ℝ → ℝ),
    Set.OrdConnected I →
    (∀ x ∈ I, ∃ y ∈ I, x < y) →
    let f0 : ℝ → ℝ := fun l => sSup (Set.range (fun u : D => f (u, l)))
    ∀ (u : ℝ → D),
      ContinuousOn u I →
      (∀ l ∈ I, f0 l = f (u l, l)) →
      (∀ p ∈ Set.univ ×ˢ I, DifferentiableAt ℝ (fun s => f (p.1, s)) p.2) →
      ContinuousOn (fun p : D × ℝ => deriv (fun s => f (p.1, s)) p.2) (Set.univ ×ˢ I) →
      ∀ l ∈ I, HasDerivWithinAt f0 (deriv (fun s => f (u l, s)) l) (Set.Ioi l) l

end Audit.A2914s1
