import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s4

noncomputable def stateMarginal {S A : Type} [Fintype S] [Fintype A]
    (ρ : PMF S) (β : S → PMF A) (T : S → A → PMF S) (γ : ℝ) : S → ℝ :=
  fun s => ∑' t : ℕ, γ ^ t *
    (Nat.rec (motive := fun _ => S → ℝ)
      (fun x => (ρ x).toReal)
      (fun _ f => fun y => ∑ x, f x * ∑ a, (β x a).toReal * (T x a y).toReal) t s)

noncomputable def bellmanOp {S A : Type} [Fintype S] [Fintype A]
    (T : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (Q : S → A → ℝ) : S → A → ℝ :=
  fun s a => r s a + γ * ∑ s', (T s a s').toReal * ∑ a', (π s' a').toReal * Q s' a'

noncomputable def nuCQLObj {S A : Type} [Fintype S] [Fintype A]
    (dβ : S → ℝ) (β μ ν : S → PMF A) (α : ℝ) (target : S → A → ℝ)
    (Q : S → A → ℝ) : ℝ :=
  α * ∑ s, dβ s *
      ((∑ a, (μ s a).toReal * Q s a) - ∑ a, (ν s a).toReal * Q s a)
    + (1 / 2 : ℝ) * ∑ s, dβ s * ∑ a, (β s a).toReal * (Q s a - target s a) ^ 2

structure NuCQLSetup (S A : Type) [Fintype S] [Fintype A] where
  T : S → A → PMF S
  r : S → A → ℝ
  γ : ℝ
  γpos : 0 < γ
  γlt : γ < 1
  Rmax : ℝ
  rbound : ∀ s a, |r s a| ≤ Rmax
  ρ : PMF S
  β : S → PMF A
  βpos : ∀ s a, 0 < (β s a).toReal
  π : S → PMF A
  ν : S → PMF A
  α : ℝ
  αpos : 0 < α
  Qhat : ℕ → S → A → ℝ
  Qtrue : ℕ → S → A → ℝ
  init : Qhat 0 = Qtrue 0
  htrue : ∀ k, Qtrue (k + 1) = bellmanOp T r γ π (Qtrue k)
  hhat : ∀ k, IsMinOn
    (nuCQLObj (stateMarginal ρ β T γ) β π ν α (bellmanOp T r γ π (Qhat k)))
    Set.univ (Qhat (k + 1))

def policyValue {S A : Type} [Fintype A] (π : S → PMF A) (Q : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, (π s a).toReal * Q s a

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (setup : NuCQLSetup S A),
    (∀ k : ℕ, 0 < k → ∀ s : S,
      policyValue setup.π (setup.Qhat (k + 1)) s ≤
        policyValue setup.π (setup.Qtrue (k + 1)) s) →
    setup.ν = setup.β

end Audit.A3829s4
