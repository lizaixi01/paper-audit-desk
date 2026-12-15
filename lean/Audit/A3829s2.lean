import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s2

noncomputable def DCQL {S A : Type} [Fintype A] (pi beta : S -> A -> ℝ) (s : S) : ℝ :=
  ∑ a, pi s a * (pi s a / beta s a - 1)

def IsArgmax {P : Type} (f : P -> ℝ) (p : P) : Prop :=
  ∀ q, f q ≤ f p

noncomputable def claim_1 : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A]
    (gamma alpha Rmax : ℝ)
    (reward : S -> A -> ℝ)
    (behavior hatbehavior : S -> A -> ℝ)
    (rho : S -> ℝ)
    (empiricalStateDist : (S -> A -> ℝ) -> S -> ℝ)
    (empiricalReturn : (S -> A -> ℝ) -> ℝ)
    (Qhat : S -> A -> ℝ)
    (FixedPoint : (S -> A -> ℝ) -> Prop)
    (piStar : S -> A -> ℝ),
    gamma ∈ Set.Ioo 0 1 ->
    (∀ s a, |reward s a| ≤ Rmax) ->
    FixedPoint Qhat ->
    ((IsArgmax (fun pi => ∑ s, rho s * (∑ a, pi s a * Qhat s a)) piStar ↔
      IsArgmax (fun pi => empiricalReturn pi - alpha * (1 / (1 - gamma)) *
        (∑ s, empiricalStateDist pi s * DCQL pi hatbehavior s)) piStar) ∧
    (∀ pi s, DCQL pi behavior s = ∑ a, pi s a * (pi s a / behavior s a - 1)))

end Audit.A3829s2
