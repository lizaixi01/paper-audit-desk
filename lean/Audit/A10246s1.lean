import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s1

def isProbDist {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x : X, 0 ≤ p x ∧ p x ≤ 1) ∧ (∑ x : X, p x = 1)

noncomputable def stateProb {S A : Type} [Fintype S] [Fintype A]
    (mu : S → ℝ) (P : S → A → S → ℝ) (pi : S → A → ℝ) : ℕ → S → ℝ
  | 0 => mu
  | t + 1 => fun s' => ∑ s : S, stateProb mu P pi t s * (∑ a : A, pi s a * P s a s')

noncomputable def discountedStateDist {S A : Type} [Fintype S] [Fintype A]
    (mu : S → ℝ) (P : S → A → S → ℝ) (gamma : ℝ) (pi : S → A → ℝ) (s : S) : ℝ :=
  (1 - gamma) * (∑' t : ℕ, gamma ^ t * stateProb mu P pi t s)

noncomputable def condExpect {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (pi : S → A → ℝ) (g : S → A → S → ℝ) (s : S) : ℝ :=
  ∑ a : A, pi s a * (∑ s' : S, P s a s' * g s a s')

noncomputable def expectedReturn {S A : Type} [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ) (mu : S → ℝ) (gamma : ℝ)
    (pi : S → A → ℝ) : ℝ :=
  ∑' t : ℕ, gamma ^ t * (∑ s : S, stateProb mu P pi t s * condExpect P pi R s)

noncomputable def delta {S A : Type} (R : S → A → S → ℝ) (gamma : ℝ)
    (f : S → ℝ) (s : S) (a : A) (s' : S) : ℝ :=
  R s a s' + gamma * f s' - f s

noncomputable def epsilon {S A : Type} [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ) (gamma : ℝ)
    (f : S → ℝ) (pi' : S → A → ℝ) : ℝ :=
  iSup (fun s : S => abs (condExpect P pi' (delta R gamma f) s))

noncomputable def dTV {S A : Type} [Fintype A]
    (pi' pi : S → A → ℝ) (s : S) : ℝ :=
  (1 / 2 : ℝ) * (∑ a : A, abs (pi' s a - pi s a))

noncomputable def surrogateL {S A : Type} [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ) (mu : S → ℝ) (gamma : ℝ)
    (pi : S → A → ℝ) (f : S → ℝ) (pi' : S → A → ℝ) : ℝ :=
  ∑ s : S, discountedStateDist mu P gamma pi s *
    condExpect P pi (fun s0 a s' => (pi' s0 a / pi s0 a - 1) * delta R gamma f s0 a s') s

noncomputable def boundD {S A : Type} [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ) (mu : S → ℝ) (gamma : ℝ)
    (pi : S → A → ℝ) (f : S → ℝ) (pi' : S → A → ℝ) (isPlus : Bool) : ℝ :=
  let base := surrogateL R P mu gamma pi f pi' / (1 - gamma)
  let err := (2 * gamma * epsilon R P gamma f pi' / (1 - gamma) ^ 2) *
    (∑ s : S, discountedStateDist mu P gamma pi s * dTV pi' pi s)
  if isPlus then base + err else base - err

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ) (mu : S → ℝ) (gamma : ℝ),
    (∀ s : S, ∀ a : A, isProbDist (P s a)) →
    isProbDist mu →
    (0 ≤ gamma ∧ gamma < 1) →
    ∀ (f : S → ℝ) (pi' pi : S → A → ℝ),
      (∀ s : S, isProbDist (pi' s)) →
      (∀ s : S, isProbDist (pi s)) →
      (boundD R P mu gamma pi f pi' true ≥
        expectedReturn R P mu gamma pi' - expectedReturn R P mu gamma pi ∧
       expectedReturn R P mu gamma pi' - expectedReturn R P mu gamma pi ≥
        boundD R P mu gamma pi f pi' false) ∧
      (pi' = pi →
        boundD R P mu gamma pi f pi' true = 0 ∧
        expectedReturn R P mu gamma pi' - expectedReturn R P mu gamma pi = 0 ∧
        boundD R P mu gamma pi f pi' false = 0)

end Audit.A10246s1
