import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7651s2

open Finset Filter Topology
open scoped Classical
variable {S A : Type} [Fintype S] [Fintype A]

abbrev Table (S A : Type) := S → A → ℝ
def dist {X : Type} [Fintype X] (p : X → ℝ) :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def policy (p : Table S A) := ∀ s, dist (p s)
structure World (S A : Type) [Fintype S] [Fintype A] where
  r : Table S A
  T : S → A → S → ℝ
  stochastic : ∀ s a, dist (T s a)

structure Sample (S A : Type) [Fintype S] [Fintype A] where
  emp : World S A
  count : S → A → ℕ
  beh : Table S A
  prob : policy beh
  observed : ∃ s a, 0 < count s a
  frequencies : ∀ s a, beh s a * (∑ b, (count s b : ℝ)) = count s a
  support : ∀ s, 0 < ∑ a, count s a → ∀ a, 0 < beh s a

def visits (D : Sample S A) (s : S) := ∑ a, D.count s a
noncomputable def invRoot (fallback : ℝ) (n : ℕ) : ℝ :=
  if n=0 then fallback else (Real.sqrt n)⁻¹

noncomputable def avg (p q : Table S A) (s : S) := ∑ a, p s a * q s a
noncomputable def penalty (D : Sample S A) (p : Table S A) :=
  avg p (fun s a => p s a / D.beh s a - 1)

noncomputable def walkQ (M : World S A) (p q : Table S A) (s : S) (a : A) :=
  ∑ t, M.T s a t * avg p q t
noncomputable def backup (M : World S A) (p q : Table S A) (γ : ℝ) (s : S) (a : A) :=
  M.r s a + γ * walkQ M p q s a
def sameBackup (M : World S A) (D : Sample S A) (p : Table S A) (γ : ℝ) :=
  ∀ q, backup D.emp p q γ = backup M p q γ

-- The tabular minimizer equations are imposed at sampled states.
-- The offset is zero in (1) and one in (2).
def learned (D : Sample S A) (p μ : Table S A) (γ α off : ℝ)
    (steps : ℕ → Table S A) (q : Table S A) :=
  (∀ i s a, 0 < visits D s →
    steps (i+1) s a = backup D.emp p (steps i) γ s a -
      α * (μ s a / D.beh s a - off)) ∧ Tendsto steps atTop (𝓝 q)
def accurate (M : World S A) (D : Sample S A) (p : Table S A)
    (γ C : ℝ) (steps : ℕ → Table S A) :=
  ∀ i s a, 0 < D.count s a →
    |backup D.emp p (steps i) γ s a - backup M p (steps i) γ s a| ≤
      C / Real.sqrt (D.count s a)

-- Ω indexes the possible samples. The inequalities are simultaneous
-- over all the states (and actions) in the displayed conclusions.
def high {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (δ : ℝ) (E : Ω → Prop) :=
  1 - δ ≤ ∑ i, if E i then w i else 0

-- Solve the discounted linear system instead of naming a matrix inverse.
def resolQ (M : World S A) (p : Table S A) (γ : ℝ) (b u : Table S A) :=
  ∀ s a, u s a = b s a + γ * walkQ M p u s a

def claim_1 : Prop :=
  ∀ (S A Ω : Type) [Fintype S] [Fintype A] [Fintype Ω]
    (M : World S A) (D : Ω → Sample S A) (w : Ω → ℝ)
    (p μ Q : Table S A) (γ δ R C large : ℝ),
    dist w → policy p → policy μ → (∀ i s a, 0 < μ s a → 0 < (D i).beh s a) →
    0 < γ → γ < 1 → 0 < δ → δ < 1 → 0 ≤ R → 0 ≤ C → 2*R/(1-γ) ≤ large →
    (∀ s a, |M.r s a| ≤ R) → backup M p Q γ = Q →
    ∃ cutoff : ℝ, ∀ α : ℝ, 0 < α →
    ∀ (steps : Ω → ℕ → Table S A) (q : Ω → Table S A),
      (∀ i, learned (D i) p μ γ α 0 (steps i) (q i)) →
      (high w δ (fun i => accurate M (D i) p γ C (steps i)) →
        high w δ (fun i => ∀ s, 0 < visits (D i) s → ∀ a,
          (∀ P E, resolQ M p γ (fun t b => μ t b / (D i).beh t b) P →
            resolQ M p γ (fun t b => C*R/(1-γ) * invRoot large ((D i).count t b)) E →
            q i s a ≤ Q s a - α * P s a + E s a) ∧
          (cutoff < α → q i s a ≤ Q s a))) ∧
      (∀ i, sameBackup M (D i) p γ → ∀ s, 0 < visits (D i) s →
         ∀ a, q i s a ≤ Q s a)

end Audit.A7651s2
