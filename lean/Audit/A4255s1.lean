import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4255s1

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

-- Normalized discounted state occupancy with common initial law ρ.
def Occupancy (γ : ℝ) (ρ : S → ℝ) (M : World S A) (p : Table S A) (d : S → ℝ) :=
  dist d ∧ ∀ x, d x = (1-γ)*ρ x + γ * ∑ s, d s * ∑ a, p s a * M.T s a x
noncomputable def expected (d f : S → ℝ) := ∑ s, d s * f s
noncomputable def performance (γ : ℝ) (M : World S A) (p : Table S A) (d : S → ℝ) :=
  expected d (avg p M.r) / (1-γ)
noncomputable def objective (γ α : ℝ) (D : Sample S A) (p : Table S A) (d : S → ℝ) :=
  performance γ D.emp p d - α/(1-γ) * expected d (penalty D p)

-- Work on the simultaneous concentration event from Assumption D.1.
def eventD (M : World S A) (D : Sample S A) (Cr CT : ℝ) :=
  ∀ s a, 0 < D.count s a →
    |D.emp.r s a - M.r s a| ≤ Cr / Real.sqrt (D.count s a) ∧
    (∑ x, |D.emp.T s a x - M.T s a x|) ≤ CT / Real.sqrt (D.count s a)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (M : World S A) (D : Sample S A) (γ α R Cr CT large : ℝ) (ρ : S → ℝ),
    0 < γ → γ < 1 → 0 < α → 0 ≤ R → 0 ≤ Cr → 0 ≤ CT →
    2*R/(1-γ) ≤ large → dist ρ → (∀ s a, |M.r s a| ≤ R) →
    eventD M D Cr CT →
    ∀ p, policy p → ∀ dh dp db, Occupancy γ ρ D.emp p dh →
      Occupancy γ ρ M p dp → Occupancy γ ρ M D.beh db →
      (∀ q, policy q → ∀ dq, Occupancy γ ρ D.emp q dq →
        objective γ α D q dq ≤ objective γ α D p dh) →
      performance γ M D.beh db -
        2*(Cr/(1-γ)+γ*R*CT/(1-γ)^2) *
          expected dh (fun s => Real.sqrt (Fintype.card A) * invRoot large (visits D s) *
            Real.sqrt (penalty D p s+1)) +
        α/(1-γ) * expected dh (penalty D p) ≤ performance γ M p dp

end Audit.A4255s1
