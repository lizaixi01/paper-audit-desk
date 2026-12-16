import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s13

abbrev PairEdge (n : ℕ) := Fin n × Fin n

def pairs (n : ℕ) : Finset (PairEdge n) :=
  Finset.univ.filter (fun e : PairEdge n => e.1 < e.2)

def edgeOf {n : ℕ} (i j : Fin n) : PairEdge n := (min i j, max i j)

/-- Explicit finite law of G(n,p), with one Bernoulli trial per unordered pair. -/
noncomputable def eventProb (n : ℕ) (p : ℝ) (event : Finset (PairEdge n) → Prop) : ℝ := by
  classical
  exact ∑ G ∈ (pairs n).powerset,
    if event G then p ^ G.card * (1 - p) ^ ((pairs n).card - G.card) else 0

/-- Length k counts edges. A colouring is extended arbitrarily to absent pairs. -/
def mono {n : ℕ} (G : Finset (PairEdge n)) (col : PairEdge n → Bool) (k : ℕ) : Prop :=
  ∃ (f : Fin (k+1) → Fin n) (b : Bool), Function.Injective f ∧
    ∀ i : Fin k, edgeOf (f i.castSucc) (f i.succ) ∈ G ∧
      col (edgeOf (f i.castSucc) (f i.succ)) = b

def forcesAtLeast {n : ℕ} (G : Finset (PairEdge n)) (t : ℝ) : Prop :=
  ∀ col : PairEdge n → Bool, ∃ k : ℕ, t ≤ (k : ℝ) ∧ mono G col k

/-- Section 3 and footnote 2. The minimax length is at least the lower
endpoint for every colouring, and at most the upper endpoint for some
colouring. Integral lengths round the two endpoints inward. -/
def claim_1 : Prop :=
  ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
    (∀ A : ℝ, ∃ N : ℕ, ∀ n ≥ N, A ≤ ((n : ℝ) - 1) * p n) →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
      1 - δ < eventProb n (p n) (fun G =>
        forcesAtLeast G ((1 - ε) * (2 / 3) * (n : ℝ)) ∧
        ∃ col : PairEdge n → Bool, ∀ k : ℕ, mono G col k →
          (k : ℝ) ≤ (1 + ε) * (2 / 3) * (n : ℝ))

end Audit.A4784s13
