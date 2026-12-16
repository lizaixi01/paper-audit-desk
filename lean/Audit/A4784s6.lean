import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s6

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

/-- Section 3. No minimum divergence rate for ω. The probability parameter
is valid on the tail. The integer path length rounds a lower bound up. -/
def claim_1 : Prop :=
  ∀ ω : ℕ → ℝ, (∀ A : ℝ, ∃ N : ℕ, ∀ n ≥ N, A ≤ ω n ∧ ω n ≤ (n : ℝ)) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
      1 - δ < eventProb n (ω n / (n : ℝ))
        (fun G => forcesAtLeast G ((1 - ε) / 3 * (n : ℝ)))

end Audit.A4784s6
