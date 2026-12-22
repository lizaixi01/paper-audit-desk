import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9224s11

open Filter



abbrev Letter (d : ℕ) := Fin (d / 2) × Bool
abbrev Word (d k : ℕ) := Fin k → Letter d

noncomputable def irreducible {d k : ℕ} (w : Word d k) : Prop :=
  ∀ a b : Fin k, a.val + 1 = b.val → w b ≠ ((w a).1, !(w a).2)

abbrev Sample (d n : ℕ) := Fin (d / 2) → Equiv.Perm (Fin n)

noncomputable def walk {d k n : ℕ} (w : Word d k) (s : Sample d n) (v : Fin n) : Fin n :=
  (List.finRange k).foldl (fun x j =>
    if (w j).2 then (s (w j).1).symm x else s (w j).1 x) v

-- Average the return indicator over all permutation tuples and starting vertices.
noncomputable def prob {d k : ℕ} (w : Word d k) (n : ℕ) : ℝ := by
  classical
  exact (∑ s : Sample d n, ∑ v : Fin n, if walk (d:=d) w s v = v then (1 : ℝ) else 0) /
    ((Fintype.card (Sample d n) : ℝ) * n)

abbrev Coeffs (d : ℕ) := (k : ℕ) → Word d k → ℕ → ℝ

-- Extract each coefficient of the expansion at 1/n = 0 by its defining limit.
noncomputable def expansion {d : ℕ} (P : Coeffs d) : Prop :=
  ∀ (k : ℕ) (w : Word d k) (m : ℕ),
    Tendsto (fun n : ℕ => (n : ℝ) ^ m *
      (prob (d:=d) w n - ∑ j ∈ Finset.range m, P k w j / (n : ℝ) ^ j))
      atTop (nhds (P k w m))

noncomputable def g {d : ℕ} (P : Coeffs d) (i k : ℕ) : ℝ := by
  classical
  exact ∑ w : Word d k, if irreducible (d:=d) w then P k w (i + 1) else 0

noncomputable def principal (d : ℕ) (p : Polynomial ℝ) (k : ℕ) : ℝ :=
  ((d : ℝ) - 1) ^ k * p.eval (k : ℝ)

noncomputable def ramanujan (d : ℕ) (f : ℕ → ℝ) (p : Polynomial ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    |f k - principal d p k| ≤
      c * (k : ℝ) ^ c * ((d : ℝ) - 1) ^ ((k : ℝ) / 2)



def claim_1 : Prop :=
  ∀ d r : ℕ, 3 ≤ d → Even d → r ≤ d →
    ∀ P : Coeffs d, expansion (d:=d) P →
    ∀ p : ℕ → Polynomial ℝ, (∀ i ≤ r, ramanujan d (g (d:=d) P i) (p i)) →
      (∀ i : ℕ, 1 ≤ i → i ≤ r → ∀ k : ℕ, 1 ≤ k → principal d (p i) k = 0) ∧
      (∀ k : ℕ, 1 ≤ k → principal d (p 0) k = (d : ℝ) * ((d : ℝ) - 1) ^ (k - 1))

end Audit.A9224s11
