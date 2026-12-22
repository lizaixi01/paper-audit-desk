import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9224s10

open Filter
open scoped BigOperators



abbrev Letter (d : ℕ) := Fin (d / 2) × Bool
abbrev Letters (d k : ℕ) := Fin k → Letter d
abbrev Sample (d n : ℕ) := Fin (d / 2) → Equiv.Perm (Fin n)

noncomputable def reduced {d k : ℕ} (w : Letters d k) : Prop :=
  ∀ i j : Fin k, j.val = i.val + 1 → w j ≠ ((w i).1, !(w i).2)

noncomputable def words (d k : ℕ) : Finset (Letters d k) := by
  classical
  exact Finset.univ.filter (fun w : Letters d k => reduced (d := d) w)

noncomputable def endpoint {d k n : ℕ} (s : Sample d n) (w : Letters d k) (v : Fin n) : Fin n :=
  (List.ofFn w).foldl (fun x a => if a.2 then (s a.1).symm x else s a.1 x) v

noncomputable def returns {d k : ℕ} (w : Letters d k) (n : ℕ) : ℝ :=
  (∑ s : Sample d n, ∑ v : Fin n,
    if endpoint (d := d) s w v = v then (1 : ℝ) else 0) /
      ((Fintype.card (Sample d n) : ℝ) * n)

noncomputable def expectedTrace (d k n : ℕ) : ℝ :=
  (n : ℝ) * ∑ w ∈ words d k, returns (d := d) w n

-- For each fixed word, the series in 1/n is required only for large n.
noncomputable def expansion (d : ℕ) (p : ∀ k : ℕ, Letters d k → ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (w : Letters d k), ∀ᶠ n : ℕ in atTop,
    HasSum (fun i : ℕ => p k w i / (n : ℝ) ^ i) (returns (d := d) w n)

noncomputable def g (d : ℕ) (p : ∀ k : ℕ, Letters d k → ℕ → ℝ) (i k : ℕ) : ℝ :=
  ∑ w ∈ words d k, p k w (i + 1)




def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d → Even d →
    ∃ p : ∀ k : ℕ, Letters d k → ℕ → ℝ, expansion d p ∧
    ∀ r : ℕ, 1 ≤ r → ∃ c : ℝ, 0 < c ∧
      ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        |expectedTrace d k n - ∑ i ∈ Finset.range r, g d p i k / (n : ℝ) ^ i| ≤
          c * ((d : ℝ) - 1) ^ (k - 1) * (k : ℝ) ^ (4 * r + 2) / (n : ℝ) ^ r

end Audit.A9224s10
