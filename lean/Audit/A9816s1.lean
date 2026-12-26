import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9816s1

abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Samples (n : ℕ) := Upper n → Bool

def entry {n : ℕ} (s : Samples n) (i j : Fin n) : ℚ :=
  if h : i < j then (if s ⟨(i,j),h⟩ then 1 else 0)
  else if g : j < i then (if s ⟨(j,i),g⟩ then 1 else 0)
  else 0

noncomputable def mean {n : ℕ} (X : Samples n → ℚ) : ℚ :=
  (∑ s : Samples n, X s) / Fintype.card (Samples n)

def randomGraph (n : ℕ) : Prop :=
  (∀ s : Samples n, ∀ i j : Fin n, entry s i i = 0 ∧ entry s i j = entry s j i) ∧
  ∀ (T : Finset (Upper n)) (b : Samples n),
    mean (n := n) (fun s => if ∀ e ∈ T, entry s e.val.1 e.val.2 = (if b e then 1 else 0)
      then 1 else 0) = (1/2 : ℚ)^T.card

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → randomGraph n

end Audit.A9816s1
