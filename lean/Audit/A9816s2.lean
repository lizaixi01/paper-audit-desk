import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9816s2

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

noncomputable def variance {n : ℕ} (X : Samples n → ℚ) : ℚ :=
  mean (n := n) (fun s => (X s - mean X)^2)

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → randomGraph n ∧
    ∀ i j : Fin n, i < j →
      let X := fun s : Samples n => entry s i j
      mean X = 1/2 ∧
      variance (n := n) (fun s => X s ^ 2) = 1/4 ∧
      ∀ k : ℕ, 1 ≤ k → mean (n := n) (fun s => X s ^ (2*k)) = 1/(4^k)

end Audit.A9816s2
