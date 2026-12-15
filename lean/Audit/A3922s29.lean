import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s29

open Finset in
noncomputable def genBinom (x : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (x - (i : ℝ))) / (Nat.factorial k : ℝ)

noncomputable def R1 (p q : ℕ) (k : ℕ) : ℝ :=
  -(-1 : ℝ) ^ (k / p) * genBinom ((q : ℝ) / (p : ℝ) - 1) (k / p)

open Classical in
noncomputable def Sval (p q : ℕ) (K : Type) [Field K] (k : ℕ) (b : K) : ℝ :=
  if h : ∃ t : ℕ, t < p ∧ (t : K) = b then
    ∑ i ∈ Finset.range (k + 1), (if i % p = Classical.choose h then R1 p q i else 0)
  else 0

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [Fact (Nat.Prime p)] [CharP K p],
    ∀ (k : ℕ) (b : K),
      Sval p (Fintype.card K) K k b ≤
        genBinom ((Fintype.card K : ℝ) / (p : ℝ) - 2) (k / p)

end Audit.A3922s29
