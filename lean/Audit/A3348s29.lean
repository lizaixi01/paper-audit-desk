import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s29

open scoped Classical

def R1 (q p i : ℕ) : ℤ := -(-1 : ℤ) ^ (i / p) * ((q / p - 1).choose (i / p) : ℤ)

def inFp (p : ℕ) (b : ZMod p) : Prop := True

noncomputable def Sval (q p : ℕ) (k : ℕ) (b : ZMod p) : ℤ :=
  ∑ i ∈ Finset.range (k + 1),
    (if (i : ZMod p) = b then R1 q p i else 0)

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (r : ℕ) (hr : 0 < r) (k : ℕ) (b : ZMod p),
    Sval (p ^ r) p k b ≤ (((p ^ r) / p - 2).choose (k / p) : ℤ)

end Audit.A3348s29
