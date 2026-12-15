import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s6

def binomial (n k : ℤ) : ℚ :=
  if k < 0 then 0
  else (∏ t ∈ Finset.range k.toNat, (n - (t : ℤ))) / (k.toNat.factorial : ℚ)

def F (k : ℤ) (i j : ℕ) : ℚ :=
  if 0 < k then
    binomial (k - 1) ((j : ℤ) - (i : ℤ) - 1)
  else if i < j then
    (-1 : ℚ) ^ ((j : ℤ) - (i : ℤ)).toNat *
      binomial (-k - 1 + ((j : ℤ) - (i : ℤ))) (-k - 1)
  else
    (-1 : ℚ) ^ ((i : ℤ) - (j : ℤ) - k).toNat *
      binomial ((i : ℤ) - (j : ℤ) - 1) (-k)

abbrev Idx (r : ℕ) :=
  {p : Fin r × Fin r // p.2.val ≤ p.1.val}

def A (r : ℕ) : Matrix (Idx r) (Idx r) ℚ :=
  fun x y =>
    F ((x.1.1.1 : ℤ) - (y.1.1.1 : ℤ)) x.1.2.val y.1.2.val

def claim_1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → (A r).rank = r

end Audit.A2883s6
