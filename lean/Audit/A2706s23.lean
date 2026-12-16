import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s23

def rho (q n a : ℕ) : ℕ :=
  (List.range n).foldl
    (fun acc i => Nat.min acc ((a * q ^ i) % (q ^ n - 1)))
    (a % (q ^ n - 1))

def subMod (q n xi xj : ℕ) : ℕ :=
  ((xi % (q ^ n - 1)) + (q ^ n - 1) - (xj % (q ^ n - 1))) % (q ^ n - 1)

def invN (q n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.biUnion fun xi =>
    s.biUnion fun xj =>
      if xi = xj then
        ∅
      else
        {rho q n (subMod q n xi xj)}

def frobImage (q n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.image fun x => (q * x) % (q ^ n - 1)

def claim_1 : Prop :=
  ∀ (q n k : ℕ), Nat.Prime q → 0 < n →
    (∀ x : ℕ, rho q n (q * x) = rho q n x) ∧
    ∀ s : Finset ℕ, s.card = q ^ k - 1 →
      invN q n (frobImage q n s) = invN q n s

end Audit.A2706s23
