import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s22

noncomputable def SingerRho (q n : ℕ) (x : ZMod (q ^ n - 1)) : ZMod (q ^ n - 1) :=
  ↑(sInf {m : ℕ | ∃ i : ℕ, i < n ∧ m = (x.val * q ^ i) % (q ^ n - 1)})

def InvN (q n : ℕ) (X : Set (ZMod (q ^ n - 1))) : Set (ZMod (q ^ n - 1)) :=
  {y | ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ y = SingerRho q n (a - b)}

def InvS (q n : ℕ) (X : Set (ZMod (q ^ n - 1))) : Set (ZMod (q ^ n - 1)) :=
  {y | ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ y = a - b}

def claim_1 : Prop :=
  ∀ (q n k : ℕ), q.Prime → 0 < n →
    ∀ X Y : Set (ZMod (q ^ n - 1)),
      X.ncard = q ^ k - 1 →
      Y.ncard = q ^ k - 1 →
      (∃ a : ZMod (q ^ n - 1), Y = (fun x => x + a) '' X) →
      InvN q n X = InvN q n Y ∧ InvS q n X = InvS q n Y

end Audit.A2706s22
