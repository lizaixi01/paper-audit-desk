import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s9

noncomputable def spectrumCount {K : Type*} [Field K] [Fintype K]
    (c : K) (d i : ℕ) : ℕ :=
  letI := Classical.decEq K
  (Finset.univ.filter fun b : K =>
    (Finset.univ.filter fun x : K =>
      (x + 1) ^ d - c * x ^ d = b).card = i).card

def claim_1 : Prop :=
  ∀ (p n : ℕ) (hp : p.Prime) (hn : 0 < n) (hodd : Odd n)
    (hpmod : p % 8 = 5)
    (a b : ℤ) (hab : a ^ 2 + b ^ 2 = (p : ℤ))
    (hbeven : Even b) (habmod : (a + b) % 4 = 1)
    (K : Type*) [Field K] [Fintype K] (hcard : Fintype.card K = p ^ n)
    (c : K) (hc : c ^ 2 = -1),
    let d : ℕ := (p ^ n + 1) / 2
    let A : K := (a : K) + (b : K) * c
    let B : K := (a : K) - (b : K) * c
    (spectrumCount c d 0 : K) =
        ((7 * (p ^ n : K) - A ^ n - B ^ n - 5) / 16) ∧
    (spectrumCount c d 1 : K) =
        (((p ^ n : K) + A ^ n + B ^ n + 5) / 4) ∧
    (spectrumCount c d 2 : K) =
        (((p ^ n : K) - A ^ n - B ^ n - 7) / 4) ∧
    (spectrumCount c d 3 : K) = 1 ∧
    (spectrumCount c d 4 : K) =
        (((p ^ n : K) + A ^ n + B ^ n - 3) / 16)

end Audit.A3774s9
