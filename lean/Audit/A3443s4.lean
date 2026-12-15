import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s4

open scoped BigOperators

noncomputable def gaussianSum {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (χ : K → ℂ) (ψ : Kˣ → ℂ) : ℂ :=
  ∑ c : Kˣ, ψ c * χ (c : K)

def claim_1 : Prop :=
  ∀ (p l : ℕ) (hp : p.Prime)
    (hl : l.Prime) (hl3 : l ≠ 3) (hl4 : l % 4 = 3)
    (la : ℕ) (hla : 0 < la)
    (N₁ : ℕ) (hN : N₁ = l ^ la)
    (hcop : Nat.Coprime p N₁)
    (f : ℕ) (hf : f = orderOf (ZMod.unitOfCoprime p hcop))
    (s : ℕ) (hs : 0 < s)
    (hindex : f = Nat.totient N₁ / 2)
    (KF : Type*) [Field KF] [Algebra ℚ KF] [NumberField KF]
    (x : KF) (hx : x ^ 2 = -((l : ℤ) : KF))
    (hxg : Algebra.adjoin ℚ ({x} : Set KF) = ⊤)
    (h : ℕ) (hh : h = NumberField.classNumber KF)
    (a b : ℤ)
    (hab : a ^ 2 + (l : ℤ) * b ^ 2 = 4 * (p : ℤ) ^ h)
    (hac : (a + 2 * (p : ℤ) ^ ((l - 1 + 2 * h) / 4)) % (l : ℤ) = 0)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod p) K]
    (hK : Nat.card K = p ^ (f * s))
    (g : Kˣ) (hg : IsPrimitiveRoot g (Nat.card K - 1))
    (ψ : Kˣ → ℂ)
    (hψmul : ∀ y z : Kˣ, ψ (y * z) = ψ y * ψ z)
    (hψg : ∀ k : ℕ, ψ (g ^ k) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N₁ : ℂ)))
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ la),
    let χ : K → ℂ := fun y =>
      Complex.exp (2 * Real.pi * Complex.I *
        (((Algebra.trace (ZMod p) K y).val : ℕ) : ℂ) / (p : ℂ))
    gaussianSum χ (fun y => ψ y ^ (la - t)) =
      ((-1 : ℂ) ^ (s - 1)) *
        (p : ℂ) ^ (((s : ℂ) * ((f : ℂ) - (h : ℂ) * (l : ℂ) ^ (la - t))) / 2) *
        ((((a : ℂ) + (b : ℂ) * Complex.sqrt (-(l : ℂ))) / 2) ^ ((s * l ^ (la - t) : ℕ) : ℂ))

end Audit.A3443s4
