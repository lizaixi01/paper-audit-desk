import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s7

noncomputable def canonicalChar (p : ℕ) [Fact p.Prime] (s m : ℕ) (x : GaloisField p (s * m)) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((ZMod.val (Algebra.trace (ZMod p) (GaloisField p (s * m)) x) : ℕ) : ℂ) / (p : ℂ))

noncomputable def cycloClass (p : ℕ) [Fact p.Prime] (s m : ℕ) (α : GaloisField p (s * m)) (N n i : ℕ) :
    Finset (GaloisField p (s * m)) :=
  @Finset.image _ _ (Classical.decEq _) (fun t : ℕ => α ^ i * (α ^ N) ^ t) (Finset.range n)

noncomputable def gaussianPeriod (p : ℕ) [Fact p.Prime] (s m : ℕ) (α : GaloisField p (s * m)) (N n i : ℕ) : ℂ :=
  ∑ x ∈ cycloClass p s m α N n i, canonicalChar p s m x

def thetaFn (n N k : ℕ) : ℂ :=
  if (Even n ∧ k = 0) ∨ (Odd n ∧ k = N / 2) then 1 else 0

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s m n N : ℕ) (αu : (GaloisField p (s * m))ˣ),
    0 < s →
    0 < m →
    1 < n →
    1 < N →
    p ^ (s * m) - 1 = n * N →
    (∀ u : (GaloisField p (s * m))ˣ, ∃ k : ℕ, αu ^ k = u) →
    (∑ i ∈ Finset.range N, gaussianPeriod p s m αu.val N n i = -1) ∧
    (∀ k ∈ Finset.range N,
      ∑ i ∈ Finset.range N,
        gaussianPeriod p s m αu.val N n i * gaussianPeriod p s m αu.val N n (i + k)
        =
      (p ^ (s * m) : ℂ) * thetaFn n N k - (n : ℂ)) ∧
    (∀ k ∈ Finset.range N,
      thetaFn n N k = 1 ↔ (-1 : GaloisField p (s * m)) ∈ cycloClass p s m αu.val N n k)

end Audit.A3443s7
