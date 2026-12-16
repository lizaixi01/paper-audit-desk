import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s3

def PrimeCountUpTo (s t : Nat) : Nat :=
  ((Finset.range (t + 1)).filter (fun r => 1 < r ∧ Nat.minFac r = r ∧ r % s = 1 % s)).card

def IsNthSmallestPrimeCongruent (s : Nat) (n : Nat) (seq : Fin n → Nat) : Prop :=
  (∀ i : Fin n, Nat.Prime (seq i) ∧ (seq i) % s = 1 % s) ∧
  (∀ i : Fin n, PrimeCountUpTo s (seq i) = i.val + 1)

def ReedSolomonCode (K : Type) [Field K] (n k : Nat) (points : Fin n → K) : Submodule K (Fin n → K) :=
  Submodule.span K {v : Fin n → K | ∃ f : Polynomial K, (f = 0 ∨ f.natDegree < k) ∧ v = fun i => Polynomial.eval (points i) f}

def HasLinearRepairScheme
    (p n d m : Nat) [Fact (Nat.Prime p)]
    (K : Type) [Field K] [Algebra (ZMod p) K]
    (C : Submodule K (Fin n → K))
    (failed : Fin n) (helpers : Fin d → Fin n) : Prop :=
  ∃ proj : Fin d → (K →ₗ[ZMod p] (Fin m → ZMod p)),
    ∃ rec : ((Fin d → Fin m → ZMod p) →ₗ[ZMod p] K),
      ∀ c : Fin n → K, c ∈ C →
        rec (fun i => proj i (c (helpers i))) = c failed

def claim_1 : Prop :=
  ∀ (p n k d s : Nat) [Fact (Nat.Prime p)],
    0 < n → 0 < k → 0 < d → k < d → d < n → s = d + 1 - k →
    ∀ seq : Fin n → Nat, IsNthSmallestPrimeCongruent s n seq →
      ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K]
        [Algebra (ZMod p) F] [Algebra F K] [Algebra (ZMod p) K]
        [IsScalarTower (ZMod p) F K],
        Module.finrank (ZMod p) F = ∏ i : Fin n, seq i →
        Module.finrank F K = s →
        Module.finrank (ZMod p) K = s * (∏ i : Fin n, seq i) →
        ∀ points : Fin n → K,
          (∀ i : Fin n, ∃ a : F, algebraMap F K a = points i ∧
            (minpoly (ZMod p) a).natDegree = seq i) →
          (∀ i j : Fin n, i ≠ j → points i ≠ points j) →
          let C : Submodule K (Fin n → K) := ReedSolomonCode K n k points
          ∀ failed : Fin n, ∀ helpers : Fin d → Fin n,
            Function.Injective helpers →
            (∀ i : Fin d, helpers i ≠ failed) →
            HasLinearRepairScheme p n d (∏ i : Fin n, seq i) K C failed helpers ∧
            ((d * (∏ i : Fin n, seq i) : Nat) : ℚ) =
              (d : ℚ) * ((s * (∏ i : Fin n, seq i) : Nat) : ℚ) / ((d + 1 - k : Nat) : ℚ)

end Audit.A3416s3
