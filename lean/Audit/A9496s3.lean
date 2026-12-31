import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9496s3

def bitXor (u v : Bool) : Bool :=
  decide (u ≠ v)

def maj3 (u v w : Bool) : Bool :=
  (u && v) || (u && w) || (v && w)

def IsDistributed (c a b : Bool) : Prop :=
  c = bitXor a b

def BooleanFunctionFamily : Type :=
  (n m : Nat) → (Fin n → Bool) → (Fin m → Bool) → Bool

def correctnessProbability {n m : Nat}
    (f : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (k : Nat) (w : Fin k → ℝ)
    (a : Fin k → (Fin n → Bool) → Bool)
    (b : Fin k → (Fin m → Bool) → Bool)
    (x : Fin n → Bool) (y : Fin m → Bool) : ℝ :=
  ∑ i : Fin k, if bitXor (a i x) (b i y) = f x y then w i else 0

def IsProbabilityWeights {k : Nat} (w : Fin k → ℝ) : Prop :=
  (∀ i : Fin k, 0 ≤ w i) ∧ (∑ i : Fin k, w i = 1)

def DistributedComputeAtLeast {n m : Nat}
    (f : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (p : ℝ) : Prop :=
  ∃ (k : Nat) (w : Fin k → ℝ)
    (a : Fin k → (Fin n → Bool) → Bool)
    (b : Fin k → (Fin m → Bool) → Bool),
    IsProbabilityWeights w ∧
      ∀ (x : Fin n → Bool) (y : Fin m → Bool),
        p ≤ correctnessProbability f k w a b x y

def HasBoundedBias (f : BooleanFunctionFamily) : Prop :=
  ∃ p : ℝ, (1 : ℝ) / 2 < p ∧
    ∀ (n m : Nat), DistributedComputeAtLeast (f n m) p

def nonlocalMajorityTarget
    (x y : Fin 3 → Bool) : Bool :=
  maj3 (bitXor (x 0) (y 0))
       (bitXor (x 1) (y 1))
       (bitXor (x 2) (y 2))

def NonlocalMajorityComputableAtLeast (q : ℝ) : Prop :=
  DistributedComputeAtLeast (n := 3) (m := 3)
    nonlocalMajorityTarget q

def claim_1 : Prop :=
  ∀ q : ℝ, (5 : ℝ) / 6 < q → q ≤ 1 →
    NonlocalMajorityComputableAtLeast q →
      ∀ f : BooleanFunctionFamily, HasBoundedBias f

end Audit.A9496s3
