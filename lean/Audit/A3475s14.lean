import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s14

structure TraceStructure (n : Nat) (K L : Type*) [Field K] [Field L] [Algebra K L] where
  tr : L → K
  map_add' : ∀ x y : L, tr (x + y) = tr x + tr y
  map_mul_algebraMap' : ∀ (r : K) (x : L), tr (algebraMap K L r * x) = r * tr x
  tr_algebraMap : ∀ x : K, tr (algebraMap K L x) = n • x

def cDelta {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype L] [DecidableEq L]
    (F : L → L) (c : K) : Nat :=
  Finset.univ.sup fun a : L =>
    Finset.univ.sup fun b : L =>
      (Finset.univ.filter fun x : L =>
        F (x + a) - algebraMap K L c * F x = b).card

def PcN {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype L] [DecidableEq L]
    (F : L → L) (c : K) : Prop :=
  cDelta F c = 1

def polyF {K L : Type*} [Field K] [Field L] [Algebra K L] (n q : Nat)
    (T : TraceStructure n K L) (g : Polynomial L) (u : K) : L → L :=
  fun x => algebraMap K L u * (x ^ q - x) + g.eval (algebraMap K L (T.tr x))

def claim_1 : Prop :=
  ∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] (p q m n : Nat)
    (hp : Nat.Prime p) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hq : q = p ^ m)
    (T : TraceStructure n K L)
    (cardK : Fintype.card K = q)
    (cardL : Fintype.card L = q ^ n)
    (g : Polynomial L) (u : K) (hu : u ≠ 0)
    (hg1 : ∀ x : K, ∃ y : K, g.eval (algebraMap K L x) = algebraMap K L y)
    (hg2 : Function.Injective fun x : K => g.eval (algebraMap K L x))
    (hg3 : ∀ y : K, ∃ x : K, g.eval (algebraMap K L x) = algebraMap K L y),
    (∀ c : K, c ≠ 1 → PcN (polyF n q T g u) c) ↔ ¬ p ∣ n

end Audit.A3475s14
