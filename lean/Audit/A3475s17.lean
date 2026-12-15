import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s17

def isPCN {L : Type} [Field L] (F : L → L) (c : L) : Prop :=
  ∀ a : L, Function.Injective fun x => F (x + a) - c * F x

def isAPCN {L : Type} [Field L] (F : L → L) (c : L) : Prop :=
  ∀ (a b : L), Set.ncard {x : L | F (x + a) - c * F x = b} ≤ 2

def setJ {K L : Type} [Field K] [Field L] [Fintype K] : Set L :=
  Set.range fun x : L => x ^ (Fintype.card K) - x

def permutesJ {K L : Type} [Field K] [Field L] [Fintype K] [Algebra K L]
    (φ : L →ₗ[K] L) : Prop :=
  Set.MapsTo (fun y => φ y) (setJ (K := K) (L := L)) (setJ (K := K) (L := L)) ∧
  Set.InjOn (fun y => φ y) (setJ (K := K) (L := L)) ∧
  Set.SurjOn (fun y => φ y) (setJ (K := K) (L := L)) (setJ (K := K) (L := L))

def kerInterTrivial {K L : Type} [Field K] [Field L] [Algebra K L]
    (φ : L →ₗ[K] L) : Prop :=
  ∀ x : L, (∃ k : K, algebraMap K L k = x) → φ x = 0 → x = 0

def twoToOneOver {K L : Type} [Field K] [Field L] [Algebra K L]
    (φ : L →ₗ[K] L) : Prop :=
  ∀ b : L, Set.ncard {x : K | φ (algebraMap K L x) = b} = 0 ∨
    Set.ncard {x : K | φ (algebraMap K L x) = b} = 2

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
  ∀ (m n t : ℕ), 0 < m → 0 < n →
  ∀ (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L],
  Fintype.card K = p ^ m → Fintype.card L = (p ^ m) ^ n →
  ∀ (u c : K), u ≠ 0 → c ≠ 1 →
  ∀ (φ : L →ₗ[K] L) (g : Polynomial L) (d : Fin t → ℕ),
  (∀ i : Fin t, 1 ≤ d i ∧ d i ≤ Fintype.card K - 1 ∧ d i ∣ Fintype.card K - 1) →
  let F : L → L := fun x => algebraMap K L u * φ x +
    ∑ i : Fin t, (Polynomial.eval (x ^ (Fintype.card K) - x) g) ^
      ((Fintype.card L - 1) / d i);
  (isPCN F (algebraMap K L c) ↔
    kerInterTrivial φ ∧ permutesJ φ) ∧
  ((∃ mm : ℕ, Fintype.card K = 2 ^ mm) → twoToOneOver φ → permutesJ φ →
    isAPCN F (algebraMap K L c))

end Audit.A3475s17
