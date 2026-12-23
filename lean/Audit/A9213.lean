import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9213

def zeroSumMultisets (G : Type*) [AddCommGroup G] [Fintype G] (m : ℕ) : Set (Multiset G) :=
  {S | S.card = m ∧ S.sum = 0}

def zeroSumSubsets (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) : Set (Finset G) :=
  {S | S.card = k ∧ ∑ x ∈ S, x = 0}

def rationalDyckWords (n m : ℕ) : Set (List Bool) :=
  {w | w.length = n + m ∧ w.count true = n ∧
    ∀ p, p < w.length →
      m * (w.take p).count true ≤ n * (p - (w.take p).count true)}

def claim_1 : Prop :=
  ∀ (k m n : ℕ), (hk : 0 < k) → (hm : 0 < m) → (hn : 0 < n) →
  ∀ (G H : Type*) [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H],
    (Nat.Coprime (Fintype.card G) (Fintype.card H) →
      (∃ f : zeroSumMultisets G (Fintype.card H) → zeroSumMultisets H (Fintype.card G), Function.Bijective f) ∧
      (∃ f : zeroSumMultisets H (Fintype.card G) → rationalDyckWords (Fintype.card G) (Fintype.card H), Function.Bijective f) ∧
      (∃ f : zeroSumMultisets G (Fintype.card H) → rationalDyckWords (Fintype.card G) (Fintype.card H), Function.Bijective f) ∧
      Set.ncard (zeroSumMultisets G (Fintype.card H)) = Set.ncard (zeroSumMultisets H (Fintype.card G)) ∧
      Set.ncard (zeroSumMultisets H (Fintype.card G)) = Nat.choose (Fintype.card G + Fintype.card H) (Fintype.card G) / (Fintype.card G + Fintype.card H)) ∧
    (∀ r : ℕ, letI : NeZero n := ⟨Nat.ne_of_gt hn⟩;
      letI : NeZero m := ⟨Nat.ne_of_gt hm⟩;
      letI : Fintype (Fin r → ZMod n) := Fintype.ofFinite _;
      letI : Fintype (Fin r → ZMod m) := Fintype.ofFinite _;
      Nat.gcd n (m ^ r) = Nat.gcd (n ^ r) m →
      Set.ncard (zeroSumMultisets (Fin r → ZMod n) (Fintype.card (Fin r → ZMod m))) =
      Set.ncard (zeroSumMultisets (Fin r → ZMod m) (Fintype.card (Fin r → ZMod n)))) ∧
    (k < Fintype.card G → Nat.Coprime k (Fintype.card G) →
      (∃ f : zeroSumSubsets G k → rationalDyckWords k (Fintype.card G - k), Function.Bijective f) ∧
      (∃ f : zeroSumSubsets G (Fintype.card G - k) → rationalDyckWords k (Fintype.card G - k), Function.Bijective f) ∧
      (∃ f : zeroSumSubsets G k → zeroSumSubsets G (Fintype.card G - k), Function.Bijective f) ∧
      Set.ncard (zeroSumSubsets G k) = Set.ncard (zeroSumSubsets G (Fintype.card G - k)) ∧
      Set.ncard (zeroSumSubsets G (Fintype.card G - k)) = Nat.choose (Fintype.card G) k / Fintype.card G)

end Audit.A9213
