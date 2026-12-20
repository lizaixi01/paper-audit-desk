import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8665

-- The number of zero-sum sequences (unordered, repetitions allowed) of
-- length m over a finite additive abelian group G.  A sequence is encoded
-- by its multiplicity vector l : G ->0 Nat with total length m, and its
-- sum is the sum over g of l g copies of g.
def zeroSumSeqCount (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) : ℕ :=
  (((Finset.univ : Finset G).finsuppAntidiag m).filter
    (fun l => ∑ g, l g • g = 0)).card

-- The number of zero-sum subsets of G of cardinality k.
def zeroSumSubsetCount (G : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (k : ℕ) : ℕ :=
  ((Finset.powersetCard k (Finset.univ : Finset G)).filter
    (fun S => ∑ g ∈ S, g = 0)).card

-- The rational Catalan number Cat_{n,m} = 1 / (n + m) * choose (n + m) n,
-- as a rational number.
def rationalCatalan (n m : ℕ) : ℚ :=
  (Nat.choose (n + m) n : ℚ) / (n + m)

-- Theorem 1.1 (1), equality part: for finite abelian groups G and H of
-- coprime orders, the two zero-sum sequence counts agree and equal the
-- rational Catalan number of the two orders.
def claim_1 : Prop :=
  ∀ (G H : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H],
    Nat.Coprime (Fintype.card G) (Fintype.card H) →
    (zeroSumSeqCount G (Fintype.card H) : ℚ) =
      (zeroSumSeqCount H (Fintype.card G) : ℚ) ∧
    (zeroSumSeqCount G (Fintype.card H) : ℚ) =
      rationalCatalan (Fintype.card G) (Fintype.card H)

-- Theorem 1.1 (2): for G = C_n^r and H = C_m^r with
-- gcd (n, m ^ r) = gcd (n ^ r, m), the reciprocity equality holds.
-- Here C_n^r is Fin r -> ZMod n.
def claim_2 : Prop :=
  ∀ (n m r : ℕ) [NeZero n] [NeZero m],
    Nat.gcd n (m ^ r) = Nat.gcd (n ^ r) m →
    zeroSumSeqCount (Fin r → ZMod n) (Fintype.card (Fin r → ZMod m)) =
      zeroSumSeqCount (Fin r → ZMod m) (Fintype.card (Fin r → ZMod n))

-- Theorem 1.1 (3), equality part: for k < |G| coprime to |G|, the number
-- of zero-sum subsets of size k equals that of size |G| - k and equals
-- 1 / |G| * choose |G| k = Cat_{k, |G| - k}.
def claim_3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ),
    0 < k → k < Fintype.card G → Nat.Coprime k (Fintype.card G) →
    zeroSumSubsetCount G k = zeroSumSubsetCount G (Fintype.card G - k) ∧
    (zeroSumSubsetCount G k : ℚ) =
      (Nat.choose (Fintype.card G) k : ℚ) / Fintype.card G ∧
    (zeroSumSubsetCount G k : ℚ) =
      rationalCatalan k (Fintype.card G - k)

-- Theorem 1.2: with invariant factor decomposition
-- G = C_{n_1} + ... + C_{n_r}, 1 < n_1 | ... | n_r, and
-- 1 <= k <= |G| - 1, equality of the zero-sum subset counts of sizes
-- k and |G| - k holds if and only if |G| is odd, or r >= 2 and
-- 2 divides n_{r-1}, or v_2 (k) < v_2 (n_r).
def claim_4 : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ) (G : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G],
    Nonempty (G ≃+ (∀ i, ZMod (n i))) →
    (∀ i, 1 < n i) →
    (∀ i j : Fin r, i ≤ j → n i ∣ n j) →
    ∀ k : ℕ, 0 < k → k ≤ Fintype.card G - 1 →
    (zeroSumSubsetCount G k = zeroSumSubsetCount G (Fintype.card G - k) ↔
      Odd (Fintype.card G) ∨
      (∃ i : Fin r, i.val + 2 = r ∧ Even (n i)) ∨
      (∃ i : Fin r, i.val + 1 = r ∧
        padicValNat 2 k < padicValNat 2 (n i)))

-- Proposition 5.1: with invariant factor decomposition as above and p
-- prime, |M(G, p)| = |M(C_p, |G|)| if and only if
-- gcd (n_1 * ... * n_{r-1}, p) = 1, the empty product being 1.
def claim_5 : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ) (G : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (p : ℕ) [NeZero p],
    Nonempty (G ≃+ (∀ i, ZMod (n i))) →
    (∀ i, 1 < n i) →
    (∀ i j : Fin r, i ≤ j → n i ∣ n j) →
    Nat.Prime p →
    (zeroSumSeqCount G p =
        zeroSumSeqCount (ZMod p) (Fintype.card G) ↔
      Nat.Coprime (∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val + 1 < r),
        n i) p)

end Audit.A8665
