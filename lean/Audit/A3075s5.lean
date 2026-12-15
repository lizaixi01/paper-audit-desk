import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s5

noncomputable def fpow (q n : ℕ) (j : ℤ) (K : Type) [Field K] (x : K) : K :=
  x ^ (q ^ (Int.toNat (j % (n : ℤ))))

def qpoly (q n : ℕ) (K : Type) [Field K] (f : K → K) : Prop :=
  ∃ a : ℕ → K, ∀ x : K, f x = ∑ i ∈ Finset.range n, a i * x ^ (q ^ i)

def permPoly (q n : ℕ) (K : Type) [Field K] (f : K → K) : Prop :=
  qpoly q n K f ∧ Function.Bijective f

open Classical in
noncomputable def coeffSeq (q n : ℕ) (K : Type) [Field K] (g : K → K) : ℕ → K :=
  if hg : qpoly q n K g then Classical.choose hg else fun _ => 0

noncomputable def applyAut (q n : ℕ) (K : Type) [Field K] (ρ : K ≃+* K) (g : K → K) : K → K :=
  fun x => ∑ i ∈ Finset.range n, ρ (coeffSeq q n K g i) * x ^ (q ^ i)

def codeEquiv (q n : ℕ) (K : Type) [Field K] (C C' : Set (K → K)) : Prop :=
  ∃ L1 L2 : K → K, ∃ ρ : K ≃+* K,
    permPoly q n K L1 ∧ permPoly q n K L2 ∧
    C' = {f | ∃ g ∈ C, f = fun x => L1 (applyAut q n K ρ g (L2 x))}

def gtGab (q : ℕ) (K : Type) [Field K] (k s : ℕ) (η : K) (h : ℕ) : Set (K → K) :=
  {f | ∃ a : ℕ → K, f = fun x =>
    (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i)))
      + η * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k))}

def autCompat (F K : Type) [Field F] [Field K] [Algebra F K] (ρF : F ≃+* F) (ρK : K ≃+* K) :
    Prop :=
  ∀ x : F, ρK (algebraMap F K x) = algebraMap F K (ρF x)

def claim_1 : Prop :=
  ∀ (p e n k s t g h : ℕ) [Fact (Nat.Prime p)] (he : 0 < e) (hn : 0 < n) (hk : 0 < k)
    (hs : 0 < s) (ht : 0 < t) (hg : 0 < g) (hh : 0 < h)
    (hgs : Nat.gcd n s = 1) (hgt : Nat.gcd n t = 1) (hk1 : 2 ≤ k) (hk2 : k ≤ n - 2),
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p] (hF : Fintype.card F = p ^ e),
  ∀ (K : Type) [Field K] [Fintype K] [CharP K p] [Algebra F K]
    (hKn : Fintype.card K = (p ^ e) ^ n),
  ∀ (η θ : K),
    η ^ (∑ i ∈ Finset.range n, (p ^ e) ^ (s * i)) ≠ (-1 : K) ^ (n * k) →
    θ ^ (∑ i ∈ Finset.range n, (p ^ e) ^ (t * i)) ≠ (-1 : K) ^ (n * k) →
    (codeEquiv (p ^ e) n K (gtGab (p ^ e) K k s η g) (gtGab (p ^ e) K k t θ h) ↔
      ((s : ℤ) ≡ (t : ℤ) [ZMOD (n : ℤ)] ∧ (g : ℤ) ≡ (h : ℤ) [ZMOD (n : ℤ)] ∧
        ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧ ∃ ρF : F ≃+* F, ∃ ρK : K ≃+* K,
          autCompat F K ρF ρK ∧ ∃ r : ℤ,
          θ * c ^ ((p ^ e) ^ h - 1) *
              (fpow (p ^ e) n (r + (h : ℤ)) K d /
                fpow (p ^ e) n (r + ((s * k : ℕ) : ℤ)) K d)
            = fpow (p ^ e) n r K (ρK η))
      ∨ ((s : ℤ) ≡ -(t : ℤ) [ZMOD (n : ℤ)] ∧ (g : ℤ) ≡ -(h : ℤ) [ZMOD (n : ℤ)] ∧
        ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧ ∃ ρF : F ≃+* F, ∃ ρK : K ≃+* K,
          autCompat F K ρF ρK ∧ ∃ r : ℤ,
          c ^ ((p ^ e) ^ g - 1) *
              (fpow (p ^ e) n (r + (g : ℤ)) K d /
                fpow (p ^ e) n (r + ((s * k : ℕ) : ℤ)) K d)
            = fpow (p ^ e) n r K (ρK η) * θ ^ ((p ^ e) ^ (s * k))))

end Audit.A3075s5
