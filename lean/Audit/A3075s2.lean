import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s2

open scoped BigOperators

/-- The set of q^s-polynomials over the field K (playing the role of F_{q^{sn}}),
i.e. functions f : K → K of the shape
f(x) = ∑_{i=0}^{n-1} a_i x^{q^{s i}} with a_i ∈ K. -/
def QSPolySet (q s n : ℕ) (K : Type) [Field K] : Set (K → K) :=
  {f : K → K | ∃ a : Fin n → K, ∀ x : K, f x = ∑ i : Fin n, a i * x ^ ((q ^ s) ^ (i : ℕ))}

/-- The set of q-polynomials over F_{q^n} (inside K, where F_{q^n} = {x : K | x^{q^n} = x}),
i.e. functions f : K → K of the shape f(x) = ∑_{i=0}^{n-1} a_i x^{q^i} with a_i ∈ F_{q^n}. -/
def QPolySet (q n : ℕ) (K : Type) [Field K] : Set (K → K) :=
  {f : K → K | ∃ a : Fin n → K, (∀ i : Fin n, (a i) ^ (q ^ n) = a i) ∧
      ∀ x : K, f x = ∑ i : Fin n, a i * x ^ (q ^ (i : ℕ))}

/-- Rank of a q^s-polynomial over F_{q^{sn}} : the rank of the associated
F_{q^s}-linear map on F_{q^{sn}}, namely n minus the F_{q^s}-dimension of the kernel. -/
noncomputable def rankS (q s n : ℕ) (K : Type) [Field K] (f : K → K) : ℕ :=
  n - Nat.log (q ^ s) (Set.ncard {x : K | f x = 0})

/-- Rank of a q-polynomial over F_{q^n}, as an F_q-linear map of F_{q^n}:
n minus the F_q-dimension of its kernel inside F_{q^n}. -/
noncomputable def rankN (q n : ℕ) (K : Type) [Field K] (f : K → K) : ℕ :=
  n - Nat.log q (Set.ncard {x : K | x ^ (q ^ n) = x ∧ f x = 0})

/-- Minimum rank-metric distance of a code of functions on K, ranks over F_{q^s}. -/
noncomputable def distS (q s n : ℕ) (K : Type) [Field K] (M : Set (K → K)) : ℕ :=
  sInf {r : ℕ | ∃ f ∈ M, ∃ g ∈ M, f ≠ g ∧ rankS q s n K (fun x => f x - g x) = r}

/-- Minimum rank-metric distance of a code of q-polynomials over F_{q^n}, ranks over F_q. -/
noncomputable def distN (q n : ℕ) (K : Type) [Field K] (M : Set (K → K)) : ℕ :=
  sInf {r : ℕ | ∃ f ∈ M, ∃ g ∈ M, f ≠ g ∧ rankN q n K (fun x => f x - g x) = r}

/-- M is an F_{q^s}-linear subspace (pointwise operations, scalars in F_{q^s}). -/
def isFqsLinear (q s : ℕ) (K : Type) [Field K] (M : Set (K → K)) : Prop :=
  (∀ f ∈ M, ∀ g ∈ M, (fun x => f x + g x) ∈ M) ∧
    ∀ c : K, c ^ (q ^ s) = c → ∀ f ∈ M, (fun x => c * f x) ∈ M

/-- M is an F_q-linear subspace (pointwise operations, scalars in F_q). -/
def isFqLinear (q : ℕ) (K : Type) [Field K] (M : Set (K → K)) : Prop :=
  (∀ f ∈ M, ∀ g ∈ M, (fun x => f x + g x) ∈ M) ∧
    ∀ c : K, c ^ q = c → ∀ f ∈ M, (fun x => c * f x) ∈ M

/-- q is a prime power. -/
def isPrimePowerQ (q : ℕ) : Prop := ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e

noncomputable def claim_1 : Prop :=
  ∀ (q s n k : ℕ) (K : Type) [Field K] [Fintype K],
    isPrimePowerQ q →
    0 < s → 0 < n → Nat.gcd n s = 1 → k < n →
    Fintype.card K = q ^ (s * n) →
    ∀ M : Set (K → K),
      M ⊆ QSPolySet q s n K →
      isFqsLinear q s K M →
      (q ^ s) ^ k = Set.ncard M →
      Set.ncard M = (q ^ s) ^ (n * (n - distS q s n K M + 1)) →
      let Mt := M ∩ QPolySet q n K
      (isFqLinear q K Mt ∧ Set.ncard Mt = q ^ (n * (n - distN q n K Mt + 1)))
        ↔ Set.ncard Mt = q ^ (n * k)

end Audit.A3075s2
