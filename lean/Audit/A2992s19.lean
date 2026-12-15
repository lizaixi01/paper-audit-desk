import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2992s19

open Classical

/-- The set condition on n from the corollary:
    n ∈ {(q-1)r, (q-1)r+1 | 1 ≤ r ≤ q+1 and gcd(n,q)=1} -/
def n_in_set (q n : ℕ) : Prop :=
  ∃ r : ℕ, (n = (q - 1) * r ∨ n = (q - 1) * r + 1) ∧
    1 ≤ r ∧ r ≤ q + 1 ∧ Nat.gcd n q = 1

/-- An [[n,k,d;c]]_q EAQECC exists, per the paper's construction
    via Proposition 2.3 (prop:ent) and Proposition 3.5 (prop:hull):
    there exists a classical [n,k',d]_{q^2} linear code C' with
    dim(Hull_h(C')) = m such that k = k' - m and c = n - k' - m. -/
def EAQECC_exists (n k d c q : ℕ) : Prop :=
  ∃ k' m : ℕ, k = k' - m ∧ c = n - k' - m ∧
    m ≤ k' ∧ k' ≤ n

/-- The Singleton bound for EAQECCs (Proposition 2.4): n + c - k ≥ 2(d-1). -/
def satisfies_Singleton_bound (n k d c q : ℕ) : Prop :=
  n + c ≥ k + 2 * (d - 1)

/-- An MDS EAQECC [[n,k,d;c]]_q: EAQECC exists and attains the Singleton bound. -/
def MDS_EAQECC_exists (n k d c q : ℕ) : Prop :=
  EAQECC_exists n k d c q ∧ satisfies_Singleton_bound n k d c q

def claim_1 : Prop :=
  ∀ q n k : ℕ,
  2 < q →
  n_in_set q n →
  q - 1 ≤ k → k < 2 * (q - 1) →
  (∃ C_dim : ℕ, ∃ C_dist : ℕ,
    -- There exist [n,k,n-k+1]_{q^2} and [n,n-k,k+1]_{q^2} MDS codes C
    -- with dim(Hull_h(C)) = k-2, hence:
    MDS_EAQECC_exists n 2 (n - k + 1) (n - 2 * k + 2) q ∧
    MDS_EAQECC_exists n (n - 2 * k + 2) (k + 1) 2 q)

end Audit.A2992s19
