import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s10

def setPartitions (S : Finset ℕ) (q : ℕ) : Finset (Finset (Finset ℕ)) :=
  (S.powerset.powersetCard q).filter (fun P =>
    (∀ J ∈ P, J.Nonempty) ∧
    (∀ J₁ ∈ P, ∀ J₂ ∈ P, J₁ ≠ J₂ → Disjoint J₁ J₂) ∧
    P.biUnion id = S)

def rho (lam : ℝ) (c : ℕ) : ℝ :=
  (1 + lam) ^ c - 1

def setSize (v : ℕ → ℕ) (J : Finset ℕ) : ℕ :=
  ∑ i ∈ J, v i

def totalSize (v : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 m, v i

/-- Theorem 3, sum over q groups (p. 4) of arXiv:1902.03470v3:
Summing Q_n({J_k}_{k=1}^q) over all partitions {J_1,...,J_q} in Pi_q({1,...,m}) gives
lambda * |V_1| * (prod_{j=2}^m rho_j(lambda)) * C(m-1, q-1) * |V|^{m-q} * n^{q-1} * (lambda * |V| + a * n)^{n-1}. -/
def claim_1 : Prop :=
  ∀ (m n q : ℕ), 2 ≤ m → 1 ≤ n → 1 ≤ q → q ≤ m →
    ∀ (a lam : ℝ), 0 < a → 0 < lam →
    ∀ (v : ℕ → ℕ),
      (∑ P ∈ setPartitions (Finset.Icc 1 m) q,
        lam * (v 1 : ℝ) *
        (∏ j ∈ Finset.Icc 2 m, rho lam (v j)) *
        (∏ J ∈ P, (setSize v J : ℝ) ^ (J.card - 1)) *
        (n : ℝ) ^ (q - 1) *
        (lam * (totalSize v m : ℝ) + a * (n : ℝ)) ^ (n - 1)) =
      lam * (v 1 : ℝ) *
      (∏ j ∈ Finset.Icc 2 m, rho lam (v j)) *
      (Nat.choose (m - 1) (q - 1) : ℝ) *
      (totalSize v m : ℝ) ^ (m - q) *
      (n : ℝ) ^ (q - 1) *
      (lam * (totalSize v m : ℝ) + a * (n : ℝ)) ^ (n - 1)

end Audit.A5117s10
