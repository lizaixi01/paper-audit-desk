import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s11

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

/-- Theorem 3, contribution of a fixed subdivision (p. 3) of arXiv:1902.03470v3:
For a partition P = {J_1, ..., J_q} of {1, ..., m} with 1 in J_1, substituting Qtilde
from (5) (with rho_{J_k} replaced by rho_{j_k}) gives
Q_n({J_k}_{k=1}^q) = lambda * |V_1| * (prod_{j=2}^m rho_j(lambda))
  * (prod_{k=1}^q |V_{J_k}|^{|J_k|-1}) * n^{q-1} * (lambda * |V| + a * n)^{n-1}. -/
def claim_1 : Prop :=
  ∀ (m n q : ℕ), 2 ≤ m → 1 ≤ n → 1 ≤ q → q ≤ m →
    ∀ (a lam : ℝ), 0 < a → 0 < lam →
    ∀ (v : ℕ → ℕ),
    ∀ (P : Finset (Finset ℕ)), P ∈ setPartitions (Finset.Icc 1 m) q →
    ∀ (J₁ : Finset ℕ), J₁ ∈ P → 1 ∈ J₁ →
      let rest : Finset (Finset ℕ) := P.erase J₁
      (∑ r ∈ rest.pi (fun J => J),
        (v 1 : ℝ) *
        (∏ j ∈ J₁.erase 1, rho lam (v j)) *
        (setSize v J₁ : ℝ) ^ ((J₁.card : ℤ) - 2) *
        (lam * (setSize v J₁ : ℝ) *
          (∏ J ∈ rest.attach, rho lam (v (r J.val J.property))) *
          (n : ℝ) ^ (q - 1) *
          (lam * (totalSize v m : ℝ) + a * (n : ℝ)) ^ (n - 1)) *
        (∏ J ∈ rest.attach,
          (v (r J.val J.property) : ℝ) *
          (∏ j ∈ J.val.erase (r J.val J.property), rho lam (v j)) *
          (setSize v J.val : ℝ) ^ ((J.val.card : ℤ) - 2))) =
      lam * (v 1 : ℝ) *
      (∏ j ∈ Finset.Icc 2 m, rho lam (v j)) *
      (∏ J ∈ P, (setSize v J : ℝ) ^ (J.card - 1)) *
      (n : ℝ) ^ (q - 1) *
      (lam * (totalSize v m : ℝ) + a * (n : ℝ)) ^ (n - 1)

end Audit.A5117s11
