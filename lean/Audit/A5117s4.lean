import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s4

def setPartitions (S : Finset ℕ) (q : ℕ) : Finset (Finset (Finset ℕ)) :=
  (S.powerset.powersetCard q).filter (fun P =>
    (∀ J ∈ P, J.Nonempty) ∧
    (∀ J₁ ∈ P, ∀ J₂ ∈ P, J₁ ≠ J₂ → Disjoint J₁ J₂) ∧
    P.biUnion id = S)

/-- Multinomial formula following Eq. (5) of arXiv:1902.03470v3 (as printed verbatim,
retaining both p in N_{p,neq}^q and n in min(m-1, n) and the right-hand sum):
sum_{q=1}^{min(m-1,n)} sum_{{J_1,...,J_q} in Pi_q({1,...,m-1})}
  sum_{(j_k)_{k=1}^q in N_{p,neq}^q} prod_{k=1}^q x_{j_k}^{|J_k|}
  = (sum_{j=1}^n x_j)^{m-1}. -/
def claim_1 : Prop :=
  ∀ (m n p : ℕ), 2 ≤ m → 1 ≤ n → 1 ≤ p → p ≤ n →
    ∀ (x : ℕ → ℂ),
      (∑ q ∈ Finset.Icc 1 (min (m - 1) n),
        ∑ P ∈ setPartitions (Finset.Icc 1 (m - 1)) q,
          ∑ j ∈ (P.pi (fun _ => Finset.Icc 1 p)).filter (fun j =>
              ∀ J₁ (h₁ : J₁ ∈ P), ∀ J₂ (h₂ : J₂ ∈ P), j J₁ h₁ = j J₂ h₂ → J₁ = J₂),
            ∏ J ∈ P.attach, x (j J.val J.property) ^ J.val.card) =
      (∑ j ∈ Finset.Icc 1 n, x j) ^ (m - 1)

end Audit.A5117s4
