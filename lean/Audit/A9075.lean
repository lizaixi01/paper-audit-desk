import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9075

def auditAdd {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) : Finset G :=
  (A.product B).image (fun p => p.1 + p.2)

def auditMul {G : Type*} [Mul G] [DecidableEq G] (A B : Finset G) : Finset G :=
  (A.product B).image (fun p => p.1 * p.2)

noncomputable def auditRelationCount {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) : ℕ := by
  classical
  exact ∑ b ∈ B, (A.filter (fun a => R a b)).card

noncomputable def auditTripleCount {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) : ℕ := by
  classical
  exact ∑ b ∈ B, ((A.filter (fun a => R a b)).offDiag).card

def auditDistances {F : Type*} [Field F] [DecidableEq F]
    (P : Finset (Fin 2 → F)) : Finset F :=
  (P.product P).image (fun p => (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2)

/-- Theorem 4.1 (general finite field sum-product structure theorem in Sec. 4). -/
def claim_1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ C K₀ : ℝ, 0 < C ∧ 1 < K₀ ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (A : Finset F) (K : ℝ),
        K₀ ≤ K → (Fintype.card F : ℝ) ^ δ < (A.card : ℝ) →
        ((auditAdd A A).card : ℝ) ≤ K * (A.card : ℝ) →
        ((auditMul A A).card : ℝ) ≤ K * (A.card : ℝ) →
          ∃ (G : Subfield F) (ξ : F) (X : Finset F),
            (Nat.card G : ℝ) ≤ K ^ C * (A.card : ℝ) ∧ ξ ≠ 0 ∧
            (X.card : ℝ) ≤ K ^ C ∧
            ∀ a ∈ A, (∃ g : F, g ∈ G ∧ ξ * g = a) ∨ a ∈ X

/-- Lemma 5.1 (Cauchy-Schwarz triple count lower bound, requiring B nonempty and X positive). -/
def claim_2 : Prop :=
  ∀ c₀ : ℝ, 0 < c₀ →
    ∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧
      ∀ (α β : Type) (A : Finset α) (B : Finset β)
        (R : α → β → Prop) (X : ℝ),
        B.Nonempty → 0 < X → C₀ * (B.card : ℝ) ≤ X →
        c₀ * X ≤ (auditRelationCount A B R : ℝ) →
          c₁ * X ^ 2 / (B.card : ℝ) ≤ (auditTripleCount A B R : ℝ)

/-- Theorem 7.1 (Erdos distance set lower bound in F_p^2 for prime p = 3 mod 4). -/
def claim_3 : Prop :=
  ∀ α : ℝ, 0 < α → α < 2 →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ c₀ C₀ : ℝ, 0 < c₀ → 0 < C₀ →
        ∃ c : ℝ, 0 < c ∧
          ∀ (p : ℕ) [Fact p.Prime] (P : Finset (Fin 2 → ZMod p)),
            p % 4 = 3 →
            c₀ * (p : ℝ) ^ α ≤ (P.card : ℝ) →
            (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ α →
              c * (P.card : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ ((auditDistances P).card : ℝ)

end Audit.A9075
