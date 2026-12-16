import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s3

def prec {α : Type} [LinearOrder α] [DecidableEq α] (G H : Finset α) : Prop :=
  G ≠ H ∧ G.card = H.card ∧
  ∀ a b, (a, b) ∈ List.zipWith Prod.mk (G.sort (· ≤ ·)) (H.sort (· ≤ ·)) → a ≤ b

def IsInitial {α : Type} [LinearOrder α] [DecidableEq α] (F : Set (Finset α)) : Prop :=
  ∀ G H : Finset α, H ∈ F → prec G H → G ∈ F

noncomputable def nu {α : Type} [DecidableEq α] [Fintype α] (F : Set (Finset α)) : ℕ :=
  sSup {n | ∃ M : Finset (Finset α),
    (∀ A ∈ M, A ∈ F) ∧
    (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
    M.card = n}

def claim_1 : Prop :=
  ∀ (m k : ℕ) (Ftilde : Set (Finset (Fin m))),
    (∀ A ∈ Ftilde, A.card = k) →
    ∃ F : Set (Finset (Fin m)),
      (∀ A ∈ F, A.card = k) ∧
      IsInitial F ∧
      F.ncard = Ftilde.ncard ∧
      nu F ≤ nu Ftilde

end Audit.A3526s3
