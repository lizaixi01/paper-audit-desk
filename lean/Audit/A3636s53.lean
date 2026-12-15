import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s53

structure SignedGraph (V : Type) where
  adj : V → V → Prop
  sign : V → V → ℤ
  adj_symm : ∀ u v : V, adj u v → adj v u
  adj_irrefl : ∀ u : V, ¬ adj u u
  sign_of_adj : ∀ {u v : V}, adj u v → sign u v = 1 ∨ sign u v = -1

def diffVec {nu : ℕ} {V : Fin nu → Type} [∀ i, DecidableEq (V i)]
    (u v : ∀ i, V i) (j : Fin nu) : ℤ :=
  if u j = v j then 0 else 1

def nepsAdj {nu : ℕ} {V : Fin nu → Type}
    (Sg : ∀ i, SignedGraph (V i)) (beta : Fin nu → ℤ)
    (u v : ∀ i, V i) : Prop :=
  ∀ i, (beta i = 0 → u i = v i) ∧ (beta i = 1 → (Sg i).adj (u i) (v i))

def claim_1 : Prop :=
  ∀ (nu : ℕ) (V : Fin nu → Type) [∀ i, DecidableEq (V i)]
    (Sg : ∀ i, SignedGraph (V i)) (beta : Fin nu → ℤ),
    (∀ i, beta i = 0 ∨ beta i = 1) →
    ∀ u v : ∀ i, V i,
      (nepsAdj Sg beta u v ↔ ∀ j, diffVec u v j = beta j) ∧
      ((∀ j, diffVec u v j = beta j) ↔ diffVec u v = beta) ∧
      ((∃ beta', (∀ i, beta' i = 0 ∨ beta' i = 1) ∧ nepsAdj Sg beta' u v) →
        ∃! beta', (∀ i, beta' i = 0 ∨ beta' i = 1) ∧ nepsAdj Sg beta' u v)

end Audit.A3636s53
