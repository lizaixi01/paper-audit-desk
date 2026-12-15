import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s18

noncomputable def dominationNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V,
    (∀ v, v ∈ S ∨ ∃ w ∈ S, G.Adj v w) ∧ S.card = n}

def cycleAdj (a b : Fin 5) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
    (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4)

def cycleOrder (r : Fin 5) : Fin 5 :=
  ⟨if r.val = 0 then 0 else if r.val = 1 then 1 else
    if r.val = 2 then 3 else if r.val = 3 then 4 else 2, by
      split_ifs <;> omega⟩

def gkRelation (k : ℕ) (a b : Fin k × Fin 5) : Prop :=
  (a.1 = b.1 ∧ cycleAdj (cycleOrder a.2) (cycleOrder b.2)) ∨
  ∃ j : Fin k, j.val + 1 < k ∧
    ((a.1.val = j.val ∧ a.2.val = 4 ∧
      b.1.val = j.val + 1 ∧ b.2.val = 0) ∨
     (b.1.val = j.val ∧ b.2.val = 4 ∧
      a.1.val = j.val + 1 ∧ a.2.val = 0))

def gk (k : ℕ) : SimpleGraph (Fin k × Fin 5) :=
  SimpleGraph.fromRel (gkRelation k)

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → dominationNumber (gk k) = 2 * k

end Audit.A3461s18
