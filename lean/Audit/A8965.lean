import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8965

def paperAuditAcyclicOn {α : Type} (R : α → α → Prop) (U : Finset α) : Prop :=
  ∀ x : {a // a ∈ U}, ¬ Relation.TransGen (fun a b : {a // a ∈ U} => R a.1 b.1) x x

def paperAuditOutdegree {α : Type} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (x : α) : ℕ :=
  (Finset.univ.filter fun y => R x y).card

def claim_1 : Prop := by
  classical
  exact ∀ (n : ℕ) (R : Fin n → Fin n → Prop),
    ∃ U : Finset (Fin n), paperAuditAcyclicOn R U ∧
      n * n ≤ (n + ∑ x : Fin n, paperAuditOutdegree R x) * U.card

end Audit.A8965
