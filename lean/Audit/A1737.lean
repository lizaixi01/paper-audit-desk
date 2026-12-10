import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1737

def simpleWorld {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ a, adj a a = false) ∧ (∀ a b, adj a b = adj b a)

def flipEdge {n : Nat} (world : Fin n → Fin n → Bool) (u v x y : Fin n) : Bool :=
  if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then !world x y else world x y

def commonCount {n : Nat} (adj : Fin n → Fin n → Bool) (a b : Fin n) : Nat :=
  ((List.finRange n).filter (fun w => adj a w && adj b w)).length

noncomputable def edgeDiscrepancy {n : Nat} (support world : Fin n → Fin n → Bool)
    (prob : Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  (commonCount world a b : ℝ) -
    (((List.finRange n).filter (fun w => support a w && support b w)).map
      (fun w => prob a w * prob b w)).sum

def printedInfluenced {n : Nat} (support world : Fin n → Fin n → Bool)
    (u v x y : Fin n) : Prop :=
  ∃ w, support u w = true ∧ support v w = true ∧ world v w = true ∧
    ((x = u ∧ y = w) ∨ (x = w ∧ y = u))

def claim_1 : Prop :=
  ∀ n : Nat, ∀ support world : Fin n → Fin n → Bool, ∀ prob : Fin n → Fin n → ℝ,
    simpleWorld support → simpleWorld world →
    (∀ a b, world a b = true → support a b = true) →
    (∀ a b, support a b = true → 0 < prob a b ∧ prob a b ≤ 1 ∧
      prob a b = prob b a ∧ (prob a b = 1 → world a b = true)) →
    ∀ u v x y, support u v = true → support x y = true →
      (edgeDiscrepancy support (flipEdge world u v) prob x y ≠
        edgeDiscrepancy support world prob x y ↔ printedInfluenced support world u v x y)

end Audit.A1737
