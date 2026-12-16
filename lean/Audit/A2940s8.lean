import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2940s8

def flipInput {n : Nat} (w : Fin n -> Bool) (S : Finset (Fin n)) : Fin n -> Bool :=
  fun i => if i ∈ S then !(w i) else w i

def sensAt {n : Nat} (f : (Fin n -> Bool) -> Bool) (w : Fin n -> Bool) : Nat :=
  (Finset.univ.filter fun i => f w ≠ f (flipInput w {i})).card

def sens {n : Nat} (f : (Fin n -> Bool) -> Bool) : Nat :=
  Finset.univ.sup fun w => sensAt f w

def feasibleBlocks {n : Nat} (f : (Fin n -> Bool) -> Bool) (w : Fin n -> Bool) (k : Nat) : Prop :=
  ∃ B : Fin k -> Finset (Fin n),
    (∀ i j, i ≠ j -> Disjoint (B i) (B j)) ∧
    ∀ i, f w ≠ f (flipInput w (B i))

noncomputable def blockSensAt {n : Nat} (f : (Fin n -> Bool) -> Bool) (w : Fin n -> Bool) : Nat :=
  (Finset.range (n + 1)).sup fun k => @ite Nat (feasibleBlocks f w k) (Classical.propDecidable _) k 0

noncomputable def blockSens {n : Nat} (f : (Fin n -> Bool) -> Bool) : Nat :=
  Finset.univ.sup fun w => blockSensAt f w

def permissibleTriple (n s b : Nat) : Prop :=
  (4 ≤ n ∧ n ≤ 12 ∧ s = 2 ∧ b = 3) ∨
  (8 ≤ n ∧ n ≤ 12 ∧ s = 4 ∧ b = 6) ∨
  (10 ≤ n ∧ n ≤ 12 ∧ s = 4 ∧ b = 7) ∨
  (11 ≤ n ∧ n ≤ 12 ∧ s = 9 ∧ b = 10) ∨
  (5 ≤ n ∧ n ≤ 12 ∧ s = 3 ∧ b = 4) ∨
  (8 ≤ n ∧ n ≤ 12 ∧ s = 6 ∧ b = 7) ∨
  (10 ≤ n ∧ n ≤ 12 ∧ s = 6 ∧ b = 8) ∨
  (n = 12 ∧ s = 4 ∧ b = 8) ∨
  (6 ≤ n ∧ n ≤ 12 ∧ s = 4 ∧ b = 5) ∨
  (9 ≤ n ∧ n ≤ 12 ∧ s = 3 ∧ b = 6) ∨
  (10 ≤ n ∧ n ≤ 12 ∧ s = 8 ∧ b = 9) ∨
  (n = 12 ∧ s = 6 ∧ b = 9) ∨
  (7 ≤ n ∧ n ≤ 12 ∧ s = 3 ∧ b = 5) ∨
  (9 ≤ n ∧ n ≤ 12 ∧ s = 5 ∧ b = 7) ∨
  (11 ≤ n ∧ n ≤ 12 ∧ s = 5 ∧ b = 8) ∨
  (n = 12 ∧ s = 8 ∧ b = 10) ∨
  (7 ≤ n ∧ n ≤ 12 ∧ s = 5 ∧ b = 6) ∨
  (9 ≤ n ∧ n ≤ 12 ∧ s = 7 ∧ b = 8) ∨
  (11 ≤ n ∧ n ≤ 12 ∧ s = 7 ∧ b = 9) ∨
  (n = 12 ∧ s = 10 ∧ b = 11)

def claim_1 : Prop :=
  ∀ n s b : Nat, n ≤ 12 ->
    ((∃ f : (Fin n -> Bool) -> Bool, sens f = s ∧ blockSens f = b) ↔
      permissibleTriple n s b)

end Audit.A2940s8
