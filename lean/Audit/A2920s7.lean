import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s7

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def repCount3 (a b c n : Nat) : Nat :=
  (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))) ×ˢ
    (Finset.range (n + 1))).filter
      (fun t => a * t.1.1 + b * t.1.2 + c * t.2 = n) |>.card

def repCount2 (a b n : Nat) : Nat :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun t => a * t.1 + b * t.2 = n) |>.card

noncomputable def frobenius3 (p a b c : Nat) : Int :=
  sSup {m : Int | ∃ n : Nat, m = (n : Int) ∧ repCount3 a b c n ≤ p}

noncomputable def frobenius2 (p a b : Nat) : Int :=
  sSup {m : Int | ∃ n : Nat, m = (n : Int) ∧ repCount2 a b n ≤ p}

def listProperty (p h : Nat) : Prop :=
  ∀ i k : Nat, 3 ≤ i → 3 ≤ k → i + h ≤ k →
    frobenius3 p (fib i) (fib (i + 2)) (fib (i + k)) =
      frobenius2 p (fib i) (fib (i + 2))

def claim_1 : Prop :=
  ∀ q ∈ ([(3, 4), (4, 4), (5, 5), (6, 5), (7, 5), (8, 5),
    (9, 6), (10, 6), (11, 6), (12, 6), (13, 6), (14, 6),
    (15, 7), (16, 7), (17, 7), (18, 7), (19, 7), (20, 7),
    (21, 7), (22, 7), (23, 7), (24, 8)] : List (Nat × Nat)),
    listProperty q.1 q.2

end Audit.A2920s7
