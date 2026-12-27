import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2694s48

def KellerAdj7 (s : Nat) (u v : Fin 7 → Fin (2 * s)) : Prop :=
  (∃ j : Fin 7, (u j).val + s = (v j).val ∨ (v j).val + s = (u j).val) ∧
    (∃ j1 : Fin 7, ∃ j2 : Fin 7, j1 ≠ j2 ∧ u j1 ≠ v j1 ∧ u j2 ≠ v j2)

def wBit (i : Fin 128) (j : Fin 7) : Nat :=
  (i.val / 2 ^ (j.val)) % 2

def InBlock7 (s : Nat) (i : Fin 128) (u : Fin 7 → Fin (2 * s)) : Prop :=
  ∀ j : Fin 7, ∃ k : Fin s, (u j).val = s * wBit i j + k.val

def IsClique128 (s : Nat) (c : Fin 128 → Fin 7 → Fin (2 * s)) : Prop :=
  (∀ i : Fin 128, InBlock7 s i (c i)) ∧
    (∀ i : Fin 128, ∀ j : Fin 128, i ≠ j → KellerAdj7 s (c i) (c j))

def HasClique128 (s : Nat) : Prop :=
  ∃ c : Fin 128 → Fin 7 → Fin (2 * s), IsClique128 s c

def Fig4Coords (s : Nat) (c : Fin 128 → Fin 7 → Fin (2 * s)) : Prop :=
  ∃ a2 : Fin 2, ∃ b2 : Fin 2,
  ∃ a3 : Fin 3, ∃ b3 : Fin 3, ∃ d3 : Fin 3,
  ∃ e3 : Fin 3, ∃ f3 : Fin 3,
  ∃ a4 : Fin 4, ∃ b4 : Fin 4, ∃ e4 : Fin 4, ∃ f4 : Fin 4,
  ∃ a5 : Fin 5, ∃ b5 : Fin 5,
  (c 0 0).val = 0 ∧ (c 0 1).val = 0 ∧ (c 0 2).val = 0 ∧
  (c 0 3).val = 0 ∧ (c 0 4).val = 0 ∧ (c 0 5).val = 0 ∧
  (c 0 6).val = 0 ∧
  (c 1 0).val = s ∧ (c 1 1).val = 1 ∧ (c 1 2).val = 0 ∧
  (c 1 3).val = 0 ∧ (c 1 4).val = 0 ∧ (c 1 5).val = 0 ∧
  (c 1 6).val = 0 ∧
  (c 3 0).val = s ∧ (c 3 1).val = s + 1 ∧
  (c 3 2).val = a2.val ∧ (c 3 3).val = b2.val ∧
  (c 3 4).val = 1 ∧ (c 3 5).val = 1 ∧ (c 3 6).val = 1 ∧
  (c 19 0).val = s ∧ (c 19 1).val = s + 1 ∧
  (c 19 2).val = a3.val ∧ (c 19 3).val = b3.val ∧
  (c 19 4).val = s + 1 ∧ (c 19 5).val = d3.val ∧
  (c 19 6).val = 1 ∧
  (c 35 0).val = s ∧ (c 35 1).val = s + 1 ∧
  (c 35 2).val = a4.val ∧ (c 35 3).val = b4.val ∧
  (c 35 4).val = e3.val ∧ (c 35 5).val = s + 1 ∧
  (c 35 6).val = f3.val ∧
  (c 67 0).val = s ∧ (c 67 1).val = s + 1 ∧
  (c 67 2).val = a5.val ∧ (c 67 3).val = b5.val ∧
  (c 67 4).val = e4.val ∧ (c 67 5).val = f4.val ∧
  (c 67 6).val = s + 1

def claim_1 : Prop :=
  ∀ s : Nat, (s = 3 ∨ s = 4 ∨ s = 6) → HasClique128 s →
    ∃ c : Fin 128 → Fin 7 → Fin (2 * s),
      IsClique128 s c ∧ Fig4Coords s c

end Audit.A2694s48
