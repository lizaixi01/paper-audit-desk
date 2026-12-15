import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2693s8

def C4diff (a b : Fin 4) : Prop :=
  (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨
  (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3)

def EdgeG {n : ℕ} (v w : Fin n → Fin 4) : Prop :=
  ∃ i, C4diff (v i) (w i)

def EdgeGs {n : ℕ} (v w : Fin n → Fin 4) : Prop :=
  EdgeG v w ∧ (Finset.univ.filter fun i => v i ≠ w i).card = 2

def IsClique {n : ℕ} (S : Finset (Fin n → Fin 4))
    (E : (Fin n → Fin 4) → (Fin n → Fin 4) → Prop) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → E v w

def T0 : Finset (Fin 4 → Fin 4) := {
  ![0,0,0,0], ![0,0,1,2], ![0,2,1,3], ![0,2,3,0],
  ![0,3,3,2], ![1,0,2,0], ![2,1,0,0], ![2,1,1,2],
  ![2,2,2,0], ![2,3,0,1], ![2,3,2,2], ![3,1,3,2] }

def T0p : Finset (Fin 4 → Fin 4) := {
  ![0,3,0,3], ![1,0,1,1], ![1,1,1,3], ![1,1,3,0],
  ![1,3,2,3], ![1,3,3,1], ![2,2,1,1], ![3,0,0,1],
  ![3,0,2,2], ![3,1,0,3], ![3,2,2,3], ![3,2,3,1] }

def T2 : Finset (Fin 4 → Fin 4) := {
  ![0,2,1,1], ![1,1,3,2], ![2,3,0,3], ![3,0,2,0] }

def T1 : Finset (Fin 4 → Fin 4) := {
  ![1,0,0,0], ![1,0,1,2], ![1,2,1,3], ![1,2,3,0],
  ![1,3,3,2], ![2,0,2,0], ![3,1,0,0], ![3,1,1,2],
  ![3,2,2,0], ![3,3,0,1], ![3,3,2,2], ![0,1,3,2] }

def T1p : Finset (Fin 4 → Fin 4) := {
  ![1,3,0,3], ![2,0,1,1], ![2,1,1,3], ![2,1,3,0],
  ![2,3,2,3], ![2,3,3,1], ![3,2,1,1], ![0,0,0,1],
  ![0,0,2,2], ![0,1,0,3], ![0,2,2,3], ![0,2,3,1] }

def T3 : Finset (Fin 4 → Fin 4) := {
  ![1,2,1,1], ![2,1,3,2], ![3,3,0,3], ![0,0,2,0] }

def tildeT : Finset (Fin 4 → Fin 4) := T0 ∪ T2

def secondBlocks (v : Fin 4 → Fin 4) : Finset (Fin 4 → Fin 4) :=
  if v 1 = 0 then T0
  else if v 1 = 1 then T1
  else if v 1 = 2 then T2
  else T3

def thirdBlocks (v : Fin 4 → Fin 4) : Finset (Fin 4 → Fin 4) :=
  if v 2 = 0 then T0p
  else if v 2 = 1 then T1p
  else if v 2 = 2 then T2
  else T3

def expandRow (v : Fin 4 → Fin 4) : Finset (Fin 10 → Fin 4) :=
  (secondBlocks v).product (thirdBlocks v) |>.image fun p =>
    ![v 0, (p.1) 0, (p.1) 1, (p.1) 2, (p.1) 3,
      (p.2) 0, (p.2) 1, (p.2) 2, (p.2) 3, v 3]

def tildeS : Finset (Fin 10 → Fin 4) :=
  tildeT.biUnion expandRow

def claim_1 : Prop :=
  tildeS.card = 2 ^ 10 ∧ IsClique tildeS EdgeGs

end Audit.A2693s8
