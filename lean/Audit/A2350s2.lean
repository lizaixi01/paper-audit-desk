import Mathlib

set_option autoImplicit false

namespace Audit.A2350s2

def clebschVertex (a : Fin 5 → Bool) : Prop :=
  Even (Finset.univ.filter (fun i => a i = true)).card

def clebschAdj (a b : Fin 5 → Bool) : Prop :=
  (Finset.univ.filter (fun i => a i ≠ b i)).card = 4

def v00000 : Fin 5 → Bool := fun _ => false

def v00011 : Fin 5 → Bool := fun i => decide (i = 3 ∨ i = 4)

def v01100 : Fin 5 → Bool := fun i => decide (i = 1 ∨ i = 2)

def v10001 : Fin 5 → Bool := fun i => decide (i = 0 ∨ i = 4)

def v00110 : Fin 5 → Bool := fun i => decide (i = 2 ∨ i = 3)

def v11000 : Fin 5 → Bool := fun i => decide (i = 0 ∨ i = 1)

def v10100 : Fin 5 → Bool := fun i => decide (i = 0 ∨ i = 2)

def clebschX : Set (Fin 5 → Bool) :=
  {v00000, v00011, v01100, v10001, v00110, v11000}

def rowZ : Set (Fin 5 → Bool) := clebschX \ {v00110}

def equivZ (Z : Set (Fin 5 → Bool)) (a b : Fin 5 → Bool) : Prop :=
  ∀ z ∈ Z, clebschAdj a z ↔ clebschAdj b z

def classZ (Z : Set (Fin 5 → Bool)) (x : Fin 5 → Bool) : Set (Fin 5 → Bool) :=
  {v | clebschVertex v ∧ equivZ Z v x}

def claim_1 : Prop :=
  clebschVertex v00011 ∧ clebschVertex v01100 ∧ clebschVertex v00110 ∧
  clebschVertex v10100 ∧ v00011 ≠ v01100 ∧
  v00110 ∈ clebschX ∧ v00110 ≠ v00000 ∧
  ¬ equivZ rowZ v00011 v01100 ∧
  classZ rowZ v00011 = {v00011} ∧
  classZ rowZ v01100 = {v10100} ∧
  ((∀ a ∈ classZ rowZ v00011, ∀ b ∈ classZ rowZ v01100, clebschAdj a b) ∨
   (∀ a ∈ classZ rowZ v00011, ∀ b ∈ classZ rowZ v01100, ¬ clebschAdj a b))

end Audit.A2350s2
