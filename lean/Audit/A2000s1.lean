import Mathlib

set_option autoImplicit false

namespace Audit.A2000s1

def repVals (i : Fin 2) : ZMod 2 := if i = 0 then 0 else 1

noncomputable def principalSize (i : Fin 2) : ℕ := Nat.card ↥(Ideal.span {repVals i})

def sSet (i : Fin 2) (c : Fin 1 → ZMod 2) : Set (Fin 1) :=
  {ℓ | Ideal.span {c ℓ} = Ideal.span {repVals i}}

def mSet (i : Fin 2) : Set (Fin 1) := if i = 0 then Set.univ else ∅

def inI (i j : Fin 2) : Prop :=
  ∀ k : Fin 2, repVals i * repVals k ≠ 0 → repVals j * repVals k ≠ 0

def inJ (i j : Fin 2) : Prop :=
  ∀ k : Fin 2, repVals i * repVals k ≠ 0 →
    ¬ Ideal.span {repVals k} ≤ Ideal.span {repVals j}

def codeWhole (c : Fin 1 → ZMod 2) : Prop := True

def codePerp (v : Fin 1 → ZMod 2) : Prop :=
  ∀ u : Fin 1 → ZMod 2, ∑ ℓ : Fin 1, u ℓ * v ℓ = 0

noncomputable def codeCard : ℕ := Nat.card {c : Fin 1 → ZMod 2 // codeWhole c}

noncomputable def bCard (fam : Fin 2 → Fin 2 → Prop) (codePred : (Fin 1 → ZMod 2) → Prop) : ℕ :=
  Nat.card {c : Fin 1 → ZMod 2 // codePred c ∧
    ∀ i : Fin 2, sSet i c ⊆ {ℓ | ∃ j : Fin 2, fam i j ∧ ℓ ∈ mSet j}}

def claim_1 : Prop :=
  (bCard inI codePerp : ℚ) ^ 2 =
    (∏ i : Fin 2, (principalSize i : ℚ) ^ (2 * Nat.card ↥(mSet i))) /
      (codeCard : ℚ) ^ 2 * (bCard inJ codeWhole : ℚ)

end Audit.A2000s1
