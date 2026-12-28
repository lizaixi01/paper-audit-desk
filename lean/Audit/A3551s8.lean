import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s8

abbrev Ksub (n j : ℕ) : Type := {s : Finset (Fin n) // s.card = j}

def octahedronVector (n j : ℕ) (φ : Fin j × Bool → Fin n) : Ksub n j → ℤ :=
  fun e =>
    ∑ x : Fin j → Bool,
      if e.1 = Finset.univ.image (fun i : Fin j => φ (i, x i)) then
        (-1 : ℤ) ^ (∑ i : Fin j, if x i then (1 : ℕ) else 0)
      else
        0

def IsOctahedron (n j : ℕ) (v : Ksub n j → ℤ) : Prop :=
  ∃ φ : Fin j × Bool → Fin n,
    Function.Injective φ ∧ v = octahedronVector n j φ

def IsNull (n j : ℕ) (J : Ksub n j → ℤ) : Prop :=
  ∀ f : Finset (Fin n), f.card + 1 = j →
    (∑ e : Ksub n j, if f ⊆ e.1 ∧ f ≠ e.1 then J e else 0) = 0

def Octahedra (n j : ℕ) : Set (Ksub n j → ℤ) :=
  {v | IsOctahedron n j v}

def NullVectors (n j : ℕ) : Set (Ksub n j → ℤ) :=
  {J | IsNull n j J}

def claim_1 : Prop :=
  ∀ n j : ℕ, 1 ≤ j →
    ((AddSubgroup.closure (Octahedra n j)) : Set (Ksub n j → ℤ))
      = NullVectors n j

end Audit.A3551s8
