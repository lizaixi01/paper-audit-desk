import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2431s1

def meshNr12Shading : Finset (ℕ × ℕ) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)}

def meshNr12InBox (n : ℕ) (π : Equiv.Perm (Fin n)) (i j k : Fin n) (a b : ℕ) : Prop :=
  (if a = 0 then k < i else if a = 1 then i < k ∧ k < j else j < k) ∧
  (if b = 0 then π k < π i else if b = 1 then π i < π k ∧ π k < π j else π j < π k)

def meshNr12Occ (n : ℕ) (π : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ π i < π j ∧
  ∀ ab ∈ meshNr12Shading, ∀ k : Fin n, ¬ meshNr12InBox n π i j k ab.1 ab.2

noncomputable def meshNr12Count (n : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  Set.ncard {p : Fin n × Fin n | meshNr12Occ n π p.1 p.2}

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Set.ncard {π : Equiv.Perm (Fin n) | meshNr12Count n π = Nat.factorial (n - 1)}
      = Nat.factorial (n - 1) ∧
    Set.ncard {π : Equiv.Perm (Fin n) | meshNr12Count n π = 0}
      = Nat.factorial n - Nat.factorial (n - 1)

end Audit.A2431s1
