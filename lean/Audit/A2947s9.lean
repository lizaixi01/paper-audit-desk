import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s9

abbrev Iplus {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  b < a ∧ π.symm a < π.symm b ∧ ∃ c : Fin n, a < c ∧ π.symm b < π.symm c

abbrev Aplus {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  a < b ∧ π.symm a < π.symm b ∧ ∃ c : Fin n, b < c ∧ π.symm b < π.symm c

noncomputable def IplusSet {n : ℕ} (π : Equiv.Perm (Fin n)) (y : Fin n) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter (fun x : Fin n => Iplus π y x)

noncomputable def AplusSet {n : ℕ} (π : Equiv.Perm (Fin n)) (y : Fin n) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter (fun x : Fin n => Aplus π x y)

noncomputable def ci {n : ℕ} (π : Equiv.Perm (Fin n)) (y : Fin n) : ℕ :=
  (IplusSet π y).card

noncomputable def ca {n : ℕ} (π : Equiv.Perm (Fin n)) (y : Fin n) : ℕ :=
  (AplusSet π y).card

abbrev rtlMax {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∀ k : Fin n, j < k → π k < π j

noncomputable def rtlPositions {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter (fun j : Fin n => rtlMax π j)

noncomputable def rtlValues {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (rtlPositions π).image π

abbrev inSymMI {n : ℕ} (M I : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  rtlPositions π = I ∧ rtlValues π = M

noncomputable def ciOn {n : ℕ} (M : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    {y : Fin n // y ∉ M} → ℕ :=
  fun y => ci π y.1

noncomputable def caOn {n : ℕ} (M : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    {y : Fin n // y ∉ M} → ℕ :=
  fun y => ca π y.1

def claim_1 : Prop :=
  ∀ (m : ℕ) (M I : Finset (Fin (m + 1))),
    M.card = I.card →
    Fin.last m ∈ M →
    Fin.last m ∈ I →
    ∀ (π σ : Equiv.Perm (Fin (m + 1))),
      inSymMI M I π →
      inSymMI M I σ →
      (ciOn M π = ciOn M σ ↔ π = σ) ∧
      (caOn M π = caOn M σ ↔ π = σ)

end Audit.A2947s9
