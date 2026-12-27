import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s10

def RTLMaxFin {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun p : Fin n =>
    (Finset.univ.filter (fun q : Fin n => p < q ∧ π p < π q)).card = 0)

def RTLMaxPositions {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (RTLMaxFin π).image (fun p : Fin n => p.val + 1)

def RTLMaxValues {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (RTLMaxFin π).image (fun p : Fin n => (π p).val + 1)

def NonInvPairs {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter (fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ π (ij.1) < π (ij.2))).image
    (fun ij : Fin n × Fin n =>
      ((π (ij.1)).val + 1, (π (ij.2)).val + 1))

def IPlus {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter (fun t : (Fin n × Fin n) × Fin n =>
    (t.1).1 < (t.1).2 ∧ (t.1).2 < t.2 ∧
    π ((t.1).2) < π ((t.1).1) ∧ π ((t.1).1) < π t.2)).image
    (fun t : (Fin n × Fin n) × Fin n =>
      ((π ((t.1).1)).val + 1, (π ((t.1).2)).val + 1))

def APlus {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter (fun t : (Fin n × Fin n) × Fin n =>
    (t.1).1 < (t.1).2 ∧ (t.1).2 < t.2 ∧
    π ((t.1).1) < π ((t.1).2) ∧ π ((t.1).2) < π t.2)).image
    (fun t : (Fin n × Fin n) × Fin n =>
      ((π ((t.1).1)).val + 1, (π ((t.1).2)).val + 1))

def AMinus {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  (NonInvPairs π).filter (fun p : ℕ × ℕ => p ∉ APlus π)

def ciVal {n : ℕ} (π : Equiv.Perm (Fin n)) (y : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun x : ℕ => (y, x) ∈ IPlus π)).card

def caVal {n : ℕ} (π : Equiv.Perm (Fin n)) (y : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun x : ℕ => (x, y) ∈ APlus π)).card

def InSymNMI (n : ℕ) (M I : Finset ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  RTLMaxPositions π = I ∧ RTLMaxValues π = M

def SymMI (n : ℕ) (M I : Finset ℕ) : Type :=
  {π : Equiv.Perm (Fin n) // InSymNMI n M I π}

def claim_1 : Prop :=
  ∀ (n : ℕ) (M I : Finset ℕ),
    M ⊆ Finset.Icc 1 n →
    I ⊆ Finset.Icc 1 n →
    M.card = I.card →
    n ∈ M ∩ I →
    ∃ ψ : SymMI n M I → SymMI n M I,
      (∀ x : SymMI n M I, ψ (ψ x) = x) ∧
      (∀ x : SymMI n M I,
        (∀ y : ℕ, y ∈ Finset.Icc 1 n → y ∉ M →
          caVal (x.1) y = ciVal ((ψ x).1) y ∧
          ciVal (x.1) y = caVal ((ψ x).1) y) ∧
        (AMinus ((ψ x).1)).card = (AMinus (x.1)).card)

end Audit.A2947s10
