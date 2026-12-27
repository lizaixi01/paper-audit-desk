import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s5

def Q1 {n : ℕ} (p : Equiv.Perm (Fin n)) (j : Fin n) : Set (Fin n) :=
  {y : Fin n | ∃ i : Fin n, j < i ∧ p j < y ∧ p i = y}

def Q2 {n : ℕ} (p : Equiv.Perm (Fin n)) (j : Fin n) : Set (Fin n) :=
  {y : Fin n | ∃ i : Fin n, i < j ∧ p j < y ∧ p i = y}

def Q3 {n : ℕ} (p : Equiv.Perm (Fin n)) (j : Fin n) : Set (Fin n) :=
  {y : Fin n | ∃ i : Fin n, i < j ∧ y < p j ∧ p i = y}

def Q4 {n : ℕ} (p : Equiv.Perm (Fin n)) (j : Fin n) : Set (Fin n) :=
  {y : Fin n | ∃ i : Fin n, j < i ∧ y < p j ∧ p i = y}

def IsStrongFixed {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) : Prop :=
  Q2 p (p.symm x) = ∅ ∧ Q4 p (p.symm x) = ∅

def IsSkewStrongFixed {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) : Prop :=
  Q1 p (p.symm x) = ∅ ∧ Q3 p (p.symm x) = ∅

def StrongFixedSet {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n) :=
  {x : Fin n | IsStrongFixed p x}

def SkewStrongFixedSet {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n) :=
  {x : Fin n | IsSkewStrongFixed p x}

noncomputable def sfix {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card ({x : Fin n // x ∈ StrongFixedSet p})

noncomputable def ssfix {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card ({x : Fin n // x ∈ SkewStrongFixedSet p})

noncomputable def patternCount {k n : ℕ}
    (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card ({a : Fin k → Fin n //
    StrictMono a ∧
      ∀ i j : Fin k, p i < p j ↔ q (a i) < q (a j)})

def signCoeff (k : ℕ) : ℂ :=
  if k = 0 then (-1 : ℂ) else (-1 : ℂ) ^ (k - 1)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (q : Equiv.Perm (Fin n)),
    (sfix q : ℂ) =
      Finset.sum (Finset.range (n + 1)) (fun k =>
        Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin k))) (fun p =>
          signCoeff k * (ssfix p : ℂ) * (patternCount p q : ℂ)))

end Audit.A2947s5
