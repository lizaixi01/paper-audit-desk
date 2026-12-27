import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s4

def p4IntBinom (u r : ℤ) : ℂ :=
  if 0 ≤ r ∧ r ≤ u then (Nat.choose u.toNat r.toNat : ℂ) else 0

def p4ParitySign (z : ℤ) : ℂ :=
  if z % 2 = 0 then 1 else -1

def p4Q1 {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter
    (fun w : Fin n => σ.symm w < σ.symm v ∧ w < v)

def p4Q2 {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter
    (fun w : Fin n => σ.symm w < σ.symm v ∧ v < w)

def p4Q3 {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter
    (fun w : Fin n => σ.symm v < σ.symm w ∧ v < w)

def p4Q4 {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter
    (fun w : Fin n => σ.symm v < σ.symm w ∧ w < v)

def p4Excess {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) : ℤ :=
  ((p4Q4 σ v).card : ℤ) - ((p4Q2 σ v).card : ℤ)

def p4IsFixedPoint {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) : Prop :=
  (p4Q2 σ v).card = (p4Q4 σ v).card

def p4IsExcedanceTop {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) : Prop :=
  (p4Q2 σ v).card < (p4Q4 σ v).card

def p4IsSkewStrongFixed {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) : Prop :=
  p4Q1 σ v = ∅ ∧ p4Q3 σ v = ∅

def p4SSF {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  ((Finset.univ : Finset (Fin n)).filter
    (fun v : Fin n => (p4Q1 σ v).card = 0 ∧ (p4Q3 σ v).card = 0)).image
      (fun v : Fin n => (v.val : ℤ) + 1)

def p4ExactExcessCount (k : ℤ) (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter
    (fun v : Fin n => p4Excess σ v = k)).card

def p4FixedPointCount (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter
    (fun v : Fin n => (p4Q2 σ v).card = (p4Q4 σ v).card)).card

def p4ExcedanceTopCount (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter
    (fun v : Fin n => (p4Q2 σ v).card < (p4Q4 σ v).card)).card

noncomputable def p4PatternCount (m n : ℕ)
    (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card ({ α : Fin m → Fin n //
    StrictMono α ∧
      ∀ i j : Fin m, τ (α i) < τ (α j) ↔ π i < π j })

def p4CoeffExcK (k : ℤ) (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  p4ParitySign ((n : ℤ) - k - 1) *
    (p4SSF σ).sum (fun x : ℤ =>
      p4IntBinom ((n : ℤ) - 1) (x - k - 1))

def p4CoeffFix (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  p4ParitySign ((n : ℤ) - 1) *
    (p4SSF σ).sum (fun x : ℤ =>
      p4IntBinom ((n : ℤ) - 1) (x - 1))

def p4CoeffExc (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  p4ParitySign ((n : ℤ) - 2) *
    (p4SSF σ).sum (fun x : ℤ =>
      p4IntBinom ((n : ℤ) - 2) (x - 2))

noncomputable def p4EvalK (k : ℤ) (N : ℕ) (τ : Equiv.Perm (Fin N)) : ℂ :=
  (Finset.range (N + 1)).sum (fun m : ℕ =>
    (Finset.univ : Finset (Equiv.Perm (Fin m))).sum
      (fun π : Equiv.Perm (Fin m) =>
        p4CoeffExcK k m π * (p4PatternCount m N π τ : ℂ)))

noncomputable def p4EvalFix (N : ℕ) (τ : Equiv.Perm (Fin N)) : ℂ :=
  (Finset.range (N + 1)).sum (fun m : ℕ =>
    (Finset.univ : Finset (Equiv.Perm (Fin m))).sum
      (fun π : Equiv.Perm (Fin m) =>
        p4CoeffFix m π * (p4PatternCount m N π τ : ℂ)))

noncomputable def p4EvalExc (N : ℕ) (τ : Equiv.Perm (Fin N)) : ℂ :=
  (Finset.range (N + 1)).sum (fun m : ℕ =>
    (Finset.univ : Finset (Equiv.Perm (Fin m))).sum
      (fun π : Equiv.Perm (Fin m) =>
        p4CoeffExc m π * (p4PatternCount m N π τ : ℂ)))

def claim_1 : Prop :=
  (∀ (k : ℤ) (N : ℕ) (τ : Equiv.Perm (Fin N)),
    (p4ExactExcessCount k N τ : ℂ) = p4EvalK k N τ) ∧
  (∀ (N : ℕ) (τ : Equiv.Perm (Fin N)),
    (p4FixedPointCount N τ : ℂ) = p4EvalFix N τ) ∧
  (∀ (N : ℕ) (τ : Equiv.Perm (Fin N)),
    (p4ExcedanceTopCount N τ : ℂ) = p4EvalExc N τ)

end Audit.A2947s4
