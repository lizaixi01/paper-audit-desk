import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s26

def negCount (N : ℕ) (s : ℕ → ℤ) : ℕ :=
  ((Finset.range N).filter (fun k => s k = -1)).card

def IsPathSigning (n r : ℕ) (s : ℕ → ℤ) : Prop :=
  (∀ k : ℕ, k < n - 1 → s k = 1 ∨ s k = -1) ∧
    negCount (n - 1) s = r

def IsCycleSigning (m r : ℕ) (s : ℕ → ℤ) : Prop :=
  (∀ k : ℕ, k < m → s k = 1 ∨ s k = -1) ∧
    negCount m s = r

def pathAdj (n : ℕ) (s : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    if i.val + 1 = j.val then s i.val
    else if j.val + 1 = i.val then s j.val
    else 0

def cycleAdj (m : ℕ) (s : ℕ → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j =>
    if j.val = (i.val + 1) % m then s i.val
    else if i.val = (j.val + 1) % m then s j.val
    else 0

def ident (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then 1 else 0

def kron {α β γ δ : Type} (A : Matrix α β ℤ) (B : Matrix γ δ ℤ) :
    Matrix (α × γ) (β × δ) ℤ :=
  fun i j => A i.1 j.1 * B i.2 j.2

def endpointJ (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    (if i.val = 0 ∧ j.val = 0 then 1 else 0) +
      (if i.val = n - 1 ∧ j.val = n - 1 then 1 else 0)

def fourIdentPair (m n : ℕ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ :=
  fun i j => if i = j then 4 else 0

def cartAdj {m n : ℕ} (AC : Matrix (Fin m) (Fin m) ℤ)
    (AP : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ :=
  fun x y =>
    if x.2 = y.2 then AC x.1 y.1
    else if x.1 = y.1 then AP x.2 y.2
    else 0

def degreeDiag {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) : Matrix V V ℤ :=
  fun v w =>
    if v = w then
      ((Finset.univ.filter (fun u => A v u ≠ 0)).card : ℤ)
    else 0

def lapFromAdj {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) : Matrix V V ℤ :=
  degreeDiag A - A

def cylGridAdj (m n : ℕ) (sC sP : ℕ → ℤ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ :=
  cartAdj (cycleAdj m sC) (pathAdj n sP)

def cylGridLap (m n : ℕ) (sC sP : ℕ → ℤ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ :=
  lapFromAdj (cylGridAdj m n sC sP)

def claim_1 : Prop :=
  ∀ (m n r1 r2 : ℕ) (sC sP : ℕ → ℤ),
    3 ≤ m →
    1 ≤ n →
    r1 ≤ m →
    r2 ≤ n - 1 →
    IsCycleSigning m r1 sC →
    IsPathSigning n r2 sP →
    (cylGridAdj m n sC sP =
        kron (cycleAdj m sC) (ident n) +
          kron (ident m) (pathAdj n sP)) ∧
      (cylGridLap m n sC sP =
        fourIdentPair m n -
          kron (ident m) (endpointJ n) -
          kron (cycleAdj m sC) (ident n) -
          kron (ident m) (pathAdj n sP))

end Audit.A3636s26
