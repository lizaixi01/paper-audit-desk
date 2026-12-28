import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s28

def cycleAdj (m r : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j =>
    if (j.val + 1) % m = i.val then
      if j.val < r then -1 else 1
    else if (i.val + 1) % m = j.val then
      if i.val < r then -1 else 1
    else 0

def kron {α β γ δ : Type} (A : Matrix α γ ℤ) (B : Matrix β δ ℤ) :
    Matrix (α × β) (γ × δ) ℤ :=
  fun x y => A x.1 y.1 * B x.2 y.2

def cartProdAdj {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℤ) (B : Matrix β β ℤ) :
    Matrix (α × β) (α × β) ℤ :=
  fun x y =>
    if x.2 = y.2 then A x.1 y.1
    else if x.1 = y.1 then B x.2 y.2
    else 0

def graphLaplacian {α : Type} [DecidableEq α]
    (A : Matrix α α ℤ) (d : α → ℤ) : Matrix α α ℤ :=
  fun i j => (if i = j then d i else 0) - A i j

def toroidalAdj (m n r1 r2 : ℕ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ :=
  cartProdAdj (cycleAdj m r1) (cycleAdj n r2)

def toroidalLaplacian (m n r1 r2 : ℕ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ :=
  graphLaplacian (toroidalAdj m n r1 r2) (fun _ => 4)

def claim_1 : Prop :=
  ∀ (m n r1 r2 : ℕ), 3 ≤ m → 3 ≤ n → r1 ≤ m → r2 ≤ n →
    (toroidalAdj m n r1 r2 =
      kron (cycleAdj m r1) (1 : Matrix (Fin n) (Fin n) ℤ) +
        kron (1 : Matrix (Fin m) (Fin m) ℤ) (cycleAdj n r2)) ∧
    (toroidalLaplacian m n r1 r2 =
      (4 : ℤ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ) -
        kron (cycleAdj m r1) (1 : Matrix (Fin n) (Fin n) ℤ) -
        kron (1 : Matrix (Fin m) (Fin m) ℤ) (cycleAdj n r2))

end Audit.A3636s28
