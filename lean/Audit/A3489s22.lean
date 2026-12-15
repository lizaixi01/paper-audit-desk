import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s22

def spinSeq (N : ℕ) : Type := Fin N → ℤ

def isSpinSeq {N : ℕ} (s : spinSeq N) : Prop :=
  ∀ i : Fin N, s i = 1 ∨ s i = -1

def idOp (N : ℕ) : spinSeq N → spinSeq N :=
  fun s => s

def rOp (N : ℕ) : spinSeq N → spinSeq N :=
  fun s i => s (Fin.rev i)

def cOp (N : ℕ) : spinSeq N → spinSeq N :=
  fun s i => - s i

def aOp (N : ℕ) : spinSeq N → spinSeq N :=
  fun s i => if Even i.val then - s i else s i

def rcOp (N : ℕ) : spinSeq N → spinSeq N :=
  fun s => rOp N (cOp N s)

def raOp (N : ℕ) : spinSeq N → spinSeq N :=
  fun s => rOp N (aOp N s)

def caOp (N : ℕ) : spinSeq N → spinSeq N :=
  fun s => cOp N (aOp N s)

def rcaOp (N : ℕ) : spinSeq N → spinSeq N :=
  fun s => rOp N (cOp N (aOp N s))

noncomputable def fixCard (N : ℕ) (op : spinSeq N → spinSeq N) : ℕ :=
  Nat.card {s : spinSeq N // isSpinSeq s ∧ op s = s}

def claim_1 : Prop :=
  ∀ N : ℕ, Odd N →
    (Odd ((N - 1) / 2) →
      (1 / 8 : ℚ) * ((fixCard N (idOp N) : ℚ) + (fixCard N (rOp N) : ℚ) +
          (fixCard N (raOp N) : ℚ)) =
        (2 : ℚ) ^ (N - 3) + (2 : ℚ) ^ ((N - 1) / 2 - 1) ∧
      fixCard N (idOp N) = 2 ^ N ∧
      fixCard N (rOp N) = 2 * 2 ^ ((N - 1) / 2) ∧
      fixCard N (raOp N) = 2 * 2 ^ ((N - 1) / 2) ∧
      fixCard N (cOp N) = 0 ∧
      fixCard N (aOp N) = 0 ∧
      fixCard N (rcOp N) = 0 ∧
      fixCard N (caOp N) = 0 ∧
      fixCard N (rcaOp N) = 0) ∧
    (Even ((N - 1) / 2) →
      (1 / 8 : ℚ) * ((fixCard N (idOp N) : ℚ) + (fixCard N (rOp N) : ℚ) +
          (fixCard N (rcaOp N) : ℚ)) =
        (2 : ℚ) ^ (N - 3) + (2 : ℚ) ^ ((N - 1) / 2 - 1) ∧
      fixCard N (idOp N) = 2 ^ N ∧
      fixCard N (rOp N) = 2 * 2 ^ ((N - 1) / 2) ∧
      fixCard N (rcaOp N) = 2 * 2 ^ ((N - 1) / 2) ∧
      fixCard N (cOp N) = 0 ∧
      fixCard N (aOp N) = 0 ∧
      fixCard N (rcOp N) = 0 ∧
      fixCard N (raOp N) = 0 ∧
      fixCard N (caOp N) = 0)

end Audit.A3489s22
