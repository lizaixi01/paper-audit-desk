import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3232s23

def revOp (N : ℕ) (s : Fin N → Bool) : Fin N → Bool :=
  fun i => s i.rev

def compOp (N : ℕ) (s : Fin N → Bool) : Fin N → Bool :=
  fun i => Bool.not (s i)

def altOp (N : ℕ) (s : Fin N → Bool) : Fin N → Bool :=
  fun i => if i.val % 2 = 0 then Bool.not (s i) else s i

def symOps (N : ℕ) : List ((Fin N → Bool) → (Fin N → Bool)) :=
  [id, revOp N, compOp N, altOp N,
    revOp N ∘ compOp N, revOp N ∘ altOp N, compOp N ∘ altOp N,
    revOp N ∘ compOp N ∘ altOp N]

def orbit (N : ℕ) (s : Fin N → Bool) : Finset (Fin N → Bool) :=
  ((symOps N).map (fun g => g s)).toFinset

def numClasses (N : ℕ) : ℕ :=
  (Finset.univ.image (orbit N)).card

def claim_1 : Prop :=
  ∀ N : ℕ, numClasses N = 2 ^ (N - 3) + 2 ^ ((N - 1) / 2 - 2 + N % 2)

end Audit.A3232s23
