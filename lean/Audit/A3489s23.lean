import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s23

def revSpin (N : ℕ) (s : Fin N → Bool) : Fin N → Bool :=
  fun i => s (Fin.rev i)

def complementSpin (N : ℕ) (s : Fin N → Bool) : Fin N → Bool :=
  fun i => !(s i)

def alternateSpin (N : ℕ) (s : Fin N → Bool) : Fin N → Bool :=
  fun i => if i.val % 2 = 0 then !(s i) else s i

def composeSpin {N : ℕ}
    (f g : (Fin N → Bool) → (Fin N → Bool)) :
    (Fin N → Bool) → (Fin N → Bool) :=
  fun s => f (g s)

def groupElements (N : ℕ) :
    List ((Fin N → Bool) → (Fin N → Bool)) :=
  let i : (Fin N → Bool) → (Fin N → Bool) := fun s => s
  let r : (Fin N → Bool) → (Fin N → Bool) := revSpin N
  let c : (Fin N → Bool) → (Fin N → Bool) := complementSpin N
  let a : (Fin N → Bool) → (Fin N → Bool) := alternateSpin N
  if N % 2 = 0 then
    [i, r, c, a, composeSpin r a, composeSpin a r,
      composeSpin r c, composeSpin a c]
  else
    [i, r, c, a, composeSpin r c, composeSpin r a,
      composeSpin c a, composeSpin r (composeSpin c a)]

def fixedCount (N : ℕ)
    (g : (Fin N → Bool) → (Fin N → Bool)) : ℕ :=
  ((Finset.univ : Finset (Fin N → Bool)).filter
    (fun s => ∀ j : Fin N, g s j = s j)).card

def cN (N : ℕ) : ℕ :=
  ((groupElements N).map (fun g => fixedCount N g)).sum / 8

def claim_1 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    (cN N : ℝ) =
      Real.rpow 2 ((N : ℝ) - 3) +
        Real.rpow 2 (((N : ℝ) - 1) / 2 - 2 + ((N % 2 : ℕ) : ℝ))

end Audit.A3489s23
