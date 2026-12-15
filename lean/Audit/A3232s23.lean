import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3232s23

def Spin (N : ℕ) := Fin N → Bool

def reverseSpin (N : ℕ) (s : Spin N) : Spin N :=
  fun i => s ⟨N - 1 - i.val, by omega⟩

def complementSpin {N : ℕ} (s : Spin N) : Spin N :=
  fun i => !(s i)

def alternateSpin {N : ℕ} (s : Spin N) : Spin N :=
  fun i => if i.val % 2 = 0 then s i else !(s i)

def identitySpin {N : ℕ} (s : Spin N) : Spin N := s

def evenOps (N : ℕ) : List (Spin N → Spin N) :=
  [identitySpin, reverseSpin N, complementSpin, alternateSpin,
    fun s => reverseSpin N (alternateSpin s),
    fun s => alternateSpin (reverseSpin N s),
    fun s => reverseSpin N (complementSpin s),
    fun s => alternateSpin (complementSpin s)]

def oddOps (N : ℕ) : List (Spin N → Spin N) :=
  [identitySpin, reverseSpin N, complementSpin, alternateSpin,
    fun s => reverseSpin N (complementSpin s),
    fun s => reverseSpin N (alternateSpin s),
    fun s => complementSpin (alternateSpin s),
    fun s => reverseSpin N (complementSpin (alternateSpin s))]

def symmetryOps (N : ℕ) : List (Spin N → Spin N) :=
  if N % 2 = 0 then evenOps N else oddOps N

def orbit (N : ℕ) (s : Spin N) : Set (Spin N) :=
  {t | ∃ g ∈ symmetryOps N, g s = t}

noncomputable def c_N (N : ℕ) : ℕ :=
  Nat.card (Set.range (orbit N))

def claim_1 : Prop :=
  ∀ N : ℕ, c_N N = 2 ^ (N - 3) + 2 ^ ((N - 1) / 2 - 2 + N % 2)

end Audit.A3232s23
