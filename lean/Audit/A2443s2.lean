import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2443s2

def fOne (x : ZMod 7) : ZMod 7 := x ^ 5 + x ^ 2

def delta (a b : ZMod 7) : Nat :=
  Fintype.card {x : ZMod 7 // fOne (x + a) - fOne x = b}

def omega (i : Nat) : Nat :=
  ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter
    (fun ab => delta ab.1 ab.2 = i)).card

def diffUniformity : Nat :=
  (Finset.univ.filter (fun ab : ZMod 7 × ZMod 7 => ab.1 ≠ 0)).sup
    (fun ab => delta ab.1 ab.2)

def spectrumEntries : List (Nat × Nat) :=
  List.filter (fun e => e.2 ≠ 0)
    (List.map (fun i => (i, omega i)) (List.range 8))

def claim_1 : Prop :=
  diffUniformity = 2 ∧
  spectrumEntries = [(0, 18), (1, 12), (2, 18), (7, 1)]

end Audit.A2443s2
