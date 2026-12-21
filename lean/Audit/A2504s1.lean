import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s1

def doubleCyclicShift (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (c : (Fin r → ZMod 4) × (Fin s → ZMod 4)) :
    (Fin r → ZMod 4) × (Fin s → ZMod 4) :=
  (fun i => c.1 ⟨(i.val + r - 1) % r, Nat.mod_lt _ hr⟩,
   fun j => c.2 ⟨(j.val + s - 1) % s, Nat.mod_lt _ hs⟩)

def doubleInner {r s : ℕ}
    (c c' : (Fin r → ZMod 4) × (Fin s → ZMod 4)) : ZMod 4 :=
  Finset.sum (Finset.univ : Finset (Fin r)) (fun i => c.1 i * c'.1 i) +
    Finset.sum (Finset.univ : Finset (Fin s)) (fun j => c.2 j * c'.2 j)

def dualDoubleCode {r s : ℕ}
    (C : Set ((Fin r → ZMod 4) × (Fin s → ZMod 4))) :
    Set ((Fin r → ZMod 4) × (Fin s → ZMod 4)) :=
  {c' | ∀ c ∈ C, doubleInner c c' = 0}

def IsDoubleCyclicCode (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (C : Set ((Fin r → ZMod 4) × (Fin s → ZMod 4))) : Prop :=
  (∃ M : Submodule (ZMod 4) ((Fin r → ZMod 4) × (Fin s → ZMod 4)),
    (M : Set ((Fin r → ZMod 4) × (Fin s → ZMod 4))) = C) ∧
  ∀ c ∈ C, doubleCyclicShift r s hr hs c ∈ C

def claim_1 : Prop :=
  ∀ (r s : ℕ) (hr : 0 < r) (hs : 0 < s), Odd r → Odd s →
    ∀ (C : Set ((Fin r → ZMod 4) × (Fin s → ZMod 4))),
      IsDoubleCyclicCode r s hr hs C →
      IsDoubleCyclicCode r s hr hs (dualDoubleCode C)

end Audit.A2504s1
