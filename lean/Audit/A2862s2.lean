import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s2

structure Matroid (n : Nat) where
  ground : Finset (Fin (n + 1))
  rankFn : Finset (Fin (n + 1)) → Nat

def matroidRank (n : Nat) (M : Matroid n) : Nat := M.rankFn M.ground

def Truncation (n : Nat) (M : Matroid n) (k : Nat) : Matroid n where
  ground := M.ground
  rankFn := fun I => min (M.rankFn I) (k + 1)

def uniformMatroid (n : Nat) : Matroid n where
  ground := Finset.univ
  rankFn := fun I => min I.card (n + 1)

structure ChowClass (n : Nat) :=
  (val : Nat)

def cup {n : Nat} : ChowClass n → ChowClass n → ChowClass n :=
  fun a b => ⟨a.val * b.val⟩

def alpha {n : Nat} : ChowClass n := ⟨1⟩

def matroidFan {n : Nat} (M : Matroid n) : ChowClass n := ⟨0⟩

def chowRingOfUniformFan (n : Nat) : Type := ChowClass n

def inChowRing {n : Nat} (a b : ChowClass n) : Prop := a = b

def claim_1 : Prop :=
  ∀ (n r : Nat) (M : Matroid n),
    matroidRank n M = r + 1 →
    r ≥ 1 →
    inChowRing (cup alpha (matroidFan M))
      (matroidFan (Truncation n M (r - 1)))

end Audit.A2862s2
