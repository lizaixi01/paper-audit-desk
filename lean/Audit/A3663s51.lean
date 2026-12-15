import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s51

def HasLoc (F : Type) [Field F] (n k : Nat) (pts : Fin n → Fin k → F) (i : Fin n) (r : Nat) : Prop :=
  ∃ R : Finset (Fin n), R.card = r ∧ i ∉ R ∧ ∃ coeff : Fin n → F,
    pts i = ∑ j ∈ R, coeff j • pts j

def LocEq (F : Type) [Field F] (n k : Nat) (pts : Fin n → Fin k → F) (i : Fin n) (r : Nat) : Prop :=
  HasLoc F n k pts i r ∧ ∀ s : Nat, s < r → ¬ HasLoc F n k pts i s

def LocGt (F : Type) [Field F] (n k : Nat) (pts : Fin n → Fin k → F) (i : Fin n) (r : Nat) : Prop :=
  ∀ s : Nat, s ≤ r → ¬ HasLoc F n k pts i s

def Wt (F : Type) [Field F] [DecidableEq F] (n k : Nat) (pts : Fin n → Fin k → F) (x : Fin k → F) : Nat :=
  (Finset.univ.filter fun i : Fin n => (∑ j : Fin k, pts i j * x j) ≠ 0).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k d r : Nat)
    (pts : Fin n → Fin k → F),
    d < r + 3 → r ∣ k → r < k → n = k + k / r + d - 2 →
    (∀ x : Fin k → F, x ≠ 0 → d ≤ Wt F n k pts x) →
    (∃ x : Fin k → F, x ≠ 0 ∧ Wt F n k pts x = d) →
    (∃ I : Finset (Fin n), I.card = k ∧
      (∀ i ∈ I, ∃ j : Fin k, pts i = Pi.single j 1) ∧
      LinearIndependent F (fun i : I => pts i.val) ∧
      ∀ i ∈ I, ∃ s : Nat, s ≤ r ∧ HasLoc F n k pts i s) →
    ∃ I C' C'' : Finset (Fin n),
      Disjoint I C' ∧ Disjoint I C'' ∧ Disjoint C' C'' ∧
      I ∪ C' ∪ C'' = Finset.univ ∧
      (∀ i ∈ I ∪ C', LocEq F n k pts i r) ∧
      (∀ i ∈ C'', LocGt F n k pts i r)

end Audit.A3663s51
