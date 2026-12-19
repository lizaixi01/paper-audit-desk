import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s10

variable {L : Type} [CompleteLattice L]

def keepsSup (f : L → L) : Prop :=
  ∀ S : Set L, S.Nonempty → f (sSup S) = sSup (f '' S)

-- On fixed points the intrinsic meet of x,y is f (x ⊓ y).
def imageLaw (f : L → L) : Prop :=
  ∀ x, f x = x → ∀ S : Set L, S.Nonempty → (∀ y ∈ S, f y = y) →
    f (x ⊓ sSup S) = sSup ((fun y => f (x ⊓ y)) '' S)

def mapping (f : L → L) : Prop :=
  f ⊤ = ⊤ ∧ (∀ x, f x ≤ x) ∧ (∀ x, f (f x) = f x) ∧ keepsSup f ∧ imageLaw f

def completeTop (L : Type) [CompleteLattice L] : Prop :=
  ∀ S : Set L, (⊤ : L) = sSup S → ⊤ ∈ S

noncomputable def spike (x : L) : L := by
  classical exact if x = ⊤ then x else ⊥

noncomputable def induced (f : L → L) (x y : L) : L := by
  classical exact if x = ⊤ ∨ y = ⊤ then x ⊓ y else f x ⊓ f y

def leftNorm (T : L → L → L) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, Monotone (T x)) ∧ (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧ ∀ x, keepsSup (T x)

def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L],
    (completeTop L → mapping (spike : L → L) ∧
      ∃ f : L → L, mapping f ∧ leftNorm (induced f)) ∧
    ((∀ x : L, keepsSup (fun y => x ⊓ y)) → mapping (id : L → L))

end Audit.A4765s10
