import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4369s2

open Set

def coreSet (L : Type) [PartialOrder L] [BoundedOrder L] : Set L :=
  {a | IsAtom a ∨ a = ⊥ ∨ a = ⊤}

abbrev Core (L : Type) [PartialOrder L] [BoundedOrder L] := ↥(coreSet L)

def coreTNorm {L : Type} [PartialOrder L] [BoundedOrder L] (T : Core L → Core L → Core L) : Prop :=
  (∀ a b c d : Core L, a.val ≤ b.val → c.val ≤ d.val → (T a c).val ≤ (T b d).val) ∧
  (∀ a b, T a b = T b a) ∧
  (∀ a b c, T (T a b) c = T a (T b c)) ∧
  (∀ a, T a ⟨⊤, Or.inr (Or.inr rfl)⟩ = a)

def tNorm {L : Type} [PartialOrder L] [BoundedOrder L] (T : L → L → L) : Prop :=
  (∀ a b c d, a ≤ b → c ≤ d → T a c ≤ T b d) ∧
  (∀ a b, T a b = T b a) ∧
  (∀ a b c, T (T a b) c = T a (T b c)) ∧
  (∀ a, T a ⊤ = a)

def generatedValues {L : Type} [PartialOrder L] [BoundedOrder L]
    (T : Core L → Core L → Core L) (x y : L) : Set L :=
  {z | ∃ a b : Core L, a.val ≠ ⊥ ∧ a.val ≤ x ∧ b.val ≠ ⊥ ∧ b.val ≤ y ∧ z = (T a b).val}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [IsAtomistic L],
    (∃ m : L, ⊥ < m ∧ m < ⊤) →
    ∀ T : Core L → Core L → Core L, coreTNorm T →
      ∃ U : L → L → L, (∀ x y, IsLUB (generatedValues T x y) (U x y)) ∧ tNorm U

end Audit.A4369s2
