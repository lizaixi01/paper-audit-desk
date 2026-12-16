import Mathlib.Data.EReal.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s2

def opLaws {L : Type} [Lattice L] (u : L → L → L) : Prop :=
  (∀ x y, u x y = u y x) ∧ (∀ x y z, u (u x y) z = u x (u y z)) ∧
  (∀ y, Monotone (fun x => u x y)) ∧ (∀ x, Monotone (u x))

def edgeNorm {L : Type} [Lattice L] (u : L → L → L) (e : L) : Prop :=
  opLaws u ∧ ∀ x, u x e = x

def nullAt {L : Type} [Lattice L] [BoundedOrder L] (u : L → L → L) (a : L) : Prop :=
  opLaws u ∧ (∀ x, x ≤ a → u x ⊥ = x) ∧ (∀ x, a ≤ x → u x ⊤ = x)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (u : L → L → L),
    (edgeNorm u ⊤ ↔ nullAt u ⊥) ∧ (edgeNorm u ⊥ ↔ nullAt u ⊤)

end Audit.A5169s2
