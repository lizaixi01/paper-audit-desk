import Mathlib.Order.Atoms
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9806s2

open Set
open scoped Classical
variable {L E : Type} [CompleteLattice L] [CompleteLattice E]

def atomQ (x : L) : Prop :=
  x ≠ ⊥ ∧ ∀ y, y < x → y = ⊥

def ji (x : L) : Prop :=
  x ≠ ⊥ ∧ ∀ y z, x = y ⊔ z → x = y ∨ x = z

def needs (x : L) : Prop := ji x ∧ ¬ atomQ x

def above (x y : L) : Prop :=
  x < y ∧ ∀ z : L, x < z → z < y → False

def extensionOf (e w : L → E) : Prop :=
  (∃ x : L, ⊥ < x ∧ x < ⊤) ∧
  Function.Injective e ∧ e ⊥ = ⊥ ∧ e ⊤ = ⊤ ∧
  (∀ x y, e (x ⊓ y) = e x ⊓ e y ∧ e (x ⊔ y) = e x ⊔ e y) ∧
  (∀ p, needs p → w p ∉ range e ∧ atomQ (w p) ∧ above (w p) (e p) ∧
     ∀ x, w p ≤ e x ↔ p ≤ x) ∧
  (∀ p q, needs p → needs q → w p = w q → p = q) ∧
  (∀ z : E, z ∈ range e ∨ ∃ p : L, needs p ∧ z = w p)

def tn (T : L → L → L) : Prop :=
  (∀ a b c d, a ≤ c → b ≤ d → T a b ≤ T c d) ∧
  (∀ a b, T a b = T b a) ∧
  (∀ a b c, T a (T b c) = T (T a b) c) ∧ ∀ a, T a ⊤ = a

def semi (T : L → L → L) : Prop :=
  ∀ (a : L) (S : Set L), sSup S ≠ ⊤ → T a (sSup S) = sSup (T a '' S)

def claim_1 : Prop :=
  ∀ (K P : Type) [CompleteLattice K] [CompleteLattice P] [Finite K] [Finite P]
    (e w : K → P) (U : P → P → P) (T : K → K → K),
    extensionOf e w → tn U → semi U → ji (⊤ : K) → tn T →
    (∀ x y, U (e x) (e y) = e (T x y)) →
    ∀ (a : K) (S : Set K), T a (sSup S) = sSup (T a '' S)

end Audit.A9806s2
