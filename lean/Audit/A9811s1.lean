import Mathlib.Order.Atoms
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9811s1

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

noncomputable def elementary (A : Set E) (x y : E) : E :=
  if x = ⊤ ∨ y = ⊤ then x ⊓ y else if x = y ∧ x ∈ A then x else ⊥

def kappa (x : E) : Set E :=
  {u | (atomQ u ∨ u = ⊤) ∧ u ≤ x}

noncomputable def restricted (e : L → E) (A : Set E) (x y : L) : E :=
  ⨆ u ∈ kappa (e x), ⨆ v ∈ kappa (e y), elementary A u v

def allowed (e w : L → E) (A : Set E) : Prop :=
  (∀ a ∈ A, atomQ a) ∧
    ∀ p, needs p → p ≠ ⊤ → elementary A (w p) (w p) ≠ ⊥ →
      ∃ u : E, atomQ u ∧ u ≤ e p ∧ u ≠ w p ∧ elementary A u u ≠ ⊥

def family (e w : L → E) : Set (L → L → E) :=
  {U | ∃ A, allowed e w A ∧ U = restricted e A}

def joinOf (S : Set (L → L → E)) (U V W : L → L → E) : Prop :=
  W ∈ S ∧ U ≤ W ∧ V ≤ W ∧ ∀ Z ∈ S, U ≤ Z → V ≤ Z → W ≤ Z

def meetOf (S : Set (L → L → E)) (U V W : L → L → E) : Prop :=
  W ∈ S ∧ W ≤ U ∧ W ≤ V ∧ ∀ Z ∈ S, Z ≤ U → Z ≤ V → Z ≤ W

def claim_1 : Prop :=
  (∀ (K P : Type) [CompleteLattice K] [CompleteLattice P] [Finite K] [Finite P]
    (e w : K → P), extensionOf e w →
      ∀ A B : Set P, allowed e w A → allowed e w B →
        joinOf (family e w) (restricted e A) (restricted e B) (restricted e (A ∪ B))) ∧
  ∃ (K P : Type) (_ : CompleteLattice K) (_ : CompleteLattice P) (_ : Finite K) (_ : Finite P)
    (e w : K → P), extensionOf e w ∧
      ∃ A B : Set P, allowed e w A ∧ allowed e w B ∧
        restricted e (A ∩ B) ∉ family e w

end Audit.A9811s1
