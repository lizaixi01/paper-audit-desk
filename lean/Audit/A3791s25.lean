import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s25

open scoped BigOperators

variable {F : Type*} [Field F]

noncomputable def supp {k : ℕ} (v : Fin k → F) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => v i ≠ 0

def Eliminated {k h : ℕ}
    (Gamma : Fin h → Finset (Fin k))
    (c : Fin h → Fin k → F)
    (I : Finset (Fin k)) (J : Finset (Fin h)) : Prop :=
  ∃ (mu : Fin h → F) (w : Fin k → F),
    (∀ j ∈ J, mu j ≠ 0) ∧
    w = ∑ j ∈ J, mu j • c j ∧
    I = J.biUnion Gamma \ supp w

def GeneralPosition {k h : ℕ}
    (Gamma : Fin h → Finset (Fin k))
    (c : Fin h → Fin k → F) : Prop :=
  ∀ (Is : Finset (Fin h)) (Js : Finset (Fin k)),
    (∃ f : {i // i ∈ Is} → {j // j ∈ Js},
      Function.Injective f ∧ ∀ i, (f i).val ∈ Gamma i.val) →
    Matrix.rank (Matrix.submatrix c
      (fun i : {i // i ∈ Is} => i.val)
      (fun j : {j // j ∈ Js} => j.val)) = Is.card

def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] {k h : ℕ}
    (G : Fin h → Finset (Fin k))
    (c : Fin h → Fin k → F)
    (I : Finset (Fin k)) (J : Finset (Fin h)),
    (∀ j, supp (c j) = G j) →
    GeneralPosition G c →
    Eliminated G c I J →
    ∀ I' ⊆ I,
      I'.card < (I'.biUnion fun i => J.filter fun j => i ∈ G j).card

end Audit.A3791s25
