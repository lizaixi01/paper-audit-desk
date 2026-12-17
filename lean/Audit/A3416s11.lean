import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s11

abbrev CodeNode (k r : ℕ) := Fin k ⊕ Fin r

def checkEntry {E : Type} [Field E] {k r : ℕ} (M : Matrix (Fin r) (Fin k) E)
    (i : Fin r) (j : CodeNode k r) : E :=
  j.elim (M i) (fun p => if i = p then 1 else 0)

def satisfiesChecks {E : Type} [Field E] {k r : ℕ} (M : Matrix (Fin r) (Fin k) E)
    (x : CodeNode k r → E) : Prop :=
  ∀ i : Fin r, ∑ j : CodeNode k r, checkEntry M i j * x j = 0

def isMDS {E : Type} [Field E] {k r : ℕ} (M : Matrix (Fin r) (Fin k) E) : Prop :=
  ∀ (J : Finset (CodeNode k r)), J.card = k →
  ∀ x y, satisfiesChecks M x → satisfiesChecks M y →
    (∀ j ∈ J, x j = y j) → x = y

def dualWord {E : Type} [Field E] {k r : ℕ} (M : Matrix (Fin r) (Fin k) E)
    (w : CodeNode k r → E) : Prop :=
  ∃ z : Fin r → E, ∀ j : CodeNode k r, w j = ∑ i : Fin r, z i * checkEntry M i j

def optimalLinearRepair (F : Type) {E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {k r : ℕ} (M : Matrix (Fin r) (Fin k) E) : Prop :=
  let l := Module.finrank F E
  ∀ erased : CodeNode k r,
    ∃ w : Fin l → CodeNode k r → E,
      (∀ i, dualWord M (w i)) ∧
      Submodule.span F (Set.range (fun i => w i erased)) = ⊤ ∧
      r * (∑ j ∈ Finset.univ.erase erased,
        Module.finrank F (Submodule.span F (Set.range (fun i => w i j)))) = (k+r-1)*l

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Algebra F E] [FiniteDimensional F E],
    ∀ (k r : ℕ) (M : Matrix (Fin (r+2)) (Fin (k+1)) E),
      (∀ j, M 0 j = 1) → (∀ j, M 1 j ≠ 0) →
      isMDS M → optimalLinearRepair F M →
      let α : Fin k → E := fun j => M 1 j.castSucc / M 1 (Fin.last k)
      ∀ j : Fin k, α j ∉ IntermediateField.adjoin F {a : E | ∃ i : Fin k, i ≠ j ∧ a = α i}

end Audit.A3416s11
