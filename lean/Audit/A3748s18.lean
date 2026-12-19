import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s18

open Finset
open scoped Classical

noncomputable def support {F I : Type} [Field F] [Fintype I] (c : I → F) :=
  univ.filter (fun i => c i ≠ 0)

def isKCore {F I : Type} [Field F] [Fintype I] (L : Submodule F (I → F))
    (S : Finset I) : Prop := ∀ v ∈ L, ¬ support v ⊆ S

def blockFamily {I : Type} {t : ℕ} (P : Fin t → Finset I) (r : ℕ) : Prop :=
  (∀ i, (P i).card = r+1) ∧ Pairwise (fun i j => Disjoint (P i) (P j))

def uniformValues {F I : Type} [Field F] (u : I → F) : Prop :=
  ∀ x y, u x ≠ 0 → u y ≠ 0 → u x = u y

def uniqueValues {F I : Type} [Field F] (u : I → F) : Prop :=
  ∀ x y, u x ≠ 0 → u y ≠ 0 → u x = u y → x = y

def misses {I : Type} [DecidableEq I] (P Q S : Finset I) (a : ℕ) : Prop :=
  (P ∩ Q ∩ S).card < a ∨ ((P ∩ Q ∩ S).card = a ∧ ¬ P \ Q ⊆ S)

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (I : Type) [Fintype I] [DecidableEq I]
    (t r d : ℕ) (v₀ : I → F) (v : Fin t → I → F),
    0 < r → r < t*r → 2 < d → d < r+3 →
    Fintype.card I+2 = t*r+t+d → t*r*(Fintype.card I)^(t*r) < Fintype.card F →
    let P₀ := support v₀
    let P := fun i => support (v i)
    P₀.card+(t-1)*(d-3) = t*r+1 → blockFamily P r →
    (∀ i, (P i ∩ P₀).card = r+3-d) →
    uniformValues v₀ → (∀ i, uniqueValues (v i)) →
    let L := Submodule.span F (insert v₀ (Set.range v))
    let M := P₀ \ univ.biUnion P
    M.card+2=d → ∀ S : Finset I, S.card=t*r →
      (((∀ i, ¬P i ⊆ S) ∧
        (¬M ⊆ S ∨ M ⊆ S ∧ ∃ i, misses (P i) P₀ S (r+2-d))) ↔ isKCore L S)

end Audit.A3748s18
