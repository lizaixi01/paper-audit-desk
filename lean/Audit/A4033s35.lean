import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033s35

def kFamily35 (n : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  insert X (((Finset.Icc 1 n).powersetCard 3).filter fun A => (A ∩ X).card = 2)

def shift35 (i j : ℕ) (H : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  H.image fun A =>
    let B := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
    if B ∈ H then A else B

-- The printed V is compared with W, not W'. Neither w nor v excludes i.
def exchanges35 (G G' : Finset (Finset ℕ)) (Y Z : Finset ℕ) (i j k l y : ℕ) : Prop :=
  ∀ w ∈ Y.erase y,
    let W : Finset ℕ := {j, l, w}
    W ∈ G ∧ W ∩ Z = ∅ ∧ W ∉ G' ∧ ({i, l, w} : Finset ℕ) ∈ G' ∧
      ∀ v ∈ Y.erase w,
        let V : Finset ℕ := {j, k, v}
        V ∈ G ∧ V ∩ W = ∅ ∧ V ∉ G' ∧ ({i, k, v} : Finset ℕ) ∈ G'

-- Lemma 13, case 4, in the intersecting, r = 3, 2r < n setting.
-- Choosing k and l existentially implements the author's relabeling.
def claim_1 : Prop :=
  ∀ (n i j : ℕ) (X : Finset ℕ) (G' : Finset (Finset ℕ)),
    let Y := Finset.Icc 1 n \ X
    let G := kFamily35 n X
    6 < n → X ⊆ Finset.Icc 1 n → X.card = 3 → i ∈ Y → j ∈ X →
    (∀ A ∈ G', A ⊆ Finset.Icc 1 n ∧ A.card = 3) →
    (∀ A ∈ G', ∀ B ∈ G', (A ∩ B).Nonempty) →
    shift35 i j G' = G → G' ≠ G →
    ∃ (Z : Finset ℕ) (k l y : ℕ),
      let X' : Finset ℕ := {i, k, l}
      Z ∈ G' ∧ Z ∉ G ∧ i ∈ Z ∧ j ∉ Z ∧ X = {j, k, l} ∧
      X ∈ G ∧ X' ∈ G ∧ Z ≠ X' ∧ insert j (Z.erase i) ∈ G ∧
      y ∈ Y ∧ Z = {i, k, y} ∧ exchanges35 G G' Y Z i j k l y ∧
      (∀ u ∈ Y, ({k, l, u} : Finset ℕ) ∈ G ∩ G') ∧
      G = kFamily35 n X' ∧
      ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 n ∧ T.card = 3 ∧ G' = kFamily35 n T

end Audit.A4033s35
