import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7389

def IsProjSubspace {P : Type} (lines : Set (Set P)) (S : Set P) : Prop :=
  ∀ x y : P, x ∈ S → y ∈ S → x ≠ y → ∀ L ∈ lines, x ∈ L → y ∈ L → ∀ z ∈ L, z ∈ S

def claim_13 : Prop :=
  ∀ {P : Type} (lines : Set (Set P)),
    (∀ L ∈ lines, ∃ x y z : P, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) →
    (∀ x y : P, x ≠ y → ∃! L, L ∈ lines ∧ x ∈ L ∧ y ∈ L) →
    (∀ x y z w : P, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (∀ L ∈ lines, ¬ (x ∈ L ∧ y ∈ L ∧ z ∈ L)) → (∀ L ∈ lines, ¬ (x ∈ L ∧ y ∈ L ∧ w ∈ L)) →
      (∀ L ∈ lines, ¬ (x ∈ L ∧ z ∈ L ∧ w ∈ L)) → (∀ L ∈ lines, ¬ (y ∈ L ∧ z ∈ L ∧ w ∈ L)) →
      (∃ L1 ∈ lines, ∃ L2 ∈ lines, x ∈ L1 ∧ y ∈ L1 ∧ z ∈ L2 ∧ w ∈ L2 ∧ ∃ p : P, p ∈ L1 ∧ p ∈ L2) →
      ∃ L3 ∈ lines, ∃ L4 ∈ lines, x ∈ L3 ∧ z ∈ L3 ∧ y ∈ L4 ∧ w ∈ L4 ∧ ∃ p : P, p ∈ L3 ∧ p ∈ L4) →
    ∀ E : Finset P,
      ((E : Set P) ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S}) ∧
      (∀ F1 ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
        ∀ F2 ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
        F1 ∩ F2 ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S}) ∧
      (∅ ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S}) ∧
      (∀ F ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
        ∀ p ∈ (E : Set P), p ∉ F →
        ∃! G, G ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S} ∧
          F ⊂ G ∧ p ∈ G ∧
          (∀ G' ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
            F ⊂ G' → G' ⊆ G → G' = G))

end Audit.A7389
