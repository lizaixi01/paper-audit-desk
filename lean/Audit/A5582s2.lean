import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5582s2

/-- Proposition 4.4 of arXiv:1512.08942v3, in its abstract combinatorial form.
The four predicates stand for: (1) black boundaries co-oriented inward,
(2) white boundaries co-oriented outward, (3) null-region co-orientations
alternate at each crossing, and (4) no black-white or null-null shared
1-dimensional border. The hypothesis says every complementary region abuts
a crossing. The proposition asserts uniqueness (not existence), and that
condition (4) follows from conditions (1)--(3). -/
inductive RegionColor : Type
  | black
  | white
  | null

def claim_1 : Prop :=
  ∀ (Region Crossing : Type)
    (abuts : Region → Crossing → Prop)
    (condition1 condition2 condition3 condition4 :
      (Region → RegionColor) → Prop),
    (∀ r : Region, ∃ x : Crossing, abuts r x) →
      ((∀ c d : Region → RegionColor,
          condition1 c ∧ condition2 c ∧ condition3 c ∧ condition4 c →
          condition1 d ∧ condition2 d ∧ condition3 d ∧ condition4 d →
          c = d) ∧
       (∀ c : Region → RegionColor,
          condition1 c → condition2 c → condition3 c → condition4 c))

end Audit.A5582s2
