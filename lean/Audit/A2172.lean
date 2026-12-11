import Mathlib

set_option autoImplicit false

namespace Audit.A2172

/-- Lemma（原文标签 lem:unit-gp-integral-ext）：整扩张里单位群等于大环单位群与子环的交。
照印刷版：R ⊆ S 按交换环的包含理解，即结构映射 algebraMap 单射。 -/
def claim_1 : Prop :=
  ∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S],
    Function.Injective (algebraMap R S) →
    (∀ x : S, IsIntegral R x) →
    ∀ x : R, IsUnit (algebraMap R S x) ↔ IsUnit x

end Audit.A2172
