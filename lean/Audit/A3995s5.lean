import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3995s5

noncomputable def groupMass {G : Type*} [CommGroup G] [Fintype G] : ℝ :=
  ∑ g : G, (orderOf g : ℝ)⁻¹

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (t l : ℕ),
    n = 2 ^ t * l → Odd l →
    letI : NeZero n := NeZero.of_pos hn
    ∃ (G : Type) (instG : CommGroup G) (instF : Fintype G),
      @Fintype.card G instF = n ∧
      @groupMass G instG instF =
        ((3 + t : ℝ) / (2 + t)) *
          @groupMass (Multiplicative (ZMod n)) inferInstance inferInstance

end Audit.A3995s5
