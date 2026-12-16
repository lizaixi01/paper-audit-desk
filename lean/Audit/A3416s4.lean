import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s4

def s1Set {K : Type} [Field K] (β a : K) (s p_i : ℕ) : Set K :=
  {x | ∃ u : ℕ, u < s ∧ ∃ q : ℕ, q < (p_i - 1) / s ∧ x = β ^ u * a ^ (u + q * s)}

def s2Set {K : Type} [Field K] (β a : K) (s p_i : ℕ) : Set K :=
  {∑ t ∈ Finset.range s, β ^ t * a ^ (p_i - 1)}

def claim_1 : Prop :=
  ∀ (F_i B K : Type) [Field F_i] [Field B] [Field K]
    [Algebra F_i B] [Algebra B K] [Algebra F_i K] [IsScalarTower F_i B K]
    (β α_i : K) (αB : B) (s p_i : ℕ),
    0 < s →
    s ∣ p_i - 1 →
    algebraMap B K αB = α_i →
    Algebra.adjoin B ({β} : Set K) = ⊤ →
    Module.finrank F_i B = p_i →
    Module.finrank B K = s →
    Module.finrank F_i K = s * p_i →
    let S1 := Submodule.span F_i (s1Set β α_i s p_i)
    let S2 := Submodule.span F_i (s2Set β α_i s p_i)
    let S := S1 ⊔ S2
    Module.finrank F_i S = p_i ∧
    ∀ x : K, ∃ f : Fin s → S, x = ∑ t : Fin s, (f t : K) * α_i ^ t.val

end Audit.A3416s4
