import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s15

def claim_1 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 5)
    (_ : Algebra (ZMod 5) K),
    Fintype.card K = 125 ∧
    ∃ π : K, IsPrimitiveRoot π 124 ∧
      let tr : K → K := fun x => ∑ i : Fin 3, x ^ (5 ^ (i : ℕ));
      let c : K × K → Fin 124 → K :=
        fun ab t => tr (ab.1 * (-π) ^ (t : ℕ) + ab.2 * π ^ (3 * (t : ℕ)));
      Module.finrank (ZMod 5) (Submodule.span (ZMod 5) (Set.range c)) = 6 ∧
      (∀ ab : K × K,
        Set.ncard {t : Fin 124 | c ab t ≠ 0} = 0 ∨
        Set.ncard {t : Fin 124 | c ab t ≠ 0} = 80 ∨
        Set.ncard {t : Fin 124 | c ab t ≠ 0} = 100 ∨
        Set.ncard {t : Fin 124 | c ab t ≠ 0} = 120) ∧
      Set.ncard {ab : K × K | Set.ncard {t : Fin 124 | c ab t ≠ 0} = 0} = 1 ∧
      Set.ncard {ab : K × K | Set.ncard {t : Fin 124 | c ab t ≠ 0} = 80} = 1860 ∧
      Set.ncard {ab : K × K | Set.ncard {t : Fin 124 | c ab t ≠ 0} = 100} = 12524 ∧
      Set.ncard {ab : K × K | Set.ncard {t : Fin 124 | c ab t ≠ 0} = 120} = 1240

end Audit.A3473s15
