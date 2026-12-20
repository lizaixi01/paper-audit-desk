import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s12

open scoped BigOperators
noncomputable def word {K : Type} [Fact (Nat.Prime 5)] [Field K] [Fintype K] [Algebra (ZMod 5) K]
    (g : K) (ab : K × K) : Fin (5^3-1) → ZMod 5 :=
  fun i => Algebra.trace (ZMod 5) K (ab.1*(-g)^i.val + ab.2*g^(((5^2+1)/2)*i.val))
noncomputable def wordMap {K : Type} [Fact (Nat.Prime 5)] [Field K] [Fintype K] [Algebra (ZMod 5) K]
    (g : K) : (K × K) →ₗ[ZMod 5] (Fin (5^3-1) → ZMod 5) where
  toFun := word g
  map_add' x y := by
    ext i
    simp only [word, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, map_add]
    ac_rfl
  map_smul' r x := by
    ext i
    simp only [word, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, add_mul, RingHom.id_apply, Pi.smul_apply,
      smul_mul_assoc, ← smul_add, LinearMap.map_smul]
noncomputable def words {K : Type} [Fact (Nat.Prime 5)] [Field K] [Fintype K] [Algebra (ZMod 5) K] (g : K) :=
  LinearMap.range (wordMap g)
def shift (w : Fin (5^3-1) → ZMod 5) : Fin (5^3-1) → ZMod 5 :=
  fun i => w ⟨(i.val+(5^3-1)-1)%(5^3-1),Nat.mod_lt _ (by norm_num)⟩
noncomputable def enumerator (C : Submodule (ZMod 5) (Fin (5^3-1) → ZMod 5)) : Polynomial ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  ∑ w : C,(Polynomial.X : Polynomial ℕ)^hammingNorm w.1
def claim_1 : Prop :=
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 5) K],Fintype.card K=125 →
    ∀ g : K,IsPrimitiveRoot g 124 →
    let C := words g
    (∀ w∈C,shift w∈C) ∧ Module.finrank (ZMod 5) C=6 ∧
    ((∀ w∈C,w≠0 → 90≤hammingNorm w) ∧ (∃ w∈C,w≠0 ∧ hammingNorm w=90)) ∧
    enumerator C=1+Polynomial.C (3720^90)+Polynomial.C 9424*Polynomial.X^100+Polynomial.C 2480*Polynomial.X^110

end Audit.A3473s12
