import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s16

open scoped BigOperators
noncomputable def word {K : Type} [Fact (Nat.Prime 3)] [Field K] [Fintype K] [Algebra (ZMod 3) K]
    (g : K) (ab : K × K) : Fin (3^9-1) → ZMod 3 :=
  fun i => Algebra.trace (ZMod 3) K (ab.1*(-g)^i.val + ab.2*g^(((3^3+1)/2)*i.val))
noncomputable def wordMap {K : Type} [Fact (Nat.Prime 3)] [Field K] [Fintype K] [Algebra (ZMod 3) K]
    (g : K) : (K × K) →ₗ[ZMod 3] (Fin (3^9-1) → ZMod 3) where
  toFun := word g
  map_add' x y := by
    ext i
    simp only [word, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, map_add]
    ac_rfl
  map_smul' r x := by
    ext i
    simp only [word, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, add_mul, RingHom.id_apply, Pi.smul_apply,
      smul_mul_assoc, ← smul_add, LinearMap.map_smul]
noncomputable def words {K : Type} [Fact (Nat.Prime 3)] [Field K] [Fintype K] [Algebra (ZMod 3) K] (g : K) :=
  LinearMap.range (wordMap g)
def shift (w : Fin (3^9-1) → ZMod 3) : Fin (3^9-1) → ZMod 3 :=
  fun i => w ⟨(i.val+(3^9-1)-1)%(3^9-1),Nat.mod_lt _ (by norm_num)⟩
noncomputable def enumerator (C : Submodule (ZMod 3) (Fin (3^9-1) → ZMod 3)) : Polynomial ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  ∑ w : C,(Polynomial.X : Polynomial ℕ)^hammingNorm w.1
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 3) K],Fintype.card K=19683 →
    ∀ g : K,IsPrimitiveRoot g 19682 →
    let C := words g
    (∀ w∈C,shift w∈C) ∧ Module.finrank (ZMod 3) C=18 ∧
    ((∀ w∈C,w≠0 → 12879≤hammingNorm w) ∧ (∃ w∈C,w≠0 ∧ hammingNorm w=12879)) ∧
    enumerator C=1+Polynomial.C (7439796^12636)+Polynomial.C 373072310*Polynomial.X^13122+Polynomial.C 6908382*Polynomial.X^13608

end Audit.A3473s16
