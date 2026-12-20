import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s29

open scoped BigOperators
noncomputable def wordMap (K L : Type) [Field K] [Field L] [Fintype L] [Algebra K L]
    (a : Lˣ) (N : ℕ) : L →ₗ[K] (Fin ((Fintype.card L-1)/N) → K) where
  toFun b t := Algebra.trace K L (b*((a:L)^N)^t.val)
  map_add' x y := by
    ext t
    simp [add_mul, map_add]
  map_smul' c b := by
    ext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def, mul_assoc]
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
noncomputable def words (K L : Type) [Field K] [Field L] [Fintype L] [Algebra K L] (a : Lˣ) (N : ℕ) :=
  LinearMap.range (wordMap K L a N)
def weight {K : Type} [Zero K] [DecidableEq K] {n : ℕ} (v : Fin n → K) : ℕ :=
  (Finset.univ.filter (fun t => v t≠0)).card
noncomputable def enum {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ} (C : Submodule K (Fin n → K)) : Polynomial ℕ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun v : Fin n → K => v∈C),Polynomial.X^(weight v)
def minDist {K : Type} [Field K] [DecidableEq K] {n : ℕ} (C : Submodule K (Fin n → K)) (d : ℕ) : Prop :=
  (∀ c∈C,c≠0 → d≤weight c) ∧ (∃ c∈C,c≠0 ∧ weight c=d)
def claim_1 : Prop :=
  ∀ (K L : Type) [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (hq : Fintype.card K=2) (hr : Fintype.card L=2^42) (a : Lˣ)
    (ha : ∀ u : Lˣ,u∈Subgroup.zpowers a),
    (Fintype.card L-1)/49=89756051247 ∧
    Module.finrank K (words K L a 49)=42 ∧ minDist (words K L a 49) 44877307904 ∧
    enum (words K L a 49)=1 + Polynomial.X^44877307904 + Polynomial.C 3 * Polynomial.X^44877832192 + Polynomial.C 21 * Polynomial.X^44877979648 + Polynomial.C 21 * Polynomial.X^44878086144 + Polynomial.C 3 * Polynomial.X^44878356480

end Audit.A3443s29
