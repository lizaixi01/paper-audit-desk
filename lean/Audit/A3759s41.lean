import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s41

open scoped Classical

noncomputable def Supp {K : Type} [Field K] {n : ℕ} (v : Fin n → K) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def dotLin {K : Type} [Field K] {n : ℕ} (v : Fin n → K) : (Fin n → K) →ₗ[K] K :=
  ∑ i, (v i) • (LinearMap.proj i : (Fin n → K) →ₗ[K] K)

def orth {K : Type} [Field K] {n : ℕ} (L : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  ⨅ v : L, LinearMap.ker (dotLin (v : Fin n → K))

def kCore {K : Type} [Field K] {n : ℕ} (L : Submodule K (Fin n → K)) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ L, ¬ (Supp v ⊆ S)

def col {K : Type} [Field K] {m n : ℕ} (G : Matrix (Fin m) (Fin n) K) (i : Fin n) : Fin m → K :=
  fun r => G r i

def isGenMat {K : Type} [Field K] {n : ℕ} (L : Submodule K (Fin n → K))
    (G : Matrix (Fin (n - Module.finrank K L)) (Fin n) K) : Prop :=
  LinearIndependent K (fun r => G r) ∧ Submodule.span K (Set.range G) = orth L

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (n k : ℕ) (L : Submodule K (Fin n → K)) (S : Finset (Fin n)),
    S.card = k →
    ∀ G : Matrix (Fin (n - Module.finrank K L)) (Fin n) K,
      isGenMat L G →
        (kCore L S ↔
          ∃ T : Finset (Fin n),
            S ⊆ T ∧
              T.card = n - Module.finrank K L ∧
              LinearIndependent K (fun i : T => col G (i : Fin n))) ∧
        (kCore L S ↔ LinearIndependent K (fun i : S => col G (i : Fin n)))

end Audit.A3759s41
