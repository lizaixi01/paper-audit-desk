import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s41

def PaperSupport {K : Type*} [Field K] {n : ℕ} (v : Fin n → K) : Set (Fin n) :=
  {i | v i ≠ 0}

def PaperPerp {K : Type*} [Field K] (n : ℕ)
    (L : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {v | ∀ u ∈ L, (Finset.univ.sum fun i : Fin n => v i * u i) = 0}
  zero_mem' := by
    intro u hu
    simp
  add_mem' := by
    intro a b ha hb u hu
    have h : (Finset.univ.sum fun i : Fin n => (a + b) i * u i)
        = (Finset.univ.sum fun i : Fin n => a i * u i)
          + (Finset.univ.sum fun i : Fin n => b i * u i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.add_apply, add_mul]
    rw [h, ha u hu, hb u hu, add_zero]
  smul_mem' := by
    intro c a ha u hu
    have h : (Finset.univ.sum fun i : Fin n => (c • a) i * u i)
        = c * (Finset.univ.sum fun i : Fin n => a i * u i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h, ha u hu, mul_zero]

def PaperIsKCore {K : Type*} [Field K] {n : ℕ}
    (L : Submodule K (Fin n → K)) (k : ℕ) (S : Set (Fin n)) : Prop :=
  S.ncard = k ∧ ∀ v : Fin n → K, v ∈ L → ¬ (PaperSupport v ⊆ S)

def PaperInfoSetOf {K : Type*} [Field K] {n : ℕ}
    (M : Submodule K (Fin n → K)) (T : Set (Fin n)) : Prop :=
  T.ncard = Module.finrank K M ∧
    ∃ G : Matrix (Fin (Module.finrank K M)) (Fin n) K,
      Submodule.span K (Set.range (fun i : Fin (Module.finrank K M) =>
        fun j : Fin n => G i j)) = M ∧
      LinearIndependent K (fun i : T => fun r : Fin (Module.finrank K M) =>
        G r (i : Fin n))

def PaperGenMatColsIndep {K : Type*} [Field K] {n : ℕ}
    (L : Submodule K (Fin n → K)) (k : ℕ) (S : Set (Fin n)) : Prop :=
  S.ncard = k ∧
    ∃ G : Matrix (Fin (n - Module.finrank K L)) (Fin n) K,
      Submodule.span K (Set.range (fun i : Fin (n - Module.finrank K L) =>
        fun j : Fin n => G i j)) = PaperPerp n L ∧
      LinearIndependent K (fun i : S => fun r : Fin (n - Module.finrank K L) =>
        G r (i : Fin n))

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (n : ℕ)
    (L : Submodule K (Fin n → K)) (k : ℕ) (S : Set (Fin n)),
      S.ncard = k →
      ((PaperIsKCore L k S ↔
        ∃ T : Set (Fin n), PaperInfoSetOf (PaperPerp n L) T ∧ S ⊆ T) ∧
       (PaperIsKCore L k S ↔ PaperGenMatColsIndep L k S))

end Audit.A3858s41
