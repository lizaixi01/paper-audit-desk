import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s41

def dotFn {F : Type*} [Field F] {n : ℕ} (v x : Fin n → F) : F :=
  ∑ i : Fin n, v i * x i

def perp {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := {w | ∀ v ∈ L, dotFn v w = 0}
  zero_mem' := fun v _ => by simp [dotFn]
  add_mem' := by
    intro a b ha hb v hv
    have ha' : ∑ i : Fin n, v i * a i = 0 := ha v hv
    have hb' : ∑ i : Fin n, v i * b i = 0 := hb v hv
    simp only [dotFn, Pi.add_apply, mul_add, Finset.sum_add_distrib, ha', hb', add_zero]
  smul_mem' := by
    intro c a ha v hv
    have ha' : ∑ i : Fin n, v i * a i = 0 := ha v hv
    have h : (∑ i : Fin n, v i * (c * a i)) = c * ∑ i : Fin n, v i * a i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp only [dotFn, Pi.smul_apply, smul_eq_mul]
    rw [h, ha', mul_zero]

def IsKCore {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F))
    (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ L, ¬ (Function.support v ⊆ (S : Set (Fin n)))

def IsInformationCoords {F : Type*} [Field F] {n : ℕ}
    (M : Submodule F (Fin n → F)) (T : Finset (Fin n)) : Prop :=
  T.card = Module.finrank F M ∧
    ∀ f : T → F, ∃ v ∈ M, ∀ i : T, v (i : Fin n) = f i

def IsGeneratorMatrix {F : Type*} [Field F] {n m : ℕ}
    (M : Submodule F (Fin n → F)) (G : Matrix (Fin m) (Fin n) F) : Prop :=
  LinearIndependent F (fun i : Fin m => G i) ∧
    Submodule.span F (Set.range (fun i : Fin m => G i)) = M

def claim_1 : Prop :=
  ∀ (q n k : ℕ) (_hq : ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ p ^ m = q)
    (F : Type*) [Field F] [Fintype F] (_hF : Fintype.card F = q)
    (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) (_hS : S.card = k),
    (IsKCore L S ↔ ∃ T : Finset (Fin n), S ⊆ T ∧ IsInformationCoords (perp L) T) ∧
    (IsKCore L S ↔
      ∀ G : Matrix (Fin (n - Module.finrank F L)) (Fin n) F,
        IsGeneratorMatrix (perp L) G →
          LinearIndependent F (fun i : S => G.transpose (i : Fin n)))

end Audit.A3759s41
