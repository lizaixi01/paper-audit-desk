import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9027

open scoped Classical Matrix

noncomputable def absTrace {p e : ℕ} [Fact (Nat.Prime p)] (x : GaloisField p e) : ZMod p :=
  Algebra.trace (ZMod p) (GaloisField p e) x

noncomputable def delsarteForm {p e m n : ℕ} [Fact (Nat.Prime p)]
    (X Y : Matrix (Fin m) (Fin n) (GaloisField p e)) : ZMod p :=
  absTrace (Matrix.trace (X * Y.transpose))

noncomputable def delsarteDual {p e m n : ℕ} [Fact (Nat.Prime p)]
    (C : Submodule (ZMod p) (Matrix (Fin m) (Fin n) (GaloisField p e))) :
    Submodule (ZMod p) (Matrix (Fin m) (Fin n) (GaloisField p e)) :=
  { carrier := {Y | ∀ X ∈ C, delsarteForm X Y = 0},
    zero_mem' := by intro X hX; simp [delsarteForm, absTrace],
    add_mem' := by
      intro Y Z hY hZ X hX
      have hY' : (Algebra.trace (ZMod p) (GaloisField p e)) (X * Y.transpose).trace = 0 := by
        simpa [delsarteForm, absTrace] using hY X hX
      have hZ' : (Algebra.trace (ZMod p) (GaloisField p e)) (X * Z.transpose).trace = 0 := by
        simpa [delsarteForm, absTrace] using hZ X hX
      rw [delsarteForm, absTrace]
      rw [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add, map_add]
      rw [hY', hZ', add_zero]
    smul_mem' := by
      intro a Y hY X hX
      have hY' : (Algebra.trace (ZMod p) (GaloisField p e)) (X * Y.transpose).trace = 0 := by
        simpa [delsarteForm, absTrace] using hY X hX
      rw [delsarteForm, absTrace]
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, map_smul]
      rw [hY', smul_zero]
 }

def MRD {p e m n k : ℕ} [Fact (Nat.Prime p)]
    (C : Submodule (ZMod p) (Matrix (Fin m) (Fin n) (GaloisField p e))) : Prop :=
  Module.finrank (ZMod p) C = e * n * k ∧
    ∀ X ∈ C, X ≠ 0 → m - k + 1 ≤ X.rank

def claim_1 : Prop :=
  ∀ (p e m n k : ℕ) [Fact (Nat.Prime p)],
    1 ≤ k → k ≤ m → m ≤ n →
    ∀ (C : Submodule (ZMod p) (Matrix (Fin m) (Fin n) (GaloisField p e))),
    MRD (k := k) C → MRD (k := m - k) (delsarteDual C)

end Audit.A9027
