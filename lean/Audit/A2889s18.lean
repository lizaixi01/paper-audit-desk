import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s18

def dag (q : ℕ) {L : Type*} [Field L] {m n : ℕ} (A : Matrix (Fin m) (Fin n) L) :
    Matrix (Fin n) (Fin m) L :=
  Matrix.of fun i j => (A j i) ^ (q : ℕ)

def hdual (q : ℕ) {L : Type*} [Field L] {n : ℕ} (C : Submodule L (Fin n → L)) :
    Submodule L (Fin n → L) :=
  Submodule.span L {v | ∀ w ∈ C, ∑ i, v i * (w i) ^ (q : ℕ) = 0}

def hull (q : ℕ) {L : Type*} [Field L] {n : ℕ} (C : Submodule L (Fin n → L)) :
    Submodule L (Fin n → L) :=
  C ⊓ hdual q C

noncomputable def wt {L : Type*} {n : ℕ} [Zero L] (v : Fin n → L) : ℕ :=
  {i : Fin n | v i ≠ 0}.ncard

noncomputable def dist (L : Type*) [Field L] {n : ℕ} (C : Submodule L (Fin n → L)) : ℕ :=
  sInf {d : ℕ | ∃ v : Fin n → L, v ∈ C ∧ v ≠ 0 ∧ d = wt v}

noncomputable def IsEaqecc (q : ℕ) (L : Type) [Field L] (n : ℕ) (K d c : ℤ) : Prop :=
  ∃ (C : Submodule L (Fin n → L)) (r : ℕ) (H : Matrix (Fin r) (Fin n) L),
    (Module.rank L C = Module.rank L (⊤ : Submodule L (Fin r → L)) → False) ∧
    ((Module.rank L C : Cardinal) = (n - r : ℕ)) ∧
    (∀ v : Fin n → L, v ∈ C ↔ ∀ i, ∑ j, H i j * v j = 0) ∧
    (2 * (Module.rank L C).toNat - (n : ℤ) + c = K) ∧
    ((Matrix.rank (H * dag q H) : ℤ) = c) ∧
    ((dist L C : ℤ) = d)

noncomputable def claim_1 : Prop :=
  ∀ (q : ℕ), 2 < q → (∃ (p : ℕ) (e : ℕ), Nat.Prime p ∧ 1 ≤ e ∧ q = p ^ e) →
    ∀ (n r : ℕ), (n = (q - 1) * r ∨ n = (q - 1) * r + 1) → 1 ≤ r → r ≤ q + 1 →
      Nat.gcd n q = 1 →
      ∀ (k : ℕ), 1 ≤ k → k < q - 1 →
        ∀ (L : Type) [Field L] [Fintype L], Fintype.card L = q ^ 2 →
          ∃ (C₁ C₂ : Submodule L (Fin n → L)),
            (Module.rank L C₁ = Module.rank L (⊤ : Submodule L (Fin k → L))) ∧
            (dist L C₁ = n - k + 1) ∧
            (Module.rank L C₂ = Module.rank L (⊤ : Submodule L (Fin (n - k) → L))) ∧
            (dist L C₂ = k + 1) ∧
            (Module.rank L (hull q C₁) = Module.rank L (⊤ : Submodule L (Fin (k - 1) → L))) ∧
            (Module.rank L (hull q C₂) = Module.rank L (⊤ : Submodule L (Fin (k - 1) → L))) ∧
            (IsEaqecc q L n 1 ((n - k + 1 : ℕ) : ℤ) ((n : ℤ) - 2 * (k : ℤ) + 1)) ∧
            (IsEaqecc q L n ((n : ℤ) - 2 * (k : ℤ) + 1) ((k + 1 : ℕ) : ℤ) 1)

end Audit.A2889s18
