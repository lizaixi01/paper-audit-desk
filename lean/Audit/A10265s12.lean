import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s12

noncomputable def modeDot (N2 : ℕ) (v w : Fin N2 → ℝ) : ℝ :=
  ∑ i : Fin N2, v i * w i

noncomputable def modeSingularEntry (N1 N3 : ℕ) (s : Fin N1 → ℝ)
    (α : Fin N3) (β : Fin N1) : ℝ :=
  if h : α.val < N1 then
    if α.val = β.val then s ⟨α.val, h⟩ else 0
  else 0

noncomputable def rectangularDiagonal (N3 N1 : ℕ) (s : Fin N1 → ℝ) :
    Matrix (Fin N3) (Fin N1) ℝ :=
  fun i j => modeSingularEntry N1 N3 s i j

def IsOrthogonalMatrix (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.transpose Q * Q = (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    Q * Matrix.transpose Q = (1 : Matrix (Fin n) (Fin n) ℝ)

noncomputable def modeEnergy (N1 N2 N3 : ℕ) (τ : ℝ) (s : Fin N1 → ℝ)
    (x : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ)) : ℝ :=
  (1 / (2 * τ)) *
    (∑ α : Fin N3, ∑ β : Fin N1,
      (modeSingularEntry N1 N3 s α β - modeDot N2 (x.2 α) (x.1 β)) ^ 2)

def modeNear (N1 N2 N3 : ℕ) (δ : ℝ)
    (x y : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ)) : Prop :=
  (∀ β : Fin N1, ∀ i : Fin N2, abs (y.1 β i - x.1 β i) < δ) ∧
  (∀ α : Fin N3, ∀ i : Fin N2, abs (y.2 α i - x.2 α i) < δ)

def IsLocalMinimum (N1 N2 N3 : ℕ)
    (E : ((Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ)) → ℝ)
    (x : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ y : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ),
      modeNear N1 N2 N3 δ y x → E x ≤ E y

def IsGlobalMinimum (N1 N2 N3 : ℕ)
    (E : ((Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ)) → ℝ)
    (x : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ)) : Prop :=
  ∀ y : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ), E x ≤ E y

def IsSaddlePoint (N1 N2 N3 : ℕ)
    (E : ((Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ)) → ℝ)
    (x : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ)) : Prop :=
  (∀ δ : ℝ, 0 < δ →
    ∃ y : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ),
      modeNear N1 N2 N3 δ y x ∧ E y < E x) ∧
  (∀ δ : ℝ, 0 < δ →
    ∃ y : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ),
      modeNear N1 N2 N3 δ y x ∧ E x < E y)

def IsCriticalPoint (N1 N2 N3 : ℕ) (s : Fin N1 → ℝ)
    (x : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ)) : Prop :=
  (∀ β : Fin N1,
    (∑ α : Fin N3,
      (modeSingularEntry N1 N3 s α β -
        modeDot N2 (x.2 α) (x.1 β)) • x.2 α) = 0) ∧
  (∀ α : Fin N3,
    (∑ β : Fin N1,
      (modeSingularEntry N1 N3 s α β -
        modeDot N2 (x.2 α) (x.1 β)) • x.1 β) = 0)

def claim_1 : Prop :=
  ∀ (N1 N2 N3 : ℕ), 0 < N2 → N2 < N1 → N2 < N3 →
  ∀ (τ : ℝ), 0 < τ →
  ∀ (s : Fin N1 → ℝ) (sio : Matrix (Fin N3) (Fin N1) ℝ)
    (U : Matrix (Fin N3) (Fin N3) ℝ) (V : Matrix (Fin N1) (Fin N1) ℝ),
    IsOrthogonalMatrix N3 U →
    IsOrthogonalMatrix N1 V →
    sio = U * rectangularDiagonal N3 N1 s * Matrix.transpose V →
    (∀ α : Fin N1, 0 ≤ s α) →
    (∀ α β : Fin N1, α ≤ β → s β ≤ s α) →
    (∀ x : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ),
      IsLocalMinimum N1 N2 N3 (modeEnergy N1 N2 N3 τ s) x →
        IsGlobalMinimum N1 N2 N3 (modeEnergy N1 N2 N3 τ s) x) ∧
    (∀ x : (Fin N1 → Fin N2 → ℝ) × (Fin N3 → Fin N2 → ℝ),
      IsCriticalPoint N1 N2 N3 s x →
        IsGlobalMinimum N1 N2 N3 (modeEnergy N1 N2 N3 τ s) x ∨
          IsSaddlePoint N1 N2 N3 (modeEnergy N1 N2 N3 τ s) x)

end Audit.A10265s12
