import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s14

noncomputable def vecDot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin n => x i * y i)

noncomputable def modeCount (N1 N3 : ℕ) : ℕ := max N1 N3

noncomputable def diagonalSingularMatrix (N1 N3 : ℕ) (s : Fin N1 → ℝ) :
    Matrix (Fin N3) (Fin N1) ℝ :=
  fun i j => if i.val = j.val then s j else 0

noncomputable def modeStrength (N1 N3 : ℕ) (s : Fin N1 → ℝ)
    (α : Fin (modeCount N1 N3)) : ℝ :=
  if h : α.val < N1 then s ⟨α.val, h⟩ else 0

def OrthogonalMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q * Matrix.transpose Q = 1 ∧ Matrix.transpose Q * Q = 1

def IsOrthonormal {n : ℕ} (r : Fin n → Fin n → ℝ) : Prop :=
  ∀ α β : Fin n, vecDot (r α) (r β) = if α = β then (1 : ℝ) else 0

def FullModeDynamics (N1 N2 N3 : ℕ) (τ : ℝ) (s : Fin N1 → ℝ)
    (A B : Fin (modeCount N1 N3) → ℝ → Fin N2 → ℝ) : Prop :=
  ∀ (α : Fin (modeCount N1 N3)) (i : Fin N2) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun u => A α u i)
      (((modeStrength N1 N3 s α - vecDot (A α t) (B α t)) * B α t i
        - Finset.univ.sum (fun γ : Fin (modeCount N1 N3) =>
            if γ = α then (0 : ℝ)
            else B γ t i * vecDot (A α t) (B γ t))) / τ) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun u => B α u i)
      (((modeStrength N1 N3 s α - vecDot (A α t) (B α t)) * A α t i
        - Finset.univ.sum (fun γ : Fin (modeCount N1 N3) =>
            if γ = α then (0 : ℝ)
            else A γ t i * vecDot (B α t) (A γ t))) / τ) (Set.Ici 0) t

def InitialModes (N1 N2 N3 : ℕ) (h21 : N2 ≤ N1)
    (r : Fin N2 → Fin N2 → ℝ) (initA initB : Fin N2 → ℝ)
    (A B : Fin (modeCount N1 N3) → ℝ → Fin N2 → ℝ) : Prop :=
  (∀ α : Fin N2,
    A (Fin.castLE (le_trans h21 (le_max_left N1 N3)) α) 0 =
      (fun i : Fin N2 => initA α * r α i) ∧
    B (Fin.castLE (le_trans h21 (le_max_left N1 N3)) α) 0 =
      (fun i : Fin N2 => initB α * r α i)) ∧
  (∀ β : Fin (modeCount N1 N3), N2 ≤ β.val →
    A β 0 = 0 ∧ B β 0 = 0)

def OnInvariantManifold (N1 N2 N3 : ℕ) (h21 : N2 ≤ N1)
    (r : Fin N2 → Fin N2 → ℝ)
    (A B : Fin (modeCount N1 N3) → ℝ → Fin N2 → ℝ) (t : ℝ) : Prop :=
  (∀ α : Fin N2,
    let αM : Fin (modeCount N1 N3) :=
      Fin.castLE (le_trans h21 (le_max_left N1 N3)) α;
    A αM t = (fun i : Fin N2 => vecDot (A αM t) (r α) * r α i) ∧
    B αM t = (fun i : Fin N2 => vecDot (B αM t) (r α) * r α i)) ∧
  (∀ β : Fin (modeCount N1 N3), N2 ≤ β.val →
    A β t = 0 ∧ B β t = 0)

def ScalarModeDynamics (N1 N2 N3 : ℕ) (h21 : N2 ≤ N1)
    (τ : ℝ) (s : Fin N1 → ℝ)
    (r : Fin N2 → Fin N2 → ℝ)
    (A B : Fin (modeCount N1 N3) → ℝ → Fin N2 → ℝ) : Prop :=
  ∀ (α : Fin N2) (t : ℝ), 0 ≤ t →
    let αM : Fin (modeCount N1 N3) :=
      Fin.castLE (le_trans h21 (le_max_left N1 N3)) α;
    let x : ℝ := vecDot (A αM t) (r α);
    let y : ℝ := vecDot (B αM t) (r α);
    let sα : ℝ := modeStrength N1 N3 s αM;
    HasDerivWithinAt (fun u : ℝ => vecDot (A αM u) (r α))
      (y * (sα - x * y) / τ) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun u : ℝ => vecDot (B αM u) (r α))
      (x * (sα - x * y) / τ) (Set.Ici 0) t

def claim_1 : Prop :=
  ∀ (N1 N2 N3 : ℕ) (hN2pos : 0 < N2) (h21 : N2 ≤ N1) (h23 : N2 ≤ N3)
    (τ : ℝ) (hτ : 0 < τ)
    (Sigma : Matrix (Fin N3) (Fin N1) ℝ)
    (U : Matrix (Fin N3) (Fin N3) ℝ)
    (V : Matrix (Fin N1) (Fin N1) ℝ)
    (s : Fin N1 → ℝ)
    (hU : OrthogonalMatrix U)
    (hV : OrthogonalMatrix V)
    (hSVD : Sigma = U * diagonalSingularMatrix N1 N3 s * Matrix.transpose V)
    (hsNonneg : ∀ α : Fin N1, 0 ≤ s α)
    (hsSorted : ∀ α β : Fin N1, α.val ≤ β.val → s β ≤ s α)
    (hsZero : ∀ α : Fin N1, N3 ≤ α.val → s α = 0)
    (r : Fin N2 → Fin N2 → ℝ)
    (hr : IsOrthonormal r)
    (initA initB : Fin N2 → ℝ)
    (A B : Fin (modeCount N1 N3) → ℝ → Fin N2 → ℝ)
    (hinit : InitialModes N1 N2 N3 h21 r initA initB A B)
    (hdyn : FullModeDynamics N1 N2 N3 τ s A B),
    (∀ t : ℝ, 0 ≤ t → OnInvariantManifold N1 N2 N3 h21 r A B t) ∧
    ScalarModeDynamics N1 N2 N3 h21 τ s r A B

end Audit.A10265s14
