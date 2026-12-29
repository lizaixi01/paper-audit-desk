import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s7

noncomputable def vecDot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

noncomputable def colVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (α : Fin n) : Fin m → ℝ :=
  fun i => M i α

noncomputable def rowVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (α : Fin m) : Fin n → ℝ :=
  fun i => M α i

noncomputable def colAt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (α : ℕ) : Fin m → ℝ :=
  if h : α < n then colVec M ⟨α, h⟩ else 0

noncomputable def rowAt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (α : ℕ) : Fin n → ℝ :=
  if h : α < m then rowVec M ⟨α, h⟩ else 0

noncomputable def diagVal {r c : ℕ} (S : Matrix (Fin r) (Fin c) ℝ) (α : ℕ) : ℝ :=
  if hc : α < c then
    if hr : α < r then S ⟨α, hr⟩ ⟨α, hc⟩ else 0
  else 0

noncomputable def modeRhsA {N1 N2 N3 : ℕ}
    (S : Matrix (Fin N3) (Fin N1) ℝ)
    (A : Matrix (Fin N2) (Fin N1) ℝ)
    (B : Matrix (Fin N3) (Fin N2) ℝ)
    (α : Fin N1) : Fin N2 → ℝ :=
  let aα : Fin N2 → ℝ := colVec A α
  let bα : Fin N2 → ℝ := rowAt B α.val
  fun i =>
    (diagVal S α.val - vecDot aα bα) * bα i
      - ∑ γ : Fin N3,
          (if γ.val ≠ α.val then rowVec B γ i * vecDot aα (rowVec B γ) else 0)

noncomputable def modeRhsB {N1 N2 N3 : ℕ}
    (S : Matrix (Fin N3) (Fin N1) ℝ)
    (A : Matrix (Fin N2) (Fin N1) ℝ)
    (B : Matrix (Fin N3) (Fin N2) ℝ)
    (α : Fin N3) : Fin N2 → ℝ :=
  let bα : Fin N2 → ℝ := rowVec B α
  let aα : Fin N2 → ℝ := colAt A α.val
  fun i =>
    (diagVal S α.val - vecDot aα bα) * aα i
      - ∑ γ : Fin N1,
          (if γ.val ≠ α.val then colVec A γ i * vecDot bα (colVec A γ) else 0)

noncomputable def matrixRhsA {N1 N2 N3 : ℕ}
    (S : Matrix (Fin N3) (Fin N1) ℝ)
    (A : Matrix (Fin N2) (Fin N1) ℝ)
    (B : Matrix (Fin N3) (Fin N2) ℝ) : Matrix (Fin N2) (Fin N1) ℝ :=
  Matrix.transpose B * (S - B * A)

noncomputable def matrixRhsB {N1 N2 N3 : ℕ}
    (S : Matrix (Fin N3) (Fin N1) ℝ)
    (A : Matrix (Fin N2) (Fin N1) ℝ)
    (B : Matrix (Fin N3) (Fin N2) ℝ) : Matrix (Fin N3) (Fin N2) ℝ :=
  (S - B * A) * Matrix.transpose A

noncomputable def changeA {N1 N2 : ℕ}
    (W21 : Matrix (Fin N2) (Fin N1) ℝ)
    (V : Matrix (Fin N1) (Fin N1) ℝ) : Matrix (Fin N2) (Fin N1) ℝ :=
  W21 * V

noncomputable def changeB {N2 N3 : ℕ}
    (U : Matrix (Fin N3) (Fin N3) ℝ)
    (W32 : Matrix (Fin N3) (Fin N2) ℝ) : Matrix (Fin N3) (Fin N2) ℝ :=
  Matrix.transpose U * W32

noncomputable def inputCorr {P N1 : ℕ} (x : Fin P → Fin N1 → ℝ) : Matrix (Fin N1) (Fin N1) ℝ :=
  fun i j => ∑ μ : Fin P, x μ i * x μ j

noncomputable def corr31 {P N1 N3 : ℕ}
    (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ) : Matrix (Fin N3) (Fin N1) ℝ :=
  fun k i => ∑ μ : Fin P, y μ k * x μ i

noncomputable def tauOf (rho : ℝ) : ℝ := 1 / rho

def claim_1 : Prop :=
  ∀ (N1 N2 N3 P : ℕ),
    0 < N1 → 0 < N2 → 0 < N3 → 0 < P →
    ∀ (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ),
      inputCorr x = (1 : Matrix (Fin N1) (Fin N1) ℝ) →
      ∀ (U : Matrix (Fin N3) (Fin N3) ℝ)
        (S : Matrix (Fin N3) (Fin N1) ℝ)
        (V : Matrix (Fin N1) (Fin N1) ℝ),
        Matrix.transpose U * U = (1 : Matrix (Fin N3) (Fin N3) ℝ) →
        U * Matrix.transpose U = (1 : Matrix (Fin N3) (Fin N3) ℝ) →
        Matrix.transpose V * V = (1 : Matrix (Fin N1) (Fin N1) ℝ) →
        V * Matrix.transpose V = (1 : Matrix (Fin N1) (Fin N1) ℝ) →
        corr31 x y = (U * S) * Matrix.transpose V →
        (∀ i : Fin N3, ∀ j : Fin N1, i.val ≠ j.val → S i j = 0) →
        (∀ α : Fin N1, 0 ≤ diagVal S α.val) →
        (∀ α β : Fin N1, α.val < β.val → diagVal S β.val ≤ diagVal S α.val) →
        ∀ (rho : ℝ), 0 < rho →
          ∀ (W21 : ℝ → Matrix (Fin N2) (Fin N1) ℝ)
            (W32 : ℝ → Matrix (Fin N3) (Fin N2) ℝ),
            (∀ t : ℝ, 0 ≤ t →
              (∀ i : Fin N2, ∀ j : Fin N1,
                HasDerivAt
                  (fun u : ℝ => tauOf rho * ((changeA (W21 u) V) i j))
                  ((matrixRhsA S (changeA (W21 t) V) (changeB U (W32 t))) i j) t) ∧
              (∀ k : Fin N3, ∀ j : Fin N2,
                HasDerivAt
                  (fun u : ℝ => tauOf rho * ((changeB U (W32 u)) k j))
                  ((matrixRhsB S (changeA (W21 t) V) (changeB U (W32 t))) k j) t)) →
            ∀ t : ℝ, 0 ≤ t →
              (∀ α : Fin N1, ∀ i : Fin N2,
                HasDerivAt
                  (fun u : ℝ => tauOf rho * ((colVec (changeA (W21 u) V) α) i))
                  ((modeRhsA S (changeA (W21 t) V) (changeB U (W32 t)) α) i) t) ∧
              (∀ α : Fin N3, ∀ i : Fin N2,
                HasDerivAt
                  (fun u : ℝ => tauOf rho * ((rowVec (changeB U (W32 u)) α) i))
                  ((modeRhsB S (changeA (W21 t) V) (changeB U (W32 t)) α) i) t)

end Audit.A10265s7
