import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s45

def claimDot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, u k * v k

def claimMatVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * v j

def claimMatForm {n : ℕ} (u : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  claimDot u (claimMatVec A v)

def claimCanonicalVec {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun k => if k = i then (1 : ℝ) else 0

def claimOrthonormalBasisFamily {n : ℕ}
    (v : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j : Fin n,
      claimDot (v i) (v j) = if i = j then (1 : ℝ) else 0) ∧
    (∀ x : Fin n → ℝ,
      ∃ c : Fin n → ℝ, x = ∑ i : Fin n, c i • v i)

def claimUnitary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.transpose * A = (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    A * A.transpose = (1 : Matrix (Fin n) (Fin n) ℝ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (f g : Fin n → Fin n → ℝ),
    claimOrthonormalBasisFamily f →
    claimOrthonormalBasisFamily g →
    ∃ (F G : Matrix (Fin n) (Fin n) ℝ),
      claimUnitary F ∧ claimUnitary G ∧
      (∀ j : Fin n, claimMatVec F (f j) = claimCanonicalVec j) ∧
      (∀ j : Fin n, claimMatVec G (g j) = claimCanonicalVec j) ∧
      (∀ (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
        claimMatForm (f i) X (g j) =
          claimMatForm (claimCanonicalVec i)
            (F * X * G.transpose) (claimCanonicalVec j))

end Audit.A10219s45
