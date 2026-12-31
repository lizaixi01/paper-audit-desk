import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s6

def vecDot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  vecDot x x

def matVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin m → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

def matMul {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) :
    Matrix (Fin a) (Fin c) ℝ :=
  fun i k => ∑ j : Fin b, A i j * B j k

def matAdd {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => A i j + B i j

def matSub {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => A i j - B i j

def matInner {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

noncomputable def spectralNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { t : ℝ |
    ∃ x : Fin n → ℝ,
      sqNorm x ≤ 1 ∧
      t = Real.sqrt (sqNorm (matVec A x)) }

noncomputable def nuclearNorm {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { t : ℝ |
    ∃ Y : Matrix (Fin m) (Fin n) ℝ,
      spectralNorm Y ≤ 1 ∧
      t = |matInner X Y| }

def outer {m n : ℕ}
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => u i * v j

def frame {m n r : ℕ}
    (u : Fin r → Fin m → ℝ)
    (v : Fin r → Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * v k j

def weightedFrame {m n r : ℕ}
    (sigma : Fin r → ℝ)
    (u : Fin r → Fin m → ℝ)
    (v : Fin r → Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, sigma k * u k i * v k j

def projMat {n r : ℕ}
    (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * u k j

def PT {m n r : ℕ}
    (u : Fin r → Fin m → ℝ)
    (v : Fin r → Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  matSub
    (matAdd (matMul (projMat u) X) (matMul X (projMat v)))
    (matMul (matMul (projMat u) X) (projMat v))

def PTperp {m n r : ℕ}
    (u : Fin r → Fin m → ℝ)
    (v : Fin r → Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  matSub X (PT u v X)

def IsInT {m n r : ℕ}
    (u : Fin r → Fin m → ℝ)
    (v : Fin r → Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  PT u v X = X

def sampling {m n : ℕ}
    (Ω : Finset (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) :
    {p : Fin m × Fin n // p ∈ Ω} → ℝ :=
  fun p => X p.1.1 p.1.2

def samplingAdjoint {m n : ℕ}
    (Ω : Finset (Fin m × Fin n))
    (lam : {p : Fin m × Fin n // p ∈ Ω} → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j =>
    if h : (i, j) ∈ Ω then
      lam ⟨(i, j), h⟩
    else
      0

def orthonormalFamily {n r : ℕ}
    (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r,
    vecDot (u k) (u l) = if k = l then (1 : ℝ) else 0

noncomputable def matrixRank {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  Module.finrank ℝ
    (Submodule.span ℝ
      (Set.range (fun i : Fin m => (fun j : Fin n => A i j))))

def samplingInjectiveOnT {m n r : ℕ}
    (Ω : Finset (Fin m × Fin n))
    (u : Fin r → Fin m → ℝ)
    (v : Fin r → Fin n → ℝ) : Prop :=
  ∀ X : Matrix (Fin m) (Fin n) ℝ,
    IsInT u v X →
    sampling Ω X = (fun (_ : {p : Fin m × Fin n // p ∈ Ω}) => (0 : ℝ)) →
    X = (fun (_ : Fin m) (_ : Fin n) => (0 : ℝ))

def IsUniqueMinimizer {m n : ℕ}
    (Ω : Finset (Fin m × Fin n))
    (M X0 : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  sampling Ω X0 = sampling Ω M ∧
  (∀ X : Matrix (Fin m) (Fin n) ℝ,
    sampling Ω X = sampling Ω M → nuclearNorm X0 ≤ nuclearNorm X) ∧
  (∀ X : Matrix (Fin m) (Fin n) ℝ,
    sampling Ω X = sampling Ω M →
    nuclearNorm X = nuclearNorm X0 →
    X = X0)

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ)
    (Ω : Finset (Fin n1 × Fin n2))
    (M X0 : Matrix (Fin n1) (Fin n2) ℝ)
    (sigma : Fin r → ℝ)
    (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ),
    orthonormalFamily u →
    orthonormalFamily v →
    (∀ k : Fin r, 0 < sigma k) →
    X0 = weightedFrame sigma u v →
    matrixRank X0 = r →
    sampling Ω X0 = sampling Ω M →
    (∃ lam : {p : Fin n1 × Fin n2 // p ∈ Ω} → ℝ,
      PT u v (samplingAdjoint Ω lam) = frame u v ∧
      spectralNorm (PTperp u v (samplingAdjoint Ω lam)) < 1) →
    samplingInjectiveOnT Ω u v →
    IsUniqueMinimizer Ω M X0

end Audit.A10219s6
