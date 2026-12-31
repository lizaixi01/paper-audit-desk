import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s53

def identMatrix (p : Nat) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => if i = j then 1 else 0

def UMatrix {n p : Nat} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.transpose X * X

def yTilde {n p : Nat} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) : Fin p → ℝ :=
  fun j => ∑ i : Fin n, X i j * y i

def deltaVec (p : Nat) (lambda_p sigma : ℝ) : Fin p → ℝ :=
  fun _ => lambda_p * sigma

def Fmat {p : Nat} (U : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin 4 × Fin p) (Fin 2 × Fin p) ℝ :=
  fun r c =>
    if c.1 = 0 then
      if r.1 = 0 then identMatrix p r.2 c.2
      else if r.1 = 1 then - (identMatrix p r.2 c.2)
      else if r.1 = 2 then U r.2 c.2
      else - (U r.2 c.2)
    else
      if r.1 = 0 then - (identMatrix p r.2 c.2)
      else if r.1 = 1 then - (identMatrix p r.2 c.2)
      else 0

def bvec {p : Nat} (delta ytilde : Fin p → ℝ) :
    Fin 4 × Fin p → ℝ :=
  fun r =>
    if r.1 = 0 then 0
    else if r.1 = 1 then 0
    else if r.1 = 2 then delta r.2 + ytilde r.2
    else delta r.2 - ytilde r.2

def cvec (p : Nat) : Fin 2 × Fin p → ℝ :=
  fun r => if r.1 = 0 then 0 else 1

def matVec {p : Nat} (A : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i => ∑ j : Fin p, A i j * v j

def fVec {p : Nat} (U : Matrix (Fin p) (Fin p) ℝ)
    (delta ytilde beta u : Fin p → ℝ) : Fin 4 × Fin p → ℝ :=
  fun r =>
    if r.1 = 0 then beta r.2 - u r.2
    else if r.1 = 1 then - (beta r.2) - u r.2
    else if r.1 = 2 then
      (matVec U beta) r.2 - delta r.2 - ytilde r.2
    else
      - ((matVec U beta) r.2) - delta r.2 + ytilde r.2

def Dblock {p : Nat} (d : Fin 4 × Fin p → ℝ) (q : Fin 4) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => if i = j then d (q, i) else 0

def diagonalFull {p : Nat} (d : Fin 4 × Fin p → ℝ) :
    Matrix (Fin 4 × Fin p) (Fin 4 × Fin p) ℝ :=
  fun r c => if r = c then d r else 0

def weightedGram {p : Nat}
    (F : Matrix (Fin 4 × Fin p) (Fin 2 × Fin p) ℝ)
    (d : Fin 4 × Fin p → ℝ) :
    Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ :=
  Matrix.transpose F * diagonalFull d * F

def gramRHS {p : Nat} (U : Matrix (Fin p) (Fin p) ℝ)
    (D1 D2 D3 D4 : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ :=
  fun r c =>
    if r.1 = 0 then
      if c.1 = 0 then
        (D1 + D2 + Matrix.transpose U * (D3 + D4) * U) r.2 c.2
      else
        (D2 - D1) r.2 c.2
    else
      if c.1 = 0 then
        (D2 - D1) r.2 c.2
      else
        (D1 + D2) r.2 c.2

def claim_1 : Prop :=
  ∀ (n p : Nat) (hn : 0 < n) (hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ j : Fin p, (∑ i : Fin n, (X i j) ^ 2) = 1)
    (y : Fin n → ℝ)
    (lambda_p sigma : ℝ)
    (hlambda : 0 < lambda_p)
    (hsigma : 0 ≤ sigma)
    (beta u : Fin p → ℝ)
    (lam : Fin 4 × Fin p → ℝ),
    let U := UMatrix X
    let yt := yTilde X y
    let delta := deltaVec p lambda_p sigma
    let f := fVec U delta yt beta u
    let d := fun r : Fin 4 × Fin p => lam r / f r
    let F := Fmat U
    let D1 := Dblock d (0 : Fin 4)
    let D2 := Dblock d (1 : Fin 4)
    let D3 := Dblock d (2 : Fin 4)
    let D4 := Dblock d (3 : Fin 4)
    weightedGram F d = gramRHS U D1 D2 D3 D4

end Audit.A10232s53
