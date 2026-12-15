import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s14

noncomputable def ConnectedAdjacency {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧
  (∀ i j, 0 ≤ A i j) ∧
  (∀ i j, A i j ≠ 0 → Relation.TransGen (fun x y => A x y ≠ 0) i j)

def IsLoopyLaplacian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ,
    ConnectedAdjacency A ∧ Q = Matrix.diagonal (fun i => ∑ j, A i j) - A

def BoundaryBlock {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hm : m ≤ n) : Matrix (Fin m) (Fin m) ℝ :=
  Q.submatrix (Fin.castLE hm) (Fin.castLE hm)

def InteriorBlock {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hm : m ≤ n) : Matrix (Fin (n - m)) (Fin (n - m)) ℝ :=
  Q.submatrix (fun i => ⟨m + i, by omega⟩) (fun i => ⟨m + i, by omega⟩)

def BoundaryInteriorBlock {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hm : m ≤ n) : Matrix (Fin m) (Fin (n - m)) ℝ :=
  Q.submatrix (Fin.castLE hm) (fun i => ⟨m + i, by omega⟩)

def InteriorBoundaryBlock {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hm : m ≤ n) : Matrix (Fin (n - m)) (Fin m) ℝ :=
  Q.submatrix (fun i => ⟨m + i, by omega⟩) (Fin.castLE hm)

noncomputable def KronReduced {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hm : m ≤ n) : Matrix (Fin m) (Fin m) ℝ :=
  BoundaryBlock Q hm - BoundaryInteriorBlock Q hm *
    (InteriorBlock Q hm)⁻¹ * InteriorBoundaryBlock Q hm

noncomputable def Accompanying {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hm : m ≤ n) : Matrix (Fin m) (Fin (n - m)) ℝ :=
  -(BoundaryInteriorBlock Q hm * (InteriorBlock Q hm)⁻¹)

def UnitVector {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

def OnesMatrix {n : ℕ} : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun _ _ => 1)

noncomputable def LaplacianAdjoint {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Q + ((1 : ℝ) / n) • OnesMatrix)⁻¹ - ((1 : ℝ) / n) • OnesMatrix

noncomputable def EffectiveResistance {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ℝ :=
  let d : Fin n → ℝ := UnitVector i - UnitVector j
  dotProduct d ((LaplacianAdjoint Q).mulVec d)

def InteriorDisturbance {n m : ℕ} (i j : Fin (n - m)) (hm : m ≤ n) :
    Fin n → ℝ :=
  UnitVector ⟨m + i, by omega⟩ - UnitVector ⟨m + j, by omega⟩

noncomputable def InteriorResistance {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin (n - m)) (hm : m ≤ n) : ℝ :=
  let d : Fin (n - m) → ℝ := UnitVector i - UnitVector j
  dotProduct d ((InteriorBlock Q hm)⁻¹.mulVec d)

def OuterProduct {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun r c => v r * v c)

noncomputable def ScaledByReal {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (c : ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of (fun r s => M r s / c)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (hm : m ≤ n) (hproper : m < n) (htwo : 2 ≤ m)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (Δ : ℝ) (i j : Fin (n - m)) (hij : i ≠ j),
    IsLoopyLaplacian Q →
    let v : Fin n → ℝ := InteriorDisturbance i j hm
    let W : Matrix (Fin n) (Fin n) ℝ := Δ • OuterProduct v
    let Qt : Matrix (Fin n) (Fin n) ℝ := Q + W
    IsLoopyLaplacian Qt →
    let u : Fin (n - m) → ℝ := UnitVector i - UnitVector j
    let a : Fin m → ℝ := (Accompanying Q hm).mulVec u
    let denom : ℝ := 1 + Δ * InteriorResistance Q i j hm
    (KronReduced Qt hm =
      KronReduced Q hm + ScaledByReal (OuterProduct a) denom) ∧
    0 ≤ InteriorResistance Q i j hm ∧
    (∀ k l : Fin n,
      EffectiveResistance Qt k l =
        EffectiveResistance Q k l -
          (Δ / (1 + Δ *
            EffectiveResistance Q ⟨m + i, by omega⟩ ⟨m + j, by omega⟩)) *
          ‖dotProduct (UnitVector k - UnitVector l)
            ((LaplacianAdjoint Q).mulVec v)‖ ^ 2) ∧
    (Δ > 0 → ∀ k l : Fin n, EffectiveResistance Qt k l ≤ EffectiveResistance Q k l) ∧
    (Δ < 0 → ∀ k l : Fin n, EffectiveResistance Q k l ≤ EffectiveResistance Qt k l)

end Audit.A3629s14
