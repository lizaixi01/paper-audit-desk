import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s7

def embAlpha {n m : ℕ} (h : m ≤ n) : Fin m → Fin n :=
  fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

def embInterior {n m : ℕ} (h : m ≤ n) : Fin (n - m) → Fin n :=
  fun j => ⟨m + j.val, by have hj := j.isLt; omega⟩

noncomputable def schurAlpha {n m : ℕ} (h : m ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  M.submatrix (embAlpha h) (embAlpha h)
    - M.submatrix (embAlpha h) (embInterior h)
      * (M.submatrix (embInterior h) (embInterior h))⁻¹
      * M.submatrix (embInterior h) (embAlpha h)

noncomputable def accompanyingAlpha {n m : ℕ} (h : m ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin (n - m)) ℝ :=
  - M.submatrix (embAlpha h) (embInterior h)
    * (M.submatrix (embInterior h) (embInterior h))⁻¹

def reducedAdjacency {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if i = j then ∑ k, R i k else - R i j

def irreducibleMat {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ M a b ≠ 0) i j

def interiorConnected {n m : ℕ} (h : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ a b : Fin (n - m),
    Relation.ReflTransGen
      (fun x y => x ≠ y ∧ A (embInterior h x) (embInterior h y) ≠ 0) a b

def positiveMat {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ i j, 0 < M i j

def claim_1 : Prop :=
  ∀ (n m : ℕ) (hmn : m ≤ n) (hm2 : 2 ≤ m) (hlt : m < n)
    (Q A L : Matrix (Fin n) (Fin n) ℝ),
    A.IsSymm →
    (∀ i j, 0 ≤ A i j) →
    (∀ i, 0 ≤ A i i) →
    L = Matrix.diagonal (fun i => ∑ j, A i j) - A →
    Q = L + Matrix.diagonal (fun i => A i i) →
    Q.IsSymm →
    irreducibleMat Q →
    (irreducibleMat (schurAlpha hmn Q))
    ∧
    ((∀ i j : Fin m, schurAlpha hmn Q i j ≤ Q (embAlpha hmn i) (embAlpha hmn j))
      ∧ (∀ i j : Fin m,
          reducedAdjacency (schurAlpha hmn Q) i j ≥ A (embAlpha hmn i) (embAlpha hmn j)))
    ∧
    (∃ S : Matrix (Fin m) (Fin m) ℝ,
      S = accompanyingAlpha hmn L
        * (1 + Matrix.diagonal (fun j => A (embInterior hmn j) (embInterior hmn j))
          * (L.submatrix (embInterior hmn) (embInterior hmn))⁻¹)⁻¹
        * Matrix.diagonal (fun j => A (embInterior hmn j) (embInterior hmn j))
        * (accompanyingAlpha hmn L).transpose
      ∧ S.IsSymm
      ∧ (∀ i j, 0 ≤ S i j)
      ∧ schurAlpha hmn Q
          = schurAlpha hmn L
            + Matrix.diagonal (fun i => A (embAlpha hmn i) (embAlpha hmn i)) + S
      ∧ (∀ i : Fin m,
          reducedAdjacency (schurAlpha hmn Q) i i
            = A (embAlpha hmn i) (embAlpha hmn i)
              + ∑ j : Fin (n - m),
                  accompanyingAlpha hmn Q i j
                    * A (embInterior hmn j) (embInterior hmn j))
      ∧ (interiorConnected hmn A
          → (∀ i : Fin m, ∃ j : Fin (n - m),
              A (embAlpha hmn i) (embInterior hmn j) ≠ 0)
          → (∃ j : Fin (n - m), 0 < A (embInterior hmn j) (embInterior hmn j))
          → positiveMat S ∧ positiveMat (accompanyingAlpha hmn Q)))

end Audit.A3629s7
