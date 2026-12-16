import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s14

noncomputable def eVec {m : Nat} (i : Fin m) : Fin m -> ℝ :=
  fun t => if t = i then 1 else 0

def embB {n k : Nat} (hkn : k <= n) (t : Fin (n - k)) : Fin n :=
  ⟨k + t.val, by have ht := t.isLt; omega⟩

def blockAA {n k : Nat} (hkn : k <= n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Q.submatrix (Fin.castLE hkn) (Fin.castLE hkn)

def blockAB {n k : Nat} (hkn : k <= n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin (n - k)) ℝ :=
  Q.submatrix (Fin.castLE hkn) (embB hkn)

def blockBA {n k : Nat} (hkn : k <= n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n - k)) (Fin k) ℝ :=
  Q.submatrix (embB hkn) (Fin.castLE hkn)

def blockBB {n k : Nat} (hkn : k <= n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  Q.submatrix (embB hkn) (embB hkn)

noncomputable def kronRed {n k : Nat} (hkn : k <= n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  blockAA hkn Q - blockAB hkn Q * (blockBB hkn Q)⁻¹ * blockBA hkn Q

noncomputable def accompanying {n k : Nat} (hkn : k <= n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin (n - k)) ℝ :=
  - blockAB hkn Q * (blockBB hkn Q)⁻¹

def outerProd {m : Nat} (u : Fin m -> ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => u i * u j

def isLoopyIrred {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ,
    A.transpose = A ∧
    (∀ i j : Fin n, 0 <= A i j) ∧
    (∀ i j : Fin n, Q i j = if i = j then ∑ x : Fin n, A i x else - A i j) ∧
    (∀ i j : Fin n, Relation.ReflTransGen (fun x y : Fin n => x ≠ y ∧ 0 < A x y) i j)

def isMoorePenrose {n : Nat} (Q P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q * P * Q = Q ∧ P * Q * P = P ∧
  (Q * P).transpose = Q * P ∧ (P * Q).transpose = P * Q

def quadForm {n : Nat} (P : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n -> ℝ) : ℝ :=
  ∑ i : Fin n, u i * (Matrix.mulVec P v) i

noncomputable def perturbW {n k : Nat} (hkn : k <= n) (delta : ℝ)
    (i j : Fin (n - k)) : Matrix (Fin n) (Fin n) ℝ :=
  delta • outerProd (eVec (embB hkn i) - eVec (embB hkn j))

def claim_1 : Prop :=
  ∀ (n k : Nat) (hkn : k <= n), 2 <= k -> k < n ->
  ∀ (Q : Matrix (Fin n) (Fin n) ℝ), isLoopyIrred Q ->
  IsUnit (blockBB hkn Q).det ->
  ∀ (delta : ℝ) (i j : Fin (n - k)), i ≠ j ->
  isLoopyIrred (Q + perturbW hkn delta i j) ->
  IsUnit (blockBB hkn (Q + perturbW hkn delta i j)).det ->
  ∀ (P Pt : Matrix (Fin n) (Fin n) ℝ),
  isMoorePenrose Q P -> isMoorePenrose (Q + perturbW hkn delta i j) Pt ->
  (1 + delta * quadForm (blockBB hkn Q)⁻¹ (eVec i - eVec j) (eVec i - eVec j)) ≠ 0 ->
  (1 + delta * quadForm P (eVec (embB hkn i) - eVec (embB hkn j))
    (eVec (embB hkn i) - eVec (embB hkn j))) ≠ 0 ->
  (kronRed hkn (Q + perturbW hkn delta i j) =
    kronRed hkn Q +
      (1 + delta * quadForm (blockBB hkn Q)⁻¹ (eVec i - eVec j) (eVec i - eVec j))⁻¹ •
        (delta •
          outerProd (Matrix.mulVec (accompanying hkn Q) (eVec i - eVec j)))) ∧
  0 <= quadForm (blockBB hkn Q)⁻¹ (eVec i - eVec j) (eVec i - eVec j) ∧
  ∀ p q : Fin n,
    quadForm Pt (eVec p - eVec q) (eVec p - eVec q) =
      quadForm P (eVec p - eVec q) (eVec p - eVec q) -
        delta / (1 + delta *
          quadForm P (eVec (embB hkn i) - eVec (embB hkn j))
            (eVec (embB hkn i) - eVec (embB hkn j))) *
          ‖quadForm P (eVec p - eVec q)
            (eVec (embB hkn i) - eVec (embB hkn j))‖ ^ 2 ∧
    (0 < delta ->
      quadForm Pt (eVec p - eVec q) (eVec p - eVec q) <=
        quadForm P (eVec p - eVec q) (eVec p - eVec q)) ∧
    (delta < 0 ->
      quadForm P (eVec p - eVec q) (eVec p - eVec q) <=
        quadForm Pt (eVec p - eVec q) (eVec p - eVec q))

end Audit.A3629s14
