import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3222s25

def Mat := Nat → Nat → ℝ

def matAdd (A B : Mat) : Mat := fun i j => A i j + B i j

def matSub (A B : Mat) : Mat := fun i j => A i j - B i j

def matScale (c : ℝ) (A : Mat) : Mat := fun i j => c * A i j

def kronecker (p q : Nat) (A B : Mat) : Mat :=
  fun i j => A (i / q) (j / q) * B (i % q) (j % q)

def identityMatrix (n : Nat) : Mat := fun i j =>
  if i = j then 1 else 0

def Jmat (a b : Nat) : Mat := fun i j =>
  if i + 1 = a ∧ j + 1 = b then 1 else 0

def pathEdgeSign (r i : Nat) : ℝ :=
  if i < r then -1 else 1

def signedPathAdjacency (m r : Nat) : Mat := fun i j =>
  if j = i + 1 ∧ i < m - 1 then
    pathEdgeSign r i
  else if i = j + 1 ∧ j < m - 1 then
    pathEdgeSign r j
  else
    0

def signedGridAdjacency (m r1 n r2 : Nat) : Mat :=
  matAdd
    (kronecker n n (signedPathAdjacency m r1) (identityMatrix n))
    (kronecker m m (identityMatrix m) (signedPathAdjacency n r2))

def signedGridLaplacianPrinted (m r1 n r2 : Nat) : Mat :=
  matSub
    (matSub
      (matScale 4 (identityMatrix (m * n)))
      (kronecker n n
        (matAdd
          (signedPathAdjacency n r2)
          (matAdd (Jmat 1 1) (Jmat m m)))
        (identityMatrix n)))
    (kronecker m m
      (identityMatrix m)
      (matAdd
        (signedPathAdjacency n r2)
        (matAdd (Jmat 1 1) (Jmat n n))))

noncomputable def signedGridEigenvalue (m n i j : Nat) : ℝ :=
  2 * (Real.cos (Real.pi * (i : ℝ) / ((m + 1 : Nat) : ℝ)) +
    Real.cos (Real.pi * (j : ℝ) / ((n + 1 : Nat) : ℝ)))

noncomputable def signedGridLaplacianEigenvalue (m n i j : Nat) : ℝ :=
  2 * (2 + Real.cos (Real.pi * (i : ℝ) / ((m : Nat) : ℝ)) +
    Real.cos (Real.pi * (j : ℝ) / ((n : Nat) : ℝ)))

noncomputable def signedGridEnergy (m n : Nat) : ℝ :=
  2 * Finset.sum (Finset.Icc 1 m) (fun i =>
    Finset.sum (Finset.Icc 1 n) (fun j =>
      |Real.cos (Real.pi * (i : ℝ) / ((m + 1 : Nat) : ℝ)) +
       Real.cos (Real.pi * (j : ℝ) / ((n + 1 : Nat) : ℝ))|))

noncomputable def signedGridLaplacianEnergy (m n : Nat) : ℝ :=
  2 * Finset.sum (Finset.Icc 1 m) (fun i =>
    Finset.sum (Finset.Icc 1 n) (fun j =>
      |Real.cos (Real.pi * (i : ℝ) / ((m : Nat) : ℝ)) +
       Real.cos (Real.pi * (j : ℝ) / ((n : Nat) : ℝ)) -
       (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (n : ℝ)|))

def balancedSignedGrid (m r1 n r2 : Nat) : Prop :=
  ∃ s : Nat → ℝ,
    (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ i j,
      0 ≤ s i * signedGridAdjacency m r1 n r2 i j * s j ∧
      s i * signedGridAdjacency m r1 n r2 i j * s j =
        |signedGridAdjacency m r1 n r2 i j|

def claim_1 : Prop :=
  ∀ (m r1 n r2 : Nat),
    0 < m ∧ 0 < n ∧ 0 ≤ r1 ∧ r1 ≤ m - 1 ∧ 0 ≤ r2 ∧ r2 ≤ n - 1 →
      balancedSignedGrid m r1 n r2 ∧
      (∀ i j,
        signedGridAdjacency m r1 n r2 i j =
          (matAdd
            (kronecker n n (signedPathAdjacency m r1) (identityMatrix n))
            (kronecker m m (identityMatrix m) (signedPathAdjacency n r2))) i j) ∧
      (∀ i j,
        signedGridLaplacianPrinted m r1 n r2 i j =
          (matSub
            (matSub
              (matScale 4 (identityMatrix (m * n)))
              (kronecker n n
                (matAdd
                  (signedPathAdjacency n r2)
                  (matAdd (Jmat 1 1) (Jmat m m)))
                (identityMatrix n)))
            (kronecker m m
              (identityMatrix m)
              (matAdd
                (signedPathAdjacency n r2)
                (matAdd (Jmat 1 1) (Jmat n n))))) i j) ∧
      (∀ i j,
        1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ n →
          signedGridEigenvalue m n i j =
            2 * (Real.cos (Real.pi * (i : ℝ) / ((m + 1 : Nat) : ℝ)) +
              Real.cos (Real.pi * (j : ℝ) / ((n + 1 : Nat) : ℝ)))) ∧
      signedGridEnergy m n =
        2 * Finset.sum (Finset.Icc 1 m) (fun i =>
          Finset.sum (Finset.Icc 1 n) (fun j =>
            |Real.cos (Real.pi * (i : ℝ) / ((m + 1 : Nat) : ℝ)) +
             Real.cos (Real.pi * (j : ℝ) / ((n + 1 : Nat) : ℝ))|)) ∧
      (∀ i j,
        1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ n →
          signedGridLaplacianEigenvalue m n i j =
            2 * (2 + Real.cos (Real.pi * (i : ℝ) / ((m : Nat) : ℝ)) +
              Real.cos (Real.pi * (j : ℝ) / ((n : Nat) : ℝ)))) ∧
      signedGridLaplacianEigenvalue m n m n = 0 ∧
      (∀ i j,
        1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ n →
          (signedGridLaplacianEigenvalue m n i j = 0 ↔ i = m ∧ j = n)) ∧
      (∀ i j,
        1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ n ∧
          ¬(i = m ∧ j = n) →
          0 < signedGridLaplacianEigenvalue m n i j) ∧
      signedGridLaplacianEnergy m n =
        2 * Finset.sum (Finset.Icc 1 m) (fun i =>
          Finset.sum (Finset.Icc 1 n) (fun j =>
            |Real.cos (Real.pi * (i : ℝ) / ((m : Nat) : ℝ)) +
             Real.cos (Real.pi * (j : ℝ) / ((n : Nat) : ℝ)) -
             (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (n : ℝ)|))

end Audit.A3222s25
