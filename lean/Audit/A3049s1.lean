import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3049s1

noncomputable def cartanBlock (n r : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (ε : Fin n → ℕ) (B : Matrix (Fin r) (Fin n) ℤ) :
    Matrix (Fin (n + r)) (Fin (n + r)) ℚ :=
  (Matrix.fromBlocks (A.map (Int.castRingHom ℚ))
    ((Matrix.diagonal (fun i : Fin n => ((ε i : ℚ))⁻¹)) *
      (B.transpose.map (Int.castRingHom ℚ)))
    (B.map (Int.castRingHom ℚ)) 0).reindex finSumFinEquiv finSumFinEquiv

noncomputable def gramBlock (n r : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (ε : Fin n → ℕ) (B : Matrix (Fin r) (Fin n) ℤ) :
    Matrix (Fin (n + r)) (Fin (n + r)) ℚ :=
  (cartanBlock n r A ε B) *
    Matrix.diagonal (Fin.append (fun i : Fin n => ((ε i : ℚ))⁻¹)
      (fun _ : Fin r => (1 : ℚ)))

structure KMDatum where
  n : ℕ
  r : ℕ
  A : Matrix (Fin n) (Fin n) ℤ
  ε : Fin n → ℕ
  B : Matrix (Fin r) (Fin n) ℤ
  gcmDiag : ∀ i : Fin n, A i i = 2
  gcmOff : ∀ i j : Fin n, i ≠ j → A i j ≤ 0
  gcmZero : ∀ i j : Fin n, A i j = 0 ↔ A j i = 0
  epsPos : ∀ i : Fin n, 0 < ε i
  epsCoprime : Finset.gcd Finset.univ ε = 1
  symmetrizable : ∀ i j : Fin n, (ε i : ℤ) * A i j = (ε j : ℤ) * A j i
  rankEq : r = n - (A.map (Int.castRingHom ℚ)).rank
  detNe : (cartanBlock n r A ε B).det ≠ 0

abbrev hVec (D : KMDatum) : Type := Fin (D.n + D.r) → ℚ

abbrev hDual (D : KMDatum) : Type := Module.Dual ℚ (hVec D)

def hIdx (D : KMDatum) (i : Fin D.n) : Fin (D.n + D.r) := Fin.castAdd D.r i

def dIdx (D : KMDatum) (s : Fin D.r) : Fin (D.n + D.r) := Fin.natAdd D.n s

def hBasis (D : KMDatum) (i : Fin D.n) : hVec D := Pi.single (hIdx D i) 1

def dBasis (D : KMDatum) (s : Fin D.r) : hVec D := Pi.single (dIdx D s) 1

noncomputable def coordDual (D : KMDatum) (p : Fin (D.n + D.r)) : hDual D :=
  (Pi.basisFun ℚ (Fin (D.n + D.r))).coord p

noncomputable def simpleRoot (D : KMDatum) (i : Fin D.n) : hDual D :=
  (∑ j : Fin D.n, (D.A j i : ℚ) • coordDual D (hIdx D j)) +
    ∑ s : Fin D.r, (D.B s i : ℚ) • coordDual D (dIdx D s)

noncomputable def formH (D : KMDatum) (x y : hVec D) : ℚ :=
  ∑ p : Fin (D.n + D.r), ∑ q : Fin (D.n + D.r),
    x p * (gramBlock D.n D.r D.A D.ε D.B) p q * y q

noncomputable def formDual (D : KMDatum) (f g : hDual D) : ℚ :=
  ∑ p : Fin (D.n + D.r), ∑ q : Fin (D.n + D.r),
    f (Pi.single p 1) * ((gramBlock D.n D.r D.A D.ε D.B)⁻¹) p q * g (Pi.single q 1)

noncomputable def betaRoot (D : KMDatum) (s : Fin D.r) : hDual D :=
  ∑ q : Fin (D.n + D.r),
    (gramBlock D.n D.r D.A D.ε D.B) (dIdx D s) q • coordDual D q

noncomputable def qveeExt (D : KMDatum) : Submodule ℤ (hVec D) :=
  Submodule.span ℤ ((Set.range (hBasis D)) ∪ (Set.range (dBasis D)))

noncomputable def qExt (D : KMDatum) : Submodule ℤ (hDual D) :=
  Submodule.span ℤ ((Set.range (simpleRoot D)) ∪ (Set.range (betaRoot D)))

def weightLatticeP (D : KMDatum) : Set (hDual D) :=
  {f | ∀ z ∈ qveeExt D, ∃ m : ℤ, f z = (m : ℚ)}

def coweightLatticePv (D : KMDatum) : Set (hVec D) :=
  {x | ∀ g ∈ qExt D, ∃ m : ℤ, g x = (m : ℚ)}

noncomputable def detAext (D : KMDatum) : ℚ := (cartanBlock D.n D.r D.A D.ε D.B).det

def claim_1 : Prop :=
  ∀ D : KMDatum,
    (∀ f ∈ weightLatticeP D, ∀ g ∈ weightLatticeP D,
      ∃ m : ℤ, formDual D f g = (m : ℚ) / detAext D) ∧
    (∀ f ∈ weightLatticeP D, ∀ x ∈ coweightLatticePv D,
      ∃ m : ℤ, f x = (m : ℚ) / detAext D)

end Audit.A3049s1
