import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s14

def Congruent (a b m : ℤ) : Prop :=
  ∃ k : ℤ, a - b = m * k

def Coprime (x y : ℤ) : Prop :=
  ∃ u v : ℤ, u * x + v * y = 1

structure Matrix where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def MatrixDet (g : Matrix) : ℤ :=
  g.a * g.d - g.b * g.c

def Gamma0 (n : ℤ) : Type :=
  { g : Matrix // MatrixDet g = 1 ∧ n ∣ g.c }

def Gamma0Semispecial (n h : ℤ) : Type :=
  { g : Matrix //
    MatrixDet g = 1 ∧
    n ∣ g.c ∧
    h ∣ g.b ∧
    Congruent (g.a * g.c) (h * g.b) h }

structure QnData where
  alpha : ℤ
  beta : ℤ
  gamma : ℤ
  r : ℤ
  s : ℤ

def QnValue (x : QnData) (u v : ℤ) : ℤ :=
  x.alpha * u ^ 2 + x.beta * u * v + x.gamma * v ^ 2

def QnDiscriminant (x : QnData) : ℤ :=
  x.beta ^ 2 - 4 * x.alpha * x.gamma

def QnMember (n C D : ℤ) (x : QnData) : Prop :=
  0 < x.alpha ∧
  0 < x.gamma ∧
  QnDiscriminant x = D ∧
  Coprime x.r (n * x.s) ∧
  QnValue x x.r (n * x.s) = n * C

def QnTransform (n : ℤ) (g : Matrix) (x : QnData) : QnData :=
  { alpha := x.alpha * g.a ^ 2 + x.beta * g.a * g.c + x.gamma * g.c ^ 2
    beta := 2 * x.alpha * g.a * g.b +
      x.beta * (g.a * g.d + g.b * g.c) + 2 * x.gamma * g.c * g.d
    gamma := x.alpha * g.b ^ 2 + 2 * x.beta * g.b * g.d + x.gamma * g.d ^ 2
    r := g.a * x.r + n * g.b * x.s
    s := g.c * x.r + g.d * x.s }

def QnRelated (n : ℤ) (x y : QnData) : Prop :=
  ∃ g : Gamma0 n, QnTransform n g.val x = y

def QnOrbit (n : ℤ) (x : QnData) : Set QnData :=
  {y | QnRelated n x y}

def QnOrbitCollection (n C D : ℤ) : Set (Set QnData) :=
  {O | ∃ x : QnData, O = QnOrbit n x ∧ QnMember n C D x}

def QnRoots (n C D : ℤ) : Set ℤ :=
  {m | 0 ≤ m ∧ m < 2 * n * C ∧ Congruent (m ^ 2) D (4 * n * C)}

structure QnhData where
  alpha : ℤ
  beta : ℤ
  gamma : ℤ
  r : ℤ
  s : ℤ

def QnhValue (n h : ℤ) (x : QnhData) (u v : ℤ) : ℚ :=
  (n : ℚ) * x.alpha * u ^ 2 + (x.beta : ℚ) * u * v +
    (x.gamma : ℚ) / h * v ^ 2

def QnhDiscriminant (n : ℤ) (x : QnhData) : ℤ :=
  x.beta ^ 2 - 4 * n * x.alpha * x.gamma

def QnhMember (n h C D : ℤ) (x : QnhData) : Prop :=
  0 < x.alpha ∧
  0 < x.gamma ∧
  QnhDiscriminant n x = D ∧
  Congruent x.gamma x.alpha h ∧
  Coprime x.r ((n / h) * x.s) ∧
  QnhValue n h x x.r (n * x.s) = (C : ℚ)

def QnhTransform (n h : ℤ) (g : Matrix) (x : QnhData) : QnhData :=
  let nPrime := n / h
  { alpha := x.alpha * g.a ^ 2 + x.beta * g.a * g.c +
      nPrime * x.gamma * g.c ^ 2
    beta := 2 * nPrime * x.alpha * g.a * (g.b / h) +
      x.beta * (g.a * g.d + nPrime * g.b * g.c) +
      2 * x.gamma * nPrime * g.c * g.d
    gamma := (nPrime * x.alpha * (g.b / h) ^ 2 +
      x.beta * (g.b / h) * g.d + x.gamma * g.d ^ 2) / h
    r := g.a * x.r + nPrime * x.s * (g.b / h)
    s := g.c * x.r + g.d * x.s }

def QnhRelated (n h : ℤ) (x y : QnhData) : Prop :=
  ∃ g : Gamma0Semispecial n h, QnhTransform n h g.val x = y

def QnhOrbit (n h : ℤ) (x : QnhData) : Set QnhData :=
  {y | QnhRelated n h x y}

def QnhOrbitCollection (n h C D : ℤ) : Set (Set QnhData) :=
  {O | ∃ x : QnhData, O = QnhOrbit n h x ∧ QnhMember n h C D x}

def QnhRoots (n h C D : ℤ) : Set ℤ :=
  {m | 0 ≤ m ∧ m < 2 * n * C ∧
    Congruent (m ^ 2) (D + 4 * C ^ 2 * (n / h)) (4 * n * C)}

def claim_1 : Prop :=
  ∀ n : ℤ, 0 < n →
    ∀ C : ℤ, 0 < C →
      ∀ D : ℤ, D < 0 →
        ∀ h : ℤ, 0 < h →
          h ∣ n ∧ h ∣ 24 ∧ Coprime (n / h - 1) h →
          Nonempty (Equiv (QnRoots n C D) (QnOrbitCollection n C D)) ∧
          Nonempty (Equiv (QnhRoots n h C D) (QnhOrbitCollection n h C D))

end Audit.A2892s14
