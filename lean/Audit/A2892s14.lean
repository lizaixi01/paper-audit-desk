import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s14

structure IntegralMatrix where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

structure MarkedForm where
  alpha : ℤ
  beta : ℤ
  gamma : ℤ
  r : ℤ
  s : ℤ

def determinantOne (A : IntegralMatrix) : Prop := A.a*A.d - A.b*A.c = 1

def gammaZero (m : ℤ) (A : IntegralMatrix) : Prop :=
  determinantOne A ∧ m ∣ A.c

def semicolonGroup (n h : ℤ) (A : IntegralMatrix) : Prop :=
  gammaZero (n/h) A ∧ h ∣ A.a*(A.c/(n/h)) - A.b*A.d

def evaluate (Q : MarkedForm) : ℤ :=
  Q.alpha*Q.r^2 + Q.beta*Q.r*Q.s + Q.gamma*Q.s^2

def discriminant (Q : MarkedForm) : ℤ := Q.beta^2 - 4*Q.alpha*Q.gamma

def ordinaryForms (n C D : ℤ) : Set MarkedForm :=
  {Q | 0 < Q.alpha ∧ 0 < Q.gamma ∧ discriminant Q = D ∧
    n ∣ Q.alpha ∧ n ∣ Q.s ∧ IsCoprime Q.r Q.s ∧ evaluate Q = n*C}

def markedForms (n h C D : ℤ) : Set MarkedForm :=
  {Q | 0 < Q.alpha ∧ 0 < Q.gamma ∧ discriminant Q = D ∧
    n/h ∣ Q.alpha ∧ n/h ∣ Q.s ∧ IsCoprime Q.r Q.s ∧
    h ∣ Q.gamma - Q.alpha/(n/h) ∧ h * evaluate Q = C}

def act (Q : MarkedForm) (A : IntegralMatrix) : MarkedForm :=
  ⟨Q.alpha*A.a^2 + Q.beta*A.a*A.c + Q.gamma*A.c^2,
    2*Q.alpha*A.a*A.b + Q.beta*(A.a*A.d + A.b*A.c) + 2*Q.gamma*A.c*A.d,
    Q.alpha*A.b^2 + Q.beta*A.b*A.d + Q.gamma*A.d^2,
    A.d*Q.r - A.b*Q.s, -A.c*Q.r + A.a*Q.s⟩

def orbits (G : IntegralMatrix → Prop) (X : Set MarkedForm) : Set (Set MarkedForm) :=
  {Y | ∃ Q ∈ X, Y = {P | ∃ A, G A ∧ act Q A = P}}

def roots (N D : ℤ) : Set ℤ :=
  {m | 0 ≤ m ∧ m < 2*N ∧ (m^2 ≡ D [ZMOD 4*N])}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  (∀ n C D : ℤ, 0 < n → 0 < C → D < 0 →
    Nonempty (↥(roots (n*C) D) ≃ ↥(orbits (gammaZero n) (ordinaryForms n C D)))) ∧
  (∀ n h C D : ℤ, 0 < n → 0 < h → h ∣ n → h ∣ (24 : ℤ) →
    IsCoprime (n/h - 1) h → 0 < C → D < 0 →
    Nonempty (↥(roots (n*C) (D + 4*C^2*(n/h))) ≃
      ↥(orbits (semicolonGroup n h) (markedForms n h C D))))

end Audit.A2892s14
