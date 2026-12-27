import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9789s3

def unitInterval : Set ℝ := Set.Icc (0 : ℝ) 1

def unitSquare : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ unitInterval ∧ p.2 ∈ unitInterval}

def rect (a b c d : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d}

def closedSquare (a b x y : ℝ) : Prop :=
  x ∈ Set.Icc a b ∧ y ∈ Set.Icc a b

def closedRect (a b c d x y : ℝ) : Prop :=
  x ∈ Set.Icc a b ∧ y ∈ Set.Icc c d

def mapsUnitSquareToUnit (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, x ∈ unitInterval → y ∈ unitInterval → f x y ∈ unitInterval

def continuousOnUnitSquare (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) unitSquare

def continuousOnRect (f : ℝ → ℝ → ℝ) (a b c d : ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (rect a b c d)

def nondecreasingEachOnUnit (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x1 x2 y, x1 ∈ unitInterval → x2 ∈ unitInterval → y ∈ unitInterval →
    x1 ≤ x2 → f x1 y ≤ f x2 y) ∧
  (∀ x y1 y2, x ∈ unitInterval → y1 ∈ unitInterval → y2 ∈ unitInterval →
    y1 ≤ y2 → f x y1 ≤ f x y2)

def nondecreasingOnRect (f : ℝ → ℝ → ℝ) (a b c d : ℝ) : Prop :=
  (∀ x1 x2 y, x1 ∈ Set.Icc a b → x2 ∈ Set.Icc a b → y ∈ Set.Icc c d →
    x1 ≤ x2 → f x1 y ≤ f x2 y) ∧
  (∀ x y1 y2, x ∈ Set.Icc a b → y1 ∈ Set.Icc c d → y2 ∈ Set.Icc c d →
    y1 ≤ y2 → f x y1 ≤ f x y2)

def continuousIncreasingOnRect (f : ℝ → ℝ → ℝ) (a b c d : ℝ) : Prop :=
  continuousOnRect f a b c d ∧ nondecreasingOnRect f a b c d

def commutativeOnUnit (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, x ∈ unitInterval → y ∈ unitInterval → f x y = f y x

def associativeOnUnit (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z, x ∈ unitInterval → y ∈ unitInterval → z ∈ unitInterval →
    f (f x y) z = f x (f y z)

def isZk (F : ℝ → ℝ → ℝ) (k : ℝ) : Prop :=
  k ∈ unitInterval ∧
  mapsUnitSquareToUnit F ∧
  nondecreasingEachOnUnit F ∧
  (∀ x, x ∈ Set.Icc (0 : ℝ) k → F 0 x = x) ∧
  (∀ x, x ∈ Set.Icc k (1 : ℝ) → F 1 x = x) ∧
  (∀ x, x ∈ unitInterval → F k x = k ∧ F x k = k)

def isContinuousZk (F : ℝ → ℝ → ℝ) (k : ℝ) : Prop :=
  isZk F k ∧ continuousOnUnitSquare F

def isUninormWithNeutral (U : ℝ → ℝ → ℝ) (e : ℝ) : Prop :=
  e ∈ unitInterval ∧
  mapsUnitSquareToUnit U ∧
  commutativeOnUnit U ∧
  associativeOnUnit U ∧
  nondecreasingEachOnUnit U ∧
  (∀ x, x ∈ unitInterval → U x e = x)

def isTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  mapsUnitSquareToUnit T ∧
  commutativeOnUnit T ∧
  associativeOnUnit T ∧
  nondecreasingEachOnUnit T ∧
  (∀ x, x ∈ unitInterval → T x 1 = x)

def isTConorm (S : ℝ → ℝ → ℝ) : Prop :=
  mapsUnitSquareToUnit S ∧
  commutativeOnUnit S ∧
  associativeOnUnit S ∧
  nondecreasingEachOnUnit S ∧
  (∀ x, x ∈ unitInterval → S x 0 = x)

noncomputable def underlyingTN (U : ℝ → ℝ → ℝ) (e : ℝ) : ℝ → ℝ → ℝ :=
  fun x y => U (e * x) (e * y) / e

noncomputable def underlyingTC (U : ℝ → ℝ → ℝ) (e : ℝ) : ℝ → ℝ → ℝ :=
  fun x y => (U (e + (1 - e) * x) (e + (1 - e) * y) - e) / (1 - e)

def isWCU (U : ℝ → ℝ → ℝ) (e : ℝ) : Prop :=
  isUninormWithNeutral U e ∧
  e ∈ Set.Ioo (0 : ℝ) 1 ∧
  isTNorm (underlyingTN U e) ∧
  isTConorm (underlyingTC U e) ∧
  continuousOnUnitSquare (underlyingTN U e) ∧
  continuousOnUnitSquare (underlyingTC U e)

def inE (e x y : ℝ) : Prop :=
  x ∈ unitInterval ∧ y ∈ unitInterval ∧
  ¬ closedSquare 0 e x y ∧
  ¬ closedSquare e 1 x y

def isUmax (U : ℝ → ℝ → ℝ) (e : ℝ) : Prop :=
  isUninormWithNeutral U e ∧
  ∀ x y, inE e x y → U x y = max x y

def isCDl (F U : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z, x ∈ unitInterval → y ∈ unitInterval → z ∈ unitInterval →
    U y z < 1 → F x (U y z) = U (F x y) (F x z)

def equalsOverlineU (U : ℝ → ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ x y, x ∈ unitInterval → y ∈ unitInterval →
    (closedSquare 0 e x y → U x y = min x y) ∧
    (¬ closedSquare 0 e x y → U x y = max x y)

def tConormPower (S : ℝ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Nat.rec (0 : ℝ) (fun _ acc => S acc x) n

def isNilpotentTConorm (S : ℝ → ℝ → ℝ) : Prop :=
  isTConorm S ∧
  continuousOnUnitSquare S ∧
  ∀ x, x ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ n : ℕ, 1 ≤ n ∧ tConormPower S n x = 1

def equalsEqn47 (U : ℝ → ℝ → ℝ) (e a : ℝ) (S : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, x ∈ unitInterval → y ∈ unitInterval →
    (closedSquare 0 e x y → U x y = min x y) ∧
    (closedSquare a 1 x y →
      U x y = a + (1 - a) * S ((x - a) / (1 - a)) ((y - a) / (1 - a))) ∧
    (¬ closedSquare 0 e x y → ¬ closedSquare a 1 x y → U x y = max x y)

def piecewiseF (F A1 A2 A3 B : ℝ → ℝ → ℝ) (k e : ℝ) : Prop :=
  ∀ x y, x ∈ unitInterval → y ∈ unitInterval →
    (closedSquare 0 e x y → F x y = A1 x y) ∧
    (closedSquare e k x y → F x y = A2 x y) ∧
    (closedRect 0 e e k x y → F x y = A3 x y) ∧
    (closedRect e k 0 e x y → F x y = max x y) ∧
    (closedSquare k 1 x y → F x y = B x y) ∧
    (¬ closedSquare 0 e x y →
     ¬ closedSquare e k x y →
     ¬ closedRect 0 e e k x y →
     ¬ closedRect e k 0 e x y →
     ¬ closedSquare k 1 x y →
     F x y = k)

def eqn427Setup (F : ℝ → ℝ → ℝ) (k e : ℝ)
    (A1 A2 A3 B : ℝ → ℝ → ℝ) : Prop :=
  continuousIncreasingOnRect A1 0 e 0 e ∧
  continuousIncreasingOnRect A2 e k e k ∧
  continuousIncreasingOnRect A3 0 e e k ∧
  continuousIncreasingOnRect B k 1 k 1 ∧
  (∀ x, x ∈ Set.Icc (0 : ℝ) e → A1 0 x = x ∧ A1 x 0 = x) ∧
  (∀ y, y ∈ Set.Icc e k → A3 0 y = y) ∧
  (∀ x, x ∈ Set.Icc k (1 : ℝ) → B 1 x = x ∧ B x 1 = x) ∧
  (∀ x, x ∈ Set.Icc e k → A2 x e = x) ∧
  piecewiseF F A1 A2 A3 B k e

def TP (x y : ℝ) : ℝ := x * y

def caseI (F U : ℝ → ℝ → ℝ) (k e : ℝ) : Prop :=
  ∃ A1 A2 A3 B : ℝ → ℝ → ℝ,
    eqn427Setup F k e A1 A2 A3 B ∧ equalsOverlineU U e

def caseII (F U : ℝ → ℝ → ℝ) (k e : ℝ) : Prop :=
  ∃ (a : ℝ) (S A1 A2 A3 B : ℝ → ℝ → ℝ),
    (k ≤ a ∧ a < 1) ∧
    isNilpotentTConorm S ∧
    equalsEqn47 U e a S ∧
    eqn427Setup F k e A1 A2 A3 B ∧
    (∀ x y, x ∈ Set.Icc a 1 → y ∈ Set.Icc a 1 →
      B x y ∈ Set.Icc a 1) ∧
    (∀ x y, x ∈ Set.Icc a 1 → y ∈ Set.Icc a 1 →
      B x y = TP x y)

def exactlyOne (P Q : Prop) : Prop :=
  (P ∧ ¬ Q) ∨ (Q ∧ ¬ P)

def claim_1 : Prop :=
  ∀ (F U : ℝ → ℝ → ℝ) (k e : ℝ),
    isContinuousZk F k →
    isUmax U e →
    isWCU U e →
    (isCDl F U ↔ e < k ∧ exactlyOne (caseI F U k e) (caseII F U k e))

end Audit.A9789s3
