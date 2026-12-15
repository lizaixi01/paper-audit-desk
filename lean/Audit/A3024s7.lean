import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s7

noncomputable def dist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt (((p.1 - q.1) ^ 2) + ((p.2 - q.2) ^ 2))

def UnitDistanceGraph (V : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V, dist p q = 1 ∨ dist p q ≠ 1

def InSegment (p a b : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    p = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

def Collinear (p a b : ℝ × ℝ) : Prop :=
  (p.1 - a.1) * (b.2 - a.2) = (p.2 - a.2) * (b.1 - a.1)

noncomputable def rot (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2,
   Real.sin θ * p.1 + Real.cos θ * p.2)

def refl (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

def RotSym (V : Finset (ℝ × ℝ)) (θ : ℝ) : Prop :=
  ∀ p, p ∈ V ↔ rot θ p ∈ V

def ReflSym (V : Finset (ℝ × ℝ)) : Prop :=
  ∀ p, p ∈ V ↔ refl p ∈ V

def TriangularSym (V : Finset (ℝ × ℝ)) : Prop :=
  RotSym V (2 * Real.pi / 3) ∧ ReflSym V

def IsSpindleOn (T : Finset (ℝ × ℝ)) (x a b y c d z : ℝ × ℝ) : Prop :=
  x ∈ T ∧ a ∈ T ∧ b ∈ T ∧ y ∈ T ∧ c ∈ T ∧ d ∈ T ∧ z ∈ T ∧
    ({x, a, b, y, c, d, z} : Finset (ℝ × ℝ)).card = 7 ∧
    dist x a = 1 ∧ dist a b = 1 ∧ dist b x = 1 ∧
    dist x y = 1 ∧ dist y b = 1 ∧ dist a y = Real.sqrt 3 ∧
    dist x c = 1 ∧ dist c d = 1 ∧ dist d x = 1 ∧
    dist x z = 1 ∧ dist z d = 1 ∧ dist c z = Real.sqrt 3 ∧
    dist y z = 1

def ContainsSpindle (T : Finset (ℝ × ℝ)) : Prop :=
  ∃ x a b y c d z : ℝ × ℝ, IsSpindleOn T x a b y c d z

def IsT (T : Finset (ℝ × ℝ)) : Prop :=
  T.card = 9 ∧ UnitDistanceGraph T ∧ ContainsSpindle T ∧
    ∃ x a b y c d z p q : ℝ × ℝ,
      IsSpindleOn T x a b y c d z ∧
      p ∈ T ∧ q ∈ T ∧
      p ∉ ({x, a, b, y, c, d, z} : Finset (ℝ × ℝ)) ∧
      q ∉ ({x, a, b, y, c, d, z} : Finset (ℝ × ℝ)) ∧
      dist x p = 1 ∧ dist p q = 1 ∧ dist q x = 1 ∧
      Collinear p y z ∧ Collinear q y z ∧
      ¬ InSegment p y z ∧ ¬ InSegment q y z

def HasThreeSpindles (U : Finset (ℝ × ℝ)) : Prop :=
  ∃ S₁ S₂ S₃ : Finset (ℝ × ℝ),
    S₁.card = 7 ∧ S₂.card = 7 ∧ S₃.card = 7 ∧
    S₁ ⊆ U ∧ S₂ ⊆ U ∧ S₃ ⊆ U ∧
    ContainsSpindle S₁ ∧ ContainsSpindle S₂ ∧ ContainsSpindle S₃ ∧
    S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃

def IsU (U : Finset (ℝ × ℝ)) : Prop :=
  U.card = 15 ∧ UnitDistanceGraph U ∧ HasThreeSpindles U ∧ TriangularSym U

def claim_1 : Prop :=
  ∃ T : Finset (ℝ × ℝ), IsT T ∧
    ∃ U : Finset (ℝ × ℝ), IsU U

end Audit.A3024s7
