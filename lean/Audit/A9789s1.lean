import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9789s1

def square : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 }

def IsFuzzy (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ f x ∧ f x ≤ 1

def RangeUnit (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ G x y ∧ G x y ≤ 1

def MonotoneFirst (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ∀ x1 x2 : ℝ,
    0 ≤ x1 → x1 ≤ 1 → 0 ≤ x2 → x2 ≤ 1 → x1 ≤ x2 → G x1 y ≤ G x2 y

def MonotoneSecond (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ y1 y2 : ℝ,
    0 ≤ y1 → y1 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 → y1 ≤ y2 → G x y1 ≤ G x y2

def MonotoneEach (G : ℝ → ℝ → ℝ) : Prop :=
  MonotoneFirst G ∧ MonotoneSecond G

def CommutativeOnUnit (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → G x y = G y x

def AssociativeOnUnit (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
    G (G x y) z = G x (G y z)

def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  RangeUnit T ∧ CommutativeOnUnit T ∧ AssociativeOnUnit T ∧ MonotoneEach T ∧
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → T x 1 = x

def IsTConorm (S : ℝ → ℝ → ℝ) : Prop :=
  RangeUnit S ∧ CommutativeOnUnit S ∧ AssociativeOnUnit S ∧ MonotoneEach S ∧
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → S x 0 = x

def IsUninormWithNeutral (U : ℝ → ℝ → ℝ) (e : ℝ) : Prop :=
  0 ≤ e ∧ e ≤ 1 ∧ RangeUnit U ∧ CommutativeOnUnit U ∧ AssociativeOnUnit U ∧
  MonotoneEach U ∧
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → U x e = x

def InZk (F : ℝ → ℝ → ℝ) (k : ℝ) : Prop :=
  0 ≤ k ∧ k ≤ 1 ∧ RangeUnit F ∧ MonotoneEach F ∧
  (∀ x : ℝ, 0 ≤ x → x ≤ 1 → F k x = k ∧ F x k = k) ∧
  (∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≤ k → F 0 x = x) ∧
  (∀ x : ℝ, 0 ≤ x → x ≤ 1 → k ≤ x → F 1 x = x)

def InE (e x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
  ¬ ((x ≤ e ∧ y ≤ e) ∨ (e ≤ x ∧ e ≤ y))

def InUMax (U : ℝ → ℝ → ℝ) (e : ℝ) : Prop :=
  IsUninormWithNeutral U e ∧
  ∀ x y : ℝ, InE e x y → U x y = max x y

noncomputable def underlyingT (U : ℝ → ℝ → ℝ) (e x y : ℝ) : ℝ :=
  U (e * x) (e * y) / e

noncomputable def underlyingS (U : ℝ → ℝ → ℝ) (e x y : ℝ) : ℝ :=
  (U (e + (1 - e) * x) (e + (1 - e) * y) - e) / (1 - e)

def ContinuousOnSquare (G : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) square

def InWCU (U : ℝ → ℝ → ℝ) (e : ℝ) : Prop :=
  IsUninormWithNeutral U e ∧ 0 < e ∧ e < 1 ∧
  IsTNorm (underlyingT U e) ∧ ContinuousOnSquare (underlyingT U e) ∧
  IsTConorm (underlyingS U e) ∧ ContinuousOnSquare (underlyingS U e)

def CDr (F U : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
    U x y < 1 → F (U x y) z = U (F x z) (F y z)

noncomputable def conv (G : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun z : ℝ =>
    sSup (insert (0 : ℝ) { w : ℝ |
      0 ≤ w ∧ w ≤ 1 ∧
      ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
        G x y = z ∧ w = min (f x) (g y) })

def IsConvexFuzzy (f : ℝ → ℝ) : Prop :=
  IsFuzzy f ∧
  ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
    x ≤ y → y ≤ z → f y ≥ min (f x) (f z)

def claim_1 : Prop :=
  ∀ (k e : ℝ) (F U : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
    InZk F k →
    ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) square →
    InUMax U e →
    InWCU U e →
    CDr F U →
    IsConvexFuzzy h →
    ∀ (f g : ℝ → ℝ),
      IsFuzzy f →
      IsFuzzy g →
      ∀ z : ℝ,
        0 ≤ z → z ≤ 1 →
        conv U (conv F f g) h z =
          conv U (conv F f h) (conv F g h) z

end Audit.A9789s1
