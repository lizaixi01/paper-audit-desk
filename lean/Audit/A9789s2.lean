import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9789s2

def inUnit (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def isBinaryOp (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, inUnit x → inUnit y → inUnit (G x y)

def isFuzzy (f : ℝ → ℝ) : Prop :=
  ∀ x, inUnit x → inUnit (f x)

def opComm (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, inUnit x → inUnit y → G x y = G y x

def opAssoc (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z, inUnit x → inUnit y → inUnit z → G (G x y) z = G x (G y z)

def opMonotone (G : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y1 y2, inUnit x → inUnit y1 → inUnit y2 → y1 ≤ y2 → G x y1 ≤ G x y2) ∧
  (∀ x1 x2 y, inUnit x1 → inUnit x2 → inUnit y → x1 ≤ x2 → G x1 y ≤ G x2 y)

def isTNormOp (T : ℝ → ℝ → ℝ) : Prop :=
  isBinaryOp T ∧ opComm T ∧ opAssoc T ∧ opMonotone T ∧
    (∀ x, inUnit x → T x 1 = x)

def isTConormOp (S : ℝ → ℝ → ℝ) : Prop :=
  isBinaryOp S ∧ opComm S ∧ opAssoc S ∧ opMonotone S ∧
    (∀ x, inUnit x → S x 0 = x)

def isUninormOp (U : ℝ → ℝ → ℝ) (e : ℝ) : Prop :=
  inUnit e ∧ isBinaryOp U ∧ opComm U ∧ opAssoc U ∧ opMonotone U ∧
    (∀ x, inUnit x → U x e = x)

def contOnSquare (G : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
    {p : ℝ × ℝ | inUnit p.1 ∧ inUnit p.2}

noncomputable def underlyingTN (U : ℝ → ℝ → ℝ) (e : ℝ) : ℝ → ℝ → ℝ :=
  fun x y => U (e * x) (e * y) / e

noncomputable def underlyingSN (U : ℝ → ℝ → ℝ) (e : ℝ) : ℝ → ℝ → ℝ :=
  fun x y => (U (e + (1 - e) * x) (e + (1 - e) * y) - e) / (1 - e)

def inWCU (U : ℝ → ℝ → ℝ) (e : ℝ) : Prop :=
  isUninormOp U e ∧ 0 < e ∧ e < 1 ∧
    isTNormOp (underlyingTN U e) ∧ contOnSquare (underlyingTN U e) ∧
    isTConormOp (underlyingSN U e) ∧ contOnSquare (underlyingSN U e)

def inE (e x y : ℝ) : Prop :=
  inUnit x ∧ inUnit y ∧ ¬ (x ≤ e ∧ y ≤ e) ∧ ¬ (e ≤ x ∧ e ≤ y)

def inUmin (U : ℝ → ℝ → ℝ) (e : ℝ) : Prop :=
  isUninormOp U e ∧ 0 < e ∧ e < 1 ∧
    ∀ x y, inE e x y → U x y = min x y

def inZk (k : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  inUnit k ∧ isBinaryOp F ∧ opMonotone F ∧
    (∀ x, inUnit x → x ≤ k → F 0 x = x) ∧
    (∀ x, inUnit x → k ≤ x → F 1 x = x) ∧
    (∀ x, inUnit x → F k x = k ∧ F x k = k)

def fuzzyConvex (f : ℝ → ℝ) : Prop :=
  ∀ x y z, inUnit x → inUnit y → inUnit z → x ≤ y → y ≤ z →
    f y ≥ min (f x) (f z)

noncomputable def convExt (G : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun z => sSup {r : ℝ | ∃ x y : ℝ, inUnit x ∧ inUnit y ∧ G x y = z ∧
    r = min (f x) (g y)}

def fuzzyEq (f g : ℝ → ℝ) : Prop :=
  ∀ z, inUnit z → f z = g z

def cdr (F U : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z, inUnit x → inUnit y → inUnit z → U x y < 1 →
    F (U x y) z = U (F x z) (F y z)

def claim_1 : Prop :=
  ∀ (k : ℝ) (F : ℝ → ℝ → ℝ) (e : ℝ) (U : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
    inZk k F →
    contOnSquare F →
    isUninormOp U e →
    inUmin U e →
    inWCU U e →
    cdr F U →
    isFuzzy h →
    fuzzyConvex h →
    ∀ (f g : ℝ → ℝ), isFuzzy f → isFuzzy g →
      fuzzyEq (convExt U (convExt F f g) h)
        (convExt U (convExt F f h) (convExt F g h))

end Audit.A9789s2
