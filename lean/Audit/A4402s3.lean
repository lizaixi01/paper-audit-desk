import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4402s3

open MvPolynomial

abbrev Vec (d : ℕ) := Fin d → ℂ
abbrev Pol (d : ℕ) := MvPolynomial (Fin d) ℂ

noncomputable def idealOf {d : ℕ} (S : Set (Vec d)) : Ideal (Pol d) :=
  ⨅ x : S, RingHom.ker (eval x.val)

noncomputable def tanDim {d : ℕ} (S : Set (Vec d)) (x : Vec d) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {v : Vec d |
    ∀ f ∈ idealOf S, ∑ j, eval x (pderiv j f) * v j = 0})

def ProjIrred {d : ℕ} (S : Set (Vec d)) : Prop :=
  S.Nonempty ∧ (idealOf S).IsPrime ∧
  (∀ x : Vec d, x ∈ S ↔ x ≠ 0 ∧ ∀ f ∈ idealOf S, eval x f = 0) ∧
  ∀ z : ℂ, z ≠ 0 → ∀ x ∈ S, z • x ∈ S

structure Surface where
  d : ℕ
  points : Set (Vec d)
  irred : ProjIrred points
  smooth : ∀ x ∈ points, tanDim points x = 3

abbrev PrimeCurve (S : Surface) :=
  {C : Set (Vec S.d) // C ⊆ S.points ∧ ProjIrred C ∧
    (∀ x ∈ C, 2 ≤ tanDim C x) ∧ ∃ x ∈ C, tanDim C x = 2}

abbrev DivR (S : Surface) := PrimeCurve S →₀ ℝ

def Flag {S : Surface} (C : PrimeCurve S) (x : Vec S.d) : Prop :=
  x ∈ C.val ∧ ∀ y ∈ C.val, tanDim C.val y = 2

noncomputable def atom {S : Surface} (C : PrimeCurve S) : DivR S := Finsupp.single C 1

def Effective {S : Surface} (E : DivR S) : Prop := ∀ C, 0 ≤ E C

def IsRatNum (x : ℝ) : Prop := ∃ r : ℚ, (r : ℝ) = x

def RatDiv {S : Surface} (E : DivR S) : Prop := ∀ C, IsRatNum (E C)

def orderAtLeast {S : Surface} (C : PrimeCurve S) (f : Pol S.d) (e : ℕ) : Prop :=
  ∃ h : Pol S.d, h ∉ idealOf C.val ∧
    h * f ∈ idealOf S.points ⊔ (idealOf C.val)^e

noncomputable def hTwist {S : Surface} (Z : PrimeCurve S → ℕ) (m : ℕ) : ℝ :=
  (Module.finrank ℂ (Submodule.span ℂ {u : S.points → ℂ |
    ∃ f : Pol S.d, f.IsHomogeneous m ∧ (∀ E, orderAtLeast E f (Z E)) ∧
      u = fun x => eval x.val f}) : ℝ)

noncomputable def intPair {S : Surface} (C B : PrimeCurve S) : ℝ := by
  classical
  let a : PrimeCurve S → ℕ := fun E => if E = C then 1 else 0
  let b : PrimeCurve S → ℕ := fun E => if E = B then 1 else 0
  exact Filter.limUnder Filter.atTop (fun m : ℕ =>
    hTwist (S := S) 0 m - hTwist a m - hTwist b m + hTwist (a+b) m)

noncomputable def pairD {S : Surface} (D E : DivR S) : ℝ :=
  D.sum fun C r => E.sum fun B t => r*t*intPair C B

def Nef {S : Surface} (D : DivR S) : Prop := ∀ C, 0 ≤ pairD D (atom C)

def Ample {S : Surface} (D : DivR S) : Prop :=
  0 < pairD D D ∧ ∀ C, 0 < pairD D (atom C)

def BigD {S : Surface} (D : DivR S) : Prop :=
  ∃ A : DivR S, Ample A ∧ Effective (D-A)

def PseudoEff {S : Surface} (D : DivR S) : Prop :=
  ∃ A : DivR S, Ample A ∧ ∀ ε : ℝ, 0 < ε → BigD (D + ε • A)

noncomputable def threshold {S : Surface} (D : DivR S) (C : PrimeCurve S) : ℝ :=
  sSup (insert 0 {t : ℝ | 0 < t ∧ BigD (D-t • atom C)})

def Zariski {S : Surface} (D N : DivR S) : Prop :=
  Effective N ∧ Nef (D-N) ∧ (∀ E ∈ N.support, pairD (D-N) (atom E) = 0) ∧
    ∀ Z : DivR S, Z.support ⊆ N.support → Z ≠ 0 → pairD Z Z < 0

noncomputable def negativePart {S : Surface} (D : DivR S) : DivR S := by
  classical
  exact if h : ∃ N, Zariski D N then Classical.choose h else 0

noncomputable def leftEnd {S : Surface} (D : DivR S) (C : PrimeCurve S) : ℝ :=
  negativePart D C

noncomputable def backN {S : Surface} (D : DivR S) (C : PrimeCurve S) (s : ℝ) : DivR S :=
  negativePart (D - (threshold D C - s) • atom C)

noncomputable def localOrder {S : Surface} (C E : PrimeCurve S) (x : Vec S.d) : ℝ :=
  (sSup {b : ℕ | ∀ f ∈ idealOf E.val, ∃ g : Pol S.d, eval x g ≠ 0 ∧
    g*f ∈ idealOf C.val ⊔ (RingHom.ker (eval x))^b} : ℕ)

noncomputable def lowerEdge {S : Surface} (D : DivR S) (C : PrimeCurve S) (x : Vec S.d)
    (t : ℝ) : ℝ :=
  (negativePart (D-t • atom C)).sum (fun E r => r * localOrder C E x)

noncomputable def upperEdge {S : Surface} (D : DivR S) (C : PrimeCurve S) (x : Vec S.d)
    (t : ℝ) : ℝ :=
  lowerEdge D C x t + pairD (D - t • atom C - negativePart (D - t • atom C)) (atom C)

def polygonSet {S : Surface} (D : DivR S) (C : PrimeCurve S) (x : Vec S.d) : Set (ℝ × ℝ) :=
  {p | leftEnd D C ≤ p.1 ∧ p.1 ≤ threshold D C ∧
    lowerEdge D C x p.1 ≤ p.2 ∧ p.2 ≤ upperEdge D C x p.1}

def quadraticRoot (a : ℝ) : Prop :=
  ∃ u v w : ℚ, u ≠ 0 ∧ (u:ℝ)*a^2 + (v:ℝ)*a + w = 0

def claim_1 : Prop :=
  ∀ (S : Surface) (D : DivR S) (C : PrimeCurve S) (x : Vec S.d),
    BigD D → RatDiv D → Flag C x →
    (∀ p ∈ (polygonSet D C x).extremePoints ℝ, p.1 ∈ Set.Ico (leftEnd D C) (threshold D C) →
      IsRatNum p.1 ∧ IsRatNum p.2) ∧
    (IsRatNum (threshold D C) ∨ quadraticRoot (threshold D C))

end Audit.A4402s3
