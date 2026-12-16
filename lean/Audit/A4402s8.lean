import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4402s8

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

noncomputable def multAt {S : Surface} (E : PrimeCurve S) (x : Vec S.d) : ℝ :=
  (sSup {b : ℕ | ∀ f ∈ idealOf E.val, ∃ g : Pol S.d, eval x g ≠ 0 ∧
     g * f ∈ idealOf S.points ⊔ (RingHom.ker (eval x))^b} : ℕ)

def nefUpstairs {S : Surface} (x : Vec S.d) (D : DivR S) (a : ℝ) : Prop :=
  a ≤ 0 ∧ ∀ C, 0 ≤ pairD D (atom C) + a * multAt C x

def ampleUpstairs {S : Surface} (x : Vec S.d) (D : DivR S) (a : ℝ) : Prop :=
  a < 0 ∧ 0 < pairD D D - a^2 ∧ ∀ C, 0 < pairD D (atom C) + a * multAt C x

def effUpstairs {S : Surface} (x : Vec S.d) (D : DivR S) (a : ℝ) : Prop :=
  Effective D ∧ 0 ≤ a + D.sum (fun C r => r * multAt C x)

def bigUpstairs {S : Surface} (x : Vec S.d) (D : DivR S) (a : ℝ) : Prop :=
  ∃ B : DivR S, ∃ b : ℝ, ampleUpstairs x B b ∧ effUpstairs x (D-B) (a-b)

noncomputable def epsilonAt {S : Surface} (D : DivR S) (x : Vec S.d) : ℝ :=
  sSup {t : ℝ | nefUpstairs x D (-t)}

noncomputable def muExceptional {S : Surface} (D : DivR S) (x : Vec S.d) : ℝ :=
  sSup (insert 0 {t : ℝ | 0 < t ∧ bigUpstairs x D (-t)})

def claim_1 : Prop :=
  ∀ (S : Surface) (D : DivR S) (x : Vec S.d), Ample D → x ∈ S.points →
    ¬ IsRatNum (epsilonAt D x) → epsilonAt D x = muExceptional D x

end Audit.A4402s8
