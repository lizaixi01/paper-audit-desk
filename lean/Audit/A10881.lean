import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10881

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

-- L151-166. The density ratio is dP/dQ. Null sets do not affect the essential supremum.
-- Lack of absolute continuity has infinite cost, as does divergent relative entropy.
noncomputable def renyiD {X : Type*} [MeasurableSpace X] (a : WithTop ℝ)
    (P Q : Measure X) : EReal :=
  if P ≪ Q then
    if a = ⊤ then ENNReal.log (essSup (P.rnDeriv Q) Q)
    else if a = 1 then
      let g := fun x => Real.log ((P.rnDeriv Q x).toReal)
      if Integrable g P then ((∫ x, g x ∂P : ℝ) : EReal) else ⊤
    else
      let t := a.untopD 1
      (((t - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (∫⁻ x, (P.rnDeriv Q x) ^ t ∂Q)
  else ⊤

def hasRDP {D X : Type*} [MeasurableSpace X] (adj : D → D → Prop)
    (a : WithTop ℝ) (e : EReal) (f : D → Measure X) : Prop :=
  ∀ d d', adj d d' → renyiD a (f d) (f d') ≤ e

def hasDP {D X : Type*} [MeasurableSpace X] (adj : D → D → Prop)
    (e δ : ℝ) (f : D → Measure X) : Prop :=
  ∀ d d', adj d d' → ∀ S : Set X, MeasurableSet S →
    (f d).real S ≤ Real.exp e * (f d').real S + δ

def isLawFamily {D X : Type*} [MeasurableSpace X] (f : D → Measure X) : Prop :=
  ∀ d, IsProbabilityMeasure (f d)

-- [REPAIR] SAFE_GENERALIZATION: arbitrary measurable output spaces, with RDP at each fixed first output as in L239.
def claim_1 : Prop :=
  ∀ (D X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    (adj : D → D → Prop) (a : WithTop ℝ) (e₁ e₂ : ℝ)
    (f : D → Measure X) (g : D → Kernel X Y),
    1 ≤ a → isLawFamily f → (∀ d, IsMarkovKernel (g d)) →
    hasRDP adj a e₁ f → (∀ x, hasRDP adj a e₂ (fun d => g d x)) →
    hasRDP adj a ((e₁ + e₂ : ℝ) : EReal) (fun d => (f d).compProd (g d))

-- Literal L266 direction. L275 instead uses adjacency of the inputs to obtain a path of images.
def printedStable {B D : Type*} (src : B → B → Prop) (dst : D → D → Prop)
    (k : ℕ) (g : B → D) : Prop :=
  ∀ x y, dst (g x) (g y) → ∃ path : ℕ → B,
    path 0 = x ∧ path k = y ∧ ∀ i, i < k → src (path i) (path (i+1))

-- [REPAIR] IMPLICIT_GUARD: c counts doublings in L273, hence is natural including zero.
-- Use the printed stability definition L266 without silently reversing its implication to L275.
def claim_2 : Prop :=
  ∀ (B D X : Type*) [MeasurableSpace X] (src : B → B → Prop) (dst : D → D → Prop)
    (a : WithTop ℝ) (e : ℝ) (c : ℕ) (f : D → Measure X) (g : B → D),
    isLawFamily f → hasRDP dst a e f → printedStable src dst (2^c) g →
    (↑((2:ℝ)^(c+1)) : WithTop ℝ) ≤ a →
    hasRDP src (if a = ⊤ then ⊤ else ↑(a.untopD 1 / 2^c)) (((3:ℝ)^c * e : ℝ) : EReal) (f ∘ g)

-- [REPAIR] IMPLICIT_GUARD: a > 1 avoids the singular denominator at one. At infinity the correction tends to zero.
def claim_3 : Prop :=
  ∀ (D X : Type*) [MeasurableSpace X] (adj : D → D → Prop)
    (a : WithTop ℝ) (e : ℝ) (f : D → Measure X),
    1 < a → isLawFamily f → hasRDP adj a e f →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    hasDP adj (e + if a = ⊤ then 0 else Real.log (1 / δ) / (a.untopD 1 - 1)) δ f

-- [REPAIR] SAFE_GENERALIZATION: include the infinite order by the limit of the bound, zero for e = 0.
-- [REPAIR] SAFE_GENERALIZATION: allow probability measures on any measurable space, using dP/dQ in place of a density ratio.
-- [REPAIR] IMPLICIT_GUARD: use essential supremum modulo null sets per L180 for the L166 bound, implied by a pointwise bound.
def claim_4 : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (P Q : Measure X) (e : ℝ),
    IsProbabilityMeasure P → IsProbabilityMeasure Q →
    renyiD ⊤ P Q ≤ e → renyiD ⊤ Q P ≤ e →
    (∀ a : ℝ, 1 ≤ a → renyiD (↑a) P Q ≤ ((2 * a * e^2 : ℝ) : EReal)) ∧
    renyiD ⊤ P Q ≤ (if e = 0 then (0 : EReal) else ⊤)

-- An initial law independent of the input, then n successive conditional releases.
-- Each history may be retained in full. A measurable output map may also discard information.
def adaptiveDP {D : Type} (adj : D → D → Prop) (e : ℝ)
    (n : ℕ) {U : Type} [mU : MeasurableSpace U] (F : D → Measure U) : Prop :=
  Nat.rec (motive := fun _ => ∀ (X : Type) (_ : MeasurableSpace X), (D → Measure X) → Prop)
    (fun X _ f => ∃ P : Measure X, IsProbabilityMeasure P ∧ ∀ d, f d = P)
    (fun _ prev X _ f => ∃ (H Y : Type) (_mh : MeasurableSpace H) (_my : MeasurableSpace Y)
      (h : D → Measure H) (k : D → Kernel H Y) (out : H × Y → X),
      prev H _mh h ∧ (∀ d, IsMarkovKernel (k d)) ∧
      (∀ z, hasDP adj e 0 (fun d => k d z)) ∧ Measurable out ∧
      ∀ d, f d = ((h d).compProd (k d)).map out)
    n U mU F

-- [REPAIR] IMPLICIT_GUARD: adjacency is symmetric and e is a nonnegative privacy budget. When Q(S) vanishes the continuous RHS is zero.
-- [REPAIR] SAFE_GENERALIZATION: allow input-independent initial coins and measurable postprocessing at each round, including zero rounds.
def claim_5 : Prop :=
  ∀ (D X : Type) [MeasurableSpace X] (adj : D → D → Prop), Symmetric adj →
    ∀ (n : ℕ) (e : ℝ) (f : D → Measure X), 0 ≤ e → adaptiveDP adj e n f →
    ∀ d d', adj d d' → ∀ S : Set X, MeasurableSet S →
    let q := (f d').real S
    (f d).real S ≤ if q = 0 then 0 else Real.exp (2 * e * Real.sqrt (n * Real.log (1 / q))) * q

-- [REPAIR] IMPLICIT_GUARD: adjacency of input pairs is symmetric and the privacy budget is nonnegative.
-- [REPAIR] SAFE_GENERALIZATION: include adaptive histories, independent initial coins, postprocessing and zero rounds.
def claim_6 : Prop :=
  ∀ (D X : Type) [MeasurableSpace X] (adj : D → D → Prop), Symmetric adj →
    ∀ (n : ℕ) (e : ℝ) (f : D → Measure X), 0 ≤ e → adaptiveDP adj e n f →
    ∀ δ : ℝ, 0 < δ → δ < 1 → e^2 * n ≤ Real.log (1 / δ) →
    hasDP adj (4 * e * Real.sqrt (2 * n * Real.log (1 / δ))) δ f

noncomputable def rrLaw (p : ℝ) (b : Bool) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac b + ENNReal.ofReal (1-p) • Measure.dirac (!b)

-- [REPAIR] IMPLICIT_GUARD: p is a probability. Both deterministic endpoints have infinite worst-case cost.
-- [REPAIR] SAFE_GENERALIZATION: at infinite order use the pure DP budget of L492.
def claim_7 : Prop :=
  ∀ (D : Type*) (adj : D → D → Prop) (f : D → Bool) (p : ℝ), 0 ≤ p → p ≤ 1 →
    let m := fun d => rrLaw p (f d)
    let cost := fun r : ℝ => if p = 0 ∨ p = 1 then (⊤ : EReal) else ↑r
    (∀ a : ℝ, 1 < a → hasRDP adj (↑a)
      (cost (Real.log (p^a * (1-p)^(1-a) + (1-p)^a * p^(1-a)) / (a-1))) m) ∧
    hasRDP adj 1 (cost ((2*p-1) * Real.log (p/(1-p)))) m ∧
    hasRDP adj ⊤ (cost |Real.log (p/(1-p))|) m

noncomputable def lapLaw (m b : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-|x-m|/b) / (2*b)))

noncomputable def lapCost (a : WithTop ℝ) (b : ℝ) : ℝ :=
  if a = ⊤ then 1/b
  else if a = 1 then 1/b + Real.exp (-1/b) - 1
  else
    let t := a.untopD 1
    Real.log (t/(2*t-1) * Real.exp ((t-1)/b) +
      (t-1)/(2*t-1) * Real.exp (-t/b)) / (t-1)

-- [REPAIR] IMPLICIT_GUARD: interpret the singular a = 1 formula by L580, and the infinite endpoint by L577-578.
def claim_8 : Prop :=
  ∀ (a : WithTop ℝ) (b : ℝ), 1 ≤ a → 0 < b →
    renyiD a (lapLaw 0 b) (lapLaw 1 b) = ↑(lapCost a b)

def unitSens {D : Type*} (adj : D → D → Prop) (f : D → ℝ) : Prop :=
  ∀ d d', adj d d' → |f d - f d'| ≤ 1

-- [REPAIR] IMPLICIT_GUARD: b is a positive scale as in L543. Use L580 at one and L578 at infinity.
def claim_9 : Prop :=
  ∀ (D : Type*) (adj : D → D → Prop) (f : D → ℝ) (a : WithTop ℝ) (b : ℝ),
    unitSens adj f → 1 ≤ a → 0 < b →
    hasRDP adj a (↑(lapCost a b)) (fun d => lapLaw (f d) b)

noncomputable def normalLaw (m s : ℝ) : Measure ℝ :=
  gaussianReal m (⟨s^2, sq_nonneg s⟩ : ℝ≥0)

-- [REPAIR] TYPO_FIX: L588 calls s² the standard deviation. L597-602 use variance s² and standard deviation s.
-- [REPAIR] IMPLICIT_GUARD: s > 0 as required by the printed density. At infinity take the limit, including zero shift.
def claim_10 : Prop :=
  ∀ (m s : ℝ), 0 < s →
    (∀ a : ℝ, 1 ≤ a →
      renyiD (↑a) (normalLaw 0 s) (normalLaw m s) = ((a*m^2/(2*s^2) : ℝ) : EReal)) ∧
    renyiD ⊤ (normalLaw 0 s) (normalLaw m s) = (if m = 0 then (0 : EReal) else ⊤)

-- [REPAIR] TYPO_FIX: L597-602 take s² as variance despite the wording of L588.
-- [REPAIR] IMPLICIT_GUARD: positive standard deviation for the density. Infinite order has the infinite budget of L499.
def claim_11 : Prop :=
  ∀ (D : Type*) (adj : D → D → Prop) (f : D → ℝ) (s : ℝ),
    unitSens adj f → 0 < s →
    (∀ a : ℝ, 1 ≤ a → hasRDP adj (↑a) ((a/(2*s^2) : ℝ) : EReal) (fun d => normalLaw (f d) s)) ∧
    hasRDP adj ⊤ ⊤ (fun d => normalLaw (f d) s)

-- [REPAIR] SAFE_GENERALIZATION: include the infinite order L166 and arbitrary probability measures, even singular pairs.
def claim_12 : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (P Q : Measure X) (a : WithTop ℝ),
    IsProbabilityMeasure P → IsProbabilityMeasure Q → 1 ≤ a →
    0 ≤ renyiD a P Q

-- [REPAIR] SAFE_GENERALIZATION: allow the upper order to be infinity, with no density or shared support restriction.
-- [REPAIR] SAFE_GENERALIZATION: probability measures on arbitrary measurable spaces with density ratios expressed via dP/dQ.
def claim_13 : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (P Q : Measure X) (a b : WithTop ℝ),
    IsProbabilityMeasure P → IsProbabilityMeasure Q → 1 ≤ a → a < b →
    renyiD a P Q ≤ renyiD b P Q

def sameNull {X : Type*} [MeasurableSpace X] (P Q : Measure X) : Prop :=
  P ≪ Q ∧ Q ≪ P

-- [REPAIR] SAFE_GENERALIZATION: include the limit exponent one at infinity. Common support is up to null sets per L180.
-- [REPAIR] SAFE_GENERALIZATION: probability measures on arbitrary measurable spaces with density ratios expressed via dP/dQ.
def claim_14 : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (P Q : Measure X) (a : WithTop ℝ),
    IsProbabilityMeasure P → IsProbabilityMeasure Q → 1 < a → sameNull P Q →
    ∀ A : Set X, MeasurableSet A →
    P A ≤ (EReal.exp (renyiD a P Q) * Q A) ^
      (if a = ⊤ then (1 : ℝ) else (a.untopD 1 - 1) / a.untopD 1)

-- [REPAIR] SAFE_GENERALIZATION: arbitrary measures of mass one, with the limiting inequality also at infinite order.
def claim_15 : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (P Q R : Measure X),
    IsProbabilityMeasure P → IsProbabilityMeasure Q → IsProbabilityMeasure R →
    ∀ p q : ℝ, 1 < p → 1 < q → 1/p + 1/q = 1 →
    (∀ a : ℝ, 1 < a →
      renyiD (↑a) P Q ≤ (((a - 1/p)/(a-1) : ℝ) : EReal) * renyiD (↑(p*a)) P R +
        renyiD (↑(q*(a-1/p))) R Q) ∧
    renyiD ⊤ P Q ≤ renyiD ⊤ P R + renyiD ⊤ R Q

-- L974: solve a*p = a*q - 1 and 1/p + 1/q = 1 for b = a*p with p > 1.
noncomputable def triangleOrder (a : ℝ) : ℝ :=
  (2*a - 1 + Real.sqrt (4*a^2 + 1)) / 2

-- [REPAIR] IMPLICIT_GUARD: inherit a > 1 from L939 to avoid zero denominators. Common support is modulo null sets L180.
-- [REPAIR] SAFE_GENERALIZATION: include the common limiting inequality at infinity, and the explicit positive root of L974.
-- [REPAIR] SAFE_GENERALIZATION: probability measures on arbitrary measurable spaces with density ratios expressed via dP/dQ.
def claim_16 : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (P Q R : Measure X),
    IsProbabilityMeasure P → IsProbabilityMeasure Q → IsProbabilityMeasure R →
    sameNull P Q → sameNull Q R →
    (∀ a : ℝ, 1 < a →
      let b := triangleOrder a
      (renyiD (↑a) P Q ≤ (((a-1/2)/(a-1) : ℝ) : EReal) * renyiD (↑(2*a)) P R + renyiD (↑(2*a-1)) R Q) ∧
      (renyiD (↑a) P Q ≤ ((a/(a-1) : ℝ) : EReal) * renyiD ⊤ P R + renyiD (↑a) R Q) ∧
      (renyiD (↑a) P Q ≤ renyiD (↑a) P R + renyiD ⊤ R Q) ∧
      (renyiD (↑a) P Q ≤ (((a-a/b)/(a-1) : ℝ) : EReal) * renyiD (↑b) P R + renyiD (↑b) R Q)) ∧
    Asymptotics.IsBigO Filter.atTop (fun a : ℝ => triangleOrder a - (2*a - 1/2)) (fun a : ℝ => 1/a) ∧
    renyiD ⊤ P Q ≤ renyiD ⊤ P R + renyiD ⊤ R Q

end Audit.A10881
