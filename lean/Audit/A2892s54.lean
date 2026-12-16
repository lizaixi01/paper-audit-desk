import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s54

def Series := Nat → Int

def seriesAdd (s t : Series) : Series := fun k => s k + t k

def seriesMul (s t : Series) : Series := fun k =>
  ∑ i ∈ Finset.range (k + 1), s i * t (k - i)

def seriesPow : Series → Nat → Series
  | s, 0 => fun _ => 1
  | s, n + 1 => seriesMul s (seriesPow s n)

def classicalTheta3 : Series := fun k =>
  ∑ n ∈ Finset.range (k / 4 + 1),
    if k = 4 * n * n then
      if n = 0 then 1 else 2
    else
      0

def classicalTheta4 : Series := fun k =>
  ∑ n ∈ Finset.range (k / 4 + 1),
    if k = 4 * n * n then
      if n = 0 then 1 else 2 * (if n % 2 = 0 then 1 else -1)
    else
      0

def theta3TimesTheta4 : Series :=
  seriesMul classicalTheta3 classicalTheta4

def theta3FourthPlusTheta4Fourth : Series :=
  seriesAdd
    (seriesPow classicalTheta3 4)
    (seriesPow classicalTheta4 4)

def InOnePlus (s : Series) (base multiple : Int) : Prop :=
  ∃ a : Series, s 0 = base ∧ ∀ k, 0 < k → s k = multiple * a k

def CongruentToOneModuloThree (s : Series) : Prop :=
  s 0 = 1 ∧ ∀ k, 0 < k → s k % 3 = 0

def claim_1 : Prop :=
  InOnePlus theta3TimesTheta4 1 4 ∧
  InOnePlus theta3FourthPlusTheta4Fourth 2 12 ∧
  CongruentToOneModuloThree theta3FourthPlusTheta4Fourth

end Audit.A2892s54
