import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5039s20

open Classical

abbrev UnitI := unitInterval

def unitOne : UnitI := ⊤

def unitZero : UnitI := ⊥

abbrev Fuzzy := UnitI → UnitI

def normalFuzzy (f : Fuzzy) : Prop := (⨆ x, f x) = unitOne

def convexFuzzy (f : Fuzzy) : Prop :=
  ∀ x y z, x ≤ y → y ≤ z → f x ⊓ f z ≤ f y

def normalConvexFuzzy (f : Fuzzy) : Prop := normalFuzzy f ∧ convexFuzzy f

noncomputable def singletonAtOne : Fuzzy := fun x => if x = unitOne then unitOne else unitZero

noncomputable def fuzzyMeet (f g : Fuzzy) : Fuzzy :=
  fun x => ⨆ y, ⨆ z, if y ⊓ z = x then f y ⊓ g z else unitZero

noncomputable def fuzzyMeetBar (f g : Fuzzy) : Fuzzy :=
  fun x => if x = unitOne then unitZero else fuzzyMeet f g x

noncomputable def fuzzyStar (f g : Fuzzy) : Fuzzy :=
  if f = singletonAtOne then g
  else if g = singletonAtOne then f
  else if f unitOne ⊓ g unitOne = unitOne then fuzzyMeet f g
  else fuzzyMeetBar f g

def claim_1 : Prop :=
  ∀ f g : Fuzzy,
    normalConvexFuzzy f →
    normalConvexFuzzy g →
    f ≠ singletonAtOne →
    g ≠ singletonAtOne →
    fuzzyStar f g unitOne = unitOne ↔ f unitOne ⊓ g unitOne = unitOne

end Audit.A5039s20
