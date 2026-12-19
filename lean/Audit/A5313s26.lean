import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5313s26

abbrev U := Set.Icc (0:ℝ) 1
abbrev Op := U → U → U

def negLaw (f : U → U) := f 0 = 1 ∧ f 1 = 0 ∧ Antitone f

def disjLaw (d : Op) :=
  (∀ y, Monotone fun x => d x y) ∧ (∀ x, Monotone (d x)) ∧
  d 0 0 = 0 ∧ d 1 0 = 1 ∧ d 0 1 = 1 ∧ d 1 1 = 1

noncomputable def threshold (d : Op) (x : U) :=
  sInf {y : U | d x y = 1}

def generated (i : Op) := ∃ d : Op, disjLaw d ∧
  (∀ x y, d x y = d y x) ∧ (∀ x, d 0 x = x ∧ d x 0 = x) ∧
  negLaw (threshold d) ∧ Continuous (threshold d) ∧
  ∀ x y, i x y = d (threshold d x) y

def laws (i : Op) :=
  (∀ x, Monotone (i x)) ∧ (∀ x y, i x (i y 0) = i y (i x 0)) ∧
  negLaw (fun x => i x 0)

def claim_1 : Prop := ∀ i : Op, let f := fun x => i x 0
  (generated i ↔ laws i ∧ Continuous f) ∧
  (generated i ↔ laws i ∧ StrictAnti f ∧ Continuous f) ∧
  (generated i ↔ laws i ∧ Function.Involutive f)

end Audit.A5313s26
