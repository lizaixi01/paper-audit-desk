import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s13

open scoped Classical

abbrev Point := Fin 2 → ℝ
abbrev Disk (R : ℝ) := {p : Point // p 0^2+p 1^2 ≤ R^2}
abbrev Circle (R : ℝ) := {p : Point // p 0^2+p 1^2=R^2}

def ray (p d : Point) : Set Point :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x=p+t•d}

def exposed (P : Finset Point) (p d : Point) : Prop :=
  (((P.powersetCard 2).filter (fun e : Finset Point =>
    (ray p d ∩ convexHull ℝ (e : Set Point)).Nonempty)).card : ℝ) <
    (P.card : ℝ)^2/9

noncomputable def angle (d : Point) : ℝ :=
  let a := Complex.arg ⟨d 0,d 1⟩
  if 0 ≤ a then a else a+2*Real.pi

def sector (p s t : Point) : Set Point :=
  {x | x=p ∨
    let a := angle s
    let b := angle t
    let c := angle (x-p)
    if a ≤ b then a ≤ c ∧ c ≤ b else a ≤ c ∨ c ≤ b}

def directions (P : Finset Point) (R : ℝ) : Set (Disk R × Circle R) :=
  {z | exposed P z.1.1 z.2.1 ∨
    ∃ d e : Circle R, exposed P z.1.1 d.1 ∧ exposed P z.1.1 e.1 ∧
      ((P.filter (fun p => p∈sector z.1.1 d.1 e.1)).card : ℝ) < (P.card : ℝ)/3 ∧
      ray z.1.1 z.2.1 ⊆ sector z.1.1 d.1 e.1}

def properArc (R : ℝ) (A : Set (Circle R)) : Prop :=
  A.Nonempty ∧ A ≠ Set.univ ∧
    ∃ T : Set ℝ, Set.OrdConnected T ∧
      (∀ a ∈ T, ∀ b ∈ T, |a-b| < 2*Real.pi) ∧
      A = {d : Circle R | ∃ t ∈ T, d.1 0=R*Real.cos t ∧ d.1 1=R*Real.sin t}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (P : Finset Point), P.card=n →
    ∀ R : ℝ, 0 < R → (∀ p ∈ P, p 0^2+p 1^2 < R^2) →
    (∀ p : Point, ∃ d : Point, d≠0 ∧ exposed P p d) →
    (∀ p : Disk R, properArc R {d : Circle R | (p,d) ∈ directions P R}) ∧
    IsOpen (directions P R) ∧
    ∀ d : Circle R, (⟨d.1,le_of_eq d.2⟩,d) ∈ directions P R

end Audit.A3555s13
