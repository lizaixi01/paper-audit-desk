import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4402s7

open MvPolynomial

abbrev J (n ρ : ℕ) := Fin ρ × Fin (2*n+2)
abbrev V (n ρ : ℕ) := J n ρ → ℂ
abbrev P (n ρ : ℕ) := MvPolynomial (J n ρ) ℂ
abbrev Patch (n ρ : ℕ) := Fin ρ → Fin (2*n+2)

variable {n ρ : ℕ}

def admissibleCoords (x : V n ρ) : Prop := ∀ i, ∃ j, x (i,j) ≠ 0

noncomputable def rescale (t : Fin ρ → ℂˣ) (x : V n ρ) : V n ρ :=
  fun j => (t j.1 : ℂ) * x j

noncomputable def equations (X : Set (V n ρ)) : Ideal (P n ρ) :=
  ⨅ x : X, RingHom.ker (eval x.val)

noncomputable def tangentDim (X : Set (V n ρ)) (x : V n ρ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {v : V n ρ |
    ∀ p ∈ equations X, ∑ i, eval x (pderiv i p) * v i = 0})

def SmoothClosed (X : Set (V n ρ)) (k : ℕ) : Prop :=
  X.Nonempty ∧ (equations X).IsPrime ∧
  (∀ x, x ∈ X ↔ admissibleCoords x ∧ ∀ p ∈ equations X, eval x p = 0) ∧
  (∀ t x, x ∈ X → rescale t x ∈ X) ∧
  ∀ x ∈ X, tangentDim X x = k + ρ

def Flagged (Y : Fin (n+1) → Set (V n ρ)) : Prop :=
  Antitone Y ∧ ∀ i, SmoothClosed (Y i) (n-i.val)

def onPatch (x : V n ρ) (b : Patch n ρ) : Prop := ∀ i, x (i,b i) ≠ 0

def DomainOf {m : ℕ} (X : Set (V n ρ)) (b : Fin m → Patch n ρ) : Set (V n ρ) :=
  {x | x ∈ X ∧ ∀ j, onPatch x (b j)}

def SectionOver (U : Set (V n ρ)) (w : Fin ρ → ℤ) (s : V n ρ → ℂ) : Prop :=
  (∀ x ∉ U, s x = 0) ∧
  (∀ x ∈ U, ∀ t : Fin ρ → ℂˣ,
    s (rescale t x) = (∏ i, (t i : ℂ)^(w i)) * s x) ∧
  ∀ x ∈ U, ∃ f g : P n ρ, eval x g ≠ 0 ∧
    ∀ y ∈ U, eval y g ≠ 0 → eval y g * s y = eval y f

abbrev Cochain (n ρ k : ℕ) := (Fin (k+1) → Patch n ρ) → V n ρ → ℂ

def Compatible {k : ℕ} (X : Set (V n ρ)) (w : Fin ρ → ℤ) (u : Cochain n ρ k) : Prop :=
  ∀ b, SectionOver (DomainOf X b) w (u b)

noncomputable def delta {k : ℕ} (X : Set (V n ρ)) (u : Cochain n ρ k) : Cochain n ρ (k+1) := by
  classical
  exact fun b x => if x ∈ DomainOf X b then
    ∑ j : Fin (k+2), (-1:ℂ)^j.val * u (b ∘ j.succAbove) x else 0

noncomputable def B (X : Set (V n ρ)) (w : Fin ρ → ℤ) :
    (k : ℕ) → Submodule ℂ (Cochain n ρ k)
  | 0 => ⊥
  | k+1 => Submodule.span ℂ {v | ∃ u : Cochain n ρ k, Compatible X w u ∧ v = delta X u}

noncomputable def dimH (X : Set (V n ρ)) (w : Fin ρ → ℤ) (k : ℕ) : ℕ :=
  let Z := Submodule.span ℂ {v : Cochain n ρ k | Compatible X w v ∧ delta X v = 0}
  Module.finrank ℂ (Z ⧸ (B X w k).comap Z.subtype)

noncomputable def hilbertFn (X : Set (V n ρ)) (w : Fin ρ → ℤ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), (-1:ℤ)^k * (dimH X w k : ℤ)

def tupleSet (n ρ : ℕ) : Set (Fin (n+1) → (Fin ρ → ℤ) → ℤ) :=
  {g | ∃ Y : Fin (n+1) → Set (V n ρ), Flagged Y ∧ g = fun i => hilbertFn (Y i)}

def claim_1 : Prop := ∀ n ρ : ℕ,
  (∀ g ∈ tupleSet n ρ, ∀ i, ∃ p : MvPolynomial (Fin ρ) ℚ, ∀ w : Fin ρ → ℤ,
    (g i w : ℚ) = eval (fun j => (w j : ℚ)) p) ∧ (tupleSet n ρ).Countable

end Audit.A4402s7
