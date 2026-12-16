import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3038s2

def XBar {d : ℕ} (X : Fin d → Type) (S : Finset (Fin d)) : Type :=
  ∀ i : Fin d, if i ∈ S then X i × X i else X i

noncomputable instance instFintypeXBar {d : ℕ} (X : Fin d → Type)
    [∀ i, Fintype (X i)] (S : Finset (Fin d)) : Fintype (XBar X S) := by
  unfold XBar
  haveI : ∀ i : Fin d, Fintype (if i ∈ S then X i × X i else X i) := fun i => by
    by_cases h : i ∈ S
    · simp only [h, ↓reduceIte]; infer_instance
    · simp only [h, ↓reduceIte]; infer_instance
  infer_instance

def xbarProj {d : ℕ} {X : Fin d → Type} {S : Finset (Fin d)}
    (x : XBar X S) (s : Fin d) (hs : s ∈ S) : X s × X s :=
  cast (if_pos hs) (x s)

def xbarProjNot {d : ℕ} {X : Fin d → Type} {S : Finset (Fin d)}
    (x : XBar X S) (s : Fin d) (hs : s ∉ S) : X s :=
  cast (if_neg hs) (x s)

def xbarHat {d : ℕ} {X : Fin d → Type} {S : Finset (Fin d)}
    (x : XBar X S) (T : Finset (Fin d)) : Set (XBar X T) :=
  {y : XBar X T |
    (∀ i, ∀ hi : i ∈ S \ T,
      xbarProjNot y i (fun h => (Finset.mem_sdiff.mp hi).2 h) =
        (xbarProj x i (Finset.mem_sdiff.mp hi).1).1 ∨
      xbarProjNot y i (fun h => (Finset.mem_sdiff.mp hi).2 h) =
        (xbarProj x i (Finset.mem_sdiff.mp hi).1).2) ∧
    (∀ i, i ∉ S \ T → HEq (y i) (x i))}

def IsAdditiveRestrictiveSystem {d : ℕ} (X : Fin d → Type)
    (Y Y_circ : ∀ S : Finset (Fin d), Finset (XBar X S))
    (A : Finset (Fin d) → Type)
    [∀ S, AddCommGroup (A S)]
    (F : ∀ S : Finset (Fin d), XBar X S → A S) : Prop :=
  (∀ S, Y_circ S ⊆ Y S) ∧
  (∀ S x, x ∈ Y S → (x ∈ Y_circ S ↔ F S x = 0)) ∧
  (∀ S : Finset (Fin d), S.Nonempty →
    ∀ x : XBar X S, x ∈ Y S ↔ ∀ T : Finset (Fin d), T ⊂ S → ∀ y ∈ xbarHat x T, y ∈ Y_circ T) ∧
  (∀ S : Finset (Fin d), ∀ s : Fin d, ∀ hs : s ∈ S,
    ∀ x₁ x₂ x₃ : XBar X S, x₁ ∈ Y S → x₂ ∈ Y S → x₃ ∈ Y S →
      (∀ i : Fin d, i ≠ s → x₁ i = x₂ i ∧ x₂ i = x₃ i) →
      (∃ p₁ p₂ p₃ : X s,
        xbarProj x₁ s hs = (p₁, p₂) ∧
        xbarProj x₂ s hs = (p₂, p₃) ∧
        xbarProj x₃ s hs = (p₁, p₃)) →
      F S x₁ + F S x₂ = F S x₃)

def claim_1 : Prop :=
  ∀ (d : ℕ) (hd : 0 < d) (X : Fin d → Type) [∀ i, Fintype (X i)]
    (Y Y_circ : ∀ S : Finset (Fin d), Finset (XBar X S))
    (A : Finset (Fin d) → Type)
    [∀ S, AddCommGroup (A S)] [∀ S, Fintype (A S)]
    (F : ∀ S : Finset (Fin d), XBar X S → A S),
    IsAdditiveRestrictiveSystem X Y Y_circ A F →
    let delta : ℝ := ((Y_circ ∅).card : ℝ) / (Fintype.card (XBar X ∅) : ℝ)
    let maxA : ℕ := Finset.univ.sup (fun S : Finset (Fin d) => Fintype.card (A S))
    ∀ S : Finset (Fin d),
      delta ^ (2 ^ S.card) * (maxA : ℝ) ^ (-(3 ^ S.card : ℤ)) ≤
        ((Y_circ S).card : ℝ) / (Fintype.card (XBar X S) : ℝ)

end Audit.A3038s2
