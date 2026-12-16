import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2807s2

def alphaVec {I : Type} [DecidableEq I] (i : I) : I → ℤ :=
  fun j => if j = i then 1 else 0

def sVec {I : Type} [DecidableEq I] [Fintype I] (A : I → I → ℤ) (i : I) (v : I → ℤ) : I → ℤ :=
  fun k => v k - (if k = i then ∑ j, v j * A i j else 0)

inductive WeylMorph {I 𝔛 : Type} [DecidableEq I] [Fintype I] (r : I → 𝔛 → 𝔛) (A : 𝔛 → I → I → ℤ) : 𝔛 → 𝔛 → ((I → ℤ) → (I → ℤ)) → Prop where
  | idM (Y : 𝔛) : WeylMorph r A Y Y (fun v => v)
  | gen (i : I) (X : 𝔛) : WeylMorph r A X (r i X) (sVec (A X) i)
  | comp {Y X Z : 𝔛} {w v : (I → ℤ) → (I → ℤ)} : WeylMorph r A Y X w → WeylMorph r A X Z v → WeylMorph r A Y Z (fun u => v (w u))

def realRoots {I 𝔛 : Type} [DecidableEq I] [Fintype I] (r : I → 𝔛 → 𝔛) (A : 𝔛 → I → I → ℤ) (X : 𝔛) : Set (I → ℤ) :=
  {v | ∃ Y : 𝔛, ∃ i : I, ∃ w : (I → ℤ) → (I → ℤ), WeylMorph r A Y X w ∧ v = w (alphaVec i)}

def isCartanScheme {I 𝔛 : Type} (r : I → 𝔛 → 𝔛) (A : 𝔛 → I → I → ℤ) : Prop :=
  (∀ i : I, ∀ X : 𝔛, r i (r i X) = X) ∧ (∀ X : 𝔛, ∀ i j : I, A X i j = A (r i X) i j)

def isRootSystem {I 𝔛 : Type} [DecidableEq I] [Fintype I] (r : I → 𝔛 → 𝔛) (A : 𝔛 → I → I → ℤ) (Δ : 𝔛 → Set (I → ℤ)) : Prop :=
  (∀ X : 𝔛, Δ X = (Δ X ∩ {v : I → ℤ | ∀ k : I, 0 ≤ v k}) ∪ {v : I → ℤ | (-v) ∈ Δ X ∧ ∀ k : I, 0 ≤ (-v) k}) ∧
  (∀ i : I, ∀ X : 𝔛, Δ X ∩ {v : I → ℤ | ∃ n : ℤ, v = n • alphaVec i} = {alphaVec i, -alphaVec i}) ∧
  (∀ i : I, ∀ X : 𝔛, sVec (A X) i '' Δ X = Δ (r i X)) ∧
  (∀ i j : I, i ≠ j → ∀ X : 𝔛, ((r i) ∘ (r j))^[Set.ncard (Δ X ∩ {v : I → ℤ | ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ v = a • alphaVec i + b • alphaVec j})] X = X)

def claim_1 : Prop :=
  ∀ {I 𝔛 : Type} [DecidableEq I] [Fintype I] [Nonempty 𝔛] (r : I → 𝔛 → 𝔛) (A : 𝔛 → I → I → ℤ) (Δ : 𝔛 → Set (I → ℤ)), isCartanScheme r A → isRootSystem r A Δ → ∀ X : 𝔛, realRoots r A X ⊆ Δ X

end Audit.A2807s2
