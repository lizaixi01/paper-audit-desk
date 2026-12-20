import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s6

open Classical
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def weakConvex {d : ℕ} (r : ℝ) (f : E d → ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun x => f x + r/2*‖x‖^2)
def smooth {d : ℕ} (f : E d → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y : E d,
    f x ≤ f y + inner ℝ (gradient f y) (x-y) + L/2*‖y-x‖^2
def subgrad {d : ℕ} (X : Set (E d)) (g : E d → ℝ) (x : E d) : Set (E d) :=
  { z | x∈X ∧ ∀ y∈X,g x+inner ℝ z (y-x)≤g y }
def normal {d : ℕ} (X : Set (E d)) (x : E d) : Set (E d) :=
  { z | x∈X ∧ ∀ y∈X,inner ℝ z (y-x)≤0 }
def claim_1 : Prop :=
  ∀ (d m n : ℕ) (X : Set (E d)) (g f0 : E d → ℝ)
    (f : Fin m → E d → ℝ) (c : Fin n → E d → ℝ)
    (L0 : ℝ) (Lf : Fin m → ℝ) (Lc : Fin n → ℝ)
    (B0 G M : ℝ) (Bf : Fin m → ℝ) (Bc : Fin n → ℝ)
    (r0 : ℝ) (r : Fin m → ℝ) (s : Fin n → ℝ) (β : ℝ),
    X.Nonempty → IsCompact X → Convex ℝ X →
    ConvexOn ℝ X g → LowerSemicontinuousOn g X →
    ContDiff ℝ 1 f0 → (∀ i,ContDiff ℝ 1 (f i)) → (∀ j,ContDiff ℝ 1 (c j)) →
    0 ≤ L0 → smooth f0 L0 → (∀ i,0 ≤ Lf i ∧ smooth (f i) (Lf i)) →
    (∀ j,0 ≤ Lc j ∧ smooth (c j) (Lc j)) →
    (∀ x∈X,max |f0 x| ‖gradient f0 x‖≤B0) →
    (∀ i,∀ x∈X,max |f i x| ‖gradient (f i) x‖≤Bf i) →
    (∀ j,∀ x∈X,max |c j x| ‖gradient (c j) x‖≤Bc j) →
    (∀ x∈X,|g x|≤G) → 0 ≤ M →
    (∀ x∈X,(subgrad X g x).Nonempty) →
    (∀ x∈X,∀ z∈subgrad X g x,∃ z1∈normal X x,∃ z2 : E d,‖z2‖≤M ∧ z=z1+z2) →
    0 ≤ r0 → weakConvex r0 f0 → (∀ i,0 ≤ r i ∧ weakConvex (r i) (f i)) →
    (∀ j,0 ≤ s j ∧ weakConvex (s j) (c j)) → 0 < β →
      (∀ i,weakConvex (β*r i*Bf i) (fun x => (β/2)*(max 0 (f i x))^2)) ∧
      (∀ j,weakConvex (β*s j*Bc j) (fun x => (β/2)*(c j x)^2))

end Audit.A3558s6
