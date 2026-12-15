import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s10

def wordBall {G : Type} [AddCommGroup G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ n : ℕ, ∃ l : Fin n → G, (∀ i, l i ∈ S) ∧ ∑ i, l i = g ∧ (n : ℝ) ≤ R}

def genSet {G : Type} [AddCommGroup G] {D : ℕ} (e : Fin D → G) : Set G :=
  {x | ∃ i, x = e i ∨ x = -e i}

def generatesSet {G : Type} [AddCommGroup G] (S : Set G) : Prop :=
  ∀ g : G, ∃ n : ℕ, ∃ l : Fin n → G, (∀ i, l i ∈ S) ∧ ∑ i, l i = g

def isKRSubgroup {G : Type} [AddCommGroup G] (G' : AddSubgroup G) (S : Set G) (S' : Set G') (K R : ℝ) : Prop :=
  (∀ x ∈ S', ((x : G') : G) ∈ wordBall S R) ∧
  ∀ g ∈ wordBall S (K + 1), ∃ a ∈ wordBall S K, ∃ b : G', b ∈ wordBall S' K ∧ a + ((b : G') : G) = g

def torsionFree {H : Type} [AddCommGroup H] {D' : ℕ} (f : Fin D' → H) (t : ℝ) : Prop :=
  ∀ a b : Fin D' → ℤ,
    (∑ i, ((|a i| : ℤ) : ℝ)) ≤ t →
    (∑ i, ((|b i| : ℤ) : ℝ)) ≤ t →
    (∑ i, a i • f i) = (∑ i, b i • f i) →
    a = b

def claim_1 : Prop :=
  ∀ (D : ℕ) (F : ℝ → ℝ), (∀ x : ℝ, 0 < x → 0 < F x) →
    ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] (e : Fin D → G), generatesSet (genSet e) →
      ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ C ∧
        ∃ D' : ℕ, 1 ≤ D' ∧ D' ≤ D ∧
          ∃ (G' : AddSubgroup G) (f : Fin D' → G'),
            generatesSet (genSet f) ∧
            isKRSubgroup G' (genSet e) (genSet f) (M : ℝ) 1 ∧
            torsionFree f (F (M : ℝ))

end Audit.A2948s10
