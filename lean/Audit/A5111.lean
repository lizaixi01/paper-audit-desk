import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5111

def ontoBidual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ L : (E →L[ℝ] ℝ) →L[ℝ] ℝ, ∃ x : E, ∀ g : E →L[ℝ] ℝ, L g = g x

/-- Lemma 2.1 -/
def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : Set E), X.Nonempty → ∀ T : E → Set E,
    (∀ x ∈ X, (T x).Nonempty ∧ IsClosed (toWeakSpace ℝ E '' T x)) →
    ∀ x₀ ∈ X, IsCompact (toWeakSpace ℝ E '' T x₀) →
    (∀ S : Set E, S.Finite → S ⊆ X → convexHull ℝ S ⊆ ⋃ x ∈ S, T x) →
    (⋂ x ∈ X, T x ∩ T x₀).Nonempty ∧ (⋂ x ∈ X, T x).Nonempty

/-- Theorem 2.2 -/
def claim_2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ontoBidual E → ∀ X : Set E, X.Nonempty → Convex ℝ X →
    ∀ f : E → E → ℝ,
    (∀ y ∈ X, ∀ l : ℝ, Convex ℝ {x | x ∈ X ∧ l ≤ f x y}) →
    (∀ x ∈ X, ∀ l : ℝ,
      IsClosed {y : ↥(toWeakSpace ℝ E '' X) | f x ((toWeakSpace ℝ E).symm y.val) ≤ l}) →
    ∀ m : ℝ, IsLUB ((fun x => f x x) '' X) m →
    (∃ x₀ ∈ X, Bornology.IsBounded {y | y ∈ X ∧ f x₀ y ≤ m}) →
    ∃ y ∈ X, ∃ v : ℝ, IsLUB ((fun x => f x y) '' X) v ∧ v ≤ m ∧
      ∀ z ∈ X, ∀ b : ℝ, (∀ x ∈ X, f x z ≤ b) → v ≤ b

/-- Theorem 2.4 -/
def claim_3 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (E : Fin n → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)], (∀ i, ontoBidual (E i)) →
    ∀ K : (i : Fin n) → Set (E i), (∀ i, (K i).Nonempty ∧ Convex ℝ (K i)) →
    ∀ f : Fin n → ((i : Fin n) → E i) → ℝ,
    let X := {q : (i : Fin n) → E i | ∀ i, q i ∈ K i}
    let W := toWeakSpace ℝ ((i : Fin n) → E i)
    (∀ i, ∀ q ∈ X, ConvexOn ℝ (K i) (fun x => f i (Function.update q i x))) →
    (∀ i, ContinuousOn (fun w => f i (W.symm w)) (W '' X)) →
    (∃ p₀ ∈ X, Bornology.IsBounded {q | q ∈ X ∧
      ∑ i, (f i q - f i (Function.update q i (p₀ i))) ≤ 0}) →
    ∃ q ∈ X, ∀ i, ∀ x ∈ K i, f i q ≤ f i (Function.update q i x)

def coerciveOnSet {E : Type} [NormedAddCommGroup E] (K : Set E) (g : E → ℝ) : Prop :=
  ∀ b : ℝ, ∃ R : ℝ, ∀ x ∈ K, R ≤ ‖x‖ → b ≤ g x

/-- Theorem 2.5 -/
def claim_4 : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    ontoBidual E → ontoBidual F →
    ∀ (K : Set E) (H : Set F), K.Nonempty → Convex ℝ K → H.Nonempty → Convex ℝ H →
    ∀ f : E → F → ℝ,
    (∀ y ∈ H, ConvexOn ℝ K (fun x => f x y) ∧
      ∀ l : ℝ, IsClosed {x : ↥K | f x.val y ≤ l}) →
    (∀ x ∈ K, ConcaveOn ℝ H (f x) ∧
      ∀ l : ℝ, IsClosed {y : ↥H | l ≤ f x y.val}) →
    (∃ a ∈ K, ∃ b ∈ H, coerciveOnSet K (fun x => f x b) ∧
      coerciveOnSet H (fun y => -f a y)) →
    ∃ a ∈ K, ∃ b ∈ H,
      (∀ x ∈ K, f a b ≤ f x b) ∧ (∀ y ∈ H, f a y ≤ f a b) ∧
      IsLeast {v : ℝ | ∃ x ∈ K, ∀ y ∈ H, f x y ≤ v} (f a b) ∧
      IsGreatest {v : ℝ | ∃ y ∈ H, ∀ x ∈ K, v ≤ f x y} (f a b)

end Audit.A5111
