import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s67

open scoped BigOperators

noncomputable def outer {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => x i * y j

noncomputable def tangent {n : ℕ} (u v : Fin n → ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∃ x y : Fin n → ℝ, X = outer u x + outer y v}

noncomputable def mask {n : ℕ} (Ω : Set (Fin n × Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if (i, j) ∈ Ω then X i j else 0

noncomputable def projT {n : ℕ} (u v : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (outer u u * X) + (X * outer v v) - ((outer u u * X) * outer v v)

noncomputable def aOf {n : ℕ} (I : Set (Fin n)) (u : Fin n → ℝ) :
    Fin n → ℝ := by
  classical
  exact fun i => if i ∈ I then - (u i) else u i

noncomputable def bOf {n : ℕ} (J : Set (Fin n)) (v : Fin n → ℝ) :
    Fin n → ℝ := by
  classical
  exact fun j => if j ∈ J then v j else - (v j)

noncomputable def witness {n : ℕ} (I J : Set (Fin n))
    (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  outer (aOf I u) v + outer u (bOf J v)

noncomputable def samplingInjectiveOnT {n : ℕ}
    (Ω : Set (Fin n × Fin n)) (u v : Fin n → ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ,
    X ∈ tangent u v → mask Ω X = 0 → X = 0

noncomputable def operatorInvertibleOnT {n : ℕ}
    (Ω : Set (Fin n × Fin n)) (u v : Fin n → ℝ) : Prop :=
  (∀ X : Matrix (Fin n) (Fin n) ℝ,
    X ∈ tangent u v →
    projT u v (mask Ω (projT u v X)) = 0 → X = 0) ∧
  (∀ Y : Matrix (Fin n) (Fin n) ℝ,
    Y ∈ tangent u v →
    ∃ X : Matrix (Fin n) (Fin n) ℝ,
      X ∈ tangent u v ∧
      projT u v (mask Ω (projT u v X)) = Y)

def adjacent {n : ℕ} (Ω : Set (Fin n × Fin n)) :
    Sum (Fin n) (Fin n) → Sum (Fin n) (Fin n) → Prop
  | Sum.inl i, Sum.inr j => (i, j) ∈ Ω
  | Sum.inr j, Sum.inl i => (i, j) ∈ Ω
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

def fullyConnected {n : ℕ} (Ω : Set (Fin n × Fin n)) : Prop :=
  ∀ x y : Sum (Fin n) (Fin n),
    Relation.ReflTransGen (adjacent Ω) x y

def blockIsComponent {n : ℕ} (Ω : Set (Fin n × Fin n))
    (I J : Set (Fin n)) : Prop :=
  I.Nonempty ∧ J.Nonempty ∧
  (∀ i j : Fin n, (i, j) ∈ Ω →
    (i ∈ I ∧ j ∈ J) ∨ (i ∉ I ∧ j ∉ J)) ∧
  (∀ i : Fin n, i ∈ I → ∀ j : Fin n, j ∈ J →
    Relation.ReflTransGen (adjacent Ω) (Sum.inl i) (Sum.inr j))

noncomputable def blockWitnessProps {n : ℕ}
    (Ω : Set (Fin n × Fin n)) (u v : Fin n → ℝ)
    (I J : Set (Fin n)) : Prop :=
  let M := witness I J u v
  M ∈ tangent u v ∧
  (∀ i j : Fin n,
    ((i ∈ I ∧ j ∈ J) ∨ (i ∉ I ∧ j ∉ J)) → M i j = 0) ∧
  (∀ i j : Fin n,
    ((i ∈ I ∧ j ∉ J) ∨ (i ∉ I ∧ j ∈ J)) →
      M i j = 2 * u i * v j) ∧
  (outer u v ≠ 0 → M ≠ 0) ∧
  M ≠ 0 ∧
  mask Ω M = 0 ∧
  ¬ samplingInjectiveOnT Ω u v ∧
  ¬ operatorInvertibleOnT Ω u v

def claim_1 : Prop :=
  ∀ (n : ℕ) (Ω : Set (Fin n × Fin n)) (u v : Fin n → ℝ),
    (∑ i : Fin n, u i ^ 2 = 1) →
    (∑ i : Fin n, v i ^ 2 = 1) →
    ((¬ fullyConnected Ω) →
        (∀ (I J : Set (Fin n)), blockIsComponent Ω I J →
          blockWitnessProps Ω u v I J)) ∧
      (operatorInvertibleOnT Ω u v → fullyConnected Ω)

end Audit.A10219s67
