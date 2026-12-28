import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s8

noncomputable def degree {n : ℕ} (H : Set (Finset (Fin n))) (v : Fin n) : ℕ :=
  Set.ncard {e : Finset (Fin n) | e ∈ H ∧ v ∈ e}

def IsUniform {n : ℕ} (r : ℕ) (H : Set (Finset (Fin n))) : Prop :=
  ∀ e : Finset (Fin n), e ∈ H → e.card = r

def NoIsolatedVertices {n : ℕ} (H : Set (Finset (Fin n))) : Prop :=
  ∀ v : Fin n, 0 < degree H v

def HasMaximumDegree {n : ℕ} (H : Set (Finset (Fin n))) (Delta : ℕ) : Prop :=
  (∀ v : Fin n, degree H v ≤ Delta) ∧ ∃ v : Fin n, degree H v = Delta

def InGeneralPosition (d n : ℕ) (f : Fin n → (Fin d → ℝ)) : Prop :=
  ∀ v : Fin (d + 1) → Fin n, Function.Injective v →
    AffineIndependent ℝ (fun i : Fin (d + 1) => f (v i))

def IsEmbedding (d n : ℕ) (f : Fin n → (Fin d → ℝ)) : Prop :=
  Function.Injective f ∧ InGeneralPosition d n f

noncomputable def coveredCount (d n : ℕ) (H : Set (Finset (Fin n)))
    (f : Fin n → (Fin d → ℝ)) (p : Fin d → ℝ) : ℕ :=
  Set.ncard {e : Finset (Fin n) |
    e ∈ H ∧ p ∈ convexHull ℝ (f '' (e : Set (Fin n)))}

noncomputable def OverlapProperty (d n : ℕ) (H : Set (Finset (Fin n))) (c : ℝ) : Prop :=
  0 < c ∧ c ≤ 1 ∧
    ∀ f : Fin n → (Fin d → ℝ), IsEmbedding d n f →
      ∃ p : Fin d → ℝ,
        c * (Set.ncard H : ℝ) ≤ (coveredCount d n H f p : ℝ)

noncomputable def overlapNumber (d n : ℕ) (H : Set (Finset (Fin n))) : ℝ :=
  sSup {c : ℝ | OverlapProperty d n H c}

def completeHypergraph (d n : ℕ) : Set (Finset (Fin n)) :=
  {e : Finset (Fin n) | e.card = d + 1}

noncomputable def cLimit (d : ℕ) : ℝ :=
  sSup {L : ℝ |
    Filter.Tendsto
      (fun n : ℕ => overlapNumber d n (completeHypergraph d n))
      Filter.atTop
      (nhds L)}

def claim_1 : Prop :=
  ∀ (d Delta : ℕ), 0 < d → 0 < Delta → ∀ (epsilon : ℝ), 0 < epsilon →
    ∃ n0 : ℕ, 0 < n0 ∧
      ∀ (n : ℕ), n0 ≤ n →
        ∀ (H : Set (Finset (Fin n))),
          IsUniform (d + 1) H →
          NoIsolatedVertices H →
          HasMaximumDegree H Delta →
          overlapNumber d n H ≤ cLimit d + epsilon

end Audit.A3555s8
