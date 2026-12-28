import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s26

open scoped Classical

noncomputable def vertexDegree {V : Type} (H : Finset (Finset V)) (v : V) : ℕ :=
  Finset.card (H.filter (fun e => v ∈ e))

def InGeneralPosition (d : ℕ) (P : Finset (Fin d → ℝ)) : Prop :=
  ∀ S : Finset (Fin d → ℝ), S ⊆ P → S.card = d + 1 →
    AffineIndependent ℝ (fun x : {a : Fin d → ℝ // a ∈ S} => (x : Fin d → ℝ))

noncomputable def simplexCount (d : ℕ) (P : Finset (Fin d → ℝ)) (q : Fin d → ℝ) : ℕ :=
  Finset.card ((P.powersetCard (d + 1)).filter
    (fun S => q ∈ convexHull ℝ (S : Set (Fin d → ℝ))))

noncomputable def simplexFraction (d : ℕ) (P : Finset (Fin d → ℝ)) (q : Fin d → ℝ) : ℝ :=
  (simplexCount d P q : ℝ) / (Nat.choose P.card (d + 1) : ℝ)

noncomputable def mappedCount {V : Type} (d : ℕ) (H : Finset (Finset V))
    (f : V → (Fin d → ℝ)) (q : Fin d → ℝ) : ℕ :=
  Finset.card (H.filter (fun e => q ∈ convexHull ℝ (f '' (e : Set V))))

noncomputable def mappedFraction {V : Type} (d : ℕ) (H : Finset (Finset V))
    (f : V → (Fin d → ℝ)) (q : Fin d → ℝ) : ℝ :=
  (mappedCount d H f q : ℝ) / (H.card : ℝ)

def claim_1 : Prop :=
  ∀ (d Δ : ℕ) (ε c : ℝ) (n : ℕ),
    0 < d →
    0 < Δ →
    0 < ε →
    ((2 : ℝ) ^ 9 * (d : ℝ) ^ 9 * (Δ : ℝ) ^ 3) / ε ^ 3 ≤ (n : ℝ) →
    ∀ (V : Type) [Fintype V],
      Fintype.card V = n →
      ∀ H : Finset (Finset V),
        (∀ e ∈ H, e.card = d + 1) →
        (∀ v : V, vertexDegree H v ≤ Δ) →
        (∃ v : V, vertexDegree H v = Δ) →
        (∀ v : V, 0 < vertexDegree H v) →
        ∀ P : Finset (Fin d → ℝ),
          P.card = n →
          InGeneralPosition d P →
          (∀ q : Fin d → ℝ, simplexFraction d P q ≤ c) →
          ∃ f : V ≃ {x : Fin d → ℝ // x ∈ P},
            ∀ q : Fin d → ℝ,
              mappedFraction d H (fun v : V => (f v).1) q ≤ c + ε

end Audit.A3555s26
