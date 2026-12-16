import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s9

noncomputable def inradius {D : ℕ} (Ω : Set (Fin D → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin D → ℝ, Metric.ball x r ⊆ Ω}

noncomputable def avgLattice {D : ℕ} (S : Finset (Fin D → ℤ)) (f : (Fin D → ℤ) → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / (S.card : ℝ)

noncomputable def avgMod {D : ℕ} (m : ℕ) (f : (Fin D → ℤ) → ℝ) : ℝ :=
  (∑ y : Fin D → Fin m, f (fun i => ((y i).val : ℤ))) / ((m : ℝ) ^ D)

noncomputable def claim_1 : Prop :=
  ∀ D : ℕ,
    ∃ CD : ℝ, ∃ K : ℝ,
      0 < CD ∧ 0 ≤ K ∧
      ∀ (m : ℕ) (f : (Fin D → ℤ) → ℝ) (Ω : Set (Fin D → ℝ)) (S : Finset (Fin D → ℤ)),
        1 ≤ m →
        (∀ x : Fin D → ℤ, 0 ≤ f x) →
        (∀ x v : Fin D → ℤ, f (fun i => x i + (m : ℤ) * v i) = f x) →
        IsOpen Ω →
        Bornology.IsBounded Ω →
        Convex ℝ Ω →
        S.Nonempty →
        (∀ x : Fin D → ℤ, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ Ω) →
        CD * (m : ℝ) ≤ inradius Ω →
        ∃ err : ℝ,
          avgLattice S f = (1 + err) * avgMod m f ∧
          |err| ≤ K * ((m : ℝ) / inradius Ω)

end Audit.A3138s9
