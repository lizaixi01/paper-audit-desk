import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s8

noncomputable def embZ {D : ℕ} (z : Fin D → ℤ) : Fin D → ℝ :=
  fun i => (z i : ℝ)

noncomputable def inradius {D : ℕ} (Ω : Set (Fin D → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ c : Fin D → ℝ, Metric.ball c r ⊆ Ω}

def latticeSet {D : ℕ} (Ω : Set (Fin D → ℝ)) : Set (Fin D → ℤ) :=
  {z | embZ z ∈ Ω}

def residueSet {D : ℕ} (Ω : Set (Fin D → ℝ)) (m : ℕ) (a : Fin D → ZMod m) : Set (Fin D → ℤ) :=
  {z | embZ z ∈ Ω ∧ ∀ i : Fin D, (z i : ZMod m) = a i}

def claim_1 : Prop :=
  ∀ D : ℕ, ∃ CD : ℝ, 1 ≤ CD ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (m : ℕ) (hm : 1 ≤ m) (a : Fin D → ZMod m) (Ω : Set (Fin D → ℝ)),
      IsOpen Ω →
      (∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ R) →
      Convex ℝ Ω →
      (latticeSet Ω).Nonempty →
      CD * (m : ℝ) ≤ inradius Ω →
      |(Set.ncard (residueSet Ω m a) : ℝ) / (Set.ncard (latticeSet Ω) : ℝ) - ((m : ℝ) ^ D)⁻¹|
        ≤ K * ((m : ℝ) / inradius Ω) * ((m : ℝ) ^ D)⁻¹

end Audit.A3138s8
