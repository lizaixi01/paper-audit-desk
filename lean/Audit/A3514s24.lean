import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s24

noncomputable def scountM (m : ℕ) (p : ℝ) : ℕ :=
  Nat.ceil (2 * (Nat.choose m 3 : ℝ) * p ^ 3)

def trianglesOfKm (m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun t : Finset (Fin m) => t.card = 3)

noncomputable def disjointTriangleSets (m M : ℕ) :
    Finset (Finset (Finset (Fin m))) :=
  Finset.univ.filter (fun S : Finset (Finset (Fin m)) =>
    S.card = M ∧ S ⊆ trianglesOfKm m ∧
      ∀ t ∈ S, ∀ u ∈ S, t ≠ u → Disjoint t u)

noncomputable def scountFactor (m M : ℕ) : ℝ :=
  ((Finset.prod (Finset.range M)
      (fun i : ℕ => Nat.choose (m - 3 * i) 3) : ℕ) : ℝ) /
    (Nat.factorial M : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (p : ℕ → ℝ),
    (∀ᶠ (m : ℕ) in Filter.atTop, (1 : ℝ) / (m : ℝ) < p m) →
    Asymptotics.IsLittleO Filter.atTop p
      (fun m : ℕ => Real.rpow (m : ℝ) (-(5 : ℝ) / 6)) →
    ∀ᶠ (m : ℕ) in Filter.atTop,
      ((disjointTriangleSets m (scountM m (p m))).card : ℝ) =
        scountFactor m (scountM m (p m))

end Audit.A3514s24
