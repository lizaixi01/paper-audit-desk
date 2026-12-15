import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s19

noncomputable def barZ {k : ℕ} (ε : Fin k → Bool)
    (x : Fin k → ℚ) (i : Fin k) : ℚ :=
  if ε i then x i else 1 - x i

def DeltaList {R : Type*} [CommRing R] : List R → R
  | [] => 1
  | t :: ts =>
      (1 - 2 * t) * ((ts.map (fun s => (s - t) * (s + t - 1))).prod) *
        DeltaList ts

noncomputable def claim1LHS (k : ℕ) (ε : Fin k → Bool) (i R : Fin k) :
    ℚ :=
  DeltaList ((List.finRange k).map (fun j =>
    if j = R then (barZ ε (fun t => 0) i)⁻¹
    else (0 : ℚ)))

noncomputable def claim1RHS (k : ℕ) (ε : Fin k → Bool) (i R : Fin k) :
    ℚ :=
  let x : Fin k → ℚ := fun _ => 0
  let z := barZ ε x i
  ((z - 2) * (1 - 2 * z) * (1 - z ^ 2) * (1 - z * (1 - z)) *
    DeltaList (((List.finRange k).filter (fun j => j ≠ i ∧ j ≠ R)).map x)) /
    z ^ (2 * k - 1) *
    (((List.finRange k).filter (fun j => j ≠ i ∧ j ≠ R)).map (fun j =>
      let w := barZ ε x j
      (1 - z * w) * (1 - z * (1 - w)) * (w - z) * (w + z - 1))).prod

def claim_1 : Prop :=
  ∀ (k : ℕ) (π : Equiv.Perm (Fin k))
    (ε : Fin k → Bool) (u i : Fin k)
    (hu : ε (π u) = false)
    (humin : ∀ v, ε (π v) = false → u ≤ v)
    (hi : i ≠ π u),
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      claim1LHS k ε i (π u) = s * claim1RHS k ε i (π u)

end Audit.A3004s19
