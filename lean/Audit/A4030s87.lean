import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s87

set_option maxHeartbeats 100000 in
private noncomputable def codeDistance {F : Type} [Field F]
    (D : Finset F) (k : ℕ) (u : Polynomial F) : ℕ := by
  classical
  exact sInf {d : ℕ | ∃ v : Polynomial F, v.natDegree < k ∧
    (D.filter (fun x => u.eval x ≠ v.eval x)).card = d}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ gap : ℕ, ∃ q₀ : ℕ,
    ∀ (F : Type) [Field F] [Fintype F],
      let q := Fintype.card F
      ∀ (D : Finset F) (k : ℕ) (u : Polynomial F),
        q₀ ≤ q → q - D.card = gap → 2 < k → k < q - 3 →
        u.natDegree = k + 1 → u.natDegree < D.card →
        codeDistance D k u ≠ D.card - k

end Audit.A4030s87
