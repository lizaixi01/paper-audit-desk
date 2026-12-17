import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s84

set_option maxHeartbeats 100000 in
private noncomputable def codeDistance {F : Type} [Semiring F]
    (D : Finset F) (k : ℕ) (u : Polynomial F) : ℕ := by
  classical
  exact sInf {d : ℕ | ∃ v : Polynomial F, v.natDegree < k ∧
    (D.filter (fun x => u.eval x ≠ v.eval x)).card = d}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ p₀ : ℕ,
    ∀ p : ℕ, ∀ hp : p.Prime, p₀ ≤ p → k < p - 1 →
      letI : NeZero p := ⟨hp.ne_zero⟩
      let D := (Finset.univ : Finset (ZMod p)).erase 0
      ∀ u : Polynomial (ZMod p), u.natDegree < p - 1 →
        (codeDistance D k u = p - 1 - k ↔ u.natDegree = k)

end Audit.A4030s84
