import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4065s2

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ),
    n = 2 * k → 4 ≤ k → 1 ≤ t → k - 1 + t ≤ n →
    ∀ (hh : h < k) (α v : Fin n → F) (η : F),
      Function.Injective α → (∀ i, v i ≠ 0) → η ≠ 0 →
      let code : (Fin n → F) → Prop := fun c =>
        ∃ a : Fin k → F, ∀ i, c i = v i *
          ((∑ j : Fin k, a j * α i ^ j.val) +
            η * a ⟨h, hh⟩ * α i ^ (k - 1 + t))
      let selfDual : Prop := ∀ x : Fin n → F,
        code x ↔ ∀ c : Fin n → F, code c → (∑ i, x i * c i) = 0
      let u : Fin n → F := fun i =>
        ∏ j ∈ (Finset.univ.erase i), (α i - α j)⁻¹
      let sigmaFromTop : ℕ → F := fun m =>
        (-1 : F) ^ m *
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ i ∈ s, α i
      let conditions : Prop :=
        h + t = k ∧
        (∃ r : F, r ≠ 0 ∧ ∀ i, v i ^ 2 / u i = r) ∧
        (∀ m : ℕ, 1 ≤ m → m < t → sigmaFromTop m = 0) ∧
        2 - η * sigmaFromTop (2 * t - 1) = 0
      (conditions → selfDual) ∧ (t ≤ h → selfDual → conditions)

end Audit.A4065s2
