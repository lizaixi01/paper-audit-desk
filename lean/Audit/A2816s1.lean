import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2816s1

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  let V := Fin n → ℝ
  ∀ (Γhat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)),
  (∀ γ ∈ Γhat, γ.val.det = 1 ∨ γ.val.det = -1) →
  DiscreteTopology Γhat →
  ∀ (Ω : Set V),
  IsOpen Ω →
  Convex ℝ Ω →
  (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → t • x ∈ Ω) →
  (∀ x ∈ Ω, x ≠ 0) →
  (∀ x : V, x ∈ closure Ω → -x ∈ closure Ω → x = 0) →
  (∀ γ ∈ Γhat, ∀ v ∈ Ω, Matrix.mulVec γ.val v ∈ Ω) →
  (∀ (γseq : ℕ → Matrix.GeneralLinearGroup (Fin n) ℝ),
    (∀ m, γseq m ∈ Γhat) →
    Function.Injective γseq →
    (∀ v ∈ Ω, v ≠ 0 →
      Filter.Tendsto (fun m => ‖Matrix.mulVec (γseq m).val v‖) Filter.atTop Filter.atTop) ∧
    (∀ K : Set V, IsCompact K → K ⊆ Ω →
      ∀ R : ℝ, ∃ M : ℕ, ∀ m ≥ M, ∀ v ∈ K, R ≤ ‖Matrix.mulVec (γseq m).val v‖))

end Audit.A2816s1
