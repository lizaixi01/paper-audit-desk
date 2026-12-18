import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s22

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ hn : 0 < n,
    let F := (Finset.univ : Finset (Finset (Fin n))).filter fun A => (⟨0, hn⟩ : Fin n) ∉ A
    let shadow := F.biUnion fun A => (Finset.univ \ A).image fun i => insert i A
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧ (shadow \ F).card = 2^(n-1)

end Audit.A4346s22
