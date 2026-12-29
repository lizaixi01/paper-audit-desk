import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10731s3

abbrev Beam (K d : ℕ) := Fin K × Fin d
abbrev Eqn (K d : ℕ) := Beam K d × Beam K d

def proper (K M N d : ℕ) : Prop :=
  ∀ S : Finset (Eqn K d), (∀ e ∈ S, e.1.1 ≠ e.2.1) →
    S.card ≤ (S.image Prod.fst).card * (N - d) + (S.image Prod.snd).card * (M - d)


def claim_1 : Prop :=
  ∀ (K M N d : ℕ), 0 < K → 0 < M → 0 < N → 0 < d → d ≤ min M N →
    (d ≤ min M (N - 1) → (proper K M N d ↔ proper K (M + 1) (N - 1) d)) ∧
    (d ≤ min (M - 1) N → (proper K M N d ↔ proper K (M - 1) (N + 1) d))

end Audit.A10731s3
