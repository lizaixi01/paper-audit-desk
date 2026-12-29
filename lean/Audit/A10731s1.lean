import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10731s1

abbrev Beam (K d : ℕ) := Fin K × Fin d
abbrev Eqn (K d : ℕ) := Beam K d × Beam K d

def proper (K M N d : ℕ) : Prop :=
  ∀ S : Finset (Eqn K d), (∀ e ∈ S, e.1.1 ≠ e.2.1) →
    S.card ≤ (S.image Prod.fst).card * (N - d) + (S.image Prod.snd).card * (M - d)

def claim_1 : Prop :=
  ∀ (K M N d : ℕ), 0 < K → 0 < d → d ≤ M → d ≤ N →
    (proper K M N d ↔ K * (K - 1) * d ^ 2 ≤ K * d * ((M - d) + (N - d))) ∧
    (proper K M N d ↔ (K + 1) * d ≤ M + N)

end Audit.A10731s1
