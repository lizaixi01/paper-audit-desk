import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10731s2

abbrev Beam (K d : ℕ) := Fin K × Fin d
abbrev Eqn (K d : ℕ) := Beam K d × Beam K d

def proper (K M N d : ℕ) : Prop :=
  ∀ S : Finset (Eqn K d), (∀ e ∈ S, e.1.1 ≠ e.2.1) →
    S.card ≤ (S.image Prod.fst).card * (N - d) + (S.image Prod.snd).card * (M - d)

def claim_1 : Prop :=
  ∀ (K M N d : ℕ), 0 < K → 0 < M → 0 < N → d ≤ min M N →
    proper K M N d →
    (d : ℚ) * K / (min M N : ℕ) ≤
      1 + ((max M N : ℕ) : ℚ) / (min M N : ℕ) - (d : ℚ) / (min M N : ℕ)

end Audit.A10731s2
