import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s16

def rDegree {V : Type} [DecidableEq V] (E : Finset (Finset V)) (s : Finset V) : ℕ :=
  (Finset.filter (fun e => s ⊆ e) E).card

noncomputable def omegaZ {V : Type} [DecidableEq V] (E : Finset (Finset V)) (Z : Finset V) (r : ℕ) (v : V) (b : ℝ) : ℝ :=
  min b (((Finset.filter (fun s => s.card = r ∧ insert v s ∈ E) (Z.powerset)).card : ℕ) : ℝ)

noncomputable def hZ {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) (Z : Finset V) (r : ℕ) (b : ℝ) : ℝ :=
  Finset.sum ((Finset.univ : Finset V) \ Z) (fun v => omegaZ E Z r v b)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r d : ℕ) (E : Finset (Finset V)) (Z : Finset V) (b : ℝ),
    2 ≤ r →
    0 < b →
    (∀ e ∈ E, e.card = r + 1) →
    (∀ s : Finset V, s.card = r → rDegree E s ≤ d) →
    (∀ e ∈ E, ¬ e ⊆ Z) →
    hZ E Z r b ≤ (d : ℝ) * (Nat.choose Z.card r : ℝ)

end Audit.A3330s16
